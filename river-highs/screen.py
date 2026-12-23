#!/usr/bin/env python3
"""Reapply the bulletin screen to local Iowa Environmental Mesonet text batches.

Uses only the Python standard library. Makes no network calls. Reads raw files
or gzip-compressed copies. See verification.md for one small example and limits.
"""
from collections import Counter, defaultdict
from datetime import date, datetime, timedelta
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple
import argparse
import csv
import gzip
import re

ROOT = Path(__file__).resolve().parent
DAY = timedelta(days=1)
MARGIN = timedelta(minutes=30)
HEADER = re.compile(r"^(\w{6}) (\w{4}) (\d{6})(?: [A-Z]{3})?\s*\n((?:FLS|FLW|RVF|FFW|FFS)\w{3})\b", re.M)
VTEC = re.compile(r"/O\.\w{3}\.(\w{4})\.FL\.W\.(\d{4})\.\d{6}T\d{4}Z-\d{6}T\d{4}Z/")
HVTEC = re.compile(r"/(\w{5})\.[0-9NU]\.\w{2}\.(?:\d{6}T\d{4}Z\.){3}\w{2}/")
NEAR = r"(\d{1,2}):(\d{2})\s*([ap]m)\s+([A-Z]{2,5})\s+(Mon|Tue|Wed|Thu|Fri|Sat|Sun)\w*"
NUM = r"[+-]?\d+(?:\.\d+)?"
LEVEL = re.compile(r"\bAt "+NEAR+r" the stage was (missing|"+NUM+r"(?= feet\b))", re.I)
HIGH = re.compile(r"maximum river stage in the 24 hours ending at "+NEAR+r" was ("+NUM+r") feet", re.I)
ZONES = dict(EDT=-4, EST=-5, CDT=-5, CST=-6, MDT=-6, MST=-7, PDT=-7, PST=-8,
             AKDT=-8, AKST=-9, HST=-10, AST=-4, CHST=10, HDT=-9, SST=-11)
WEEK = "Mon Tue Wed Thu Fri Sat Sun".split()


class Section(NamedTuple):
    gauge: str
    office: str
    event: str
    product: str
    issue: datetime
    at: datetime | None
    level: D | None
    end: datetime | None
    high: D | None


def records(filename):
    with (ROOT / filename).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def date_product(text, start, end):
    m = HEADER.search(text)
    if not m:
        raise ValueError("Missing WMO header")
    day, hour, minute = (int(m[3][i:i+2]) for i in (0, 2, 4))
    for d in (start, end, end - DAY):
        try:
            t = datetime(d.year, d.month, day, hour, minute)
        except ValueError:
            continue
        if start <= t.date() < end or (t.date() == end and hour == minute == 0):
            return t, f"{t:%Y%m%d%H%M}-{m[2]}-{m[1]}-{m[4]}"
    raise ValueError("Cannot assign issue time inside the archive interval")


def statement(pattern, text, issue):
    matches = pattern.findall(text)
    if len(matches) != 1:
        return None, None
    hour, minute, ampm, zone, weekday, height = matches[0]
    if zone.upper() not in ZONES or height.lower() == "missing" or D(height) == -9999:
        return None, None
    offset = timedelta(hours=ZONES[zone.upper()])
    local = issue + offset
    days = (local.weekday() - WEEK.index(weekday.title())) % 7
    h = int(hour) % 12 + (12 if ampm.lower() == "pm" else 0)
    when = (local - timedelta(days=days)).replace(hour=h, minute=int(minute)) - offset
    if when > issue or (issue - when).days > 3:
        return None, None
    return when, D(height)


def parse(data, spec, seen, totals):
    start, end = (date.fromisoformat(spec[k]) for k in ("start_utc", "end_utc"))
    if data.count(b"\x01") != int(spec["records"]):
        raise ValueError("Unexpected number of bulletin separators")
    for raw in data.split(b"\x01")[1:]:
        totals["raw"] += 1
        key = start.year, sha256(raw.strip()).digest()
        if key in seen:
            totals["duplicates"] += 1
            continue
        seen.add(key)
        text = raw.decode("latin1")
        issue, product = date_product(text, start, end)
        if issue.year != start.year or issue.date() >= date(2026, 12, 22):
            continue
        totals["products"] += 1
        for part in text.split("$$"):
            if ".FL.W." not in part:
                continue
            v, h = VTEC.findall(part), HVTEC.findall(part)
            if len(v) != 1 or len(h) != 1 or h[0] == "00000":
                continue
            totals["sections"] += 1
            body = " ".join(part.split())
            at, level = statement(LEVEL, body, issue)
            finish, high = statement(HIGH, body, issue)
            if high is not None:
                totals["highs"] += 1
            if at is not None or finish is not None:
                yield Section(h[0], *v[0], product, issue, at, level, finish, high)


def screen(rows, totals):
    """Count all three windows before looking at the saved cases."""
    prior = defaultdict(list)
    for s in sorted(rows, key=lambda x: (x.issue, x.gauge, x.product)):
        history = prior[s.issue.year, s.office, s.gauge, s.event]
        if s.high is not None:
            stamps = defaultdict(set)
            for a in history:
                if a.issue < s.issue and s.end-DAY < a.at < s.end:
                    stamps[a.at].add(a.level)
            candidates = [a for a in history if a.issue < s.issue and
                          a.at in stamps and len(stamps[a.at]) == 1]
            for which, left in (("label", s.end-DAY), ("issue", s.issue-DAY),
                                ("margin", s.issue-DAY+MARGIN)):
                eligible = [a for a in candidates if (a.at >= left if which == "margin" else a.at > left)]
                if not eligible:
                    continue
                totals[which] += 1
                value = max(a.level for a in eligible)
                if value - s.high > D("0.11"):
                    totals[which+"_flag"] += 1
                    if which == "margin":
                        yield s, [a for a in eligible if a.level == value]
        if s.level is not None:
            history.append(s)


def index():
    """Reconcile the saved archive counts, before applying any parser."""
    specs = records("batches.csv")
    by_hash = {r["sha256"]: r for r in specs}
    if len(specs) != 241 or len(by_hash) != len(specs):
        raise ValueError("Manifest is incomplete or has duplicate hashes")
    for kind in ("FLS", "FLW"):
        cursor = "2022-01-01"
        for r in specs:
            if r["kind"] != kind:
                continue
            if r["start_utc"] != cursor or r["end_utc"] <= cursor:
                raise ValueError(f"{kind} gap or overlap at {cursor}")
            cursor = r["end_utc"]
        if cursor != "2026-12-22":
            raise ValueError(f"{kind} ends at {cursor}")
    n = sum(int(r["records"]) for r in specs)
    if n != 210730:
        raise ValueError("Wrong archive count")
    return by_hash


def prefixes(supplied):
    # A partial year can be checked through its first gap in either series.
    ends = {}
    for year in range(2022, 2027):
        cursors = []
        for kind in ("FLS", "FLW"):
            cursor = f"{year}-01-01"
            for r in supplied:
                if r["kind"] == kind and r["start_utc"] == cursor and cursor.startswith(str(year)):
                    cursor = r["end_utc"]
            cursors.append(cursor)
        ends[year] = date.fromisoformat(min(cursors))
    return ends


def compare(hits, covered, demo):
    # Only now read the previously published selection. Accept any tied maximum.
    def wanted(issue, product):
        if demo:
            return issue.date() < date(2022, 1, 16) and product.split("-")[-1].startswith("FLS")
        return issue.date() < covered[issue.year]

    expected = {}
    for r in records("sections.csv"):
        code = r["later_product"]
        if wanted(datetime.strptime(code[:12], "%Y%m%d%H%M"), code):
            expected[r["gauge"], r["event"], code] = r
    matched, ties, differences = 0, 0, []
    for s, earlier in hits:
        if not wanted(s.issue, s.product):
            continue
        key = s.gauge, s.event, s.product
        rec = expected.pop(key, None)
        if (rec and s.office == rec["office"] and s.high == D(rec["reported_high_ft"])
                and s.end == datetime.fromisoformat(rec["end_utc"])
                and any(a.product == rec["earlier_product"] and a.level == D(rec["earlier_ft"])
                        and a.at == datetime.fromisoformat(rec["earlier_utc"]) for a in earlier)):
            matched += 1
            ties += int(len(earlier) > 1)
        else:
            differences.append(key)
    print("Matched flags:", matched, "including", ties, "with tied maxima.")
    if expected or differences:
        raise ValueError(f"Missing: {len(expected)}. New or differing: {len(differences)}. "
                         f"First keys: {(list(expected)+differences)[:3]}")


def run(inputs):
    specs = index()
    seen, totals, rows, supplied = set(), Counter(), [], []
    for raw in inputs:
        b = gzip.decompress(raw) if raw.startswith(b"\x1f\x8b") else raw
        spec = specs.get(sha256(b).hexdigest())
        if not spec or spec in supplied:
            raise ValueError("Unrecognised or repeated batch. Check the original bytes and dates.")
        rows.extend(parse(b, spec, seen, totals))
        supplied.append(spec)
    supplied.sort(key=lambda x: x["start_utc"])
    hits = list(screen(rows, totals))
    print("Batches:", len(supplied), "Raw records:", totals["raw"], "Duplicates:", totals["duplicates"])
    print("Products:", totals["products"], "Point sections:", totals["sections"], "Highs:", totals["highs"])
    for w in ("label", "issue", "margin"):
        print(w, "comparable:", totals[w], "flags:", totals[w+"_flag"])
    covered = prefixes(supplied)
    years = {y: str(d - DAY) for y,d in covered.items() if d > date(y,1,1)}
    demo = len(supplied) == 1 and supplied[0]["kind"] == "FLS" and supplied[0]["start_utc"] == "2022-01-01"
    if demo:
        print("Single-batch example. Only FLS statements were supplied.")
    elif years:
        print("Paired coverage from 1 January through", years)
        print("Only flags within that coverage are checked against sections.csv.")
    else:
        print("Partial inputs only. No paired coverage from 1 January. No comparison to sections.csv.")
        return
    compare(hits, covered, demo)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*", help="Local IEM response files, plain or gzip")
    args = parser.parse_args()
    if args.files:
        run(p.read_bytes() for p in args.files)
    else:
        index()
        print("Manifest only: 241 batches, 210730 records before deduplication.")
        print("Supply local text or .gz files to run the screen. See verification.md.")
