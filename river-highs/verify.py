#!/usr/bin/env python3
"""Check the saved flood comparisons offline with Python 3.10 or newer.

Optional argument --gauge WILW2 prints public links for one gauge.
Historical quality control only. This program has no connection to a warning system.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from datetime import datetime, timedelta
from decimal import Decimal as D, ROUND_HALF_UP
from pathlib import Path
from statistics import median
from urllib.parse import urlencode

ROOT = Path(__file__).resolve().parent
TOL = D("0.11")
DT = datetime.fromisoformat


def read(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def issue(product):
    return datetime.strptime(product[:12], "%Y%m%d%H%M")


def tenth(value):
    return D(value).quantize(D("0.1"), rounding=ROUND_HALF_UP)


def gap(x):
    return D(x["usgs_earlier_ft"]) - D(x["reported_high_ft"])


def breadth(rows):
    return (len(rows), len({x["gauge"] for x in rows}), len({x["office"] for x in rows}))


def links(x):
    print(x["gauge"], x["review"], x["earlier_ft"], "ft vs high", x["reported_high_ft"], "ft")
    for column in ["earlier_product", "later_product"]:
        k = x[column]
        print("  https://mesonet.agron.iastate.edu/api/1/nwstext/" + k)
        print("  https://mesonet.agron.iastate.edu/wx/afos/p.php?e=" + k[:12] + "&pil=" + k.split("-")[-1])
    if x["usgs_site"]:
        end = DT(x["end_utc"])
        times = "/".join(t.strftime("%Y-%m-%dT%H:%M:00Z") for t in [end-timedelta(days=1), end])
        params = dict(f="json", monitoring_location_id="USGS-"+x["usgs_site"],
                      parameter_code="00065", datetime=times, limit=2000)
        print("  https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?" + urlencode(params))


def audit(gauge):
    rows = read("sections.csv")
    reasons = Counter(x["review"] for x in rows)
    assert reasons == {"different or missing endpoint": 15, "unmapped": 116, "incomplete": 134,
                       "disagree": 62, "gap within tolerance": 2, "retained": 463}
    print("Screened discrepancies", len(rows), dict(reasons))
    assert len({(x["gauge"], x["later_product"], x["event"]) for x in rows}) == len(rows)
    keep, exact, short = [], [], []
    for x in rows:
        a, e = DT(x["earlier_utc"]), DT(x["end_utc"])
        i, j = issue(x["earlier_product"]), issue(x["later_product"])
        assert a <= i < j and a < e <= j
        assert e - a <= timedelta(days=1) and j - a <= timedelta(minutes=1410)
        assert D(x["earlier_ft"]) - D(x["reported_high_ft"]) > TOL
        if gauge == x["gauge"]:
            links(x)
        if x["review"] != "retained":
            continue
        # Two prescribed endpoints. USGS and NWS may share one instrument.
        assert x["usgs_site"] and gap(x) > TOL
        for k in ("earlier_ft", "end_ft"):
            assert abs(D(x["usgs_"+k]) - D(x[k])) <= TOL
        keep.append(x)
        if all(tenth(x["usgs_"+k]) == D(x[k]) for k in ("earlier_ft", "end_ft")):
            exact.append(x)
        if x["hours"]:
            eligible = int(x["max_spacing_min"]) <= 30 and tenth(x["usgs_end_ft"]) == D(x["end_ft"])
            assert eligible == (x["short_sample"] == "1")
            if eligible:
                short.append(x)
    assert breadth(keep) == (463, 148, 33)
    assert len({x["later_product"] for x in keep}) == 401
    assert len({(x["gauge"], x["earlier_utc"]) for x in keep}) == 430
    assert sum(int(x["max_spacing_min"]) <= 30 for x in keep) == 456
    gaps = list(map(gap, keep))
    at_least_one = [x for x in keep if gap(x) >= 1]
    assert median(gaps) == D("0.35") and sum(g > D(".50") for g in gaps) == 168
    assert len(at_least_one) == 71 and len({x["gauge"] for x in at_least_one}) == 48
    largest = max(keep, key=gap)
    assert largest["gauge"] == "WILW2" and gap(largest) == D("13.28")
    print("Retained 463 sections / 401 bulletins / 148 gauges / 33 offices")
    print("430 distinct gauge and earlier-minute pairs. Median gap", median(gaps), "ft")
    print("168 over 0.50 ft, 71 at least 1 ft at 48 gauges. Maximum", gap(largest), "ft at WILW2.")
    print("Year    sections    bulletins    gauges    gap >= 1 ft")
    for year in range(2022, 2027):
        y = [x for x in keep if x["later_product"].startswith(str(year))]
        print(year, len(y), len({x["later_product"] for x in y}),
              len({x["gauge"] for x in y}), sum(gap(x) >= 1 for x in y), sep="       ")
    assert breadth(exact) == (360, 133, 31)
    assert median(map(gap, exact)) == D(".34") and sum(gap(x) >= 1 for x in exact) == 56
    print("Both endpoints round exactly (half up): 360 sections / 133 gauges / 31 offices, 56 at least 1 ft")
    # One maximum was printed without a decimal. Preserve the original screen,
    # then test whether whole-foot rounding could matter.
    decimal_highs = [x for x in keep if "." in x["reported_high_ft"]]
    assert breadth(decimal_highs) == (462, 147, 33)
    assert len({x["later_product"] for x in decimal_highs}) == 400
    assert median(map(gap, decimal_highs)) == D(".35")
    assert sum(gap(x) >= 1 for x in decimal_highs) == 71
    only = [x for x in keep if "." not in x["reported_high_ft"]]
    assert len(only) == 1 and only[0]["gauge"] == "MLAT2"
    print("Exclude one whole-foot high: 462 sections / 400 bulletins / 147 gauges / 33 offices.")
    strict = [x for x in exact if all(D(x[k]).as_tuple().exponent == -1
              for k in ("earlier_ft", "end_ft", "reported_high_ft"))]
    assert breadth(strict) == (359, 132, 31) and sum(gap(x) >= 1 for x in strict) == 56
    print("All three heights printed to tenths and both observations round exactly: 359 sections at 132 gauges.")
    fields = ["short_ft", "start_15_min_earlier_ft", "from_end_ft", "usgs_end_ft", "day_ft"]
    matches = [sum(tenth(x[k]) == D(x["reported_high_ft"]) for x in short) for k in fields]
    assert len(short) == 163 and matches == [135, 126, 93, 4, 0]
    print("163 eligible sections with assigned hours. Matches to stored predictions", dict(zip(fields, matches)))
    # These are extracted scores. The separate 2021 panel survives only as a summary.
    impact = read("impacts.csv")
    assert len(impact) == 27 and len({(x["station"], x["issued"][:4]) for x in impact}) == 27
    split = []
    for x in impact:
        levels = [D(z.strip()) for z in x["level"].split("|")]
        assert all(D(x["first_ft"]) - v >= TOL and v - D(x["high_ft"]) >= TOL for v in levels)
        if x["ap_status"] == "agrees":
            assert all(D(x["ap_first"]) - v >= TOL for v in levels) and x["ap_level_split"] == "1"
            split.append(x)
    assert len(split) == 16
    print("Earlier observation corroborated across an impact level in 16 of 27 selected gauge-years.")



def williamson():
    rows = read("williamson.csv")
    points = [(DT(x["utc"]), D(x["usgs_ft"])) for x in rows]
    assert all(D(x["usgs_ft"]) == D(x["weather_archive_ft"]) for x in rows)
    assert [t for t, h in points] == [DT("2025-02-16 12:00") + timedelta(minutes=15*i) for i in range(97)]
    earlier = dict(points)[DT("2025-02-16 19:00")]
    peak = max(h for t, h in points)
    short = max(h for t, h in points if t > DT("2025-02-17 08:24"))
    assert (peak, earlier, short, points[-1][1]) == tuple(map(D, ("48.35", "48.08", "34.80", "30.79")))
    print("Williamson: 97 readings agree. Full day", peak, "ft. Shorter history", short, "ft.")

def replay():
    rows = read("replay.csv")
    hold = [x for x in rows if x["issue_utc"].startswith("2026-12-21")]
    assert len(rows) == 54 and len(hold) == 26
    assert all(DT(x["release_utc"]) < DT(x["issue_utc"]) for x in rows)
    def match(x, source):
        return (x[source+"_sample_utc"] == x["quoted_utc"]
                and abs(D(x[source+"_ft"])-D(x["quoted_ft"])) <= D(".051"))
    scores = [sum(match(x, k) for x in hold) for k in ["message", "export"]]
    threshold = [x for x in rows if x["flood_ft"]]
    assert scores == [23, 1] and len(threshold) == 51
    assert all((D(x["message_ft"]) >= D(x["flood_ft"])) ==
               (D(x["export_ft"]) >= D(x["flood_ft"])) for x in threshold)
    print("Report time vs later export, day two: 23 vs 1 of 26. No change of side at 51 flood stages.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gauge", type=str.upper, help="Show original archive links for this gauge.")
    audit(parser.parse_args().gauge)
    williamson()
    replay()
