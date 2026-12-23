#!/usr/bin/env python3
"""Rebuild the pre-repair Westminster calibration and test, Python 3.10+.

Uses accepted frequencies in broadcasts.csv. The calculation needs no audio
or network. NumPy is optional for the block resampling interval.
"""
import csv
from collections import defaultdict
from datetime import datetime, timedelta
from math import log, exp
from pathlib import Path
from statistics import median, mean

B = 0.000168
CSV = Path(__file__).with_name("broadcasts.csv")


def classify(row):
    name = row["archive_id"].split("_")
    t = datetime.strptime(name[4]+name[5], "%Y%m%d%H%M%S")
    phase = "pilot" if t.year == 2017 and t.month in (1, 6) and t.day <= 7 else (
        "repair" if t >= datetime(2017, 8, 21, 11) else "test")
    pitches = {k: float(v) for k, v in row.items() if k.endswith("_Hz") and v}
    if float(row["melody_score"] or 0) < 7 or len(pitches) < 8:
        pitches.clear()
    return dict(time=t, slot=name[6], phase=phase, hz=pitches,
                decoded=bool(row["melody_score"]),
                air=float(row["park_6h_C"]) if row["park_6h_C"] else None,
                prior=float(row["day_before_C"]) if row["day_before_C"] else None,
                season=float(row["seasonal_C"]) if row["seasonal_C"] else None,
                week=float(row["week_before_C"]) if row["week_before_C"] else None)


def calibrate(pilot):
    lines = defaultdict(list)
    for r in pilot:
        if r["air"] is not None:
            for tone, f in r["hz"].items():
                lines[tone].append(log(f)+B*r["air"])
    return {k: median(y) for k, y in lines.items() if len(y) >= 3}


def estimate(r, zero):
    values = [(zero[k]-log(f))/B for k, f in r["hz"].items() if k in zero]
    return median(values) if len(values) >= 8 else None


def mae(rows, col):
    return mean(abs(r[col]-r["air"]) for r in rows)


def interval(rows):
    # Nonempty seven-day blocks, same calibration in every resample.
    try:
        import numpy as np
    except ImportError:
        print("NumPy unavailable. Skipped the optional resampling interval.")
        return
    blocks = defaultdict(list)
    for r in rows:
        b = (r["time"]-datetime(2016, 8, 11)).days // 7
        blocks[b].append(abs(r["estimate"]-r["air"]))
    v = np.array([(sum(blocks[k]), len(blocks[k])) for k in sorted(blocks)])
    ix = np.random.default_rng(20261220).integers(len(v), size=(5000, len(v)))
    s, n = v[ix].sum(axis=1).T
    lo, hi = np.quantile(s/n, [.025, .975])
    assert (round(lo, 2), round(hi, 2)) == (.53, .79)
    print(f"Seven-day blocks ({len(v)}), 95% interval {lo:.4f} to {hi:.4f} C")


def main():
    with CSV.open(encoding="utf-8", newline="") as f:
        data = [classify(x) for x in csv.DictReader(f)]
    pilot, test, repair = [[x for x in data if x["phase"] == phase]
                            for phase in ("pilot", "test", "repair")]
    assert (len(data), len(pilot), len(test), len(repair)) == (603, 25, 448, 130)
    assert sum(bool(x["hz"]) and x["air"] is not None for x in pilot) == 18
    zero = calibrate(pilot)
    print(f"Calibration: 18 openings, {len(zero)} lines. Example at 0 C: {exp(zero['q1019_Hz']):.6f} Hz")
    for r in data:
        r["estimate"] = estimate(r, zero)
    scored = [x for x in test if x["estimate"] is not None and x["air"] is not None]
    assert sum(r["decoded"] for r in test) == 447
    assert sum(r["estimate"] is not None for r in test) == 203
    assert sum(r["estimate"] is not None for r in repair) == 2
    assert len(scored) == 190 and len({x["time"].date() for x in scored}) == 119
    print("448 test broadcasts, 447 decoded, 203 passed sound tests, 190 with complete weather.")
    for slot, n, expected, near in [("Six", 92, .42, 84), ("Midnight", 98, .86, 71), ("All", 190, .65, 155)]:
        rows = [x for x in scored if slot == "All" or x["slot"] == slot]
        e = [x["estimate"]-x["air"] for x in rows]
        m = mae(rows, "estimate")
        within = sum(abs(x) <= 1 for x in e)
        assert (len(e), round(m, 2), within) == (n, expected, near)
        print(f"{slot}: n={n}, mean absolute {m:.6f} C, median absolute {median(map(abs,e)):.4f}, "
              f"bias {mean(e):+.4f}, within 1 C {within}")
    interval(scored)
    common = [x for x in scored if x["prior"] is not None and x["season"] is not None]
    errors = [mae(common, k) for k in ("estimate", "prior", "season")]
    assert len(common) == 180 and [round(e, 2) for e in errors] == [.65, 1.96, 2.76]
    print("Common 180, bells / prior day / seasonal:", *(f"{v:.5f}" for v in errors))
    week = [x for x in scored if x["week"] is not None]
    assert len(week) == 181
    shifted = mean(abs(r["estimate"]-r["week"]) for r in week)
    assert round(shifted, 2) == 3.69
    print("Common 181, bells vs same / week-earlier weather:", round(mae(week, "estimate"), 4), round(shifted, 4))
    by_day = {(r["time"].date(), r["slot"]): r for r in scored}
    pairs = [(r, by_day.get((d-timedelta(days=1), slot))) for (d, slot), r in by_day.items()]
    pairs = [(r, p) for r, p in pairs if p]
    large = [(r, p) for r, p in pairs if abs(r["air"]-p["air"]) >= 2-1e-7]
    correct = sum((x["estimate"]-y["estimate"])*(x["air"]-y["air"]) > 0 for x, y in large)
    assert (len(pairs), len(large), correct) == (123, 52, 52)
    print("Adjacent days: 123 pairs, 52 changing by at least 2 C. Correct direction in all 52.")
    points = [(r["air"], log(r["hz"]["q1019_Hz"])) for r in scored if "q1019_Hz" in r["hz"]]
    x0 = mean(a for a, b in points)
    slope = 1e6*sum((a-x0)*b for a, b in points)/sum((a-x0)**2 for a, b in points)
    assert len(points) == 188 and round(slope, 2) == -169.25
    print(f"1,019 Hz line: n={len(points)}, slope {slope:.4f} ppm per C")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    main()
