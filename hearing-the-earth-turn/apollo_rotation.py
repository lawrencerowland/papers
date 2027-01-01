"""The Earth's rotation in Apollo 17 radio echoes
Held-out test on the third lunar excursion, 13–14 December 1972 UTC.

Run python apollo_rotation.py with ffmpeg on PATH, numpy, scipy and ephem.
Tested using numpy 2.3.5, scipy 1.17.0 and ephem 4.2.1. About 40 MiB of
public MP3s are streamed into memory. Nothing is uploaded or saved. For
local files set APOLLO_AUDIO to their directory. --rows prints peak data.
Use --table for a short numerical check from echoes.csv without retrieving audio.
The table is read only after peak selection and scoring in a full run.

Sources
https://apollojournals.org/alsj/a17/a17.html
https://apollojournals.org/alsj/a17/a17.clsout3.html#1694044
https://www.honeysucklecreek.net/msfn_missions/Apollo_17_mission/hl_apollo_17.html
https://www.nasa.gov/wp-content/uploads/static/history/SP-4029/Apollo_17i_Timeline.htm
The mission clock was advanced by 2h40. The journal reports station trouble at
169:40:44 and Lindsay's narrative also places a change near that time.
The separate tracking table gives a different time. We stop before either.
The tracking station and dates were known. The recordings were held back.

Plan recorded in the session before fetching the audio (private, not registered)
Apollo 17, EVA 3, pre-audio plan. Use six half-open one-hour bins starting 163:33:00 and ending 169:33:00 on the corrected mission clock, about seven minutes before communication trouble at 169:40:44 in the journal. Use the original A17 scan() and no handover fitting, with the 23 or so clips covering the interval. Correct speed using the nominal 60 Hz line. Broad fixed target 2500 <= delay ms < 2620, control bands [2380,2500) and [2620,2740); all are taken from the same raw peak scan, no residual gate. Station prediction = Goldstone round trip to Moon centre at each detected time + 69.75 ms (mean of 69.5 and 70.0 from previous EVAs). No fitted constants or peaks omitted from the target band. Score unweighted hourly medians for both observations and predictions at retained times, with equal weight per hour. At hour midpoints predicted 2573.07,2566.27,2561.43,2558.78,2558.37,2560.13 ms, change -12.94 ms, vs centre -7.60 ms. Earlier and later radio route unknown in detail, assume unchanged Goldstone for interval.
Require >=4 target peaks per hour, >=30 total, at least three hours with >=2 distinct audio files contributing, and total target count >=twice either same-width control. Otherwise insufficient. To pass, require station prediction RMS error <=2.5 ms and <=75% of the RMS error of each of these two rivals fitted to the six points: geocentric delay with best additive constant, and best straight line against median detection time. Require last minus first negative and within 3 ms of predicted difference at actual detection times. Require bend = mean of first and last hours minus mean of hours 3 and 4 >=3ms. Hour 6 vs 5 direction reported separately, not required (small change). Secondary controls: compare raw lag, Quindar tones if present, and look at all 720 permutations of 6 hourly median deviations from geocentre with intercept removed, compared for agreement with predicted station deviations. No interpretation as independent randomisation. Report all failures. No additional walks or detector changes.

The time code at the start of each journal clip is approximate. Only seconds
with audio are used. Echo candidates in adjacent bins may overlap. The 69.75 ms
offset absorbs fixed ground-path and lunar-surface effects and is not a new
measurement of distance. This tests a known rotating-station prediction.
The frequency check and sensitivity tests do not enter the pass decision.
"""

import os, sys, hashlib, subprocess as sp, urllib.request as u
from itertools import permutations
import numpy as np
import ephem as e
import scipy.signal as sig
from scipy.fft import rfft, irfft
from scipy.ndimage import uniform_filter1d as uf

mission = 17
start = 163 * 3600 + 33 * 60
end = start + 6 * 3600
digests = {
    "A17A1631953.mp3": "e4c14f52f5f9ad67",
    "A17A1633344.mp3": "129b7d0877e1ddea",
    "A17A1635745.mp3": "4a51f8793d9a8d30",
    "A17A1641107.mp3": "01ff59575c16f05e",
    "A17A1642335.mp3": "998b150c8ec5b200",
    "A17A1643751.mp3": "f22234bf276dad32",
    "A17A1645119.mp3": "3e7b9fa05800d841",
    "A17A1650430.mp3": "8724e04370dbd1a3",
    "A17A1652749.mp3": "5f853400de51d3e8",
    "A17A1655334.mp3": "2ee48a1aeb6159d2",
    "A17A1660233.mp3": "240187d28b8c11ef",
    "A17A1661610.mp3": "ae4d7f30b176fe75",
    "A17A1663100.mp3": "bca4af2193f075e4",
    "A17A1664946.mp3": "eb8db6e18e43e431",
    "A17A1671427.mp3": "f68eb7f81244f17f",
    "A17A1672735.mp3": "6f1b587f61449519",
    "A17A1673530.mp3": "cc00b9e127507f1a",
    "A17A1675510.mp3": "4d399a5ea8239cdb",
    "A17A1681612.mp3": "b69e2307e791e8b0",
    "A17A1683550.mp3": "5e6e6ee08add18c1",
    "A17A1684856.mp3": "7e84f56fa97d897c",
    "A17A1685822.mp3": "0430507136a231fa",
    "A17A1691754.mp3": "737887fdff425fb3",
}
files = list(digests)

sites = {
    "G": ("-116.89", "35.425"),
    "H": ("148.977", "-35.584"),
    "M": ("-4.25", "40.43"),
}
epoch = {15: "1971/07/26 13:34:00", 17: "1972/12/07 02:53:00"}


def loadfile(f):
    local = os.getenv("APOLLO_AUDIO")
    if local:
        with open(os.path.join(local, f), "rb") as src:
            mp3 = src.read()
    else:
        with u.urlopen(
            f"https://apollojournals.org/alsj/a{mission}/" + f, timeout=120
        ) as src:
            mp3 = src.read()
    if not hashlib.sha256(mp3).hexdigest().startswith(digests[f]):
        raise RuntimeError("Source has changed: " + f)
    cmd = [
        "ffmpeg",
        "-v",
        "error",
        "-i",
        "pipe:0",
        "-ar",
        "8000",
        "-ac",
        "1",
        "-f",
        "f32le",
        "-",
    ]
    return np.frombuffer(sp.check_output(cmd, input=mp3), dtype="<f4")


def geo(t):
    ob = e.Observer()
    ob.date = e.Date(epoch[mission]) + t / 86400
    ob.pressure = 0
    q = {"centre": e.Moon(ob.date).earth_distance * e.meters_per_au * 2 / 299792.458}
    for k, (lon, lat) in sites.items():
        ob.lon = lon
        ob.lat = lat
        ob.elevation = 1000
        moon = e.Moon(ob)
        q[k] = moon.earth_distance * e.meters_per_au * 2 / 299792.458
        q[k + "alt"] = float(moon.alt)
    return q


def sec(t):
    s = int(t[4:11])
    return s // 10000 * 3600 + s // 100 % 100 * 60 + s % 100


def hms(v):
    h = int(v // 3600)
    m = int(v // 60 % 60)
    s = int(v % 60)
    return "%02d:%02d:%02d" % (h, m, s)


def tone(x, f0=60, span=2):
    z = abs(rfft(x * np.hanning(len(x)), len(x) * 4))
    df = 8000 / (len(x) * 4)
    i = round((f0 - span) / df)
    j = round((f0 + span) / df)
    k = np.argmax(z[i:j]) + i
    if not np.any(z[i:j]):
        return np.nan, 0.0
    return (k + 0.5 * (z[k - 1] - z[k + 1]) / (z[k - 1] + z[k + 1] - 2 * z[k])) * df, z[
        k
    ] / max(1e-20, np.median(z[i:j]))


# prewhiten on overlapping 32ms Fourier slices; preserve band energy relative to floor
def narrow(x):
    from scipy.fft import rfft, irfft

    k = 256
    s = 64
    win = np.hanning(k).astype("f") ** 0.5
    y = np.zeros(len(x), "f")
    for i in range(0, len(x) - k, 8000 * 24):
        z = np.lib.stride_tricks.sliding_window_view(x[i : i + 8000 * 24 + k - s], k)[
            ::s
        ]
        p = rfft(win * z)
        ab = abs(p)
        den = (
            ab
            + np.mean(ab[:, 11:72], axis=1)[:, None] * 0.35
            + np.median(ab[:, 11:72]) * 0.15
            + 1e-9
        )
        p /= den
        p[:, :11] = 0
        p[:, 72:] = 0
        # whiten localized stationary tones
        w = irfft(p) * win
        for j in range(4):
            b = w[j::4].ravel()
            y[i + j * s : i + j * s + len(b)] += b
    # adaptive whitening of long-lived narrow peaks
    k = 8192
    s = 4096
    win = np.hanning(k).astype("f") ** 0.5
    a = np.lib.stride_tricks.sliding_window_view(y, k)[::s]
    z = rfft(a * win)
    v = abs(z)
    h = uf(v**2, 7, axis=0)
    z /= np.sqrt(np.maximum(1e-5, h + uf(h, 49, axis=1) * 0.1))
    z[:, :350] = 0
    z[:, 2200:] = 0
    w = irfft(z) * win
    out = np.zeros_like(y)
    for i in [0, 1]:
        a = w[i::2].ravel()
        out[i * s : i * s + len(a)] += a
    return out


def peaky(y, w=8000):
    left = 16000
    right = 32000
    n = 24000
    view = np.lib.stride_tricks.sliding_window_view(y, right + w)[:: w // 2]
    out = []
    for k in range(0, len(view), 64):
        v = view[k : k + 64]
        a = v[:, :w]
        b = v[:, left:]
        R = irfft(rfft(b, n=n) * np.conj(rfft(a, n=n)), n=n)[:, : right - left]
        z = abs(R) / np.maximum(np.std(R, axis=1)[:, None], 1e-7)
        jj = np.argmax(z, axis=1)
        out.append(
            np.column_stack(
                (
                    (np.arange(len(v)) + k) * 0.5,
                    (left + jj) / 8,
                    z[np.arange(len(v)), jj],
                )
            )
        )
    return np.vstack(out)


def scan(f, x):
    t0 = sec(f)
    i = files.index(f)
    limits = end if i == len(files) - 1 else min(end, sec(files[i + 1]))
    sid = np.arange(0, len(x), 120000)
    fs = np.array(
        [tone(x[l : l + 120000], 60, 6)[0] if l + 32000 < len(x) else 60.0 for l in sid]
    )
    good = np.flatnonzero(np.isfinite(fs))
    if len(good) != len(fs):
        # Silence may leave the frequency undefined. Fill only for elapsed time, never for detections.
        fs = (
            np.interp(np.arange(len(fs)), good, fs[good])
            if len(good)
            else np.full_like(fs, 60.0)
        )
    elapsed = np.r_[0, (fs / 60 * np.diff(np.r_[sid, len(x)] / 8000)).cumsum()]
    chosen = {}
    peaks = peaky(narrow(x))
    for row in peaks[peaks[:, 2] >= 5.45]:
        t, d, r = row[:3]
        at = t0 + np.interp(t, np.r_[sid, len(x)] / 8000, elapsed)
        if at < start or at >= limits:
            continue
        key = int(at // 15)
        k = int(t * 8000)
        fr, z = tone(x[max(k - 16000, 0) : k + 48000], 60, 6)
        if not z > 8:
            continue
        v = [t, r, d, fr, d * fr / 60]
        v = np.round(v, 5).tolist()
        if key not in chosen or chosen[key][2] < v[1]:
            chosen[key] = [at, *v]
    coverage = max(0, min(t0 + elapsed[-1], limits) - max(t0, start))
    return round(float(coverage), 2), [
        np.round([i, *v], 7).tolist() for v in sorted(chosen.values())
    ]


def evaluate(obs):
    d = np.array([r for _, _, _, rows in obs for r in rows])
    print(
        "coverage in seconds",
        round(sum(s for _, _, s, _ in obs), 1),
        "of 21600. Total peak candidates",
        len(d),
    )
    start = 163 * 3600 + 33 * 60
    assert np.all((d[:, 1] >= start) & (d[:, 1] < start + 21600))
    labels = ((d[:, 1] - start) // 3600).astype(int)
    medians = []
    print(
        "hour / lower control / target / upper control / files / observed / predicted / centre / raw / median time"
    )
    counts = []
    for h in range(6):
        rows = d[labels == h]
        f = rows[:, 6]
        n = [int(np.sum((f >= v) & (f < v + 120))) for v in [2380, 2500, 2620]]
        z = rows[(f >= 2500) & (f < 2620)]
        n.append(len(set(z[:, 0])))
        counts.append(n)
        if not len(z):
            print(h + 1, *n, "no candidates")
            continue
        times = z[:, 1]
        pred = [geo(t) for t in times]
        row = [
            np.median(z[:, 6]),
            np.median([q["G"] for q in pred]) + 69.75,
            np.median([q["centre"] for q in pred]),
            np.median(z[:, 4]),
            np.median(times),
        ]
        print(h + 1, *n, *[round(float(x), 4) for x in row[:-1]], hms(row[-1]))
        medians.append(row)
    lo, mid, hi, nf = np.array(counts).T
    enough = (
        min(mid) >= 4
        and sum(mid) >= 30
        and sum(nf >= 2) >= 3
        and sum(mid) >= 2 * max(sum(lo), sum(hi))
    )
    print(
        "counts", int(sum(lo)), int(sum(mid)), int(sum(hi)), "sufficient", bool(enough)
    )
    if len(medians) < 6:
        print("Insufficient")
        return
    obs, station, centre, raw, t = np.array(medians).T
    hours = (t - start) / 3600
    flat = centre + np.mean(obs - centre)
    line = np.polyval(np.polyfit(hours, obs, 1), hours)

    def rms(z):
        return float(np.sqrt(np.mean(z * z)))

    a, c, l = (rms(obs - y) for y in (station, flat, line))

    def change(x):
        return float(x[-1] - x[0])

    def bend(x):
        return float((x[0] + x[-1] - x[2] - x[3]) / 2)

    print("RMS (ms), station, centre, line", a, c, l)
    print(
        "changes (ms), measured, station, centre, raw",
        *[change(v) for v in (obs, station, centre, raw)],
    )
    print("bend (ms) measured, station", bend(obs), bend(station))
    print(
        "last two hours (ms) measured, station",
        obs[-1] - obs[-2],
        station[-1] - station[-2],
    )
    gate = [
        enough,
        a <= 2.5,
        a <= 0.75 * c,
        a <= 0.75 * l,
        change(obs) < 0,
        abs(change(obs) - change(station)) <= 3,
        bend(obs) >= 3,
    ]
    print("gates", list(map(bool, gate)), "PASS" if all(gate) else "NO PASS")
    print("hourly residuals, ms", np.round(obs - station, 3))
    # Descriptive order test after subtracting geocentric motion and a mean.
    x = obs - flat
    y = station - centre
    y -= y.mean()
    loss = rms(x - y)
    print(
        "permutations tied or closer",
        sum(rms(np.array(p) - y) <= loss + 1e-10 for p in permutations(x)),
        "of 720",
    )
    print(
        "raw lag vs station after additive correction (RMS ms)",
        rms(raw - station - np.mean(raw - station)),
    )
    return d, medians


def quindar(x):
    # Find short narrow tones without first using the 60 Hz line
    z = x[: len(x) // 640 * 640].reshape(-1, 640)
    out = []
    for start in range(0, len(z) - 1, 1200):
        y = z[start : start + 1200]
        h = abs(rfft(y * np.hanning(640), axis=-1))
        p = (h[:, 194:208] ** 2).sum(axis=1) / np.maximum(
            1e-8, (h[:, 20:] ** 2).sum(axis=1)
        )
        for k in sig.find_peaks(p, distance=6, height=0.65)[0]:
            i = (k + start) * 640
            a = x[i - 320 : i + 960]
            if len(a) != 1280:
                continue
            f, s = tone(a, 2510, 90)
            g, j = tone(x[max(0, i - 32000) : i + 32000], 60, 6)
            if s > 20 and j > 8 and 2450 <= f < 2580:
                ref = 2475 if f < 2516 else 2525
                out.append([i / 8e3, f, ref, g])
    return out


def diagnostic(obs, pulses):
    pairs = []
    for j, ((f, _, cover, d), p) in enumerate(zip(obs, pulses)):
        if not p or not cover:
            continue
        pp = np.array(p)
        pairs.extend(pp)
    s, f, r, g = np.array(pairs).T
    e = 1e3 * (f / r - g / 60) * 2.56
    print(
        len(e),
        "candidate tones. Frequency discrepancy in Hz, before and after:",
        np.median(abs(f - r)),
        np.median(abs(f * 60 / g - r)),
    )
    print(
        "Clock discrepancy over 2.56s in ms",
        np.percentile(e, [5, 25, 50, 75, 95]),
        np.median(abs(e)),
    )
    print("Spearman rank r")
    from scipy.stats import spearmanr

    print(spearmanr(g, f / r).statistic)
    for ref in (2475, 2525):
        k = r == ref
        print(
            ref,
            int(sum(k)),
            np.median(abs(f[k] * 60 / g[k] - r[k])),
            np.percentile(e[k], [25, 50, 75]),
        )


def checks(obs):
    d = np.array([r for _, _, _, rows in obs for r in rows])
    start = 163 * 3600 + 33 * 60
    z = d[(d[:, 6] >= 2500) & (d[:, 6] < 2620)]

    def score(a):
        t = (a[:, 1] - start) // 3600
        station = [geo(s)["G"] + 69.75 for s in a[:, 1]]
        res = np.array(
            [
                np.median(a[t == h, 6]) - np.median(np.array(station)[t == h])
                for h in range(6)
            ]
        )
        return np.sqrt(np.mean(res**2))

    drops = [score(z[z[:, 0] != j]) for j in set(z[:, 0])]
    print(
        "Files:", len(drops), "RMS dropping one file at a time", min(drops), max(drops)
    )
    a = z[np.r_[True, np.diff(z[:, 1]) >= 15]]
    print("After removing neighbours within 15s", len(a), score(a))
    print("RMS of corrected hourly medians minus prediction", score(z))
    pred = np.array([geo(s)["G"] + 69.75 for s in z[:, 1]])
    print(
        "individual median abs, largest, within two",
        np.median(abs(z[:, 6] - pred)),
        max(abs(z[:, 6] - pred)),
        sum(abs(z[:, 6] - pred) <= 2),
    )
    print("min separation", np.min(np.diff(z[:, 1])))
    print("worst rows")
    for i in np.argsort(-abs(z[:, 6] - pred))[:6]:
        print(int(z[i, 0]), hms(z[i, 1]), z[i, 2], z[i, 6], pred[i])


def timing_check(obs=None):
    """Secondary checks only. The journal gives passage starts, not sample times."""
    import csv
    from pathlib import Path

    with Path(__file__).with_name("echoes.csv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src))
    if obs is not None:
        # This comparison is made only after the original detector has run in full.
        measured = {
            (f, t): (at, raw, hz, ms)
            for f, _, _, group in obs
            for _, at, t, _, raw, hz, ms in group
            if 2500 <= ms < 2620
        }
        keyed = {
            (r["file"], float(r["file_s"])): tuple(
                float(r[k]) for k in ("mission_s", "lag_ms", "hum_hz", "corrected_ms")
            )
            for r in rows
        }
        if measured.keys() != keyed.keys() or not all(
            np.allclose(measured[k], keyed[k], rtol=0, atol=[0.1, 0.13, 0.0005, 0.16])
            for k in keyed
        ):
            raise ValueError("The fresh scan differs from echoes.csv. Inspect --rows.")
        print("Full scan agrees with echoes.csv within stated rounding tolerances.")
    times = np.array([float(r["mission_s"]) for r in rows])
    y = np.array([float(r["corrected_ms"]) for r in rows])
    call = np.array([sec("A17A" + r["passage"].replace(":", "")) for r in rows])
    assert np.allclose(
        y, [float(r["lag_ms"]) * float(r["hum_hz"]) / 60 for r in rows],
        rtol=0, atol=0.00023
    )
    def rms(z):
        return float(np.sqrt(np.mean(z**2)))

    for mode in ("file clock", "commander only", "all passages"):
        t = times.copy()
        if mode == "commander only":
            which = call == 167 * 3600 + 7 * 60 + 11
            t[which] = call[which]
        if mode == "all passages":
            t = call
        group = ((t - start) // 3600).astype(int)
        def med(q):
            a = np.asarray(q)
            return np.array([np.median(a[group == h]) for h in range(6)])
        here = [geo(k) for k in t]
        p = med([r["G"] for r in here]) + 69.75
        c = med([r["centre"] for r in here])
        a = med(y)
        x = (med(t) - start) / 3600
        print(mode, "counts", np.bincount(group), "observed", np.round(a, 5))
        print("predicted", np.round(p, 5), "RMS", rms(a-p))
        if mode == "file clock":
            print("RMS, centre + offset, fitted line, fitted quadratic",
                  rms(a-c-(a-c).mean()), *[rms(a-np.polyval(np.polyfit(x, a, deg), x)) for deg in (1,2)])
            print("Hour midpoint RMS",
                  rms(a-np.array([geo(start+1800+h*3600)["G"]+69.75 for h in range(6)])))
            # Girlanda's Houston coordinates, same nominal elevation as in geo().
            sites["Houston"] = ("-95:21:37", "29:45:26")
            try:
                u = med([geo(k)["Houston"] for k in t])
                print("Houston + offset RMS", rms(a-u-(a-u).mean()))
            finally:
                del sites["Houston"]
            z = (call - t)
            print("Passage minus sample clock (s), min, max, count beyond one minute",
                  z.min(), z.max(), (np.abs(z) > 60).sum())
            print("Last hour minus previous, ms", a[5]-a[4], p[5]-p[4])
    print("Re-timing keeps the detections fixed. It cannot reconstruct missing audio.")


if __name__ == "__main__":
    if "--table" in sys.argv:
        timing_check()
        sys.exit(0)
    obs, pulses = [], []
    for f in files:
        x = loadfile(f)
        covered, rows = scan(f, x)
        obs.append((f, digests[f], covered, rows))
        pulses.append(quindar(x))
        if "--rows" in sys.argv:
            for j, at, t, score, raw, hz, ms in rows:
                print(f, hms(at), t, score, raw, hz, ms)
        del x
    evaluate(obs)
    checks(obs)
    diagnostic(obs, pulses)
    timing_check(obs)
