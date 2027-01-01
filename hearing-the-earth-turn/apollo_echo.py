"""Can a moonwalk recording tell us when the ground station changed?
Reproduction code for the station handover annex. No audio is bundled.

Run one walk at a time to limit memory and execution time.
    python apollo_echo.py 17a --shuffle
    python apollo_echo.py 17b --shuffle
    python apollo_echo.py 15 --shuffle
Without arguments the default is Apollo 17, second moonwalk.
Requires ffmpeg on PATH and Python packages numpy, scipy and ephem.
Tested with numpy 2.3.5, scipy 1.17.0 and ephem 4.2.1. Uses about 144 MiB
of network transfers for all three tests. Each clip is decoded in memory.
To use local MP3s set APOLLO_AUDIO to their directory. Add --rows for
every candidate (seconds on file, score, raw delay in ms, clock in Hz,
corrected delay in ms, model residual in ms). Add --shuffle for 999
permutations of delays across times. Use --diagnostic for the revised
detector on Apollo 15 (development data only). No data are uploaded.

The Australian station history was consulted AFTER the switch estimates.
A15 first EVA failed with the original detector. Its first four files were
for calibration. A new detector was developed on A15, then locked for both
A17 tests. First two A17 EVA1 surface clips had a preliminary screen with
a different detector. Timing was blind to the station tables, not to the
expected sites or Moon visibility. Predictions are retrospective estimates
from complete walks. The detector never reads transcripts or handover tables.

Test required 3+6 hits (6+6 for A17), at least two files on each side,
median absolute residual <=2 ms among hits per side, better support than
one station, a bracket <=30 minutes containing the handover, midpoint
within 10 minutes. A17 EVA2 agrees at minute precision. The station table
does not establish second-level containment. The split need not track
the uplink and downlink separately. Residuals are conditional on selection.
False peaks and slow tape drift remain possible. Gaps are left empty.

Independent comparison (Hamish Lindsay, Australian tracking histories)
https://www.honeysucklecreek.net/msfn_missions/Apollo_15_mission/hl_Apollo15.html
31 July 1971 HSK day, 0053 AEST on 1 August = 14:53 UTC 31 July.
https://www.honeysucklecreek.net/msfn_missions/Apollo_17_mission/hl_apollo_17.html
12/13 Dec 1972 HSK LM/Rover two-way 1525 / 1706 AEDT = 04:25 / 06:06 UTC.
NASA SP-4029, Apollo_15i_Timeline.htm and Apollo_17i_Timeline.htm
https://www.nasa.gov/wp-content/uploads/static/history/SP-4029/Apollo_17i_Timeline.htm
A17 journal GET includes 2h40 added to the mission clock.
The times in a file are approximate. We use the filename as the start,
correct elapsed time by the estimated local recording speed, and cut at
the next file or EVA end. No interpolation of missing conversations.
Station ranges use the lunar centre. A fitted constant absorbs the lunar
surface offset, ground links, electronics and other fixed delays.
"""

import os, sys, hashlib, subprocess as sp, urllib.request as u
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import ephem as e
from scipy.fft import rfft, irfft
from scipy.ndimage import uniform_filter1d as uf
from scipy.optimize import brentq

# File time codes and SHA-256 prefixes for detecting re-encodes.
records = {
    "15": """1193051.2d25cd00763f3d97 1194245.b9c2497ac4058698 1195255.32e2f5271c058291
1201334.f249beb8ec0851cf 1202507.9e4065993dbe9883 1203940.3ce2c79fe7fd26bc
1205747.eabdded678e0aef1 1211227.79fc8a5e057f92be 1212513.b2cbc88be30c9768
1214435.53662a3f3c9fc94e 1215608.ea6f5d6a9b0221b4 1221315.5d4b661cae221505
1221452.607dc06eef1fa476 1222835.49c86af9ad97d772 1223529.c7ce80a8d91e3515
1225953.765cfde8f6ced335 1231201.09baf0a6c3319bec 1232602.73cddc217dfbbea0
1234341.af2482d773c8e7bb 1240359.786b71c49b8bbe6e 1241637.84bbf413aebac82d
1243037.434e8fb0a7c1c756 1250523.fcf93233996f51a4 1252202.4c92203709f697ff
1254402.f57ceb1c014040b1 1254905.2de0c697605fcb43 1260008.68db6df36c7dbb49""",
    "17a": """1165349.6fd074f6469add55 1170525.3969cc8c11c27dd4 1172449.9840d0a4a7d44186
1173756.aa2762fae5f5cf98 1175451.73576f1993621448 1181422.384f2d6e2fcc30fd
1183423.b804280b9227f227 1184806.20741d6f4b358172 1190707.e94271b33db79336
1192436.ebaac30fec63470f 1194510.a8a47c5d46c9b5ae 1195720.676131fbebafdc6a
1201037.c01f43d6f638e89f 1203615.7f1ff77a485bb125 1205730.1dff627f199b55aa
1211233.dfd506f96d293eb2 1212628.227e24a7dfb83ebd 1214627.5348721536fe277e
1220706.d675f01a613bf54a 1222211.b1f58c1c00d946b1 1223634.8e4796538f4caef5
1225539.75bdfb4ef667d40f 1231710.f73583623a8e2013 1233604.7d53b0f5acb2dc43
1235555.58273344ee0ed620""",
    "17b": """1403501.2223a16acc2af949 1405548.74ee1f09aa014d36 1411600.38c93fc56f8c60ea
1412909.466be9787bf76a43 1414552.a81667988280ee36 1415907.db8970e08cc055b4
1421907.54c020083799bdf3 1424337.4fd70642b671f35c 1430419.b24e297029d63453
1431707.059319c8bc2695b6 1432935.1fea567d7821c895 1434649.19d0c7630abb5f34
1440802.d8419c41c2ac5b3a 1442630.dc2c2a899709f6d6 1445105.63319ef8ea443ad4
1450105.69ec68e908d7087e 1452348.57e32f967d23fb42 1454008.fac40fb2d8036f60
1455609.2849e346bc734738 1461232.6a981f32c18d86ed 1462525.957ca99f6f1dcfbd
1463050.346baf376c412c0a 1464749.1602f277747ef8c2 1465648.96836796bf80f59c
1470319.f43225c7aa10ac05 1472317.f03c1247602913e0 1474349.f9f99b128732de80
1475932.0b86a5843f365d16""",
}
intervals = {
    "15": (119 * 3600 + 39 * 60 + 17, 126 * 3600 + 11 * 60 + 59),
    "17a": (117 * 3600 + 1 * 60 + 49, 124 * 3600 + 13 * 60 + 42),
    "17b": (140 * 3600 + 35 * 60 + 6, 148 * 3600 + 12 * 60 + 2),
}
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
def white(x):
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
            + np.mean(ab[:, 11:72], axis=1)[:, None] * 0.25
            + np.median(ab[:, 11:72]) * 0.2
            + 1e-9
        )
        p /= den
        p[:, :11] = 0
        p[:, 72:] = 0
        w = irfft(p) * win
        for j in range(4):
            b = w[j::4].ravel()
            y[i + j * s : i + j * s + len(b)] += b
    return y


def findpeak(y, w=4000):
    # 0.5s window every .25s, lags 1.55 to 4.05s
    w2 = w // 2
    left = 12400
    right = 32400
    n = 24000
    view = np.lib.stride_tricks.sliding_window_view(y, right + w)[::w2]
    out = []
    for k in range(0, len(view), 80):
        v = view[k : k + 80]
        a = v[:, :w]
        b = v[:, left:]
        # circular convolution no aliasing in valid range
        R = irfft(rfft(b, n=n) * np.conj(rfft(a, n=n)), n=n)[:, : right - left]
        R /= np.sqrt(
            (a * a).sum(axis=1)[:, None]
            * np.maximum(uf(b * b, w, axis=1)[:, w2 : w2 + right - left] * w, 1e-7)
            + 1e-12
        )
        z = abs(R)
        jj = np.argmax(z, axis=1)
        out.append(
            np.column_stack(
                (
                    (np.arange(len(v)) + k) * w2 / 8000,
                    (left + jj) / 8,
                    z[np.arange(len(v)), jj],
                    z.std(axis=1),
                )
            )
        )
    return np.vstack(out)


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


def scan(f):
    x = loadfile(f)
    t0 = sec(f)
    i = files.index(f)
    limits = end if i == len(files) - 1 else min(end, sec(files[i + 1]))
    sid = np.arange(0, len(x), 120000)
    fs = np.array(
        [tone(x[l : l + 120000], 60, 6)[0] if l + 32000 < len(x) else 60.0 for l in sid]
    )
    good = np.flatnonzero(np.isfinite(fs))
    if len(good) != len(fs):
        # Three silent A17 blocks. Fill only for elapsed time, never for detections.
        fs = (
            np.interp(np.arange(len(fs)), good, fs[good])
            if len(good)
            else np.full_like(fs, 60.0)
        )
    elapsed = np.r_[0, (fs / 60 * np.diff(np.r_[sid, len(x)] / 8000)).cumsum()]
    chosen = {}
    peaks = findpeak(white(x)) if original else peaky(narrow(x))
    for row in peaks[peaks[:, 2] >= (0.20 if original else 5.45)]:
        t, d, r = row[:3]
        at = t0 + np.interp(t, np.r_[sid, len(x)] / 8000, elapsed)
        if at < start or at >= limits:
            continue
        key = int(at // 15)
        k = int(t * 8000)
        fr, z = tone(x[max(k - 16000, 0) : k + 48000], 60, 6)
        if not (z >= 10 if original else z > 8):
            continue
        v = [t, r, d, fr, d * fr / 60]
        if not original:
            v = np.round(v, 5).tolist()
        if key not in chosen or chosen[key][2] < v[1]:
            chosen[key] = [at, *v]
    coverage = max(0, min(t0 + elapsed[-1], limits) - max(t0, start))
    return round(float(coverage), 2), [
        np.round([i, *v], 7).tolist() for v in sorted(chosen.values())
    ]


def fit(y, aa, bb, fixed=True, constant=False):
    opts = (
        np.arange(-15, 800.01, 0.5) if not constant else np.arange(1500, 4050.01, 0.5)
    )

    def part(q, rev, fix):
        cand = opts if not fix else np.array([614.3])
        r = np.abs((y - q)[:, None] - cand)
        s = (r <= 4) * (len(y) * 4 + 1.0) - np.minimum(r, 4)
        if rev:
            s = s[::-1]
        S = np.vstack((np.zeros(len(cand)), np.cumsum(s, axis=0)))
        if rev:
            S = S[::-1]
        j = S.argmax(axis=1)
        return S[np.arange(len(j)), j], cand[j]

    l, lp = part(aa, False, fixed)
    r, rp = part(bb, True, False)
    j = np.argmax(l + r)
    a, b = lp[j], rp[j]
    xi = y - np.where(np.arange(len(y)) < j, aa + a, bb + b)
    L = np.flatnonzero(abs(xi[:j]) <= 4)
    R = np.flatnonzero(abs(xi[j:]) <= 4) + j
    return j, a, b, L, R, xi


def cumulative(v):
    l = np.clip(np.ceil((v + 15 - 4) * 2), 0, 1631).astype("i")
    r = np.clip(np.floor((v + 15 + 4) * 2) + 1, 0, 1631).astype("i")
    out = np.zeros((len(v) + 1, 1632), dtype=np.int16)
    i = np.arange(1, len(v) + 1)
    out[i, l] += 1
    out[i, r] -= 1
    out.cumsum(axis=0, dtype=np.int16, out=out)
    out.cumsum(axis=1, dtype=np.int16, out=out)
    return out.max(axis=1)


def summary(label, ts, y, aa, bb, fixed=False, constant=False):
    j, a, b, L, R, xi = fit(y, aa, bb, fixed, constant)
    print(label, "matched bins", len(L), len(R), "offsets (ms)", a, b)
    if label == "station pair" and L.size and R.size:
        for k in (L, R):
            print(
                "  median absolute error of selected matches (ms)",
                round(float(np.median(abs(xi[k]))), 3),
            )
        t0, t1 = ts[L[-1]], ts[R[0]]
        print("  bracket GET", hms(t0), hms(t1), "midpoint", hms((t0 + t1) / 2))
        print(
            "  UTC on the walk date",
            hms(
                (
                    (t0 + t1) / 2
                    + (13 * 3600 + 34 * 60 if mission == 15 else 2 * 3600 + 53 * 60)
                )
                % 86400
            ),
        )
    return L, R, xi


def report(tag):
    global mission, files, digests, start, end, original
    mission = int(tag[:2])
    original = mission == 15 and "--diagnostic" not in sys.argv
    start, end = intervals[tag]
    prefix = "a15a" if mission == 15 else "A17A"
    digests = {
        prefix + s.split(".")[0] + ".mp3": s.split(".")[1] for s in records[tag].split()
    }
    files = list(digests)
    print(
        "Walk", tag, "files", len(files), "original A15 detector", original, flush=True
    )
    with ThreadPoolExecutor(max_workers=1) as tp:
        obs = list(tp.map(scan, files))
    print(
        "approximate seconds covered", round(sum(u for u, _ in obs)), "of", end - start
    )
    d = np.array(
        [v for i, (_, vs) in enumerate(obs) for v in vs if mission != 15 or i >= 4]
    )
    d = d[np.argsort(d[:, 1])]
    ts, y = d[:, 1], d[:, 6]
    print("scored candidates", len(y))
    a, b = ("H", "M") if mission == 15 else ("G", "H")
    q = [geo(t) for t in ts]
    aa, bb, c = (np.array([w[k] for w in q]) for k in [a, b, "centre"])
    target = brentq(lambda t: geo(t)[a + "alt"] - geo(t)[b + "alt"], start, end)
    print("equal elevation GET", hms(target))
    L, R, err = summary("station pair", ts, y, aa, bb, mission == 15)
    print("files with hits", len(set(d[L, 0])), len(set(d[R, 0])))
    print(
        "best single-site support",
        max(cumulative(y - np.array([w[k] for w in q]))[-1] for k in sites),
    )
    summary("geocentre with two offsets", ts, y, c, c)
    summary("constant with step", ts, y, y * 0, y * 0, False, True)
    if mission == 17:
        summary("reversed order", ts, y, bb, aa)
    if "--rows" in sys.argv:
        for row, e0 in zip(d, err):
            print(
                hms(row[1]),
                files[int(row[0])],
                *np.round(row[2:], 5),
                round(float(e0), 3),
            )
    if "--shuffle" in sys.argv:

        def support(z):
            if mission == 15:
                _, _, _, left, right, _ = fit(z, aa, bb, True)
                return len(left) + len(right)
            return max(cumulative(z - aa) + cumulative((z - bb)[::-1])[::-1])

        rng = np.random.default_rng(19690720)
        vals = np.array([support(rng.permutation(y)) for _ in range(999)])
        print(
            "shuffled ties or better", sum(vals >= support(y)), "of 999, max", max(vals)
        )
    if tag == "17b":
        # Exploratory only. Reuse the two first-walk offsets and refit only the split.
        u = abs(y - aa - 69.5)
        v = abs(y - bb - 598.0)

        def score(x):
            return (x <= 4) * (4 * len(y) + 1.0) - np.minimum(x, 4)

        j = int(
            np.argmax(
                np.r_[0, score(u).cumsum()] + np.r_[score(v)[::-1].cumsum()[::-1], 0]
            )
        )
        left = np.flatnonzero(u[:j] <= 4)
        right = np.flatnonzero(v[j:] <= 4) + j
        print(
            "EVA1 constants",
            len(left),
            len(right),
            hms(ts[left[-1]]),
            hms(ts[right[0]]),
        )
        # All peaks in a broad band, without the 4 ms model selection.
        rows = []
        for hour in range(141, 147):
            k = (
                (ts >= hour * 3600)
                & (ts < (hour + 1) * 3600)
                & (y >= 2550)
                & (y <= 2660)
            )
            rows.append(np.array([np.median(z[k]) for z in [y, aa, c]]))
            print(
                "GET hour, count, median ms (observed, Goldstone, geocentre)",
                hour,
                sum(k),
                np.round(rows[-1], 3),
            )
        print("last minus first (ms)", np.round(rows[-1] - rows[0], 3))


if __name__ == "__main__":
    for tag in [k for k in sys.argv[1:] if k in records] or ["17b"]:
        report(tag)
