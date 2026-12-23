"""Re-measure one Radio 4 MP3 locally without storing audio.

Use Python 3.10+, NumPy, SciPy and the FFmpeg command line. Supply the path
of a local archived MP3, or - for stdin. The original study decoded the
first 800,000 bytes. The decoder and the encoding of the source matter.
"""
from pathlib import Path
import csv
import hashlib
import subprocess
import sys

import numpy as np
from scipy import fft

from verify import CSV, classify, estimate, calibrate

FS = 8000
Q = np.array([141.8, 186., 222.8, 244., 299.6, 313.1, 364.6, 403.8, 455.7,
              506.6, 515.25, 681., 758.65, 773.1, 872.2, 1018.6, 1042.6,
              1300.8, 1351., 1401., 1596.8, 1818., 2008.5, 2348.])


def measure(y, wanted):
    window = np.hanning(20000).astype("f")
    t = (np.arange(0, len(y)-19999, 2000)+10000)/FS
    frames = np.lib.stride_tricks.sliding_window_view(y, 20000)[::2000]*window
    bins = fft.rfftfreq(65536, 1/FS)
    power = np.abs(fft.rfft(frames, 65536, axis=1, workers=1))**2*(2/window.sum())**2

    def extract(p, f):
        index = bins.searchsorted
        a, b = index(f*.9932), index(f*1.0037)+1
        pad = max(12, .008*f)
        shoulders = np.concatenate([p[..., index(f-pad-16):index(f-pad+1)],
                                    p[..., index(f+pad-1):index(f+pad+16)]], axis=-1)
        return a, b, np.median(shoulders, axis=-1)

    scores = []
    for f in Q:
        a, b, bg = extract(power, f)
        signal = power[:, a:b].max(axis=1)
        db = 10*np.log10(signal+1e-15)
        contrast = 10*np.log10((signal+1e-15)/(bg+1e-15))
        scores.append(np.clip((contrast-10)/15, 0, 1)*np.clip((db+55)/12, 0, 1))
    block = np.convolve(np.sum(scores, axis=0), np.ones(56)/56, mode="valid")
    times = t[:len(block)]+6.875
    best = int(np.argmax(block*(times <= 25)))
    # Nominal 14 s locating window. Include peak frames within 7.5 s of center.
    p = power[np.abs(t-times[best]) <= 7.5].mean(axis=0).astype(float)
    result = {"melody_score": round(float(block[best]), 3)}
    for f in Q:
        key = f"q{round(f)}_Hz"
        if key not in wanted:
            continue
        low, high, noise = extract(p, f)
        i = low + int(p[low:high].argmax())
        a, b, c = np.log(p[i-1:i+2]+1e-20)
        shift = np.clip(.5*(a-c)/(a+c-2*b+1e-18), -.5, .5)
        peak = b-.25*(a-c)*shift
        level = round(float(10/np.log(10)*peak), 2)
        snr = round(float(10/np.log(10)*(peak-np.log(noise+1e-20))), 2)
        if low < i < high-1 and level >= -55 and snr >= 14:
            result[key] = round(float(bins[i]+shift*bins[1]), 6)
    return result


def main(path):
    if path == "-":
        raw = sys.stdin.buffer.read(800000)
    else:
        with Path(path).open("rb") as f:
            raw = f.read(800000)
    print("Opening SHA-256", hashlib.sha256(raw).hexdigest())
    audio = subprocess.run(["ffmpeg", "-v", "error", "-i", "pipe:0", "-ac", "1",
                            "-ar", "8000", "-f", "f32le", "pipe:1"], input=raw,
                           stdout=subprocess.PIPE, check=True).stdout
    y = np.frombuffer(audio, "<f4")
    if len(y) < 35*FS:
        raise SystemExit("Fewer than 35 decoded seconds.")
    with CSV.open(encoding="utf-8") as f:
        data = list(csv.DictReader(f))
    pilot = [a for a in map(classify, data) if a["phase"] == "pilot"]
    zero = calibrate(pilot)
    values = measure(y, zero)
    score = values.pop("melody_score")
    print("Melody score", score, "accepted tones", len(values))
    for k, v in values.items():
        print(k, v)
    if score < 7 or len(values) < 8:
        print("Opening does not meet the acoustic criteria.")
    else:
        print(f"Chime estimate {estimate({'hz': values}, zero):.5f} C")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 measure.py OPENING.mp3")
    main(sys.argv[1])
