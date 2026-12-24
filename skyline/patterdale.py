"""Reproduce the numerical case study accompanying the skyline proofs.

Run from a separate data directory with Python 3, NumPy, SciPy, Rasterio
and curl. Use --download to fetch the two public grids, then omit it.
The large source grids are downloaded separately from their providers.

© Environment Agency copyright and/or database right 2022. All rights reserved.
Contains OS data © Crown copyright and database right 2026. Both OGL 3.0.
Locations © OpenStreetMap contributors, https://www.openstreetmap.org/copyright
This numerical study supplies no hypotheses or evidence to Lean.
"""

import hashlib
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import rasterio as rio
from scipy.ndimage import map_coordinates
from scipy.optimize import brentq

base = "https://environment.data.gov.uk/geoservices/datasets/13787b9a-26a4-4775-8523-806d13af58fc/wcs?service=WCS&version=2.0.1&request=GetCoverage&coverageId=13787b9a-26a4-4775-8523-806d13af58fc__Lidar_Composite_Elevation_DTM_1m&format=image%2Ftiff&"
d = Path("dtm")
d.mkdir(exist_ok=True)


def load(xy):
    e, n = xy
    size = 2000
    name = d / f"{e}_{n}.tif"
    path = name.with_suffix(".part")
    if not name.exists():
        u = base + f"subset=E({e},{e + size})&subset=N({n},{n + size})"
        r = subprocess.run(
            ["curl", "--max-time", "110", "--retry", "1", "-sSfL", u, "-o", str(path)],
            check=False,
        )
        if r.returncode or not path.exists() or path.stat().st_size < 8000000:
            raise RuntimeError(f"Tile download failed at {xy}")
        with rio.open(path) as f:
            assert (
                f.shape == (size, size)
                and f.crs.to_epsg() == 27700
                and tuple(f.bounds) == (e, n, e + size, n + size)
            )
        path.rename(name)
    with rio.open(name) as f:
        h = f.read(1, masked=True)
        assert h.count() == size**2


if "--download" in sys.argv:
    with ThreadPoolExecutor(2) as t:
        list(
            t.map(
                load,
                [
                    (e, n)
                    for e in range(337000, 347000, 2000)
                    for n in range(507000, 517000, 2000)
                ],
            )
        )
    if not Path("terrain50.zip").exists():
        subprocess.run(
            [
                "curl",
                "-fsSL",
                "--max-time",
                "300",
                "--retry",
                "2",
                "https://api.os.uk/downloads/v1/products/Terrain50/downloads?area=GB&format=ASCII+Grid+and+GML+%28Grid%29&redirect",
                "-o",
                "terrain50.part",
            ],
            check=True,
        )
        Path("terrain50.part").rename("terrain50.zip")

if not Path("terrain50.zip").exists() or (
    not Path("terrain.npy").exists() and len(list(d.glob("*.tif"))) != 25
):
    raise SystemExit(
        "Missing terrain. Run again with --download in a separate writable directory."
    )

if not Path("terrain.npy").exists():
    arr = np.lib.format.open_memmap("terrain.npy", "w+", np.float32, (10000, 10000))
    arr[:] = np.nan
    for f in sorted(Path("dtm").glob("*.tif")):
        with rio.open(f) as m:
            x, y = int(m.bounds.left) - 337000, 517000 - int(m.bounds.top)
            arr[y : y + 2000, x : x + 2000] = m.read(1, masked=True).filled(np.nan)
    assert np.isfinite(arr).all()
    arr.flush()
    del arr
z = np.load("terrain.npy", mmap_mode="r")


def height(x, y):
    a, b = np.broadcast_arrays(
        np.asarray(517000 - y, dtype=float) - 0.5,
        np.asarray(x - 337000, dtype=float) - 0.5,
    )
    t = map_coordinates(
        z,
        [a.ravel(), b.ravel()],
        order=1,
        mode="constant",
        cval=np.nan,
        prefilter=False,
    )
    return t.reshape(a.shape).astype(float)


def geod(x, y, X, Y):
    e = X - x
    n = Y - y
    return (np.degrees(np.arctan2(e, n)) % 360, np.hypot(e, n))


def locate(x, y, b, d):
    return x + np.sin(np.radians(b)) * d, y + np.cos(np.radians(b)) * d


def tilt(heights, eye, d, r=6371000):
    return np.degrees(np.arctan2(heights - eye - d * d / (2 * r), d))


def osdata():
    if not Path("osgrid.npy").exists():
        src = ZipFile("terrain50.zip")
        dst = np.full((1200, 1200), np.nan, np.float32)
        for entry in src.namelist():
            if (
                not entry.lower().startswith("data/ny/ny")
                or "ost50grid" not in entry.lower()
            ):
                continue
            with ZipFile(BytesIO(src.read(entry))) as tf:
                s = BytesIO(
                    tf.read(
                        next(t for t in tf.namelist() if t.lower().endswith(".asc"))
                    )
                )
                meta = dict(
                    line.decode().split() for line in (s.readline() for _ in range(5))
                )
                x = (int(float(meta["xllcorner"])) - 310000) // 50
                y = (530000 - int(float(meta["yllcorner"])) - 10000) // 50
                if 0 <= y <= 1000 and 0 <= x <= 1000:
                    dst[y : y + 200, x : x + 200] = np.loadtxt(s, dtype="float32")
        # SD files start south of N=500000.
        for entry in src.namelist():
            if (
                not entry.lower().startswith("data/sd/sd")
                or "ost50grid" not in entry.lower()
            ):
                continue
            with ZipFile(BytesIO(src.read(entry))) as tf:
                s = BytesIO(
                    tf.read(
                        next(t for t in tf.namelist() if t.lower().endswith(".asc"))
                    )
                )
                meta = dict(
                    line.decode().split() for line in (s.readline() for _ in range(5))
                )
                x = (int(float(meta["xllcorner"])) - 310000) // 50
                y = (530000 - int(float(meta["yllcorner"])) - 10000) // 50
                if 0 <= y <= 1000 and 0 <= x <= 1000:
                    dst[y : y + 200, x : x + 200] = np.loadtxt(s, dtype="float32")
        np.save("osgrid", dst)
    return np.load("osgrid.npy", mmap_mode="r")


persistent = None


def osheight(x, y):
    global persistent
    if persistent is None:
        persistent = osdata()
    a, b = np.broadcast_arrays((530000 - y) / 50 - 0.5, (x - 310000) / 50 - 0.5)
    return (
        map_coordinates(
            persistent,
            [a.ravel(), b.ravel()],
            order=1,
            mode="constant",
            cval=np.nan,
            prefilter=False,
        )
        .reshape(a.shape)
        .astype(float)
    )


if (
    hashlib.sha256(z).hexdigest()
    != "e0488e4f86e6cd53d9438489f45a8d73cd0de6a2180e500daa01465d4eca078f"
):
    raise SystemExit(
        "Environment Agency terrain has changed. Review the revision first."
    )
if (
    hashlib.sha256(Path("terrain50.zip").read_bytes()).hexdigest()
    != "d03e91d3adcf5927b2f2e2ef0d7b6ccf18a2e63728d6ebef83c6c9aa2a3c64a7"
):
    raise SystemExit("Terrain 50 source has changed. Review the revision first.")

hill = (340148, 508219)


def rays(e, n, b, d, fn=height, dh=1.7, curve=6371000):
    x, y = locate(e, n, b[:, None], d[None, :])
    z = fn(x, y)
    return tilt(z, height(e, n) + dh, d[None, :], curve)


q = (340014, 516103)


def scene(pt=q, lo=140, hi=185, da=0.01, ds=1.0, dh=1.7, rad=6371000, save=None):
    b = np.round(np.arange(lo, hi + 0.1 * da, da), 6)
    d = np.arange(1, 8500.05, ds)
    far = np.arange(8500, 30001, 20.0)
    data = []
    for u in np.array_split(b, (len(b) + 59) // 60):
        row = [u]
        t = rays(*pt, u, d, dh=dh, curve=rad)
        for i, j in [(1, 9001), (1, 3500), (3500, 5200), (5200, 9001)]:
            i0 = np.searchsorted(d, i)
            i1 = np.searchsorted(d, j)
            I = np.nanargmax(t[:, i0:i1], axis=1) + i0
            row.extend([t[np.arange(len(u)), I], d[I]])
        r = rays(*pt, u, far, fn=osheight, dh=dh, curve=rad)
        assert np.isfinite(r).all()
        j = r.argmax(axis=1)
        row.extend([r[np.arange(len(u)), j], far[j]])
        data.append(np.array(row))
    out = np.concatenate(data, axis=1)
    if save:
        np.save(save, out)
    return out


eye0 = 1.7
RE = 6371000.0


def cells(pt, b, lo=1.0, hi=8500.0, dh=1.7, RE=RE):
    """All intersections of one ray with the 1 m interpolation cell boundaries,
    plus every possible interior stationary maximum of angular elevation.
    Evaluate by double precision, without a radial sampling interval."""
    x, y = pt
    xb, yb = locate(0, 0, b, 1.0)
    cuts = [np.array([lo, hi])]
    for a, t in [(x, xb), (y, yb)]:
        if abs(t) < 1.0e-12:
            continue
        a1, a2 = sorted((a + lo * t, a + hi * t))
        s = (np.arange(np.floor(a1) - 1, np.ceil(a2) + 1) + 0.5 - a) / t
        cuts.append(s[(s > lo) & (s < hi)])
    u = np.unique(np.concatenate(cuts))

    def val(r):
        e, n = locate(x, y, b, r)
        return map_coordinates(
            z,
            [517000 - n - 0.5, e - 337000 - 0.5],
            output=np.float64,
            order=1,
            mode="constant",
            cval=np.nan,
            prefilter=False,
        )

    eye = float(height(x, y)) + dh
    v = val(u) - eye - u**2 / (2 * RE)
    half = np.diff(u) / 2
    mid = u[:-1] + half
    vm = val(mid) - eye - mid**2 / (2 * RE)
    # On each cell q(r)=A(r-mid)^2+B(r-mid)+C. Maximize q(r)/r.
    good = half > 1e-7
    A = np.divide(
        (v[1:] + v[:-1]) / 2 - vm, half**2, where=good, out=np.zeros_like(half)
    )
    B = np.divide(v[1:] - v[:-1], half * 2, where=good, out=np.zeros_like(half))
    G = vm - B * mid + A * mid**2
    j = (A < 0) & (G < 0)
    rr = np.sqrt(G[j] / A[j])
    rr = rr[abs(rr - mid[j]) < half[j]]
    r = np.r_[u, rr]
    heights = np.r_[v, val(rr) - eye - rr**2 / (2 * RE)]
    assert np.isfinite(heights).all()
    return r, heights


def high(pt, b, lo=1.0, hi=8500.0, **kw):
    r, z = cells(pt, b, lo, hi, **kw)
    j = np.argmax(z / r)
    x, y = locate(*pt, b, r[j])
    return np.array([np.degrees(np.arctan(z[j] / r[j])), r[j], x, y, height(x, y)])


def camera(left, right):
    h1, d1, x1, y1, z1 = left
    h2, d2, x2, y2, z2 = right
    dist = np.hypot(x1 - x2, y1 - y2)
    sd = np.sqrt(max(0.0, (dist**2 - (d2 - d1) ** 2) / (4 * d1 * d2)))
    u, v = np.tan(np.radians([h1, h2]))
    ang = np.degrees(np.arctan((v - u) / (2 * sd)))
    grade = np.degrees(np.arctan((z2 - z1) / dist))
    return np.array([dist, z2 - z1, ang, grade])


def test_road(pt, p):
    b, d = geod(*pt, *p)
    r, z = cells(pt, b, lo=0.05, hi=d)
    hx = height(*p)
    eye = height(*pt) + eye0
    slope = (hx - eye - d**2 / (2 * RE)) / d
    margin = slope * r - z
    k = np.argmin(margin)
    print(
        "road",
        p,
        np.round(
            [
                hx,
                b,
                d,
                np.degrees(np.arctan(slope)),
                margin[k],
                r[k],
                min(margin[r < d - 10]),
                min(margin[r < d - 50]),
            ],
            5,
        ),
    )


def switch(pt, from_, to_, split=3500, **kw):
    def delta(b):
        return high(pt, b, 1.0, split, **kw)[0] - high(pt, b, split, 8500.0, **kw)[0]

    b = brentq(delta, from_, to_, xtol=1.0e-8)
    return [b, high(pt, b, 1.0, split, **kw)[1], high(pt, b, split, 8500.0, **kw)[1]]


w = (339853, 515639)

if __name__ == "__main__":
    print("Ranges and heights in metres. Bearings clockwise from grid north.")
    for pt, name in [(w, "hostel"), (q, "Rooking")]:
        arr = scene(pt)
        b, h, distance, near, nd, mid, md, far, fd, outer, od = arr
        print(
            name,
            "eye",
            height(*pt) + 1.7,
            "lowest skyline",
            b[h.argmin()],
            h.min(),
            "minimum margin vs outer check",
            min(h - outer),
        )
        assert min(h - outer) > 0
        if "--csv" in sys.argv:
            np.savetxt(
                name + ".csv",
                arr.T,
                delimiter=",",
                fmt="%.6f",
                header="bearing,sky,range,near,near_range,mid,mid_range,far,far_range,outer,outer_range",
            )
        for point in [(340262.1, 508598.5), hill]:
            test_road(pt, point)
    print("Each switch gives bearing and the two sources in order of range.")
    print(
        "Source columns are elevation angle, range, easting, northing, ground height."
    )
    for left, right, split in [
        (149.3, 149.6, 3500),
        (159.2, 159.6, 4700),
        (163.8, 164.2, 4700),
        (174.7, 175.1, 3500),
    ]:
        b, a, dst = switch(w, left, right, split)
        print("switch", b, high(w, b, 1, split).round(3), high(w, b, split).round(3))
    for b in [161.36, 164, 165.5, 174.11, 175, 176, 177, 177.72327]:
        print(
            b,
            high(w, b).round(5),
            "middle",
            high(w, b, 3500, 4700).round(4),
            "far",
            high(w, b, 4700).round(4),
        )
    print(
        "Chord columns are plan run, height difference, camera angle, endpoint grade angle."
    )
    for pt, ab in [(w, (175, 176)), (w, (169, 170)), (q, (157, 155))]:
        p1, p2 = [high(pt, v) for v in ab]
        D, dh, im, gnd = camera(p1, p2)
        print(pt, ab, np.round([D, dh, im, gnd], 5))
        if pt == w and ab == (175, 176):
            assert 30.38 < im < 30.40 and 12.10 < gnd < 12.12
            x, y = np.linspace(p1[2:4], p2[2:4], int(D) + 1).T
            print(
                "Profile elevations at approximately one metre intervals",
                height(x, y).round(2),
            )
    print("Sensitivity. Fixed bearings, then the same offsets from the local minimum.")
    for pt, opts in [
        (w, {}),
        (w, {"dh": 1.25}),
        (w, {"dh": 2.15}),
        (w, {"RE": np.inf}),
        ((339853, 515619), {}),
        ((339853, 515659), {}),
        ((339833, 515639), {}),
        ((339873, 515639), {}),
        ((339845, 515641), {}),
    ]:
        b, a, r = switch(pt, 171, 179, **opts)
        print(
            pt,
            opts,
            round(b, 4),
            camera(high(pt, 175, **opts), high(pt, 176, **opts)).round(3),
            camera(high(pt, b + 0.08, **opts), high(pt, b + 1.08, **opts)).round(3),
        )
