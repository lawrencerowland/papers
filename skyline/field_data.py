"""Create the small numerical companion used by the Patterdale exploration.

In the same data directory as patterdale.py's terrain.npy, use
python3 -B /path/to/field_data.py. Only the resulting field-data.json
is used in the interactive view. No imagery or network services are needed
by the reader. The mesh is for drawing only. Elevation angles use the 1 m DTM.

© Environment Agency copyright and/or database right 2022. All rights reserved.
Contains OS data © Crown copyright and database right 2026. OGL 3.0.
Locations © OpenStreetMap contributors, ODbL.
"""
import json
from pathlib import Path

import numpy as np

from patterdale import RE, camera, eye0, geod, height, high, hill, osheight, rays, w

step = 40
east = np.arange(-1000, 5801, step)
south = np.arange(-80, 8521, step)
mesh = height(w[0] + east[None, :], w[1] - south[:, None])
assert np.isfinite(mesh).all()
bearings = np.arange(2800, 3701) / 20
breaks = [1, 3500, 5200, 8500]


def observer(pt):
    # Each angular maximum is refined on the bilinear cells. The ranges
    # overlap at the cut points, so a source there may belong to two bands.
    scan = np.array(
        [[high(pt, b, l, r) for l, r in zip(breaks, breaks[1:])] for b in bearings]
    )
    sky = scan[np.arange(len(bearings)), np.argmax(scan[:, :, 0], axis=1)]
    outer = rays(*pt, bearings, np.arange(8500, 30001, 20), fn=osheight).max(axis=1)
    assert np.isfinite(outer).all() and (sky[:, 0] > outer).all()
    certificate = camera(sky[700], sky[720])
    print(pt, "175 to 176 degrees", certificate.round(4))
    if pt == w:
        assert np.allclose(certificate, [135.347, 29.033, 30.389, 12.107], atol=0.002)
    else:
        assert np.allclose(certificate, [147.038, 29.407, 29.47, 11.31], atol=0.002)
    ray, distance = geod(*pt, *hill)
    eye = float(height(*pt)) + eye0
    road = float(height(*hill))
    target = np.degrees(np.arctan((road - eye - distance**2/(2*RE))/distance))
    shoulder = high(pt, ray, 1, distance)
    assert shoulder[0] > target
    return {
        "location": list(pt), "eye": round(eye, 5),
        "angles": np.rint(scan[:, :, :2] * [1e6, 100]).astype(int).tolist(),
        "road": [round(float(x), 6) for x in (ray, distance, target, *shoulder[:2])],
    }


payload = {
    "origin": [int(w[0] + east[0]), int(w[1] - south[0])],
    "step": step,
    "decimetres": np.rint(mesh * 10).astype(int).tolist(),
    "start": 140, "samplesPerDegree": 20, "cuts": breaks, "radius": int(RE),
    "views": [observer(w), observer((339845, 515641))],
}
Path("field-data.json").write_text(json.dumps(payload, separators=(",", ":")) + "\n")
