"""Recompute the Patterdale experiment from the two source grids.

Run in the data directory prepared by the pinned skyline/patterdale.py.
The original program checks the source hashes on import. Numerical work only.
© Environment Agency copyright and/or database right 2022. All rights reserved.
Contains OS data © Crown copyright and database right 2026. OGL v3.0.
Location © OpenStreetMap contributors. https://www.openstreetmap.org/copyright
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys

import numpy as np
from scipy.optimize import brentq

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'skyline'))
import patterdale as p

site = (339853, 515639)
eyes = (1.50, 1.70, 1.90)
steps = (-5, 0, 5)  # metres left of the ray at the original tie
split = 3500
earth = 6371000.
os_hash = 'ab1a6066abe49db9571c9f3c84d04c0c7c79ea3ebfa7ecc5b522fab80f6b84be'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def tie(pt, dh=1.7):
    def diff(b):
        return p.high(pt, b, 1, split, dh=dh)[0] - p.high(pt, b, split, 8500, dh=dh)[0]
    x = brentq(diff, 174.70, 175.10, xtol=2e-13)
    require(abs(diff(x)) < 1e-9, 'Tie did not converge')
    return x


def readings(pt, b):
    """Near and far leaders, recomputed separately for every height."""
    out = []
    for dh in eyes:
        near = p.high(pt, b, 1, split, dh=dh)
        far = p.high(pt, b, split, 8500, dh=dh)
        out.append([near[0], near[1], far[0], far[1]])
    return np.array(out)


def infer(read):
    a, b, c = np.tan(np.deg2rad(np.max(read[:, (0, 2)], axis=1)))
    require(a > b > c and a+c >= 2*b-1e-12, 'Horizon consistency')
    return np.array([.2/(a-b), .2/(b-c), .4/(a-c), abs(a+c-2*b)/4])


def heights(pt, b, r):
    return p.height(*p.locate(*pt, b, r)) - r*r/(2*earth)


def row(pt, b):
    vals = readings(pt, b)
    _, _, r, _ = infer(vals)
    require(1 <= r <= 8500.001, 'Inferred range outside model')
    eye = float(p.height(*pt)) + eyes[0]
    gap = eye + r*np.tan(np.deg2rad(max(vals[0,0], vals[0,2]))) - float(heights(pt,b,r))
    require(gap > -.003, 'Negative virtual height gap')
    # The profile is plotted at 50 m intervals. It is never used for the fit.
    profile = np.rint(10*heights(pt, b, np.arange(50, 8501, 50))).astype(int).tolist()
    return [round(b, 11), np.round(vals, 12).tolist(), round(gap, 4), profile]


def generate():
    require(site == p.w and p.RE == earth, 'Changed coordinates or curvature')
    require(hashlib.sha256(p.osdata()).hexdigest() == os_hash, 'Check OS raster')
    b0 = tie(site)
    trials = []
    for shift in steps:
        pt = tuple(map(float, p.locate(*site, b0-90, shift)))
        bc = tie(pt)
        # Include each local tie, the original bearing and fine offsets at the switch.
        angles = sorted(set([b0] + [b0+j*.003 for j in range(-60,61)] +
                            [bc+u for u in (-.002,-.001,-.0005,0,.0005,.001,.002)]))
        data = [row(pt, b) for b in angles]
        out = p.rays(*pt, np.array(angles), np.arange(8500.,30001.,20.),
                     p.osheight, dh=eyes[0])
        # The highest outer angle occurs for the lowest eye. Compare against
        # the lowest inner envelope (highest eye) at the same bearing.
        low = np.array([max(rec[1][2][0],rec[1][2][2]) for rec in data])
        margin = np.min(low-out.max(axis=1))
        require(margin > 1, 'Outer scan changed')
        print('left shift, tie, original-bearing sources, outer margin',
              shift, round(bc,8), np.round(infer(readings(pt,b0))[:3],1), round(margin,5))
        trials.append(dict(left=shift, ground=round(float(p.height(*pt)), 6),
                           original=angles.index(b0), local=angles.index(bc),
                           margin=round(float(margin), 5), data=data))
    return dict(grid=list(site), bearing=round(b0,11), trials=trials)


def checks(field):
    b = tie(site)
    v = readings(site,b)
    r1, r2, r, tol = infer(v)
    angle = np.max(v[:, (0,2)], axis=1)
    h = float(p.height(*site))+1.70
    z = float(heights(site,b,r))
    pred = h-.20+r*np.tan(np.deg2rad(angle[0]))
    mid = h+r*np.tan(np.deg2rad(angle[1]))
    harmonic = 2/(1/v[1,1]+1/v[1,3])
    require(abs(r-harmonic) < 2e-5 and abs(r1-v[1,1]) < 2e-4 and
            abs(r2-v[1,3]) < 2e-4, 'Source along adjacent eye spans changed')
    require(3100.42 < r < 3100.45 and 174.53 < pred-z < 174.56 and
            174.42 < mid-z < 174.44 and 1.88e-5 < tol < 1.90e-5, 'Unexpected geometry')
    require(abs(b-174.92000982)<1e-6 and
            abs(field['trials'][0]['data'][field['trials'][0]['local']][0]-174.83106769)<1e-6 and
            abs(field['trials'][2]['data'][field['trials'][2]['local']][0]-175.00296520)<1e-6,
            'Switch changed')
    j = field['trials'][1]['original']
    require(field['trials'][1]['local']==j, 'Centre index')
    st = field['trials']
    require(infer(np.array(st[0]['data'][st[0]['original']][1]))[2] < 2200 and
            infer(np.array(st[2]['data'][st[2]['original']][1]))[2] > 7000, 'Side shifts')
    print('Original ray. Degrees from grid north, absolute eye height',b,h)
    print('Near and far leaders. Angle, range, easting, northing, ground')
    print(p.high(site,b,1,split),p.high(site,b,split,8500))
    print('Three angles', angle)
    print('Adjacent and end ranges (m)', r1, r2, r)
    print('Terrain, centre ray, endpoint intersection, corrected (m)', z,mid,pred)
    print('Gaps under centre and endpoint intersection (m)',mid-z,pred-z)
    print('Single-point tolerance in slope, local equivalent in arcsec',
          tol, np.degrees(tol*np.cos(np.radians(angle[1]))**2)*3600)
    for offset in [-.001, .001]:
        print('Bearing offset, mixed range',offset,infer(readings(site,b+offset))[2])
    # A fine radial scan is a separate numerical check of the central ray.
    for dh, mx in zip(eyes,angle):
        scan = p.rays(*site,np.array([b]),np.arange(1.,8500.,.05),dh=dh).max()
        require(-2e-6 < mx-scan < .001, 'Fine radial scan differs')
    print('All numerical checks passed.')


def check_packed(expected):
    doc = (here/'explore.html').read_text()
    packed = json.loads(doc.split('<script type="application/json" id="field">',1)[1].split('</script>',1)[0])
    require(packed['grid']==expected['grid'] and abs(packed['bearing']-expected['bearing'])<1e-8,
            'Embedded origin or bearing changed')
    require(len(packed['trials'])==3,'Observer count')
    for a,b in zip(packed['trials'],expected['trials']):
        for key in ('left','original','local'):
            require(a[key] == b[key], key)
        for key in ('margin','ground'):
            require(abs(a[key]-b[key])<.00002,key)
        require(len(a['data'])==len(b['data']),'Sample count')
        for p1,p2 in zip(a['data'],b['data']):
            require(abs(p1[0]-p2[0])<1e-8 and
                    np.allclose(p1[1], p2[1], rtol=1e-10, atol=1e-8) and
                    abs(p1[2]-p2[2])<.002 and np.max(np.abs(np.subtract(p1[3],p2[3])))<=1,
                    'Embedded sample changed')
    counts = [len(item['data']) for item in packed['trials']]
    require(counts == [128, 127, 128], 'Check the sampling plan and the count in the paper')
    print('Embedded curves and profiles agree for', sum(counts), 'position and bearing pairs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--json', type=Path, help='Optional output for rebuilding the illustrations')
    parser.add_argument('--check', action='store_true', help='Compare all embedded samples')
    args = parser.parse_args()
    result = generate()
    checks(result)
    if args.json:
        args.json.write_text(json.dumps(result, separators=(',',':'), allow_nan=False))
    if args.check:
        check_packed(result)
