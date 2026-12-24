"""Independent numerical illustrations for the equal-law pair.

Run with Python 3, NumPy and SciPy. Heights in metres, x and y in km.
These calculations check the figures. Lean checks the identities for A and B.
The third hill has a conventional proof.
"""
from math import exp, sqrt, log
from bisect import bisect_right
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

# At each knot, depth in eighths of a km, row maximum in m and crest x in km.
FRONT = [(-16,0,0),(-8,800,-1),(-2,720,0)]
BACK = [(2,720,0),(8,800,1),(10,720,0)]
TAIL = [(15,360,0),(16,0,0)]
A = FRONT + [(0,710,0)] + BACK + [(11,710,0)] + TAIL
B = FRONT + [(-1,710,0),(0,360,0),(1,710,0)] + BACK + [(13,710,0)] + TAIL
C = FRONT + [(4,800,1),(6,720,0),(11,710,0)] + TAIL
KNOTS = sorted({y/8 for data in (A,B) for y,_,_ in data})

def step(t):
    if t <= 0:
        return 0.
    if t >= 1:
        return 1.
    a,b = exp(-1/t),exp(-1/(1-t))
    return a/(a+b)

def crest(data,y):
    i = min(len(data)-2,max(0,bisect_right([q[0] for q in data],8*y)-1))
    a,l,p = data[i]
    b,h,q = data[i+1]
    t = step((8*y-a)/(b-a))
    return l+(h-l)*t, p+(q-p)*t

def row(y,t):
    # The third hill before the column relocation, for the row diagram.
    if t == 'C':
        return crest(C,y)
    a,p = crest(A,y)
    b,q = crest(B,y)
    assert abs(p-q) < 1e-10
    return a+(b-a)*t,p

def value(x,y,t=0):
    r,p = row(y,t)
    return step(25/36*(4-x*x))*r*(1-(x-p)**2/80)

def field(x,y,t):
    r,p = np.array([row(float(a),t) for a in y]).T
    w = np.array([step(25/36*(4-a*a)) for a in x])
    return (w[None,:]*r[:,None])*(1-(x[None,:]-p[:,None])**2/80)

def inverse_step(t):
    if t <= 0:
        return 0.
    if t >= 1:
        return 1.
    a = log(t/(1-t))
    return .5+.5*a/(2+sqrt(4+a*a))

# A primitive of the cutoff, normalised to end at 1. The cutoff is constant
# on [.08,.92]. Each transition has integral .01 by reflection.
def D(u):
    if u <= .06:
        return 0.
    if u >= .94:
        return 1.
    if u > .92:
        return 1-D(1-u)
    if u >= .08:
        return (u-.07)/.86
    return quad(lambda t: step((t-.06)/.02), .06, u, epsabs=1e-14)[0]/.86

def G(h):
    if h <= 360:
        return .1*D(inverse_step(h/360))
    return .1+.4*D(inverse_step((h-360)/350))

def move(x, y, inverse=False):
    """Map a point of the third hill along its column, fixing both ends."""
    k = step(1-4*(x-1)**2)
    if k == 0. or abs(y) >= 2:
        return y
    def new(v):
        return v+k*G(value(x,v,'C')/(1-x*x/80))
    return brentq(lambda v: new(v)-y, -2, 2, xtol=5e-14) if inverse else new(y)

def exposed(x, level, terrain):
    """Sum lengths of exposed intervals, with the third hill in its final position."""
    f = lambda y: value(x,y,terrain)-level
    shift = (lambda y: move(x,y)) if terrain == 'C' else (lambda y:y)
    knots = [y/8 for y,_,_ in {'C':C,0:A,1:B}[terrain]]
    total = 0.
    for a,b in zip(knots,knots[1:]):
        if max(f(a),f(b)) <= 0:
            continue
        if f(a)*f(b) < 0:
            z = brentq(f,a,b,xtol=1e-14)
            if f(a) < 0:
                a = z
            else:
                b = z
        total += shift(b)-shift(a)
    return total

def width(y,t,level):
    r,p = row(y,t)
    if r <= level:
        return 0.
    if level <= 0:
        return 4.
    def cut(x):
        return step(25/36*(4-x*x))*r*(1-(x-p)**2/80)-level
    v = sqrt(80*(1-level/r))
    right = p+v if p+v <= 1.6 else brentq(cut,1.6,2)
    left = p-v if p-v >= -1.6 else brentq(cut,-2,-1.6)
    return right-left

def area(t,level):
    if level == 0:
        return 16.
    knots = [y/8 for y,_,_ in C] if t == 'C' else KNOTS
    pts = knots[:]
    for a,b in zip(knots,knots[1:]):
        if (row(a,t)[0]-level)*(row(b,t)[0]-level)<0:
            pts.append(brentq(lambda y: row(y,t)[0]-level,a,b))
        for x in [-1.6,1.6]:
            if (value(x,a,t)-level)*(value(x,b,t)-level)<0:
                pts.append(brentq(lambda y: value(x,y,t)-level,a,b))
    pts = sorted(set(pts))
    pieces = [quad(width,a,b,args=(t,level),epsabs=3e-11,epsrel=1e-11,limit=200)
              for a,b in zip(pts,pts[1:])]
    assert sum(err for _,err in pieces) < 1e-9
    return sum(val for val,_ in pieces)

def nodes(intervals,n):
    x,w = np.polynomial.legendre.leggauss(n)
    return [np.concatenate([a+(b-a)*(x+1)/2 if v==0 else (b-a)*w/2
             for a,b in zip(intervals,intervals[1:])]) for v in [0,1]]

def moments(n=80):
    x,wx = nodes([-2,-1.6,0,1.6,2],n)
    y,wy = nodes(KNOTS,n)
    def avg(a):
        return np.dot(wy,np.dot(a,wx))/16
    a,b = field(x,y,0),field(x,y,1)
    mean = avg(a)
    m2 = avg(a**2)
    gap = avg((a-b)**2)
    assert abs(mean-avg(b)) < 1e-7 and abs(m2-avg(b**2)) < 1e-5
    assert abs(avg(((a+b)/2)**2) - (m2-gap/4)) < 1e-5
    return mean,m2,gap

def run():
    print('Horizontal area above water in square kilometres')
    print('Level (m)        A      half         B     third')
    for level in [0,200,350,360,400,500,535,600,650,700,710,715,720,750,790,800]:
        a,h,b,c = [area(t,level) for t in (0,.5,1,'C')]
        assert max(abs(a-b),abs(a-c))<1e-6
        print(f'{level:9d}{a:9.4f}{h:10.4f}{b:10.4f}{c:10.4f}')
    mean,m2,gap = moments()
    assert np.max(np.abs(np.array(moments(112))-[mean,m2,gap])) < 1e-5
    print(f'Mean {mean:.6f} m, second moment {m2:.6f} m², average squared difference {gap:.6f} m².')
    print(f'Midpoint second moment falls by {gap/4:.6f} m².')
    print(f'Standard deviation at endpoints {sqrt(m2-mean**2):.6f} m, midpoint {sqrt(m2-mean**2-gap/4):.6f} m.')
    x = np.linspace(-2,2,801)
    y = np.linspace(-2,2,1601)
    w = np.array([step(25/36*(4-a*a)) for a in x])
    for t in [0,.1,.25,.5,.75,.9,1]:
        z = field(x,y,t)
        assert abs(z.max()-800)<1e-8 and z.min()==0
        assert np.allclose(z.max(axis=0),w*(800-10*(np.abs(x)-1)**2),atol=1e-9,rtol=0)
        assert abs(z[len(y)//2,:].max()-(710-350*t))<1e-8
    assert move(1,.5) == 1 and move(-1,-1) == -1 and move(0,-.25) == -.25
    rng = np.random.default_rng(24122026)
    for x0,y0 in rng.uniform([.5,-2],[1.5,2],(20000,2)):
        y1 = move(x0,y0)
        assert abs(move(x0,y1,True)-y0)<1e-8
        assert abs(y1) <= 2
        assert value(x0,y0,'C') <= 800-10*(x0-1)**2+1e-7
    print('Third example, inverse and skyline inequality checked at 20,000 seeded samples in the changing strip.')
    for x in [-1.9,-1,0,.6,.8,1,1.2,1.4,1.92]:
        for level in [110,350,360,444,535,600,705,710,715,720,755,799]:
            a,b,c = [exposed(x,level,t) for t in (0,1,'C')]
            assert max(abs(a-b),abs(c-b))<1e-8
    print('Lengths agree on A, B and the relocated third hill at 9 positions and 12 levels.')
    print('Band area divided by full thickness in m² per m, for half-widths 1 m to 1 mm')
    print('Half-width (m)       360 m       535 m       710 m       720 m')
    for eps in [1,.1,.01,.001]:
        vals = [(area(0,h-eps)-area(0,h+eps))*1e6/(2*eps) for h in [360,535,710,720]]
        print(f'{eps:14.3f}'+''.join(f'{v:12.0f}' for v in vals))
    print('All numerical checks passed.')

if __name__ == '__main__':
    run()
