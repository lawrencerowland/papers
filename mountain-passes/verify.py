"""Numerical checks for the local saddle. Requires Python, SciPy and NumPy.
All computations in this script concern the local, unscaled core, before
division by K. Neither the global transport nor a full surface is simulated.
"""
from math import exp, log, pi, sqrt, isfinite
from functools import lru_cache
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import expit
from numpy.polynomial.legendre import leggauss

ell, L = pi/16, 7*pi/32
RHO = 1/64

def step(x):
    """C-infinity step with step(x)+step(1-x)=1."""
    y = np.clip(np.asarray(x,dtype=float),1.e-13,1-1.e-13)
    return expit(1/(1-y)-1/y)

def factors(v):
    v = np.asarray(v)
    d = np.minimum(v,1-v)
    # Only the part tau for d<=1/8 is used. Any values where lambda=0 are immaterial.
    tau = 1+ell*d/L
    lam = step(2-16*d)**4
    beta = 1.6*step(8*d-1) # integral 5/8 before rescaling
    return tau,lam,beta

@lru_cache(None)
def rule(n):
    x,w = leggauss(n)
    v = (x+3)/32  # transition 1/16 < v < 1/8
    y,t = (x+1)/32,w/16 # two copies of each interval, total length 1/8
    tau,lam,_ = factors(np.r_[y,v])
    return tau,lam,np.r_[t,t]

class Core:
    """U'=omega. power a gives omega=r^a. log b uses an equivalent
    normalised modulus of order r log(1/r)^b. In both cases
    J(r)=integral_0^r t/U(t) dt is available in closed form."""
    def __init__(self,kind,a):
        self.a,self.kind = a,kind
        assert (kind=='power' and 0<a<1) or (kind=='log' and 1<a<=2)
    def lu(self,x):
        # x = log r. Return log U(r).
        a = self.a
        if self.kind=='power':
            return (1+a)*x-log(1+a)
        return 2*x+a*np.log1p(-x/4)-log(2-a/4)
    def lr(self,y):
        a = self.a
        if self.kind=='power':
            return (y+log(1+a))/(1+a)
        x = (y+log(2-a/4))/2
        for _ in range(7):
            x = x-(self.lu(x)-y)/(2-a/(4-x))
        return x
    def J(self,x): # input log r
        a = self.a
        if self.kind=='power':
            return (1+a)*exp((1-a)*x)/(1-a)
        return 4*(2-a/4)*(1-x/4)**(1-a)/(a-1)
    def b_over_a(self,y):
        x = self.lr(y)
        return (4*L/ell)*(exp(y-2*x)*self.J(x)-0.5)
    def q0b(self,y,tau,lam):
        # Quotient Q0/B. Everything is dimensionless.
        x = self.lr(y)
        ax = self.lr(y-np.log(tau))
        return 1/(lam*self.b_over_a(y)*np.exp(2*(x-ax))+1-lam)
    def defect(self,y,n=112):
        # E/B. Compute on separate panels from the adaptive test.
        tau,lam,weights = rule(n)
        return np.dot(weights,1-self.q0b(y,tau,lam))
    def q_over_b(self,y,v,defect=None):
        tau,lam,beta = factors(v)
        if defect is None:
            defect = self.defect(y)
        return self.q0b(y,tau,lam)+beta*defect
    def lq(self,y,v,defect=None):
        return 2*self.lr(y)+log(self.b_over_a(y))+np.log(self.q_over_b(y,v,defect))
    def height(self,r,v):
        """Solve Q(h,v)=r*r. Input ordinary r, return ordinary h."""
        u = log(r)
        f = lambda y: float(self.lq(y,v)-2*u)
        return exp(brentq(f,2*u-100,log(1/8),xtol=2.e-13))

def calc_area(c,y):
    # Independent area by rays for a band from zero to exp(y) at radius RHO.
    # On a flank u in [0,1], use r=min(RHO,U^-1(h/u)).
    # On a core integrate its squared radius Q. Use actual min(RHO^2,Q)
    # to allow the test to detect leaving the band of exact constancy.
    x0 = log(RHO)
    z0 = y-c.lu(x0)
    assert z0<0
    flank = RHO**2*exp(z0)+quad(lambda z:exp(2*c.lr(y-z)+z),
                              z0,0,epsabs=1.e-80,epsrel=2.e-12)[0]
    e = c.defect(y)
    B = exp(2*c.lr(y))*c.b_over_a(y)
    def q(v):
        return min(RHO**2/B,float(c.q_over_b(y,v,e)))
    avg = 2*quad(q,0,0.5,epsabs=3.e-13,epsrel=2.e-13,
                 points=[1/16,1/8,1/4],limit=200)[0]
    actual = 2*L*flank+ell*B*avg
    target = 4*L*c.J(x0)*exp(y)
    return abs(actual/target-1),abs(avg-1)

def run():
    models = [('power',a) for a in (.1,.5,.9,.99,.9999)]
    models += [('log',a) for a in (1.02,1.25,1.5,2.)]
    vs = np.r_[0.,np.linspace(1/16,1/8,401),np.linspace(1/8,1/4,81),0.5]
    hstep = 1.e-5
    n = 0
    worst = dict(area=0.,mean=0.,seam=0.,inverse=0.,radius=0.)
    slope_low,slope_high = 10,0
    for family,a in models:
        c = Core(family,a)
        # Start well inside Q<RHO^2 and take 11 logarithmically spaced heights.
        y0 = brentq(lambda y: 2*c.lr(y)+log(c.b_over_a(y))-2*log(RHO/2),
                    -130,c.lu(log(RHO)))
        band = []
        for y in y0-np.linspace(0.,65.,11):
            assert abs(c.lu(c.lr(y))-y)<5.e-12
            assert c.b_over_a(y)>=7
            u,v = calc_area(c,y)
            band.append(u)
            worst["area"]=max(worst["area"],u)
            worst["mean"]=max(worst["mean"],v)
            slopes = (c.lq(y+hstep,vs)-c.lq(y-hstep,vs))/(2*hstep)
            slope_low = min(slope_low,float(min(slopes)))
            slope_high = max(slope_high,float(max(slopes)))
            # Exact continuation H=(1+ell*v/L)U(r) through the seam.
            r = exp(c.lr(y))
            for t in (0.,1/32,1/16):
                difference = c.lq(y+log(1+ell*t/L),t)-2*log(r)
                worst["seam"]=max(worst["seam"],abs(float(difference)))
            for t in (0.,.073,.081,.091,.095,.12,.17,.19,.25,.5):
                radial = exp(0.5*float(c.lq(y,t)))
                worst["radius"]=max(worst["radius"],radial/RHO)
                got = c.height(radial,t)
                worst["inverse"]=max(worst["inverse"],abs(got/exp(y)-1))
            n+=1
        print("%-6s %6.4f   max relative area error %.3g" % (family,a,max(band)))
    print("Heights tested:",n)
    print("Logarithmic slopes of Q, sampled:",round(slope_low,6),round(slope_high,6))
    print("Number of slope samples:",n*len(vs))
    print("Radial inverse checks:",10*n)
    for key,value in worst.items():
        print("Maximum %-10s %.7g"%(key,value))
    assert 1/3-1.e-6<slope_low<=slope_high<3+1.e-6
    assert worst['radius']<1
    for k,v in worst.items():
        assert isfinite(v) and (k=='radius' or v<5.e-10), (k,v)
    print("Local checks passed. Floating-point tests are not proofs.")

if __name__=='__main__':
    run()
