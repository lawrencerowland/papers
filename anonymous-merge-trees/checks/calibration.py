"""Fixed-list masking and a subsequent calibrated weight, Sections 15-18.

Numerical examples of the actual radial cutoff law. With v = squared radius
as a fraction of the model disc's squared radius, local height s+b*u has
u=v*cos(2 theta). Under normalised disc area v is uniform on [0,1].
The density in u is the arcsine mixture int_{|u|}^1 beta(v)/sqrt(v^2-u^2) dv
divided by pi and normalised to a prescribed mass. We test the cancellations
in local coordinates. Seven global weights result from 1,z,z^2,z^3 and
the indicators z>=s at the three event heights. The data model is exact.
Quadrature only tests a finite example.
"""
from itertools import product
from math import acosh,log,pi
import numpy as np
from scipy.special import roots_legendre,expit

alpha=2.**-9
b=2.**-16
total=6+3*alpha
levels=np.array([.75,.5,.25])
centres=np.array([-.86,-.46,-.19,.36,.76])
width=.087
def taper(x):
    a=(x-.4)/.6
    p=np.clip(a,1e-14,1-1e-14)
    return expit(1/p-1/(1-p))  # flat at both ends
def rule(n,lo=0.,hi=1.):
    x,w=roots_legendre(n)
    return lo+(hi-lo)*(x+1)/2,w*(hi-lo)/2
def raw(u,n):
    # Density dM/du close to the centre. Split off the exact logarithm.
    assert np.all((u>0)&(u<.4))
    v,w=rule(n,.4,1.)
    core=np.arccosh(.4/u)
    tail=((w*taper(v))[:,None]/np.sqrt(v[:,None]**2-u[None,:]**2)).sum(axis=0)
    # int_0^1 taper(v) dv = .7 by reflection on [.4,1]
    return (core+tail)*(alpha/(.7*pi))
def tests(u):
    return np.array([np.ones_like(u),u,u**2,u**3,1.*(u>=0)])
def bump_rule(n):
    x,w=rule(n,-1.,1.)
    h=np.exp(1-1/(1-x*x))
    return x,w*h/(w@h)
def bump_matrix(n):
    x,w=bump_rule(n)
    return np.column_stack([tests(a+width*x)@w for a in centres])
def core_rule(delta,n,truncate=True):
    # integrate each side with fourth-power substitution at zero
    pieces=[]
    for lo,hi in [(0.,.4),(.4,1.)]:
        t,w=rule(n,lo**.25,hi**.25)
        u=delta*t**4
        weight=4*delta*t**3*w*raw(u,n)
        if truncate: weight*=taper(u/delta)
        pieces.append((u,weight))
    return [np.concatenate(v) for v in zip(*pieces)]
def rhs(delta,n):
    u,w=core_rule(delta,n)
    return (tests(u)+tests(-u))@w

def build(delta):
    # Solve once, then independently increase all quadrature orders and
    # assemble the signed mass as individual nodes for each event.
    M=bump_matrix(96)
    y=rhs(delta,96)
    c=np.linalg.solve(M,-y)
    u,w=core_rule(delta,177)
    v,p=bump_rule(177)
    X=np.concatenate([u,-u]+[a+width*v for a in centres])
    Y=np.concatenate([w,w]+[j*p for j in c])
    local=np.abs(tests(X)@Y).max()
    trial=[]
    for s in levels:
        z=s+b*X
        # Form the indicator using the signed offset. Adding a sub-ulp
        # negative offset to s before comparing can round it to the event.
        Q=np.array([np.ones_like(z),z,z*z,z**3]+[1.*(X>=(q-s)/b) for q in levels])
        trial.append(np.abs(Q@Y).max())
    norm=sum(abs(Y))
    # Supremum of each mass correction as a *height* density.
    v,g=rule(177,-1.,1.)
    Z=g@np.exp(1-1/(1-v*v))
    sup=max(abs(c))/(Z*width*b)
    # The baseline part is >= (6-sup)/6 for any leaf. The incident
    # signed residual contributes >= -sup in addition to a positive core.
    residual=(6-sup)/6-sup
    assert residual>0
    assert max(trial)<1.e-16 and local<1.e-16
    print("delta %.7g   local %.3g   seven global %.3g   density floor %.5f   TV bound %.4g"%
          (delta,local,max(trial),residual,6*norm/total))
    return X,Y

# The trees use one-based leaf bitmasks 1,2,4,8. At events the two
# input blocks are replaced by their union. All upper masks are small
# enough to lie inside the untruncated central portion of each pulse.
balanced=((1,2),(4,8),(3,12))
comb=((1,2),(3,4),(7,8))
def weight(B):
    return sum(w for i,w in enumerate((1,1,2,2)) if B&(1<<i))

def pilot(shape,delta):
    h=delta/4
    mass=core_rule(h,180,truncate=False)[1].sum()
    x=b*h
    marker=6*x+mass
    lower=alpha/(.7*pi*b)*acosh(.4/h)
    # For 0<r<=x the one-sided pulse per unit height is at least lower.
    assert mass>=lower*x and 4/(6+lower)<1./64 and lower/2>4
    active=[1,2,4,8]; merged=[]; decoded=[]
    for j,((l,r),s) in enumerate(zip(shape,levels)):
        assert l in active and r in active
        above=6*(1-s)+(j+.5)*alpha
        # Upper halves of H integrate to zero by the height indicators,
        # so limiting areas are exactly proportional to leaf weights.
        limits=[weight(B)*above/6 for B in active]
        gaps=[abs(a-d) for a in limits for d in limits if a!=d]
        assert not gaps or marker<min(gaps)/2
        pilot_values=[lim-weight(B)*x-(mass/2 if B in (l,r) else 0)
                      for lim,B in zip(limits,active)]
        # Recover losses from the anonymous values alone.
        losses=sorted([min(limits,key=lambda y:abs(y-a))-a
                       for a in reversed(pilot_values)],reverse=True)
        assert len(losses)==2 or losses[1]>losses[2]
        assert (losses[0]+losses[1])>(1-1./64)*marker
        active.remove(l);active.remove(r);active.append(l|r)
        merged.append(l|r)
        readings=[]
        for B in active:
            code=sum(2**(2-i) for i,A in enumerate(merged) if A&B==A)
            w=weight(B)
            val=(w/6)*(above/total)/16+sum(2**(2-i)*(w*x+(mass if A&B==A else 0))
                                            /marker for i,A in enumerate(merged))
            assert abs(val-code)<3/16
            readings.append(val)
        for errors in product([-.249,.249],repeat=len(readings)):
            bits=sorted(round(v+e) for v,e in zip(reversed(readings),errors))
            row=[q for q in bits if q&(1<<(2-j))]
            assert len(row)==1
            assert row[0]==sum(2**(2-i) for i,A in enumerate(merged) if A&merged[j]==A)
        decoded.append(row[0])
    return decoded

def main():
    print("Radial cutoff test, fixed raw law 6 + three singular contributions.")
    for d in [16,20,24]:
        delta=2.**-d
        build(delta)
        codes=[pilot(tree,delta) for tree in (balanced,comb)]
        assert codes==[[4,2,7],[4,6,7]]
        print("Recovered outgoing event codes after all extreme +/-0.249 errors:",codes)
    print("Floating-point quadrature, no interval enclosure. The proof is analytic.")
if __name__=='__main__': main()
