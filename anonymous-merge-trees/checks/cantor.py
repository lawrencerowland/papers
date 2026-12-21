"""Finite numerical checks of the cancellation and distinct roots in §§12-13.

The initial transform below is a separate analytic check fixture satisfying
(10). It is a difference of two translated, differentiated bumps, with no
saddle term. The actual saddle-law test is calibration.py. No dimension
claim is inferred by extrapolating finite samples.
"""
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import brentq

def nodes(n):
    t,w=roots_legendre(n)
    v=.5+.36*t
    f=1-1/(1-t*t)
    df=-2*t/(1-t*t)**2
    ddf=-2/(1-t*t)**2-8*t*t/(1-t*t)**3
    p=np.exp(f)
    w=w/(w@p)
    return v,w*np.array([p,p*df/.36,p*(ddf+df*df)/.36**2])

v,D=nodes(192)
B=lambda a: D[0]@np.exp(a*v)

def check_gap():
    # Compare direct derivatives at a moderate scale to the expression
    # after integration by parts, using an independent quadrature order.
    w,E=nodes(252);left=.54;gap=.048
    errors=[]
    for m in [0,1,2]:
        z=left+gap*w
        for j in range(m):
            assert abs(E[m]@z**j)<5.e-11
        for a in [.91,1.,1.09]:
            direct=(-1)**m*gap*(E[m]@np.exp(a*z))
            byparts=gap**(m+1)*a**m*np.exp(a*left)*B(a*gap)
            errors.append(abs(direct-byparts))
    assert max(errors)<5.e-12
    print("Gap integral, max absolute discrepancy %.4g"%max(errors))

def build(stages):
    pieces=[(.53,.64)]
    gaps=[]
    for j in range(1,stages+1):
        nxt=[]
        for a,b in pieces:
            width=.06*2**(-j)/j**2
            l=(a+b-width)/2
            gaps.append((l,width,j))
            nxt.extend([(a,l),(l+width,b)])
        pieces=nxt
    return sorted(gaps),pieces

def experiment(m,k,stages):
    gaps,parts=build(stages)
    # H(a) has a zero of multiplicity >=m at 0 and satisfies H(1)=0,
    # H'(1)=1. The expm1 formula avoids subtracting two nearby numbers.
    def H(a):
        return (a**m*np.exp(.67*(a-1))*np.expm1(.041*(a-1))/.041
                * B(.01*a)/B(.01))
    assert abs(H(1))<1e-14 and abs((H(1.000001)-H(.999999))/2e-6-1)<1e-8
    def contribution(a,g):
        l,length,j=g
        height=length**k/j**2
        return height*length**(m+1)*a**m*np.exp(a*l)*B(a*length)
    roots=[]
    for j,(lo,hi) in enumerate(parts):
        assert all(l+length<=lo+2.e-15 for l,length,_ in gaps[:j])
        assert all(l>=hi-2.e-15 for l,_,_ in gaps[j:])
        def value(a): return H(a)+sum(contribution(a,g) for g in gaps[j:])
        a=brentq(value,.8,1.2,xtol=1.e-15)
        assert abs(value(a))<3.e-14
        roots.append(a)
    steps=np.diff(roots)
    assert min(steps)>0
    ratios=[d/(length**(k+m+1)/j**2) for d,(_,length,j) in zip(steps,gaps)]
    assert .1<min(ratios) and max(ratios)<10
    print("m=%d k=%d depth=%d roots=%d min separation %.4g, scaled range %.4g to %.4g"%
          (m,k,stages,len(roots),min(steps),min(ratios),max(ratios)))

if __name__=='__main__':
    check_gap()
    for args in [(0,0,6),(0,1,5),(1,0,5),(1,1,4),(2,0,4)]:experiment(*args)
