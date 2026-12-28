"""Independent rational checks of endpoints, eligibility and numerical displays."""
from fractions import Fraction as F
from itertools import product
from math import ceil

def choices(d,lo,hi,b,R):
    # Compare with EVERY feasible decision in each corner state.
    ok=set(range(len(d)))
    for costs in product(*zip(lo,hi)):
        available={i for i,t in enumerate(costs) if t<=b}
        if not available: return set()
        best=min(d[j] for j in available)
        ok &= {i for i in available if d[i]<=R*best}
    return ok

def bad_width(d,lo,hi,t,M,R):
    a=sorted(set(lo+hi+t))
    bad=lambda b:any(di<=M and c<=b for di,c in zip(d,t)) and not choices(d,lo,hi,b,R)
    assert all(bad(x)==bad((x+y)/F(2)) for x,y in zip(a,a[1:]))
    assert not bad(a[-1])
    return sum(y-x for x,y in zip(a,a[1:]) if bad(x))

def amounts(d,f,e,M,R):
    minus=lambda v:[x-v*a for x,a in zip(f,e)]
    plus=lambda v:[x+v*a for x,a in zip(f,e)]
    fixed=bad_width(d,minus(1),plus(1),plus(1),M,R)
    robust=bad_width(d,minus(2),plus(2),plus(2),M,R)
    moving=bad_width(d,minus(2),plus(2),f,M,R)
    return fixed,robust,moving

def check_sweeps():
    d=[3,2,1]
    e=[1,1,0]
    count=0
    for f in product(range(1,5),repeat=3):
        for b in range(8):
            def works(h):
                lo=[x-r for x,r in zip(h,e)]
                hi=[x+r for x,r in zip(h,e)]
                return bool(choices(d,lo,hi,b,F(3,2)))
            ramp=[max(x-r,min(b,x+r)) for x,r in zip(f,e)]
            hset=product(*(range(x-r,x+r+1) for x,r in zip(f,e)))
            wide=choices(d,[x-2*r for x,r in zip(f,e)],
                         [x+2*r for x,r in zip(f,e)],b,F(3,2))
            assert all(works(h) for h in hset)==works(ramp)==bool(wide)
            count+=1
    return count

def check():
    # An exact winner can be unknown while a good enough walk is certain.
    d0=[100,108]
    lo0,hi0=[9,8],[11,8]
    assert bad_width(d0,lo0,hi0,hi0,108,F(1)) == 2
    assert bad_width(d0,lo0,hi0,hi0,108,F(11,10)) == 0
    assert choices(d0,lo0,hi0,9,F(11,10)) == {1}
    assert choices(d0,lo0,hi0,11,F(1)) == {0}
    R=F(11,10)
    M=F(7)
    grid=sum(M/R**i for i in (1,2,3))
    assert F(5)*R**3<M<=F(5)*R**4
    assert [round(x*100) for x in (2*grid,4*grid,2*M+4*grid)]==[3482,6963,8363]
    for r in (F(111,100),F(1101,1000),F(11001,10000)):
        d=[M/r**i for i in range(4)]
        assert min(d)>5 and max(d)==M
        sums=amounts(d,[420,450,480,510],d,M,R)
        s=sum(d[1:])
        assert sums==(2*s,4*s,2*M+4*s)
        if r==F(111,100):
            assert [round(x*100) for x in sums]==[3421,6842,8242]
    # Exactly 2 times the possible competitor is permitted.
    assert bad_width([4,2],[0,1],[0,101],[0,101],4,2)==0
    assert bad_width([4,F(199,100)],[0,1],[0,2],[0,2],4,2)==1
    # A reference may precede the low state. The first interval has
    # length 9 even though the resource spread is only 1 in each row.
    assert bad_width([4,F(199,100)],[9,11],[10,12],[1,13],4,2)==10
    assert bad_width([4],[9],[10],[1],4,2)==9
    # A boundary case with no strictly separated scales.
    assert bad_width([2,1],[0,1],[0,2],[0,2],2,2)==0
    a=[F(63,10),F(615,100),F(55,10),7]
    hi=[414,414,426,400]
    lo=[402,402,416,400]
    widths=[]
    for mask in range(8):
        after=[v if not (1<<i)&mask else hi[i] for i,v in enumerate(lo)]
        widths.append(bad_width(a,after,hi,hi,M,R))
    # Bit positions A, B and C give A+B at 3, C alone at 4.
    names=["".join(t for i,t in enumerate("ABC") if (1<<i)&j) for j in range(8)]
    assert dict(zip(names,widths))=={"":22,"A":22,"B":22,"C":12,"AB":10,"AC":12,"BC":12,"ABC":0}
    assert not choices(a,lo,hi,412,R) and choices(a,lo,hi,414,R)
    assert 5*F(11,10)**3<7<=5*F(11,10)**4
    assert 5*F(111,110)**8<F(54,10)<=5*F(111,110)**9
    assert 8*R**6<16<=8*R**8
    earth=8+4*sum(4/R**j for j in (1,2,3))
    assert [ceil(earth*100),ceil(earth*50)]==[4779,2390]
    assert F(16,10)*3+F(26,10)==F(74,10)
    print("Exact endpoint, supremum, survey, price and terrain examples passed.")
    print("Checks across all centre vectors and budgets on a small grid:",check_sweeps())
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
