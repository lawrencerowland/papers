"""Exact arithmetic and small independent endpoint checks. Run with verify.py."""
from fractions import Fraction as Q
from itertools import combinations, product
import sys
if not __debug__:
    sys.exit('Run the cases with assertions enabled.')

R = Q(11,10)
def winners(table,fee):
    scores=[d+fee(c) for d,c in table]
    return {x for x,s in zip(table,scores) if s==min(scores)}

def separate(delta,fee):
    x,y,z=(8,412+delta),(12,412-delta),(Q(21,2),412)
    # At every linear price, z costs 1/2 km more than the mean of x and y.
    assert 2*z[0]==x[0]+y[0]+1 and 2*z[1]==x[1]+y[1]
    assert winners([x,y,z],lambda c:Q(2,delta)*c)=={x,y}
    assert winners([x,y,z],lambda c:fee*max(0,c-412))=={z}
    assert y[0]>R*z[0] and y[1]<412<x[1]
separate(100,Q(1,25))
separate(12,Q(1,4))

# Named routes and their independent lower and upper endpoints.
F=[(Q('6.30'),402,414),(Q('6.15'),402,414),(Q('5.50'),416,426)]
D=[d for d,_,_ in F]+[Q(7)]
lo=[l for _,l,_ in F]+[400]
hi=[u for _,_,u in F]+[400]
labels=range(len(F))
subsets=[set(t) for i in range(len(F)+1) for t in combinations(labels,i)]
def threats(b,l,u):
    s=min(d for d,c in zip(D,u) if c<=b)
    return {i for i in labels if l[i]<=b and R*D[i]<s}

def direct(b,l,u):
    # Intersect the sets of acceptable labels over every endpoint scenario.
    good=set(range(len(D)))
    for a in product(*zip(l,u)):
        ok={i for i,c in enumerate(a) if c<=b}
        best=min(D[i] for i in ok)
        good &= {i for i in ok if D[i]<=R*best}
    return good

lost=[]
for E in subsets:
    total=0
    for b in range(400,431):
        B=threats(b,lo,hi)
        assert (not B)==bool(direct(b,lo,hi))
        residual=[]
        for v in product(*zip(lo,hi)):
            l=[v[i] if i in E else a for i,a in enumerate(lo)]
            u=[v[i] if i in E else a for i,a in enumerate(hi)]
            assert threats(b,l,u)<=B-E
            assert (not threats(b,l,u))==bool(direct(b,l,u))
            residual.append(bool(threats(b,l,u)))
        assert any(residual)==bool(B-E)
        total+=any(residual)  # all endpoints here are integer, intervals closed on the left
    lost.append(total)
assert subsets==[set(),{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}]
assert lost==[22,22,22,12,10,12,12,0]
assert threats(412,lo,hi)=={0,1} and threats(414,lo,hi)==set()
assert threats(416,lo,hi)=={2} and threats(426,lo,hi)==set()
def max_chain(s):
    return max([0]+[hi[i]-lo[i]+max_chain(D[i]) for i in labels if R*D[i]<s])
assert max_chain(7)==22

def ladder(r):
    return [7/r**j for j in range(4)]
assert 5*R**3<7<=5*R**4
cap=2*sum(ladder(R)[1:])
assert Q('34.815')<cap<Q('34.816')
assert Q('34.21')<2*sum(ladder(Q('1.11'))[1:])<cap
assert 5*Q(11,10)**3<7<=5*Q(11,10)**4
assert 5*Q(111,110)**8<Q('5.4')<=5*Q(111,110)**9
# Test the ordinary price decisions on the sharp family, including ties.
for r in [Q('1.11'),Q('1.10001')]:
    table=[(d,Q(414+14*j)) for j,d in enumerate(ladder(r))]
    assert min(d for d,c in table)>=5 and all(c-d>=400 for d,c in table)
    cuts=ladder(R)
    def H(q):
        return min(c+d for d,c in table if d<=q)
    def fee(w):
        return lambda c:max(0,c-w)
    pts={c+s*d for d,c in table for s in [-1,1]}
    pts.update(H(q)-2*q for q in cuts[1:])
    pts.update(H(q) for q in cuts)
    pts=sorted(pts)
    for b in pts+[(x+y)/2 for x,y in zip(pts,pts[1:])]:
        if b<min(c+d for d,c in table): continue
        L=min(max(d,(d+c-b)/2) for d,c in table)
        i,j=0,3
        for _ in range(2):
            mid=(i+j+1)//2
            if min(d+fee(b+cuts[mid])(c) for d,c in table)<cuts[mid]: i=mid
            else: j=mid-1
        assert i==j and cuts[i]<=R*L
        for d,c in winners(table,fee(b-cuts[i])):
            passed=d<=cuts[i] and c+d<=b
            if not passed:
                assert any(H(q)-2*q<b<=H(q) for q in cuts[1:])
            else:
                assert all(d<=R*y for y,z in table if z-y<=b)
print('Endpoint, price, grid and tie cases passed. Worst residual widths',lost)
