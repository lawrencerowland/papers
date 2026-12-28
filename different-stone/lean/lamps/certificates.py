if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')
from itertools import product,combinations
from collections import Counter
import json, math
from pathlib import Path
def canonical(t):
    n=len(t)
    kids=[[] for _ in t]
    cycle=set(range(n))
    for j in range(n):cycle=set(t[x] for x in cycle)
    for i,p in enumerate(t):
        if i not in cycle:kids[p].append(i)
    def rooted(i):
        return '('+''.join(sorted(rooted(k) for k in kids[i]))+')'
    blocks=[]
    while cycle:
        i=next(iter(cycle))
        ring=[]
        while i in cycle:
            cycle.remove(i);ring.append(rooted(i));i=t[i]
        blocks.append(min('.'.join(ring[j:]+ring[:j]) for j in range(len(ring))))
    return '|'.join(sorted(blocks))
def getgraphs(n):
    gs={}
    allowed=[[j for j in range(n) if i!=j] for i in range(n)]
    tests=[[i for i in range(n) if i not in T] for T in combinations(range(n),3)]
    for t in product(*allowed):
        if any(not any(t[i] in T for i in T) for T in tests):continue
        gs.setdefault(canonical(t),t)
    return sorted(gs.values())

def pair(x,i,t):
    return (x>>i&1)*2+(x>>t[i]&1)


# Columns of the integer feasibility problem are all nonnegative.
# A omits one common present. B also omits one row of each extreme colour.
# P is a nonnegative table of total 1, specifying that present.
# Each constraint is (coefficients, right side). Equalities come first,
# then inequalities with direction >=. No floating point arithmetic here.
def constraints(t,mode,price,distinct=False):
    n=len(t);R=range(1<<n)
    G=[x for x in R if len(set(pair(x,i,t) for i in range(n)))==4]
    L=[(x,1) for x in G]+[(x,-1) for x in R]+[(x,0) for x in G]
    F=[];Z=[];cuts=[]
    for j in range(4):
        for u in combinations(range(n),j):
            m=sum(1<<i for i in u)
            F.append(([d*int(x&m==m) for x,d in L],1+int(j==0)))
    F.append(([int(d==0) for x,d in L],1))
    Z.append(([-int(d==1) for x,d in L],2-price))
    total=[int(d!=-1) for x,d in L]
    def occ(i,j):return [int(d!=-1 and pair(x,i,t)==j) for x,d in L]
    for i in range(n):
        for j in (1,2):Z.append((occ(i,j),1))
    if mode:
        for i in range(n):
            for j in (1,2,3):
                if mode==1:
                    if i:F.append(([x-y for x,y in zip(occ(i,j),occ(0,j))],0))
                else:
                    F.append(([4*x-y for x,y in zip(occ(i,j),total)],0))
    if distinct:
        for q in R:
            for sign in (1,-1):
                # The two extreme settings have already been reserved once in loose.
                bound=0 if sign==-1 and q in (0,(1<<n)-1) else 1
                Z.append(([-int(x==q and d in (sign,0)) for x,d in L],-bound))
    # Additional integral expressions that a certificate is allowed to split on.
    cuts=[occ(0,1),[int(d!=-1 and (x&1)) for x,d in L],total]
    cuts += [[int(d==-1 and (x&s)==r) for x,d in L]
        for s in range(1<<n) if s.bit_count()==4 for r in [0,s]]
    cuts += [[int(j==i) for j in range(len(L))] for i in range(len(L))]
    return L,F,Z,cuts

def prove(F,Z,cuts,cert):
    if isinstance(cert,list):
        i,k,left,right=cert
        assert isinstance(i,int) and 0<=i<len(cuts) and isinstance(k,int)
        v=cuts[i]
        # The integer dot product with v is <= k or >= k+1.
        a=prove(F,Z+[([-x for x in v],-k)],cuts,left)
        b=prove(F,Z+[(v,k+1)],cuts,right)
        return a+b
    Q=F+Z
    # A nonnegative integer row combination of inequalities (free signs
    # for equalities) yields left side <=0 and right side strictly positive.
    sums=[0]*len(F[0][0]);w=0
    for key,z in cert.items():
        i=int(key)
        assert 0<=i<len(Q) and type(z)==int and (i<len(F) or z>0)
        row,b=Q[i]
        w+=b*z
        for j,u in enumerate(row):sums[j]+=z*u
    assert max(sums)<=0 and w>0
    return 1

def verify(n,distinct=False):
    graphs=getgraphs(n)
    print('Lamps, wiring classes', n,len(graphs))
    prices=({6:(21,22,40),7:(14,18,24)})[n] if not distinct else {6:(65,65,65),7:(15,20,32)}[n]
    for mode,price in enumerate(prices):
        count=0
        for i,t in enumerate(graphs):
            fn=Path(__file__).parent/'cert'/f'{"s" if distinct else ""}{n}_{mode}_{i}.json'
            data=json.loads(fn.read_text())
            assert list(t)==data['graph']
            L,F,Z,cuts=constraints(t,mode,price,distinct)
            count+=prove(F,Z,cuts,data['certificate'])
        print('mode, lower bound, integer contradictions',mode,price,count)
if __name__=='__main__':
    verify(6);verify(7);verify(6,True);verify(7,True)
