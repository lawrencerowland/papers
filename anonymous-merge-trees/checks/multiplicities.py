"""Size-history multiplicities and the large examples of sections 16a-b."""
from collections import Counter
from math import factorial as fac, comb,prod
from enumeration import trees,information,shape

def history(n,inputs):
    counts=Counter({1:n}); H=[tuple(counts.elements())]
    ways=1
    for a,b in inputs:
        assert a<=b
        for v,needed in Counter([a,b]).items():
            assert counts[v]>=needed
            # Leaves are indistinguishable. Previously created subtrees
            # have distinct birth ranks, even when sizes are the same.
            if v>1: ways*=comb(counts[v],needed)
            counts[v]-=needed
        counts[a+b]+=1
        H.append(tuple(sorted(counts.elements())))
    assert counts[n]==1 and len(H)==n
    return tuple(H),ways

def decode_inputs(H):
    for x,y in zip(H,H[1:]):
        a,b=sorted((Counter(x)-Counter(y)).elements())
        assert list((Counter(y)-Counter(x)).elements())==[a+b]
        yield a,b

def schedule(k):
    assert k&(k-1)==0 and k>0
    steps=[(1,1)]*(3*k)+[(1,2)]*k+[(1,3)]*k+[(2,2)]*k+[(1,4)]*k+[(4,5)]*k
    size=9
    while k>1:
        k//=2
        steps+=[(size,size)]*k
        size*=2
    return steps

def lower(k):
    v=k; N=fac(3*k)*fac(k)**4; shapes=2
    while v>1:
        N*=fac(v)//2**(v//2)
        v//=2
        shapes=shapes*(shapes+1)//2
    return N,shapes

def family(n,steps):
    # Enumerate only forests compatible with these specific input sizes.
    # This version uses explicit identities and no counting formula.
    live={tuple([(1,())]*n)}
    for j,step in enumerate(steps,1):
        other=set()
        for forest in live:
            for a,(w,t) in enumerate(forest):
                if w!=step[0]:continue
                for b in range(a+1,len(forest)):
                    h,u=forest[b]
                    if h!=step[1]:continue
                    new=list(forest)
                    new.pop(b);new.pop(a)
                    new.append((w+h,(j,*sorted((t,u)))))
                    other.add(tuple(sorted(new)))
        live=other
    return [tree for ((w,tree),) in live if w==n]

def main():
    count=0
    for n in range(2,11):
        counts=Counter(information(t)[0] for t in trees(n))
        for H,N in counts.items():
            assert history(n,decode_inputs(H))==(H,N)
            count+=1
    print("Exact ranked multiplicity from size choices vs full enumeration:",count,"histories")
    print(" k    leaves    ranked lower bound   full ranked size-history class   unranked lower bound")
    for k in [1,2,4,8,16]:
        h,N=history(9*k,schedule(k))
        lo,u=lower(k)
        assert lo<=N<=fac(9*k-1)
        print(k,9*k,lo,N,u)
        if k<=2:
            ts=family(9*k,schedule(k))
            assert all(information(t)[0]==h for t in ts)
            us={shape(t) for t in ts}
            assert len(ts)==N and len(us)>=u
            print("   explicit forests gave",len(ts),"ranked and",len(us),"unranked")
    print("Subfamily bounds need not count the entire size-history class.")
if __name__=='__main__':main()
