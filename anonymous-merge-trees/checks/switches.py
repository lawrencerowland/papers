"""Chronological switches and sharp radius checks. Exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from random import Random

def random_tree(rng,n):
    # Raw masses in each band grow linearly at random positive integer
    # rates. Divide by the final total to get the normalised model.
    active={-i:0 for i in range(1,n+1)}
    parent={};bands=[]
    for j in range(1,n):
        band={e:(v,v+rng.randint(1,11)) for e,v in active.items()}
        bands.append(band)
        active={e:b for e,(a,b) in band.items()}
        i,k=rng.sample(list(active),2)
        active[j]=active.pop(i)+active.pop(k)
        parent[i]=parent[k]=j
    return parent,bands

def range_of_contact(A,B,c):
    # Exact intersection of |f-g|<=c with [0,1] in band coordinates.
    a=A[0]-B[0]; slope=A[1]-B[1]-a
    if not slope: return (0,1) if abs(a)<=c else None
    l,h=sorted([F(-c-a,slope),F(c-a,slope)])
    return (max(0,l),min(1,h)) if max(0,l)<=min(1,h) else None

def available(band,c):
    edges={}
    for e,f in combinations(band,2):
        contact=range_of_contact(band[e],band[f],c)
        if contact is not None:
            edges[e,f]=edges[f,e]=contact
    return edges

def full_search(i,parent,bands,contacts):
    # Chronological reachability with no switch limit. Keep the earliest
    # arrival on each slot and iterate relaxations until closure.
    live={i}
    for j in range(i,len(bands)):
        times={e:0 for e in live if e in bands[j]}
        changed=True
        while changed:
            changed=False
            for (e,f),(l,h) in contacts[j].items():
                if e in times and times[e]<=h:
                    when=max(l,times[e])
                    if when<times.get(f,2):
                        times[f]=when
                        changed=True
        if j+1!=parent[i] and any(parent[e]==j+1 for e in times):
            return True
        live={e for e in times if parent[e]!=j+1}
    return False

def short_search(i,parent,contacts):
    # Inspect single switches first, then only the sibling as intermediate.
    sib,=[e for e,p in parent.items() if p==parent[i] and e!=i]
    first=None;second=False
    for j in range(i,parent[i]):
        for (e,f),(l,h) in contacts[j].items():
            if e==i and parent[f]!=parent[i]:return 1
        if first is None and (i,sib) in contacts[j]:
            first=(j,contacts[j][i,sib][0])
        if first is not None:
            for (e,f),(l,h) in contacts[j].items():
                if e==sib and parent[f]!=parent[i] and first<=(j,h):
                    second=True
    return 2 if second else 0

def radii():
    # Check the identity-alignment discrepancies in the two sharp examples.
    # Lower bounds, and equality over all alignments, use theorem A.
    lo,mid,hi=F(1,4),F(3,4),F(7,8)
    for d in [F(1,20),F(1,200),F(1,100000)]:
        a1=[];a2=[]
        for i in range(1025):
            x=F(i,1024)
            if x<lo:
                U=[x,x,5*x,d*x]
                V=[x*(1+d/4),x*(1+d/4),x*(5-d/2),d*x]
            elif x<mid:
                U=[2*x,5*x,d*x]
                V=[x*(2+d/2),x*(5-d/2),d*x]
            elif x<hi:
                U=[(2+d)*x,5*x]
                V=[(2+d)*x-d*mid/2,5*x+d*mid/2]
            else:
                U=V=[(7+d)*x]
            assert sum(U)==sum(V)
            a1.append(max(abs(a-b) for a,b in zip(sorted(U),sorted(V))))
            A=2*x;B=2*x+d+(x-F(1,2))**2;C=5*x
            p=max(0,1-4*abs(x-F(1,2)))
            if lo<=x<mid:
                u=[A,B,C];v=[A+d*p/2,B-d*p/2,C]
                assert min(B-A,C-A,C-B)>=d
                if x==F(1,2):assert v[0]==v[1]
                a2.append(max(abs(a-b) for a,b in zip(sorted(u),sorted(v))))
        assert max(a1)==mid*d/2 and max(a2)==d/2
    print("Two sharp examples, three d values each, 1025 depths. Predicted maxima attained.")

def main():
    radii()
    rng=Random(71591)
    counts=[0,0,0]
    for n in range(4,11):
        for k in range(50):
            par,bands=random_tree(rng,n)
            for c in [0,1,3,7]:
                graphs=[available(band,c) for band in bands]
                for i in range(1,n-1):
                    m=short_search(i,par,graphs)
                    assert bool(m)==full_search(i,par,bands,graphs)
                    counts[m]+=1
    print("350 generated trees with 4 through 10 leaves, four raw budgets.")
    print("All",sum(counts),"origin/budget decisions agreed with unrestricted reachability.")
    print("No witness / direct / needs sibling for this origin:",*counts)
    assert all(counts)
if __name__=='__main__':main()
