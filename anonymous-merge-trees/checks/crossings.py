"""Exact rational tests for the two-contact example, including noisy samples."""
from fractions import Fraction as F
from itertools import product
from decoder import certify

def add(*vecs):
    return tuple(sum(col) for col in zip(*vecs))

def minus(u,v):
    return tuple(a-b for a,b in zip(u,v))

# The second reading is the integral of height z=1-x against incremental area.
def A(x): return x/6,(x-x*x/2)/6
def B(x): return x*x/2,(3*x*x-2*x**3)/6
def C(x): return x/3,(2*x-x*x)/6
def at(x,change=(0,0)):
    x=F(x)
    if x<F(1,4):
        half=tuple(q/2 for q in A(x))
        return [half,half,B(x),C(x)]
    # Readings at a position are determined by its previous history and
    # its local growth since the last exchange. Equal areas need not mean
    # equal first moments, so carry the full two-coordinate offsets.
    a,b,c=A(x),B(x),C(x)
    if change[0] and x>=F(1,3):
        s=F(1,3)
        a,b=add(a,minus(B(s),A(s))),add(b,minus(A(s),B(s)))
    if change[1] and x>=F(2,3):
        s=F(2,3)
        bs=add(B(s),minus(b,B(x)))
        b,c=add(B(x),minus(C(s),B(s))),add(C(x),minus(bs,C(s)))
    if x<F(3,4): return [a,b,c]
    if x<F(7,8): return [add(a,b),c]
    return [add(a,b,c)]

def data(N,changes,channels,eps):
    rows=[]
    for k in range(N+1):
        x=F(k,N)
        vals=at(x,changes)
        if k%3: vals.reverse()
        shift=k%len(vals)
        vals=vals[shift:]+vals[:shift]
        noisy=[tuple(y+eps*(-1)**(i+j+k) for j,y in enumerate(v[:channels]))
               for i,v in enumerate(vals)]
        rows.append((1-x,noisy))
    return rows

def main():
    assert A(F(1,3))[0]==B(F(1,3))[0]
    assert B(F(2,3))[0]==C(F(2,3))[0]
    assert A(F(1,3))[1]-B(F(1,3))[1]==F(1,324)
    print("Raw locations of contacts 1/3, 2/3. First contact moment gap 1/324.")
    for flags in product((0,1),repeat=2):
        label=['A','B','C']
        if flags[0]: label[0],label[1]=label[1],label[0]
        if flags[1]: label[1],label[2]=label[2],label[1]
        parent=3 if label[2]=='A' else 2
        assert (parent==3)==all(flags)
        for k in range(769):
            x=F(k,768)
            plain=at(x)
            altered=at(x,flags)
            assert sorted(v[0] for v in plain)==sorted(v[0] for v in altered)
            assert add(*plain)==add(*altered)
        print("Switches",flags,"parent of 1",parent,"same areas and total moments at 769 cuts")
    one=certify(data(192,(0,0),1,0))
    assert one.status=='inconclusive' and one.parents[0]=={2,3}
    print("Area only at 193 cuts:",one)
    for flags,par in [((0,0),2),((1,1),3)]:
        for eps in [F(0),F(1,100000)]:
            for k in range(3,15):
                N=2**k
                ans=certify(data(N,flags,2,eps),eps)
                assert ans.status in ('refine','inconclusive','certified')
                if ans.status=='certified':
                    assert ans.parents==({par},{3})
                    assert all(lo<=s<hi for (lo,hi),s in
                               zip(ans.brackets,[F(3,4),F(1,4),F(1,8)]))
                    print("Area + first moment",flags,"eps",eps,"first dyadic grid",
                          N,"intervals:",ans)
                    break
            else: raise AssertionError("Did not terminate")
    assert certify(data(2,(0,0),2,F(0))).status=='refine'
    bad=data(16,(0,0),2,0)
    bad[4]=(bad[4][0],[(F(0),F(0))]*3)
    assert certify(bad).status=='inconsistent'
    print("Coarse and corrupted records handled.")
if __name__=='__main__':main()
