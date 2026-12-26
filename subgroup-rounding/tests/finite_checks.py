"""Arithmetic checks for the rounding proof, in exact integers only.
The finite runs illustrate the argument. They do not establish the theorem.
"""
from itertools import product

def partitions(n):
    if n==0:
        yield ()
        return
    for blocks in partitions(n-1):
        yield blocks+((n-1,),)
        for i,b in enumerate(blocks):
            yield blocks[:i]+(b+(n-1,),)+blocks[i+1:]

def bases(n):
    # Transvections on coefficient vectors give invertible changes of basis.
    # Two-step products can change more than one block at a time.
    changes=[(i,j,k) for i in range(n) for j in range(n) if i!=j for k in (-2,-1,1,2)]
    yield ()
    for t in changes:
        yield (t,)
    for a in changes:
        i,j,k=a
        yield (a,((j+1)%n,j,-k))

def transform(a,change,sign):
    z=list(a)
    for i,j,k in (change if sign==1 else reversed(change)):
        z[i]+=sign*k*z[j]
    return z

def anchor_coords(x,blocks,p):
    # Columns are p e_c at each first point c, and e_i - e_c at all
    # other points i of that block. Return the coordinates of p*x.
    z=[p*t for t in x]
    for block in blocks:
        z[block[0]]=sum(x[i] for i in block)
    return z

def ambient(v,blocks,p):
    # The inverse map from integral coordinates to the subgroup.
    z=list(v)
    for block in blocks:
        z[block[0]]=p*v[block[0]]-sum(v[i] for i in block[1:])
    return z

def residue(x,blocks,p):
    return tuple(sum(x[i] for i in b)%p for b in blocks)

def remainder(x,blocks,p,change,div):
    a=transform(anchor_coords(x,blocks,p),change,1)
    b=transform([div(t,p) for t in a],change,-1)
    v=ambient(b,blocks,p)
    return tuple(t-u for t,u in zip(x,v))

def down(t,p):
    return t//p

def truncate(t,p):
    return abs(t)//p if t>=0 else -(abs(t)//p)

def main():
    for x,y in product(range(-100,101),repeat=2):
        assert (x+2*y)//2==x//2+y
    print("40,401 signed translates satisfy the floor identity.")
    # Basis (e_a-e_b, e_a+e_b) in a two-point block.
    def two(x,div):
        a,b=x
        k,m=div(a-b,2),div(a+b,2)
        return (a-k-m,b+k-m)
    assert two((1,0),down)==two((0,1),down)==(1,0)
    assert two((1,0),truncate)!=(two((0,1),truncate))
    print("Flooring returns the same marker at both points. Truncation toward zero does not.")
    for p,n,domain in ((2,4,range(-2,3)),(3,3,range(-2,3)),(4,3,range(-2,3))):
        words=list(product(domain,repeat=n))
        tests=bad=total=0
        witness=None
        for blocks in partitions(n):
            residues=[residue(x,blocks,p) for x in words]
            for change in bases(n):
                selected={}
                for x,key in zip(words,residues):
                    m=remainder(x,blocks,p,change,down)
                    assert residue(m,blocks,p)==key
                    assert selected.setdefault(key,m)==m
                    tests+=1
                for block in blocks:
                    marks={remainder([int(i==x) for i in range(n)],blocks,p,change,down)
                           for x in block}
                    m,=marks
                    assert any(m[i]!=0 for i in block)
                    total+=1
                    if next(i for i,a in enumerate(m) if a) not in block:
                        bad+=1
                        if witness is None:
                            witness=(blocks,block,m)
        assert bad>0
        print(f"Mod {p}: {tests:,} word tests. In {bad:,} of {total:,} block tests the "
              "first nonzero entry was outside the required block.")
        print("Witness (partition, block, marker)",witness)
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
