"""Small arithmetic checks for the statements in the saved sources.
Python 3.10+, standard library only. All comparisons use integers or exact ratios.
Passing these finite tests has no bearing on the external limit theorems.
"""
from itertools import product, combinations
from fractions import Fraction

def need(test,*context):
    if not test:
        raise RuntimeError(context)

def subsets(n):
    return [s for k in range(1,n+1) for s in combinations(range(n),k)]

def subsums(x):
    return {sum(x[i] for i in s) for s in subsets(len(x))}

def marks(mask,k,n):
    return (mask >> (n % k)) & 1

def signed():
    # Compute the left side as the sum of the individual periodic scores.
    # On the right each individual offset is padded before a *shared* phase.
    # Include duplicate entries, positions with no mark and negative offsets.
    n=mixed=0
    for k in range(1,8):
        for mask in range(1<<k):
            for r in range(1,10):
                values=range(r,r+4)
                lists=[[0,t*t-t,-t,(t-t*t)//2,-t] for t in values]
                lead=[0,1,0,3]
                shifts=[max(map(abs,row)) for row in lists]
                K=max(shifts)
                distinct=[sum(all(marks(mask,k,phase+j) for j in row)
                              for phase in range(k)) for row in lists]
                packed=[[lead[i]+(K-shifts[i])+max(0,shifts[i]+j) for j in row]
                        for i,row in enumerate(lists)]
                num=[sum(all(marks(mask,k,b+j) for j in row) for row in packed) for b in range(k)]
                for i,row in enumerate(lists):
                    need(all(offset==lead[i]+K+v for offset,v in zip(packed[i],row)),k,mask,r,i)
                need(sum(distinct)==sum(num),k,mask,r)
                need(k*max(num)>=sum(distinct),k,mask,r)
                mixed += int(all(distinct) and max(num)<len(lists))
                n+=1
    need(mixed>0,'no example separating individual from simultaneous success')
    print('Signed offsets and a common origin:',n,'lists of four samples,',mixed,'with separate successes but no perfect common phase.')

def folded():
    # Compare two descriptions of the array projection on a finite grid.
    # Even when two outputs agree the parameter positions are retained.
    f=lambda t:(0,-t,t*t,t*(t-1)//2)
    n=diff=0
    for m in (1,2,3):
        for v in product(range(4),repeat=m):
            for z in product(range(4),repeat=m):
                joint={sum(z[i] for i in s)+b for s in subsets(m)
                       for b in f(sum(v[i] for i in s))}
                expanded={a+p for a in subsums(z) for t in subsums(v) for p in f(t)}
                need(joint<=expanded,m,v,z)
                diff+=int(joint!=expanded)
                n+=1
    # Replacing p(v1+v2) by p(v1)+p(v2) can give a false positive.
    A={1,2,3,4}
    z=(1,1)
    v=(1,1)
    need(subsums(z)<=A and subsums(tuple(a+t*t for a,t in zip(z,v)))<=A)
    need(sum(z)+sum(v)**2==6 and 6 not in A)
    print('Projection from independent choices:',n,'arrays,',diff,'strict inclusions. Bad substitution accepts 4 where 6 is required.')

def duplicates():
    # For the indicator of one point in a two-cycle, any number of copies
    # at time zero still has mean 1/2. Its mean on the trivial factor is
    # the constant 1/2, whose square is 1/4.
    F=[Fraction(0),Fraction(1)]
    full=sum(v*v for v in F)/2
    repeated=(sum(F)/2)**2
    need((full,repeated)==(Fraction(1,2),Fraction(1,4)))
    print('Repeated zero offset:',full,'for the indicator and',repeated,'after projection and repetition.')

def rows():
    # Every m-tuple in Z/m has a nonempty zero subsum. Validate the choice of
    # one common index set for four shifts *simultaneously*. Taking 2m rows
    # covers the binomial t(t-1)/2 even for even m.
    n=0
    for m in range(2,4):
        rank=2*m
        for v in product(range(rank),repeat=rank):
            sums={0:0}
            a=0
            found=False
            for t,b in enumerate(v,1):
                a+=b
                if a%rank in sums:
                    w=sum(v[sums[a%rank]:t])
                    need(all(q%m==0 for q in (0,w,-w*w,w*(w-1)//2)),v,w)
                    found=True
                    break
                sums[a%rank]=t
            need(found,v)
            n+=1
    # Every shorter rank can fail for a fixed test. For the linear shift,
    # m-1 rows all equal to 1 have no nonempty sum in mZ.
    for m in range(2,12):
        need(all(t%m for t in subsums([1]*(m-1))))
    print('Uniform row choice on finite cycles:',n,'arrays. Short-rank controls failed as required.')

def shear():
    # Lebesgue area on a torus, B=(-1/8,1/8)^2, given x in that interval.
    # For t=n*x intersect three open intervals in y, allowing integer lifts.
    # The boundary consists of affine functions of t whose intersections
    # are multiples of 1/8. Hence midpoint integration in t is exact here.
    # Endpoints have area zero. Lengths are measured in units of 1/32.
    tests=0
    for n in range(4,257,4):
        single=joint=0
        for t in range(-4*n+1,4*n,2):
            t=t%32
            for k in (0,32):
                low=max(-4,k-t-4)
                high=min(4,k-t+4)
                single+=max(0,high-low)
                for j in (-32,0):
                    joint+=max(0,min(high,j+t+4)-max(low,j+t-4))
        need(Fraction(single,32*16*n)==Fraction(1,64),n,single)
        need(Fraction(joint,32*16*n)==Fraction(1,128),n,joint)
        if n>=8:
            x=Fraction(1,2*n)
            need(x<Fraction(1,8) and n*x==Fraction(1,2),n)
        tests+=1
    print('Torus shear:',tests,'exact integrals. One shift gives 1/64 and opposite shifts together give 1/128.')

def half_turn():
    # Test the exact open radius in HalfTurn.lean. Exhaust all numerator
    # residues for small moduli and tuples of inputs *including repetitions*.
    n=0
    for degree,limit in ((1,20),(2,12),(3,7)):
        r=degree+1
        count=2**r-1
        for den in range(1,limit+1):
            for num in range(den):
                in_arc={i for i in range(den) if abs(2*((num*pow(i,degree,den))%den)-den)*count<den}
                for v in product(range(den),repeat=r):
                    n+=1
                    need(any(x%den not in in_arc for x in subsums(v)),degree,den,num,v)
    # Closed endpoints fail already at degree one: 1/3 and 2/3.
    need(all(abs(Fraction(x,3)-Fraction(1,2))==Fraction(1,6) for x in subsums([1,1])))
    print('Open half-turn bound:',n,'rational trials. A closed endpoint admits the repeated pair (1,1).')

if __name__=='__main__':
    signed()
    folded()
    duplicates()
    rows()
    half_turn()
    shear()
    print('Finite checks completed.')
