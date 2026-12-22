"""Cross-check against every assembly of the two witness families.

Run with Python 3.9+ in the proofs directory. This finite optimisation
does not prove an upper bound for arbitrary formulas. truth_sets.py checks
a complete grammar on small records. depth_check.py is the earlier program.
"""
import sys
sys.dont_write_bytecode = True
from itertools import product
from pathlib import Path
import subprocess
from truth_sets import formula, ok, check


def plans(a,b,g):
    # a+1 demanded types. b pairs. The member starts at type 0.
    calls=a+g
    for p in range(calls+1):
        # p of the requests use ordinary existential signs, repeats first.
        h=b+calls-p
        if g:
            k=1+(b>0)
        else:
            k=max(1,1+(p<a),1+(b>1),1+(p<a)+(p+1<b))
        yield p,h,k
    if not g:
        # Prohibit all remaining singletons in one existential call.
        for direct in range(max(0,b-2)):
            yield direct+1, b+a-direct, 2


def run():
    comparisons=starts=separations=0
    for m in range(6):
        n=2**m
        # Exact costs first. Propagate slack on all three axes.
        cap=2*n+2
        best=[[[2]*4 for _ in range(cap+1)] for _ in range(cap+1)]
        for a in range(n):
            for b in range(a+2):
                for g in (0,1):
                    options=list(plans(a,b,g))
                    for e,h,k in options:
                        best[e][h][k]=max(best[e][h][k],a+b+2)
                    if not a or n>8:
                        continue
                    for e,h,k in product(range(n+2),range(2*n+2),range(5)):
                        found=any(q<=e and r<=h and w<=k for q,r,w in options)
                        check(found==ok(a,b,e,h,k,g),('recipe',m,a,b,g,e,h,k))
                        starts+=1
        largest=0
        for e,h in product(range(cap+1),repeat=2):
            for k in range(4):
                if e:
                    best[e][h][k]=max(best[e][h][k],best[e-1][h][k])
                if h:
                    best[e][h][k]=max(best[e][h][k],best[e][h-1][k])
                if k:
                    best[e][h][k]=max(best[e][h][k],best[e][h][k-1])
                check(best[e][h][k]==formula(n,e,h,k),('minimum',m,e,h,k))
                comparisons+=1
            r=best[e][h]
            changes=(h>=1 or n>1 and e>=1, n>1 and h>=2, n<h and e+h<2*n)
            check(tuple(y>x for x,y in zip(r,r[1:]))==changes,('steps',m,e,h,r))
            check(r[3]-r[2]<=1 and r[2]-r[1]<=n,('jump',m,e,h,r))
            largest=max(largest,r[2]-r[1])
            separations+=1
        check(largest==(n if m else 0),('maximum',m,largest))
        print('m',m,'up to',cap,'of each sign. Greatest second jump',largest,flush=True)
    print('PASS.',comparisons,'witness optima,',starts,'rewrite budgets,',separations,
          'checks of all three strict changes.',flush=True)


if __name__=='__main__':
    home=Path(__file__).resolve().parent
    for file in ['depth_check.py','truth_sets.py']:
        subprocess.run([sys.executable,'-B',str(home/file)],check=True)
    run()
