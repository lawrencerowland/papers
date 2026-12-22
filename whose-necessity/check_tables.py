"""Direct finite semantics for Whose necessity? Only the Python standard library.

The first calculation of N enumerates essences. It never asks for a matching
profile. A second calculation uses matching alone. The last test compares
them on every partition, existence relation and frame on a 2 by 2 grid.
"""
from itertools import product
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def powerset(S):
    xs = tuple(S)
    for i in range(1 << len(xs)):
        yield frozenset(x for j,x in enumerate(xs) if (i >> j) & 1)

def analyse(rows, active=None, views=None, reference=None):
    # Tables run down the worlds. Points are pairs (world, individual).
    W = range(len(rows))
    D = range(len(rows[0]))
    assert all(len(s)==len(D) for s in rows)
    pts = frozenset(product(W,D))
    actual = pts if active is None else frozenset(active)
    assert actual <= pts
    R = {w:set(W) for w in W} if views is None else views
    q = {p:rows[p[0]][p[1]] for p in pts}
    block = {w:frozenset(a for a in actual if a[0]==w) for w in W}
    visible = {w:frozenset(a for a in actual if a[0] in R[w]) for w in W}
    A = frozenset(frozenset(p for p in pts if q[p] in S) for S in powerset(set(q.values())))
    # Necessary actualist inclusion and the possession clause.
    def includes(w,X,Y):
        return X & visible[w] <= Y
    def essence(p,X):
        return p in X and all(includes(p[0],X,Y) for Y in A if p in Y)
    ess = {p:[X for X in A if essence(p,X)] for p in pts}
    assert all(ess.values())  # no vacuous case in any complete profile stock
    N = frozenset(p for p in pts if
        all(X & block[v] for X in ess[p] for v in R[p[0]]))
    matches = {p:{v:{b for b in block[v] if q[b]==q[p]} for v in R[p[0]]} for p in pts}
    assert N=={p for p in pts if all(matches[p].values())}
    for p in pts:
        i = p[1]
        if all(t[1]==i for m in matches[p].values() for t in m):
            assert (p in N)==all((v,i) in actual and q[v,i]==q[p] for v in R[p[0]])
    assert (N in A)==all((p in N)==(b in N) for p in pts for b in pts if q[p]==q[b])
    if reference is None:
        return len(pts)
    # A single world-independent functional on ALL subsets of points.
    assert reference in actual
    def P(X,w):
        return reference in X
    G = frozenset(p for p in pts if all(p in X for X in A if P(X,p[0])))
    ok = {
        'Ax1':all(not (P(X,w) and P(Y,w)) or P(X&Y,w) for w in W for X in A for Y in A),
        'Ax2a':all(P(X,w)!=P(pts-X,w) for X in A for w in W),
        'Ax2b':all(not P(X,w) or P(X,v) for w in W for v in R[w] for X in A),
        'membership':N in A,
        'vote3':all(P(N,w) for w in W),
        'Ax4':all(not(P(X,w) and includes(w,X,Y)) or P(Y,w) for w in W for X in A for Y in A),
        'B':all(w in R[v] for w in W for v in R[w]),
    }
    assert all(pts-X in A for X in A)
    assert all(X&Y in A for X in A for Y in A)
    assert G in A and all(P(G,w) for w in W)
    assert all(essence(p,G) for p in G)
    assert G=={p for p in pts if q[p]==q[reference]}
    return N,G,actual,len(A),[k for k in ok if not ok[k]]

def named():
    left=('rbg','rbg','brg')
    right=('rbg','rrg','bbg')
    assert left[0]==right[0] and all(a[0]==b[0] for a,b in zip(left,right))
    assert list(map(Counter,zip(*left)))==list(map(Counter,zip(*right)))
    for lab,rows,verdict in [('Relay',left,True),('Loose',right,False)]:
        N,G,T,n,bad=analyse(rows,reference=(0,2))
        assert not bad and ((0,0) in N)==verdict and n==8
        assert G=={(v,2) for v in range(3)}
        assert N==(T if verdict else G)
        print(lab,'| tests',n,'| six pass | N(Ada,here)',verdict,'| only Beacon is G')
    R={k:set(range(3)) if k<3 else set(range(3,6)) for k in range(6)}
    # Use the common gold standard for the disconnected union.
    N,G,T,n,bad=analyse(left+right,views=R,reference=(0,2))
    assert bad==['membership'] and (0,0) in N and (3,0) not in N
    print('Union | only N membership fails | N at the two red bases differs')
    marked=[[(c,(v,i) in N) for i,c in enumerate(r)] for v,r in enumerate(left+right)]
    N2,G2,_,n,bad=analyse(marked,views=R,reference=(0,2))
    assert not bad and N==N2 and G==G2
    print('Union with verdict added | six pass | all old N and G verdicts preserved')
    # A, B and the bystander. Blue is either ordinary or absent.
    rows=('gbr','bgr')
    allowed=[{(v,i) for v,r in enumerate(rows) for i,c in enumerate(r) if c in choice}
             for choice in powerset("rgb")]
    for w in range(2):
        assert {frozenset(i for v,i in X if v==w) for X in allowed}==set(powerset(range(3)))
    assert {(0,0),(1,0)} not in allowed
    print('Exchange | every local subset represented | rigid name of A missing')
    for varying in (False,True):
        act={(v,i) for v,r in enumerate(rows) for i,c in enumerate(r) if not varying or c!='b'}
        N,G,T,n,bad=analyse(rows,act,reference=(0,0))
        assert not bad and n==8 and N==T and (0,0) in N and ((1,0) in T)!=varying
        assert G=={(0,0),(1,1)} and G<=T
        assert all(sum((v,i) in G for i in range(3))==1 for v in range(2))
        assert not any(all((v,i) in G for v in range(2)) for i in range(3))
        # Koons's A6 applied to G. The unqualified and existential boxes fail.
        always={p for p in [(v,i) for v in range(2) for i in range(3)]
                if all((u,p[1]) in G for u in range(2))}
        strong={p for p in [(v,i) for v in range(2) for i in range(3)]
                if all((u,p[1]) in T and (u,p[1]) in G for u in range(2))}
        assert always==strong==set() and always in allowed
        if varying:
            for X in allowed:
                when={(v,i) for v in range(2) for i in range(3)
                      if all((u,i) not in T or (u,i) in X for u in range(2))}
                assert when in allowed and ((0,0) in X)==((0,0) in when)
            print('Conditional reading | all 8 inputs admitted after boxing | positive answers preserved')
        print('Varying' if varying else 'Constant','domain | six pass | G admitted and positive | one actual G per world | no common bearer')
    # Ada, Cai, Ben, Dia, Pilot.
    coarse=('rrbbg','bbrrg')
    fine=[list(zip(r,'ccssc')) for r in coarse]
    a,g,t,n,b=analyse(coarse,reference=(0,4))
    f,h,u,m,d=analyse(fine,reference=(0,4))
    assert not b and not d and n==8 and m==32
    assert g==h=={(0,4),(1,4)} and t==u and a==t and f==g
    assert len(a-f)==8 and not f-a
    print('Stripe | tests',n,'and',m,'| both six pass | only Pilot is G | losses',len(a-f))

def partitions(n, prefix=()):
    if len(prefix)==n:
        yield prefix
    else:
        for i in range(max(prefix,default=-1)+2):
            yield from partitions(n,prefix+(i,))

def sweep():
    relations=list(powerset(product(range(2),repeat=2)))
    models=pairs=0
    for a,b,c,d in partitions(4):
        for R in relations:
            view={u:{v for i,v in R if i==u} for u in range(2)}
            for E in relations:
                pairs+=analyse([(a,b),(c,d)],E,view)
                models+=1
    assert models==15*16*16 and pairs==4*models
    print('2 by 2 | 15 partitions x 16 frames x 16 existence patterns =',models,'models |',pairs,'pair verdicts')
    print('No discrepancies in recurrence, admission or the isolation implication.')

if __name__=='__main__':
    named()
    sweep()
    print('PASS')
