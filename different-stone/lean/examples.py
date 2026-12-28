"""Finite illustrations and independent tests for A different stone for each question.
Use python3 -I examples.py. Standard library only. Not the proofs of the bounds.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def check(cond, why):
    if not cond:
        raise RuntimeError(why)


def partitions(n, q):
    """One representative per partition into at most q unlabelled bins."""
    def extend(c, size):
        if len(c) == n:
            yield c
        else:
            for a in range(min(size + 1, q)):
                yield from extend(c+(a,), max(size, a+1))
    yield from extend((), 0)


def sign(p):
    return (-1)**sum(a > b for a, b in combinations(p, 2))


def change(p, i, j):
    return tuple(p[j] if t == i else p[i] if t == j else a
                 for t, a in enumerate(p))


def bins(c, a):
    out = [0]*(max(c)+1)
    for i, j in enumerate(c):
        out[j] += a[i]
    return tuple(out)


def trials(q):
    n = q+1
    p = tuple(range(n))
    A, B = (set(r for r in permutations(p) if sign(r) == t) for t in (1,-1))
    check(A.isdisjoint(B) and len(A) == len(B) == factorial(n)//2, 'parity')
    deleted = [{w[:-1] for w in T} for T in (A,B)]
    flips = {change(p, i, j) for i,j in combinations(p,2)}
    check(p not in flips and len(flips) == q*(q+1)//2, 'omission example')

    def bag(*plus, less=-1):
        return tuple(1 + plus.count(i) - (less == i) for i in p)
    K = p[2:]
    common = {bag(k) for k in K} | {bag(0,1,less=k) for k in K}
    common.update(bag(s,k,less=l) for s in (0,1) for k,l in combinations(K,2))
    G,H = (common | {bag(t)} for t in (0,1))
    check(G-H and H-G and len(G) == len(H) == q*(q-1)+1, 'bag middle')

    mid = {(k,)+p for k in K}
    mid.update((s,)+change(p,i,j) for s in (0,1)
               for i,j in combinations(p,2) if s not in (i,j))
    J,L = (mid | {(t,)+p} for t in (0,1))
    check(J-L and L-J and len(J) == len(L) == q*q, 'word square')

    h = 2*(n//2)
    bench = [set() for _ in range(h)]
    for w in A:
        for j in range(h):
            bench[j].add(tuple(w[(i+j) % h] for i in range(h)))
    check(all(len(T) == len(A) for T in bench) and not set.intersection(*bench),
          'bench and lever')
    count = 0
    for c in partitions(n,q):
        count += 1
        letter = lambda w: tuple(c[i] for i in w)
        total = lambda w: bins(c,w)
        for test in (letter,total):
            check(Counter(map(test,A)) == Counter(map(test,B)), 'parity observation')
            check(test(p) in set(map(test,flips)), 'omission observation')
        for X,Y,read in ((J,L,letter),(G,H,total)):
            check(set(map(read,X)) == set(map(read,Y)), 'middle observation')
        for collection in (deleted,bench):
            first = Counter(map(letter,collection[0]))
            for other in collection[1:]:
                check(first == Counter(map(letter,other)), 'deleted column or bench')
    print(f'{q} marks, {count} partitions modulo names: examples passed')


def exact_rank(rows):
    m = [list(map(Fraction,row)) for row in rows]
    i = 0
    for col in range(len(m[0])):
        j = next((j for j in range(i,len(m)) if m[j][col]), None)
        if j is None:
            continue
        m[i],m[j] = m[j],m[i]
        scale = m[i][col]
        m[i] = [x/scale for x in m[i]]
        for j in range(len(m)):
            if j != i:
                m[j] = [u-m[j][col]*v for u,v in zip(m[j],m[i])]
        i += 1
    return i


def grid():
    # Section 12 has already reduced the putative seven-point case to this grid.
    pts = [(x,y) for x,y in product(range(3),repeat=2) if 0 < x+y < 4]
    rows = [[f(x,y) == c for x,y in pts]
            for f in [lambda x,y:x, lambda x,y:y,lambda x,y:x+y]
            for c in sorted({f(x,y) for x,y in pts})]
    check(exact_rank(rows) == 6, 'grid rank')
    for j,pt in enumerate(pts):
        r = exact_rank([row[:j]+row[j+1:] for row in rows])
        check(r == (5 if pt==(1,1) else 6), 'centre forced to vanish')
    print('Grid of seven candidates: exact rank 6, every kernel vector zero at centre')


def double():
    # Two yes/no totals on the same bag, with no totals for their intersections.
    # Columns of a four-row Hadamard matrix orthogonal to the all-ones vector.
    H = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    def lift(z):
        return tuple(6+sum(a*b for a,b in zip(z,h)) for h in H)
    signed = {lift(tuple(a*b for a,b in zip(p,s))):sign(p)*s[0]*s[1]*s[2]
              for p in permutations([1,2,3]) for s in product((-1,1),repeat=3)}
    check(Counter(signed.values()) == {1:24,-1:24}, 'signed permutation orbit')
    def pair(a,u,v):
        return (sum(a),sum(a[i] for i in u),sum(a[i] for i in v))
    questions = [t for k in range(5) for t in combinations(range(4),k)]
    rays = set()
    for u,v in product(questions, repeat=2):
        sums = Counter()
        for a,s in signed.items():
            sums[pair(a,u,v)] += s
        check(not any(sums.values()), 'failure of paired sums')
        codes = [(int(i in u),int(i in v)) for i in range(4)]
        if len(set(codes)) < 3:
            continue
        if len(set(codes)) == 3:
            i,j = next((i,j) for i,j in combinations(range(4),2) if codes[i]==codes[j])
            r = tuple(int(k==i)-int(k==j) for k in range(4))
        else:
            r = tuple((-1)**(a+b) for a,b in codes)
        check(pair(r,u,v)==(0,0,0), 'invisible direction')
        rays.add(max(r,tuple(-a for a in r)))
    check(len(rays)==9, 'six plus three')
    print('Two totals: all 256 ordered question pairs cancel on 24 + 24 distinct bags, 9 directions')


if __name__ == '__main__':
    for q in range(2,6):
        trials(q)
    grid()
    double()
