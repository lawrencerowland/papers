"""Enumerate truth sets from the grammar on the smallest rooms.

Python 3.9+. Standard library only. No sample of generated formula lengths.
Fix the bearer's mark, then work over *all* rooms with zero, one or two
copies of each nonbearer type. An integer bitset gives the extension at
all pointed rooms at once. Multiplicities are kept when testing uniqueness.
Quotienting at two uses the earlier table theorem for larger finite rooms.

Each fixed bearer valuation gives a separate necessary test for a proposed
equivalence. Passing separate tests need not supply one formula valid in
both. The Lean witnesses and a separate construction test handle that.
"""
from itertools import product


def check(value, why):
    if not value:
        raise AssertionError(why)


def formula(n, e, h, k):
    unlimited = min(e+h+2, n+h+1, 2*n+1)
    if k == 0:
        return 2
    if k == 1:
        if h == 0:
            return min(e+2, n+1)
        return max(3+min(e, n-1), 1+min(e+h, n))
    if k == 2 and h > n:
        return min(e+h+1, 2*n+1)
    return unlimited


def ok(a, b, e, h, k, at_bearer):
    if b > h or a+b+int(at_bearer) > e+h:
        return False
    if at_bearer:
        return k >= (2 if b else 1)
    if k == 0:
        return False
    if k == 1:
        return b <= 1 and a <= e
    if k == 2:
        return b <= e+1 or (e >= 1 and e+h > a+b)
    return True


def enumerate_sets(m, bearer_mark, budget=4):
    n = 2**m
    rooms, flat_atoms, sizes, points = [], {}, [], []
    for counts in product(range(3), repeat=n):
        # Rows of points are distinct across rooms, even when the badges coincide.
        members, mask = [], 0
        for typ, number in enumerate((1,)+counts, -1):
            if number == 0:
                continue
            bit = 1 << len(sizes)
            sizes.append(1+sum(counts))
            points.append((counts, typ))
            flat_atoms[typ] = flat_atoms.get(typ, 0) | bit
            members.extend([bit]*number)
            mask |= bit
        rooms.append((mask, members))
    top = (1 << len(sizes))-1
    # With a fixed bearer mark every subset of the n+1 local types is Boolean.
    # At arbitrary depth P alone still tests only the bearer, and ◇ is identity.
    flat = {sum(b for b,j in zip(flat_atoms.values(), w) if j)
            for w in product((0,1),repeat=n+1)}
    check(len(flat) == 2**(n+1), 'flat')
    cache = {}

    def operations(x):
        if x not in cache:
            P = E = H = 0
            for mask, members in rooms:
                if members[0] & x:
                    P |= mask
                if mask & x:
                    E |= mask
                    holders = [bit for bit in members if x & bit]
                    if len(holders)==1:
                        H |= holders[0]
            cache[x] = P,E,H
        return cache[x]

    # Free Boolean closure against every zero-cost formula. Every remaining
    # conjunction splits e+h into two positive costs already treated.
    def close(seeds):
        seen, queue = set(seeds), list(seeds)
        while queue:
            x = queue.pop()
            for y in (top^x, *(x&z for z in flat)):
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return seen

    # The price test is posed only for at least two demanded types.
    targets = {}
    for a in range(1,n):
        for b in range(a+2):
            for bearer in (False, True):
                targets[a,b,bearer] = sum(
                    1 << j for j,(counts,t) in enumerate(points)
                    if t == (-1 if bearer else 0) and
                    all(counts[i] >= 1+(i<b) for i in range(a+1)))
    small = [sum(1<<j for j,s in enumerate(sizes) if s<=b) for b in range(2*n+2)]
    stages = {}
    tests = hits = visited = 0
    for k in range(4):
        totals = []
        for total in range(budget+1):
            for e in range(total+1):
                h = total-e
                if not k or not total:
                    values = flat
                else:
                    seeds = set(stages[k-1,e,h])
                    seeds.update(operations(x)[0] for x in stages[k-1,e,h])
                    if e:
                        seeds.update(stages[k,e-1,h])
                        seeds.update(operations(x)[1] for x in stages[k-1,e-1,h])
                    if h:
                        seeds.update(stages[k,e,h-1])
                        seeds.update(operations(x)[2] for x in stages[k-1,e,h-1])
                    for i,j in product(range(e+1),range(h+1)):
                        if 0 < i+j < total and (i,j) <= (e-i,h-j):
                            other = stages[k,e-i,h-j]
                            seeds.update(x&y for x in stages[k,i,j] for y in other)
                    values = close(seeds)
                stages[k,e,h] = values
                # Smallest radius covering the minimum size of each nonempty extension.
                worst = next(b for b,mask in enumerate(small)
                             if all(not x or x&mask for x in values))
                check(worst == formula(n,e,h,k), ('wrong minimum',m,bearer_mark,k,e,h,worst))
                if m==1 and k in (2,3) and (e,h)==(0,3):
                    check(len(values)=={2:3136,3:5020}[k], 'prior enumeration')
                for (a,b,at),target in targets.items():
                    possible = target in values
                    check(possible==ok(a,b,e,h,k,at), ('synonyms',m,bearer_mark,k,e,h,a,b,at))
                    hits += 1
                tests += 1
                visited += len(values)
                totals.append((e,h,len(values),worst))
        print('marks',m,'bearer mark',bearer_mark,'depth',k,'budgets',len(totals),
              'largest set',max(t[2] for t in totals),'max minimum',max(t[3] for t in totals),flush=True)
    return tests, hits, visited


def run():
    counts = [enumerate_sets(m,g) for m in (0,1) for g in range(2**m)]
    print('PASS. Bound comparisons, target checks, total truth sets across budgets:',
          *map(sum,zip(*counts)))


if __name__ == '__main__':
    run()
