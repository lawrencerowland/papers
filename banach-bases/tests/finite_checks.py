"""Small, deterministic challenges to the constructions in the paper.
Only Python integers and exact fractions are used. These tests can catch
errors in the argument or an implementation. They cannot prove a ZF theorem.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def differences(x, y):
    return {i for i, (a, b) in enumerate(zip(x, y, strict=True)) if a != b}


def distance(x, y):
    return len(differences(x, y))


def slot_repair():
    # Two pairs (0,1) and (2,3). In basis e0,e0+e2,e1,e3
    # the first two expansion coefficients are x0-x2, x2.
    # First use assigns the first basis vector to 0, the second to 1.
    def defect(x):
        return (x[0]-x[2], x[2])

    def clean(x):
        while any(defect(x)):
            i = max(i for i, t in enumerate(defect(x)) if t)
            y = list(x)
            y[2*i] -= defect(x)[i]
            x = tuple(y)
            assert not any(defect(x)[i:])
        return x

    assert defect((0, 0, 1, 0)) == (-1, 1)
    for x in product(range(-2, 3), repeat=4):
        assert clean(x) == (0, x[1], 0, x[3])
    # Classifying tuples by ordinal rank of their first occurrence.
    views = [(3, 2), (0, 3), (3, 2), (2, 3), (0, 3)]
    ranks = list(dict.fromkeys(views))
    tags = [ranks.index(v) for v in views]
    assert tags == [0, 1, 0, 2, 1]
    assert next((i, j) for i, j in combinations(range(5), 2)
                if tags[i] == tags[j]) == (0, 2)
    print("Slots: 625 inputs, nonzero earlier correction, duplicate view ranks.")


def files(rows):
    """Keep the whole row (and its name) exactly at its first nonzero."""
    result = [set() for t in rows[0]]
    for b, row in enumerate(rows):
        if any(row):
            i = next(i for i, value in enumerate(row) if value)
            result[i].add((b, row))
    return tuple(map(frozenset, result))


def charge(p, q, include_selected=True):
    return {b for i in differences(p, q)
            for b, _ in (p[i] | q[i] if include_selected else p[i])}


def row_transfer():
    n, letters = 4, 3
    # The four addresses are all subsets of a two-point set.
    # Test each bit for 0, 1 or unrestricted, then repeat all columns.
    masks = tuple(tuple(x for x in range(n)
                        if all(b < 0 or (x >> i) & 1 == b for i, b in enumerate(test)))
                  for test in product((-1, 0, 1), repeat=2))*3

    def matrix(f):
        columns = []
        for t in masks:
            v = [int(x in t and f[x] == a)
                 for x in range(n) for a in range(letters)]
            # Elementary invertible row operations mix signs and addresses.
            for i in range(1, len(v)):
                v[i] -= v[i-1]
            v[0] += v[-1]
            columns.append(v)
        return tuple(zip(*columns))

    words = list(product(range(letters), repeat=n))
    rows = list(map(matrix, words))
    books = list(map(files, rows))
    # Arbitrary common outputs are legal on this finite address set. Include
    # an inconsistent one with a duplicate name and a spurious zero row.
    bad = list(books[-1])
    bad[1] |= {(0, (0,)*len(masks)), (0, (3,)*len(masks))}
    charges = [[charge(p, q) for p in books] for q in
               (books[0], books[17], tuple(bad))]
    moves = cancellations = count = 0
    for i, j in combinations(range(len(words)), 2):
        edits = differences(words[i], words[j])
        changed = differences(rows[i], rows[j])
        assert len(edits) <= len(changed)
        assert distance(books[i], books[j]) <= 2*len(changed)
        for costs in charges:
            assert changed <= costs[i] | costs[j]
            assert len(edits) <= len(costs[i]) + len(costs[j])
        for x in edits:
            assert any(edits.intersection(t) == {x} for t in masks)
        # Full column differences depend only on the subset that passed.
        seen = {}
        for l, t in enumerate(masks):
            diff = tuple(x[l]-y[l] for x, y in zip(rows[i], rows[j]))
            assert seen.setdefault(frozenset(edits.intersection(t)), diff) == diff
        cancellations += any(seen[frozenset(edits)][b] == 0 for b in changed)
        for b in changed:
            hits = [next((l for l, t in enumerate(rows[k][b]) if t), None)
                    for k in (i, j)]
            moves += None not in hits and hits[0] != hits[1]
        count += 1
    assert moves and cancellations

    # Example in section 4. Genuine masked indicators, with the empty
    # test (all pass) first. Two edits and cancellation in the last row.
    def two_points(word):
        out = []
        for t in ((0, 1), (0,), (1,)):
            a, b, c, d = (int(x in t and word[x] == letter)
                          for x in (0, 1) for letter in (0, 1))
            column = (a, c, b, c + d - a - b)
            u, v, w, z = column
            assert (u, w, v, z + u + w - v) == (a, b, c, d)
            out.append(column)
        return tuple(zip(*out))

    f0, g0 = (0, 0), (1, 1)
    p, q = two_points(f0), two_points(g0)
    assert p[-1] == q[-1] == (0, -1, 1)
    f, g = files(p), files(q)
    assert differences(f, g) == {0}
    assert len(charge(f, f, False)) + len(charge(g, f, False)) == 1 < distance(f0, g0)
    assert charge(g, f) == differences(p, q) == {0, 1, 2}
    print("Both sides: one input name for two edits, three names with output.")
    a = files(((0, 3, 2, 0),))
    b = files(((0, 0, 2, 1),))
    assert differences(a, b) == {1, 2}
    print(f"Rows: {count} word pairs, {moves} file moves, "
          f"{cancellations} pairs with cancellation, three common outputs.")


def centres():
    total = 0
    for n, alphabet in ((3, 2), (2, 3)):
        words = list(product(range(alphabet), repeat=n))
        for bits in range(1, 1 << len(words)):
            sample = tuple(x for i, x in enumerate(words) if bits >> i & 1)
            radius = {u: max(distance(x, u) for x in sample) for u in words}
            p = min(radius.values())
            best = [u for u in words if radius[u] == p]
            consensus = tuple(next(iter(vals)) if len(vals) == 1 else 0
                              for vals in map(set, zip(*best)))

            @lru_cache(None)
            def cover(u, k):
                if k == 0:
                    return set()
                x = next(x for x in sample if distance(x, u) >= p)
                support = differences(u, x)
                bound = support.copy()
                for j in support:
                    v = (*u[:j], x[j], *u[j+1:])
                    bound.update(cover(v, k-1))
                return bound

            for u in words:
                for k in range(n+1):
                    for w in best:
                        if distance(w, u) <= k:
                            assert differences(w, u) <= cover(u, k)
            for u in sample:
                assert differences(consensus, u) <= cover(u, p)
            total += 1
    print(f"Centres: {total} nonempty samples, every comparison word and radius.")


def balanced():
    # Blocks {0,1}, {2,3}. The basis vectors are (a,-a,c,-c)
    # and (b,-b,d,-d). Restricting to active terms need only preserve
    # the difference on the block in question.
    examples = spills = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        det = a*d-b*c
        if not det:
            continue

        def synthesise(pair):
            u, v = pair
            x, y = a*u+b*v, c*u+d*v
            return x, -x, y, -y

        for index, row in enumerate(((a, b), (c, d))):
            coeffs = ((d, -c), (-b, a))[index]
            full = tuple(Fraction(j, det) for j in coeffs)
            assert synthesise(full) == ((1, -1, 0, 0), (0, 0, 1, -1))[index]
            local = tuple(t if active else 0 for t, active in zip(full, row))
            spills += synthesise(full) != synthesise(local)
            for selected in ((0, 0), (7, -2), (Fraction(1, 3), Fraction(-4, 5))):
                markers = []
                for k, reading in enumerate((local, (0, 0))):
                    v = synthesise(sub(reading, selected))
                    assert v[0]+v[1] == v[2]+v[3] == 0
                    markers.append(tuple(int(k == j)-v[2*index+j] for j in (0, 1)))
                assert markers[0] == markers[1]
                assert sum(markers[0]) == 1
                examples += 1
    assert spills
    print(f"Blocks: {examples} marker pairs, {spills} basis/block cases "
          "with a genuine difference off the block.")


def coding_and_costs():
    # Associating the full domain distinguishes an absent final row
    # from an extra row with no set bits.
    def rows(s):
        return {(i, b) for i, entry in enumerate(s) for b in entry}
    a = ({1},)
    b = ({1}, set())
    assert rows(a) == rows(b) and len(a) != len(b)
    for k in (8, 100, 10000):
        caps = range(1, k+2)
        x = tuple(j % 2 for j in caps)
        y = x[:-2] + (x[-1], x[-2])
        assert max(x) == max(y) == 1
        assert max(abs(j*(t-u)) for j, t, u in zip(caps, x, y)) == k+1
    # High-arity cancellation. Each of three binary columns of
    # numbers is harmless singly, the sum cancels the whole common tail.
    for n in (11, 31, 101):
        a = [int(j % 2 == 0) for j in range(1, n+1)]
        b = [1-j for j in a]
        c = [1]*(n-1)+[0]
        assert [i+j-k for i, j, k in zip(a,b,c)] == [0]*(n-1)+[1]
        assert n > max(a)+max(b)+max(c)
    print("Codes and costs: empty final row, three late swaps, three cancellations.")


def low_allowances():
    # Every pair on a finite slice is close. Enumerate all possible
    # low-cost sets at caps 2 and 3, then test sharpness of the boxes.
    from math import prod, factorial
    caps = (2, 3)
    grid = tuple(product(*(range(n + 1) for n in caps)))
    best = [0]*4
    for bits in range(1, 1 << len(grid)):
        subset = [x for i, x in enumerate(grid) if bits >> i & 1]
        diameter = max(max(col) - min(col) for col in zip(*subset))
        for k in range(len(best)):
            if diameter <= 2*k:
                best[k] = max(best[k], len(subset))
    for k, found in enumerate(best):
        bound = prod(min(n + 1, 2*k + 1) for n in caps)
        cost = {x: k if max(x) <= 2*k else max(*caps, k) + 1 for x in grid}
        assert sum(v <= k for v in cost.values()) == found == bound
        for x, y in combinations(grid, 2):
            assert max(map(abs, sub(x, y))) <= cost[x] + cost[y]
    assert prod(min(n+1, 3) for n in range(1, 10)) == 13122
    assert prod(n+1 for n in range(1, 10)) == factorial(10) == 3628800
    print("Allowances: 4,095 nonempty subsets of the 3 by 4 grid, "
          "sharp bounds at four budgets, full nine-entry bound 13,122.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    slot_repair()
    row_transfer()
    centres()
    balanced()
    coding_and_costs()
    low_allowances()
