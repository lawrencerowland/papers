"""Separate integer checks for Who chooses the intervals?
Uses Python's bit_count and sends the largest index to its assigned run.
All intervals are closed. No dependency beyond Python 3.10+.
"""
from itertools import combinations, product
from math import comb

def is_marked(n):
    return n.bit_count() % 2 == 1

def place(bound, j, previous_end):
    # Pick very different disjoint intervals, and place the next contribution
    # using only the data available when this run is received.
    stride = 1 << bound.bit_length()
    start = max(previous_end + 1, (j+1) ** 2 * 373 + bound * (j % 3 + 1))
    end = start + 3 * stride + bound
    b = 2 * stride * (1 + start // (2 * stride))
    pad = b + (stride if is_marked(b) else 0)
    assert bound < pad and start <= pad <= end - bound
    assert not is_marked(pad) and pad % stride == 0
    return pad, (start, end)

def trial(m, length, pinned):
    r = 2 ** m
    d = r - 1
    terms, targets = ([d], [None]) if pinned else ([], [])
    previous_end = 0
    for j in range(len(terms),length):
        pad, target = place(r*d+sum(terms), j, previous_end)
        previous_end = target[1]
        assert d + pad > sum(terms)
        terms.append(d + pad)
        targets.append(target)
    seen = set()
    for k in range(1, min(length,r)+1):
        for F in combinations(range(len(terms)),k):
            t = sum(terms[i] for i in F)
            assert is_marked(t) and t not in seen
            seen.add(t)
            run = targets[max(F)]
            if run is not None:
                assert run[0] <= t <= run[1]
    assert len(seen) == sum(comb(length,k) for k in range(1,min(length,r)+1))
    # The first guaranteed obstruction occurs at length r+1 in pinned tests.
    if pinned and length > r:
        assert not is_marked(sum(terms[:r+1]))
    return len(seen)

def peak():
    checks = 0
    for m in range(1,17):
        for k in range(1,2**m+1):
            assert (k*(2**m-1)).bit_count() == m
            checks += 1
    return checks

def small():
    trials = 0
    for m in (1,2,3):
        r = 2**m
        for x in range(r):
            for tail in product((1,2,3,5),repeat=r):
                partial = {0:0}
                total = 0
                for j,b in enumerate(tail,1):
                    total += b
                    rem = total % r
                    if rem in partial:
                        block = sum(tail[partial[rem]:j])
                        assert block % r == 0 and block > 0
                        assert not all(map(is_marked,(x,block,x+block)))
                        break
                    partial[rem] = j
                else:
                    raise AssertionError('no zero block')
                trials += 1
    return trials

if __name__ == '__main__':
    print('Complementary bit counts checked:', peak())
    print('Short obstruction cases:', small())
    for m in (1,3,5):
        for pinned in (False,True):
            print(f'm={m}, r={2**m}, 17 terms, pinned={pinned}, tested sums:',
                  trial(m,17,pinned))
    print('All finite checks passed.')
