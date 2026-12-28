"""Independent finite checks of the interval construction. No Lean imports."""
from itertools import product


def fits(P, S, s):
    return all(bit == '0' or S[s+i] == '1' for i, bit in enumerate(P))


def fill(S, words, l, r):
    for Q in reversed(words):
        for s in range(l, r-len(Q)+1):
            if fits(Q, S, s):
                return fill(S, words, l, s) + Q + fill(S, words, s+len(Q), r)
    return '0' * (r-l)


def test(S, reverse=False):
    # In each subproblem check every possible offset for W1=101.
    # The bound 3 is only used when the proposed placement exists.
    words = ['1','101']
    P = words[-1]
    x = fill(S, words[::-1] if reverse else words, 0, len(S))
    assert len(x) == len(S) and fits(x, S, 0)
    if reverse:
        return x
    tests = 0
    for u in range(3, len(S)-5):
        if fits(P, S, u):
            for a in range(u-3+1):
                for b in range(max(a+12, u+6), len(S)+1):
                    assert P in x[a:b], (S, x, a, b)
                    tests += 1
    return tests


def step(S, words, s):
    Q = words[-1]
    assert len(Q) <= s and s+len(Q) <= len(S) and fits(Q, S, s)
    W = Q + fill(S, words, len(Q), s) + Q
    assert fits(W, S, 0)
    words.append(W)


def periodic(period, n):
    S = (period * (n // len(period) + 1))[:n]
    words = ['1']
    checks = 0
    while len(words[-1]) * 2 + 3 * len(period) <= n:
        sz = len(words[-1])
        s = ((sz + len(period) - 1) // len(period) + 2) * len(period)
        step(S, words, s)
        W = words[-1]
        for P in words:
            assert W.startswith(P) and W.endswith(P)
            # Every multiple of the period is a fitting start.
            h = len(period) + 3 * len(P)
            for a in range(len(W)-h+1):
                assert P in W[a:a+h]
                checks += 1
    return checks


def main():
    checks = 0
    for t in product("01", repeat=14):
        checks += test(''.join(t))
    print(2**14, 'support masks,', checks, 'buffered placements and windows checked')
    checks = 0
    for t in product("01", repeat=6):
        checks += periodic('1'+''.join(t), 2048)
    print(2**6, 'periodic supports,', checks, 'long windows in nested words checked')
    # The rich support contains all positions except 1. The first
    # word after 1 is 101, with delay bound 3. Choose s=20.
    S = "10" + "1" * 21
    Q = "101"
    shortest = Q + test(S[3:20], reverse=True) + Q
    longest = Q + fill(S, ['1',Q], 3, 20) + Q
    assert fits(shortest, S, 0) and fits(longest, S, 0)
    assert Q not in shortest[3:15] and Q in longest[3:15]
    print("shortest-first fails on [3,15) with the same endpoints")
    print("  shortest", shortest)
    print("  longest ", longest)


if __name__ == "__main__":
    main()
