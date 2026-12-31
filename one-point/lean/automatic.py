"""Finite calculation in One point would do, part L. Python illustration, not a proof.
Read JSON from stdin or use --example. See README.md for input and output conventions.
"""
import argparse
import json
import sys


def mul(f, g):
    """Compose transformations, applying g first."""
    return tuple(f[v] for v in g)


def parse(m):
    o, a = m["outputs"], m["start"]
    if not isinstance(o, list) or not o or not all(type(i) is int and i in (0, 1) for i in o):
        raise ValueError("outputs must be a nonempty list of zeros and ones")
    n = len(o)
    if type(a) is not int or not 0 <= a < n:
        raise ValueError("invalid start state")
    rows = m["digits"]
    if not isinstance(rows, list) or len(rows) < 2 or any(
        not isinstance(r, list) or len(r) != n or
        any(type(q) is not int or not 0 <= q < n for q in r) for r in rows
    ):
        raise ValueError("need at least two digits, each with one destination per state")
    if rows[0][a] != a:
        raise ValueError("zero must fix the start")
    return a, tuple(o), tuple(map(tuple, rows))


def columns(digits):
    # Form all actions for exactly h digits, remembering which can come
    # from a nonzero word, even if that word acts just like all zeros.
    zero, positive, h = digits[0], set(digits[1:]), 1
    while mul(zero, zero) != zero:
        positive = ({mul(d, r) for r in positive for d in digits} |
                    {mul(d, zero) for d in digits[1:]})
        zero = mul(digits[0], zero)
        h += 1
    visited = {mul(d, zero) for d in positive}
    todo = list(visited)
    letters = positive | {zero}
    while todo:
        r = todo.pop()
        for d in letters:
            t = mul(d, r)
            if t not in visited:
                visited.add(t)
                todo.append(t)
    return h, zero, tuple(sorted(visited))


def read(q, o, digits, h, n):
    # Pad on the left to a multiple of h. A representative need only
    # be fixed by h zeros, even though the original start is fixed by one.
    word = []
    while n:
        n, i = divmod(n, len(digits))
        word.append(i)
    for _ in range(-len(word) % h):
        q = digits[0][q]
    for i in reversed(word):
        q = digits[i][q]
    return o[q]


def analyse(machine, prefix=0):
    a, o, digits = parse(machine)
    h, zero, D = columns(digits)
    S = {mul(zero, r) for r in D}
    cells = [f for f in S if mul(f, f) == f]
    rep, by_state = {}, {}
    for q in sorted({f[a] for f in cells}):
        signature = (o[q],) + tuple(o[r[q]] for r in D)
        by_state[q] = rep.setdefault(signature, q)
    rows = {frozenset(by_state[f[a]] for f in cells if mul(g, f) == f) for g in cells}
    plans = sorted((sorted(r) for r in rows if not any(s < r for s in rows)),
                   key=lambda v: (len(v), v))
    lit = [r for r in plans if all(o[q] for q in r)]
    strong = all(any(o[f[a]] and mul(f, g) == f for f in cells) for g in cells)
    result = dict(group=h, columns=len(S), cells=len(cells), minimal_plans=plans,
                  lit_plans=lit, price=len(lit[0]) if lit else None,
                  strong=strong, right=bool(lit), dates=bool(lit))
    if prefix:
        result["prefixes"] = {
            str(q): "".join(str(read(q, o, digits, h, n)) for n in range(prefix))
            for q in sorted(set().union(*plans))
        }
    return result


def matrix(P, k, outputs):
    """P[i][j] stores the entry in row i and column j of part L5."""
    n = k * len(P)
    digits = [list(range(n))]
    for i in range(len(P)):
        for a in range(k):
            for j in range(len(P[0])):
                digits.append([k*i + (a + q % k - P[q // k][j]) % k for q in range(n)])
    return dict(start=0, outputs=outputs, digits=digits)


def example(name, k):
    if name == "five":
        return dict(start=0, outputs=[0, 0, 1, 0, 1],
                    digits=[[0, 3, 4, 1, 2], [1, 2, 1, 1, 2]])
    if name == "six":
        return dict(start=0, outputs=[0, 0, 0, 1, 0, 1],
                    digits=[[0, 1, 4, 5, 2, 3], [3, 2, 0, 1, 2, 3]])
    if name == "gap":
        return matrix([[0, 0], [1, 0], [0, 1]], 2, [0, 1] * 3)
    if name == "price":
        return matrix([[0] * k, list(range(k))], k, [0] + [1] * (2*k-1))
    return dict(start=0, outputs=[0, 1, 0], digits=[[0, 2, 1], [1, 1, 1]])


def check(value, message):
    if not value:
        raise AssertionError(message)


def self_test():
    for mask in range(16):
        M = [[(mask >> (2*i+j)) & 1 for j in range(2)] for i in range(2)]
        r = analyse(matrix([[0, 0]] + M, 2, [0, 1]*3))
        check(r["strong"] == all(map(any, zip(*M))), ("columns", mask))
        check(r["dates"] == any(map(all, M)), ("rows", mask))
    for name, n, cells, rows in [
        ("five", 4, 4, [[1, 2], [3, 4]]),
        ("six", 26, 11, [[0], [2, 3], [4, 5]]),
    ]:
        r = analyse(example(name, 0))
        check((r["group"], r["columns"], r["cells"]) == (2, n, cells), name)
        check(r["minimal_plans"] == rows and not r["lit_plans"], name)
        check(r["strong"] and not r["right"] and not r["dates"], name)
    for k in range(1, 9):
        r = analyse(example("price", k))
        check(r["lit_plans"] == [list(range(k, 2*k))], ("price", k))
    r = analyse(example("group", 0), 16)
    check(r["group"] == 2, "group length")
    # For n > 0 the last 1 resets to state 1, then each trailing zero flips.
    tail = "".join(str((n & -n).bit_length() % 2) for n in range(1, 16))
    check(r["prefixes"] == {"1": "1" + tail, "2": "0" + tail},
          ("grouped prefixes", r))
    check(analyse(dict(start=0, outputs=[0, 1], digits=[[0, 0], [0, 0]]))
          ["minimal_plans"] == [[0]], "a nonzero word may act as zero")
    print("Passed both binary gaps, 16 Boolean tables, 8 prices, grouping and duplicate digits.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    menu = parser.add_mutually_exclusive_group()
    menu.add_argument("--example", choices=["five", "six", "gap", "price", "group"])
    menu.add_argument("--self-test", action="store_true")
    parser.add_argument("--k", type=int, default=3, help="price in the price example")
    parser.add_argument("--prefix", type=int, default=0, help="digits to print for each tape")
    parser.add_argument("--machine", action="store_true", help="print input instead of answer")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.k < 1 or args.prefix < 0:
        parser.error("choose positive k and a nonnegative prefix length")
    try:
        m = example(args.example, args.k) if args.example else json.load(sys.stdin)
        parse(m)
        result = m if args.machine else analyse(m, args.prefix)
    except (KeyError, TypeError, ValueError) as e:
        parser.error(str(e))
    json.dump(result, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
