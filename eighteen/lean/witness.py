"""Prepare exact witnesses from the two supplied integer tables.

Only Python's standard library is used. The search for a transport is
independent of the upper-set enumeration in uppercausal18.py.
The lower calculation uses all four deterministic choices of output
given the next input. No optimiser or approximate arithmetic is used.
"""
from collections import Counter, deque
from itertools import product
from pathlib import Path
from hashlib import sha256
import runpy

ROOT = Path(__file__).resolve().parent
def load(name, digest):
    p = ROOT / "original" / name
    if sha256(p.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Digest mismatch for {name}")
    return runpy.run_path(str(p))

L = load("causal18.py", "afa9a7e58931a98207c0a0dae223b04c7f66304e52286193498a7b15ef862827")
U = load("uppercausal18.py", "af64a667a55ceddee1b9dfb583f22764b7944f7955c121ea32e407dd4d8de792")

def require(ok, what):
    if not ok:
        raise ValueError(what)

def machine(g):
    return [(0, 2)] + [(a, t) for a in range(1, g) for t in range(3)
                       if t < a and a + 3 <= g + t]

def after(s, hit):
    a, t = s
    if hit:
        return (0, 2) if t == 2 else (a + 1, t + 1)
    return a + 1, 0

def records(depth, cap):
    # Bit i of r says a one occurred i sites ago. Remove the oldest
    # when the cap is exceeded. Breadth-first, zero before one.
    todo = [0]
    index = {0: 0}
    transitions = []
    for r in todo:
        dest = []
        for b in (0, 1):
            v = ((r << 1) | b) % (1 << depth)
            if v.bit_count() > cap:
                v -= 1 << (v.bit_length() - 1)
            if v not in index:
                index[v] = len(todo)
                todo.append(v)
            dest.append(index[v])
        transitions.append(tuple(dest))
    return transitions

def allocate(h, x, sources, targets):
    """Integral augmenting paths. A supplier is an old state and input.
    The receiver may have greater age or fewer trailing hits, or both."""
    S = machine(16)
    start, end = "start", "end"
    cap = {}
    adj = {}
    def edge(a, b, n):
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
        cap[a, b] = n
        cap[b, a] = 0
    for i, n in enumerate(targets):
        edge(i, end, n)
    for (s, z), n in sources.items():
        edge(start, (s, z), n)
        a, t = after(S[s], x != z)
        for i, (b, u) in enumerate(S):
            if a <= b and u <= t:
                edge((s, z), i, n)
    total = 0
    while True:
        prev = {start: None}
        q = deque([start])
        while q and end not in prev:
            a = q.popleft()
            for b in adj[a]:
                if b not in prev and cap[a, b]:
                    q.append(b)
                    prev[b] = a
        if end not in prev:
            break
        v, path = end, []
        while v != start:
            path.append((prev[v], v))
            v = prev[v]
        d = min(cap[e] for e in path)
        for a, b in path:
            cap[a, b] -= d
            cap[b, a] += d
        total += d
    require(total == sum(targets) == sum(sources.values()), ("infeasible", h, x))
    return [(s, x, z, i, cap[i, (s, z)]) for s, z in sorted(sources)
            for i in range(len(S)) if cap.get((i, (s, z)), 0)]

def opening_example(H, R, edges, d):
    """Original input all tails. The high-bias output is complemented.
    Follow all positive paths for the two displayed rows."""
    out = "TT" + "H" * 13 + "TTT"
    hits = [i+1 for i in range(len(out)-2) if out[i:i+3] == "TTT"]
    require(len(out) == 18 and hits == [16], "wrong example")
    options = {(h, s) for h, w in enumerate(d) for s, n in enumerate(R[h]) if w*n > 0}
    for toss in out:
        x = int(toss == "T")
        options = {(H[h][x], target) for h, record in enumerate(edges)
                   for s, bit, z, target, weight in record
                   if (h, s) in options and bit == x and z == 0 and weight > 0}
    require(options, "no positive path for the opening example")
    print("Opening example:", out, "against 18 tails. Only triple starts at 16. Positive path found.")


def upper():
    S = machine(16)
    tx = records(3, 2)
    A, B = U["A"], U["B"]
    R = [[2 * a + b for a, b in zip(row, col)] for row, col in zip(A, B)]
    require(len(R) == len(tx) == 7 and len(S) == 40, "dimensions")
    # Stationary record weights from three independent quarter bits.
    d = [0] * len(tx)
    for w in product((0, 1), repeat=3):
        h = 0
        for x in w:
            h = tx[h][x]
        d[h] += 3 ** w.count(0)
    law = [0] * len(tx)
    edges = []
    for h, (j, k) in enumerate(tx):
        require(len(R[h]) == 40 and min(R[h]) > 0 and sum(R[h]) == 3000000, "R")
        law[j] += 3 * d[h]
        law[k] += d[h]
        a0 = {(s, 0): 6 * r for s, r in enumerate(A[h]) if r}
        a0.update({(s, 1): r for s, r in enumerate(R[h])})
        a1 = {(s, 0): 3 * r for s, r in enumerate(B[h]) if r}
        f = allocate(h, 0, a0, [3 * r for r in R[j]]) + allocate(h, 1, a1, R[k])
        edges.append(f)
        # Check the flows directly against the two conditional laws.
        lhs, rhs = Counter(), Counter()
        for s, x, z, i, n in f:
            a, t = after(S[s], x != z)
            b, u = S[i]
            require(n > 0 and a <= b and u <= t and x*z == 0, "bad move")
            lhs[s, z] += n
            rhs[x, i] += n
        for i in range(40):
            for b in (0, 1):
                require(lhs[i, b] == (3-2*b) * R[h][i], "input")
                require(rhs[b, i] == (3-2*b) * R[tx[h][b]][i], "output")
    require(law == [4 * a for a in d] and sum(d) == 64, "stationarity")
    print("K=18: 14 integral transports,", sum(map(len, edges)),
          "positive edges, record weights", d)
    opening_example(tx, R, edges, d)
    return S, tx, R, edges, d

def lower():
    S = machine(15)
    tx = records(16, 4)
    Q = L["Q"]
    require(len(tx) == len(Q) == 2517 and len(S) == 37, "dimensions")
    next_s = [(S.index(after(s, True)),
               S.index(after(s, False)) if after(s, False) in S else None)
              for s in S]
    old = [[0] * len(S) for _ in tx]
    for _ in range(63):
        new = []
        for (j, k), q in zip(tx, Q):
            a, b = old[j], old[k]
            row = []
            for hit, miss in next_s:
                # Policies for (input 0, input 1) are 11, 10, 00, 01.
                r1 = b[hit] - 3*q
                r0 = a[hit] + q
                best = max(4*r1, 3*r1 + r0)
                if miss is not None:
                    r = a[miss] + q
                    best = max(best, 3*r + r0, 3*r + r1)
                row.append(-(-best//4))
            new.append(row)
        old = new
    # Direct inequality. A common translation leaves the drift unchanged.
    shift = -min(map(min, old))
    V = [[n + shift for n in row] for row in old]
    slack = []
    for h, ((j, k), q) in enumerate(zip(tx, Q)):
        for s, (hit, miss) in enumerate(next_s):
            r = V[k][hit] - 3*q
            f = max(r, V[j][miss] + q) if miss is not None else r
            g = max(r, V[j][hit] + q)
            slack.append(4*V[h][s] - 3*f - g)
    require(min(slack) >= 64, "no negative drift")
    print("K=17:", len(slack), "inequalities, least slack", min(slack),
          "in quarter units, largest shifted potential", max(map(max, V)))
    # The row printed in the manuscript. The next step must be a hit.
    i = S.index((12, 0))
    hit, miss = next_s[i]
    j, k = tx[0]
    q = Q[0]
    c0, c1 = V[j][hit], V[k][hit]
    m0, m1 = c1 - 3*q, max(c0 + q, c1 - 3*q)
    row = (q, V[0][i], c0, c1, m0, m1, 4*V[0][i] - 3*m0 - m1)
    require(miss is None and row == (188747, 409294, 2042182, 368298, -197943, 2230929, 76),
            "worked inequality")
    print("Worked row: empty record, clock (12,0), margin", row[-1])
    return S, tx, Q, V

if __name__ == "__main__":
    upper()
    lower()
