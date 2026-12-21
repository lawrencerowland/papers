"""A finite certificate for anonymous cuts. Sections 7-8 of the draft.

Vectors at a cut are paired internally and unlabelled across cuts. The norm
is the sup norm. The indicated coordinate dominates c times positive mass,
and the norm of the linear reading is at most L. Use Fraction or other
exact arithmetic for proofs. Floats require outside error enclosures.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from functools import lru_cache

@dataclass(frozen=True)
class Result:
    status: str
    parents: tuple  # one frozenset of candidate parents per nonfinal event
    brackets: tuple  # (lower included, upper excluded) in height units

    def __str__(self):
        return self.status + ' ' + str([sorted(x) for x in self.parents])

def has_matching(left, right, pairs):
    """Existence of a perfect bipartite matching by augmenting paths."""
    if len(left) != len(right):
        return False
    owner = {}
    def augment(i, seen):
        for j in right:
            if (i, j) not in pairs or j in seen:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j], seen):
                owner[j] = i
                return True
        return False
    return all(augment(i, set()) for i in left)

def viable_edges(left, right, pairs):
    """Return None for an infeasible graph. Otherwise all allowed edges."""
    if not has_matching(left, right, pairs):
        return None
    return {(i,j) for i in left for j in right if (i,j) in pairs
            and has_matching(left-{i}, right-{j}, pairs)}

@lru_cache(maxsize=1024)
def compatible_step(U, W, budget):
    """All possible pairs and marks, retaining only completable matches."""
    left, right = set(range(len(U))), set(range(len(W)))
    possible = {(i,j) for i in left for j in right if
                all(abs(a-b) <= budget for a,b in zip(U[i],W[j]))}
    if len(U)==len(W):
        edges = viable_edges(left,right,possible)
        if edges is None:
            return None
        return frozenset(edges), frozenset(), frozenset()
    assert len(U)==len(W)+1
    arcs, dying, born = set(), set(), set()
    for i,k in combinations(left,2):
        for j in right:
            if any(abs(a+b-d)>budget for a,b,d in zip(U[i],U[k],W[j])):
                continue
            keep = viable_edges(left-{i,k},right-{j},possible)
            if keep is not None:
                arcs.update(keep)
                born.add(j)
                dying.update((i,k))
    return tuple(map(frozenset, (arcs, dying, born))) if born else None

def certify(samples, eps=0, L=1, c=1, coordinate=0):
    """samples = [(height, [vector, vector, ...]), ...] from 1 down to 0.

    Returns a sufficient certificate, an inconclusive result, or a detected
    inconsistency. Detection of all possible inconsistencies is not claimed.
    """
    samples=list(samples)
    if len(samples)<2 or samples[0][0]!=1 or samples[-1][0]!=0:
        raise ValueError("Include the top and bottom cuts")
    if eps<0 or c<=0 or L<c:
        raise ValueError("Invalid constants")
    n=len(samples[0][1])
    if n<2 or len(samples[-1][1])!=1 or any(not row for t,row in samples):
        raise ValueError("Invalid endpoint or empty record")
    dims={len(v) for t,row in samples for v in row}
    if len(dims)!=1 or coordinate<0 or coordinate>=next(iter(dims)):
        raise ValueError("Invalid vector coordinates")
    factor=Fraction(L)/Fraction(c)
    events=[]
    # For each position propagate just the set of born event numbers
    # that can reach that position. Leaves start with the empty set.
    reach=[set() for _ in range(n)]
    parents=[set() for _ in range(n-1)]
    for (top,U),(bot,W) in zip(samples,samples[1:]):
        if top<=bot:
            raise ValueError("Heights must strictly decrease")
        if len(U)<len(W):
            return Result('inconsistent',(),())
        if len(U)>len(W)+1:
            return Result('refine',(),())
        total=lambda row: sum(v[coordinate] for v in row)
        upper=total(W)-total(U)+2*n*eps
        if upper<0:
            return Result('inconsistent',(),())
        outcome=compatible_step(tuple(map(tuple,U)),tuple(map(tuple,W)),
                                factor*upper+3*eps)
        if outcome is None:
            return Result('inconsistent',(),())
        arcs,dying,born=outcome
        next_reach=[set() for _ in W]
        for i,j in arcs:
            next_reach[j].update(reach[i])
        if born:
            events.append((bot,top))
            event=len(events)
            for i in dying:
                for origin in reach[i]:
                    parents[origin-1].add(event)
            for j in born:
                next_reach[j].add(event)
        reach=next_reach
    assert len(events)==n-1 and not parents[-1]
    out=tuple(frozenset(row) for row in parents[:-1])
    if any(not row for row in out):
        return Result('inconsistent',out,tuple(events))
    status='certified' if all(len(row)==1 for row in out) else 'inconclusive'
    return Result(status,out,tuple(events))
