"""Independent exhaustive check of the first gap, in the people language.

One mark, no actual existential, at most three Ess. Count occurrences
in the expression TREE. This script evaluates finite rooms of named people,
closes under each constructor, and forgets syntactically different phrases
only if they have the same extension at every point of every room.
Python 3.9+. No dependencies or file operations.
"""
from itertools import product

# The bearer always has mark 0 in the main check. Flipping the sole mark
# throughout the syntax exchanges the two cases at no additional cost.
# Checking both separately is cheap. Among nonbearers use all multiplicities
# zero, one and two. These rooms include every size below five and the only
# type of five-person room that cannot already be reduced to size four.
# Larger counts, and other five-person rooms, have the same theory as their
# truncation to two per nonbearer type, by the table lemma.
def solve(bearer_mark):
    rooms, marks, bearers, size, kind = [], 0, 0, [], {}
    for a,b in product(range(3),repeat=2):
        room=[]
        for i,z in enumerate([bearer_mark]+[0]*a+[1]*b):
            key = (a,b, i==0,z)
            if key not in kind:
                kind[key] = 1<<len(kind)
                size.append(1+a+b)
            bit = kind[key]
            room.append(bit)  # one entry for EACH actual person
            if not i:
                bearers |= bit
            if z:
                marks |= bit
        rooms.append(room)
    assert len(size)==21
    top=(1<<len(size))-1
    flat = {0,top,marks,top^marks,bearers,top^bearers}
    while True:
        added = {x&y for x in flat for y in flat}|{top^x for x in flat}
        if added <= flat:
            break
        flat |= added
    assert len(flat)==8
    def positive(x):
        result=0
        for room in rooms:
            if x & room[0]:
                for bit in room:
                    result |= bit
        return result
    def essence(x):
        result=0
        for room in rooms:
            holders = [bit for bit in room if bit & x]
            if len(holders)==1:
                result |= holders[0]
        return result

    def close(seeds):
        # Root chains of negation and free Boolean conjunction.
        final=set(seeds)
        queue=list(seeds)
        while queue:
            x=queue.pop()
            for y in (x^top,*(x&z for z in flat)):
                if y not in final:
                    final.add(y)
                    queue.append(y)
        return final

    def smallest(x):
        return min(size[i] for i in range(len(size)) if x & (1<<i))
    stages={}
    result=[]
    for k in range(4):
        row=[]
        for h in range(4):
            if not k:
                vals=flat
            else:
                # Possibility is the identity. NE is true everywhere.
                seeds = set(stages[k-1,h])
                seeds.update(map(positive,stages[k-1,h]))
                if h:
                    seeds.update(stages[k,h-1])
                    seeds.update(map(essence,stages[k-1,h-1]))
                # Any conjunction with non-flat children splits the
                # positive cost. Zero Ess has exactly the flat behaviour
                # for this fixed bearer mark, at ALL depths.
                for j in range(1,h//2+1):
                    seeds.update(x&y for x in stages[k,j] for y in stages[k,h-j])
                vals=close(seeds)
            stages[k,h]=vals
            worst=max(map(smallest,vals-{0}))
            row.append(worst)
            print('Bearer mark',bearer_mark,'depth',k,'Ess',h,
                  'extensions',len(vals),'largest minimum',worst,flush=True)
        result.append(row)
    return result

if __name__=='__main__':
    for bit in (0,1):
        assert solve(bit)==[[2,2,2,2],[2,3,3,3],[2,3,4,4],[2,3,4,5]]
    print('Both choices of bearer mark checked.')
