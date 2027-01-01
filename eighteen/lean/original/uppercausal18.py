"""Integer certificate for a one-way causal joining of quarter coins.
Run with standard Python 3.10 or later. No external files are needed.
"""
from itertools import combinations_with_replacement

K = 18
G = K - 2
M = 1000000
MAX_AGE = 2
REMEMBER = 2
A = (
    (55260, 55222, 55213, 18354, 73557, 18379, 6065, 97988, 2175, 38, 60235, 32639, 38, 88583, 38, 38, 53863, 30942, 38, 81720, 38, 38, 81786, 3792, 38, 67238, 6219, 38, 55105, 38, 38, 55171, 38, 38, 0, 0, 0, 0, 0, 0),
    (152965, 198, 160, 38, 38, 65319, 38, 94664, 38, 47, 38, 67043, 38, 38, 119914, 38, 38, 45086, 67952, 38, 104389, 47, 38, 97829, 47, 38, 73410, 47, 38, 55095, 47, 55171, 38, 38, 0, 0, 0, 0, 0, 0),
    (55260, 152925, 189, 38, 189, 38, 83637, 65385, 45647, 38, 94670, 38, 38, 67071, 30132, 38, 74324, 38, 38, 72309, 38, 38, 73882, 38, 38, 73420, 38, 38, 55105, 38, 38, 55171, 38, 38, 0, 0, 0, 0, 0, 0),
    (331069, 274, 189, 38, 110871, 38, 47, 38, 38, 47, 129062, 151, 47, 29408, 75, 47, 42712, 75, 47, 73769, 75, 47, 97838, 38, 38, 30966, 38, 42491, 55105, 38, 38, 55010, 198, 38, 0, 0, 0, 0, 0, 0),
    (55260, 55222, 22643, 50923, 97922, 38, 38, 83854, 38, 16311, 92836, 38, 38, 79701, 8920, 38, 62461, 22344, 38, 41790, 39968, 38, 47915, 37664, 38, 55580, 17878, 38, 55105, 38, 38, 55171, 38, 38, 0, 0, 0, 0, 0, 0),
    (409232, 38, 38, 38, 38, 85, 47, 189, 38, 47, 90472, 38, 38, 189, 38, 47, 38, 189, 112849, 38, 104398, 38, 97838, 38, 38, 38, 73420, 38, 38, 55105, 38, 38, 55171, 38, 0, 0, 0, 0, 0, 0),
    (55260, 331025, 264, 38, 217, 38, 38, 110946, 38, 38, 113, 38, 38, 129251, 42239, 38, 38, 38, 38, 72309, 38, 38, 73882, 38, 38, 73420, 38, 38, 55105, 38, 38, 55171, 38, 38, 0, 0, 0, 0, 0, 0),
)
B = (
    (75, 75, 75, 75, 75, 75, 75, 75, 44714, 75, 79993, 75, 75, 8713, 66746, 75, 69649, 75, 75, 6302, 59049, 75, 75, 48997, 75, 36812, 75, 75, 36837, 75, 75, 75, 75, 75, 110606, 184651, 75, 36982, 75, 207999),
    (75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 151, 75, 75, 75, 75, 94, 201, 75, 170, 331994, 75, 664840),
    (75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 214, 75, 75, 151, 75, 75, 91389, 75, 43345, 81589, 75, 75, 61240, 75, 75, 49045, 75, 75, 36837, 75, 75, 75, 75, 75, 110606, 75, 75, 159022, 75, 364387),
    (75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 226, 113, 75, 906, 75, 996055),
    (75, 75, 65214, 75, 75, 75, 75, 75, 75, 75, 36523, 43539, 75, 30145, 45345, 75, 69618, 75, 75, 65276, 75, 75, 48997, 75, 75, 36812, 75, 75, 36837, 75, 75, 75, 75, 75, 110606, 184651, 75, 36982, 75, 187505),
    (75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 94, 75, 75, 75, 75, 75, 75, 75, 65276, 75, 75, 48997, 75, 75, 36787, 75, 75, 36831, 94, 75, 75, 94, 264, 75, 75, 331931, 75, 477382),
    (75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75277, 75, 75, 91351, 75, 75, 28425, 75, 75, 49129, 75, 49045, 75, 75, 36837, 75, 75, 75, 122304, 75, 110606, 36699, 75, 189, 75, 397963),
)

def output_transitions():
    histories = [()]
    index = {(): 0}
    transitions = []
    for h in histories:
        aged = tuple(a + 1 for a in h if a < MAX_AGE)
        row = []
        for target in (aged, (0,) + aged[:REMEMBER-1]):
            if target not in index:
                index[target] = len(histories)
                histories.append(target)
            row.append(index[target])
        transitions.append(tuple(row))
    return transitions

def check():
    nxt = output_transitions()
    states = [(0, 2)] + [(a, t) for a in range(1, G) for t in range(min(a, 3))
                          if a + 3 - t <= G]
    hit = [0 if t == 2 else states.index((a + 1, t + 1))
           for a, t in states]
    miss = [states.index((a + 1, 0)) if a + 4 <= G else None
            for a, t in states]
    if len(A) != len(nxt) or len(B) != len(nxt):
        raise ArithmeticError('Wrong number of rows.')
    for row in A + B:
        if len(row) != len(states) or min(row) < 0 or sum(row) != M:
            raise ArithmeticError('Invalid probability vector.')
    R = [[2 * u + v for u, v in zip(a, b)] for a, b in zip(A, B)]
    if min(map(min, R)) <= 0:
        raise ArithmeticError('Conditional state law lacks full support.')
    upper_sets = {tuple(i for i, (a, t) in enumerate(states) if a <= stop[t])
                  for stop in combinations_with_replacement(range(-1, G+1), 3)}
    for h, (h0, h1) in enumerate(nxt):
        zero, one = [0] * len(states), [0] * len(states)
        for i, (j, k) in enumerate(zip(hit, miss)):
            if A[h][i] and k is None:
                raise ArithmeticError('Forbidden miss.')
            zero[j] += R[h][i]
            if k is not None:
                zero[k] += 6 * A[h][i]
            one[j] += 3 * B[h][i]
        for U in upper_sets:
            if (sum(zero[i] - 3 * R[h0][i] for i in U) < 0 or
                sum(one[i] - R[h1][i] for i in U) < 0):
                raise ArithmeticError('Dominance failed.')
    print('Verified', len(nxt), 'histories,', len(states), 'states and',
          len(upper_sets), 'upper sets for K =', K)

if __name__ == '__main__':
    check()
