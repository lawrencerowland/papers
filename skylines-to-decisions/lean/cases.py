"""Rational checks of the examples. These finite menus do not prove the terrain theorems."""
from fractions import Fraction as Q
from itertools import combinations

def opt(lengths, rows, b):
    def least(test):
        return min((d for j,d in enumerate(lengths) if test(j)),default=None)
    separate = [least(lambda j: row[j] <= b) for row in rows]
    common = least(lambda j: all(row[j] <= b for row in rows))
    return separate, common

def check(condition):
    if not condition:
        raise ValueError("Unexpected decision in separating case")

def corridors():
    for third in (True, False):
        d = [2,2,3] if third else [2,2]
        c = [[1,2,1],[2,1,1]] if third else [[1,2],[2,1]]
        for b in [0,1,Q(199,100),2,3]:
            values, shared = opt(d,c,b)
            check(values == ([2,2] if b>=1 else [None,None]))
            if 1<=b<2:
                check((Q(shared, min(values)) == Q(3,2)) if third else shared is None)
            else:
                check(shared==values[0])

def omissions():
    count = 0
    for n in range(2,10):
        gates = range(n)
        for size in range(1,n+1):
            for group in combinations(gates,size):
                rows = [[412 if i==j else 400 for j in gates] for i in group]
                for b in [399,400,Q(41199,100),412,413]:
                    individual, common = opt([4]*n, rows, b)
                    check(all(t==(4 if b>=400 else None) for t in individual))
                    check(common==(4 if (b>=412 or b>=400 and size<n) else None))
                    count+=1
    return count

if __name__=="__main__":
    corridors()
    print("Confirmed both corridor examples and", omissions(), "gate menus, including endpoints.")
