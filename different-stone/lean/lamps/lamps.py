if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')
"""Construct two ordinary-lamp installations. Python >= 3.10, standard library.
Run directly. 'Here' is the first common scene. Gold is a separate fixed beacon.
No arithmetic gate or selector occurs inside the physical display function.
"""
from collections import Counter
from dataclasses import dataclass
from math import comb

def ceildiv(n, d):
    return -(-n // d)

def bit(i,j):
    return (i >> j) & 1

def parameters(n, k):
    assert n % 2 == 0 and n >= 4 and 2 <= k < n
    a = ceildiv(n,k)
    e = ceildiv(n - 2*k, a - 2) if a > 2 else 0
    return a, e

@dataclass
class Pair:
    n: int
    k: int
    a: int
    lamp_controls: list[int]
    wires: list[tuple[int, ...]]
    inspected: list[int]
    extra: list[tuple[int, ...]]

    def raw(self, scene):
        return tuple(tuple(scene[src] for src in row) for row in self.wires)

    def core(self, side):
        return [tuple(bit(x,i) for i in self.lamp_controls)
                for x in range(1<<self.n) if x.bit_count() % 2 == side]

def build(n,k,omit_menu=False):
    a,e = parameters(n,k)
    L = 1<<a
    # pi[s][p] tells which added scene bit is used in port p of word s.
    # The construction only assigns *primary* values. All ports are wires.
    pi = [list(range(a)) for _ in range(L)]
    used = set()
    for j in range(1,a):
        p, q = (1<<j)-2, (1<<(j+1))-1
        assert p ^ q == 1 + (1<<j)
        for s in (p,q):
            assert s not in used
            used.add(s)
            pi[s][0],pi[s][j] = j,0
    pick = {(bit(s,0),pi[s][0]):s for s in range(L)}
    assert len(pick)==2*a
    source, controls, wires = {}, [], []
    scenes = {c:[] for c in range(1,L-1)}
    for i in range(0,n,2):
        base = len(controls)
        for s in range(L):
            b = bit(s,0)
            controls.append(i+b)
            source[i+b] = base+s
            wires.append((base+s,)+tuple(base+pick[bit(s,j),pi[s][j]] for j in range(1,a)))
            for c,sc in scenes.items():
                sc.append(b ^ bit(c,pi[s][0]))
    h = min(k-e,n//2)
    inspected = [i*L+1 for i in range(h)]
    left = list(range(2*h,n))
    for u in range(e):
        row = left[u*a:(u+1)*a]
        assert row
        row = (row+[i for i in range(n) if i not in row])[:a]
        lamp = len(controls)
        inspected.append(lamp)
        wires.append((lamp,)+tuple(source[i] for i in row[1:]))
        controls.append(row[0])
        for sc in scenes.values():
            sc.append(sc[source[row[0]]])
    extra = list(map(tuple,scenes.values()))
    return Pair(n,k,a,controls,wires,inspected,extra[:1] if omit_menu else extra)

def persistent_spectra(states):
    return set.intersection(*(set(w) for w in states))

def audit(m,omit_menu=False,check_all=True):
    n,k,a = m.n,m.k,m.a
    e = parameters(n,k)[1]
    M = len(m.wires)
    assert M==len(m.lamp_controls)==n*(1<<(a-1))+e
    assert all(len(row)==a and row[0]==r and min(row)>=0 and max(row)<M
               for r,row in enumerate(m.wires))
    assert len(m.inspected)<=k
    assert all(set(w)=={0,1} for w in m.extra)
    assert len(m.extra)==(1 if omit_menu else (1<<a)-2)
    assert set(m.lamp_controls)==set(range(n))
    assert {m.lamp_controls[z] for r in m.inspected for z in m.wires[r]}==set(range(n))
    # For every omitted controller flipping it bijects the two core lists
    # while preserving every lamp whose controller is different.
    if check_all:
        A,B=m.core(0),m.core(1)
        for i in range(n):
            use=[j for j,u in enumerate(m.lamp_controls) if u!=i]
            assert Counter(tuple(w[j] for j in use) for w in A)==Counter(tuple(w[j] for j in use) for w in B)
        assert set(A).isdisjoint(B)
    hist=[]
    menus=[]
    for side in (0,1):
        old=m.extra+m.core(side)
        new=[m.raw(w) for w in old]
        assert all(tuple(v[0] for v in row)==w for row,w in zip(new,old))
        menu=tuple(frozenset(col) for col in zip(*new))
        if not omit_menu:
            assert all(len(S)==1<<a for S in menu)
            menus.append(menu)
            # Since the actual menus all agree, equality of profiles equals equality of raw readings.
        old_ne=persistent_spectra(old)
        new_ne=persistent_spectra(new)
        assert old_ne==({0,1} if side else set())
        assert all((old_val in old_ne)==(val in new_ne)
                   for w,row in zip(old,new) for old_val,val in zip(w,row))
        hist.append(Counter(tuple(row[i] for i in m.inspected) for row in new))
    assert omit_menu or menus[0]==menus[1]
    assert hist[0]!=hist[1]
    assert sum((hist[0]-hist[1]).values())==1<<(n-1)
    return M,len(old)

def check_no_calibration(n,k):
    m=build(n,k)
    # Retain the core and one shared present but still count whole personal menus.
    old = m.extra[:1]+m.core(1)
    new = [m.raw(w) for w in old]
    menus = [frozenset(col) for col in zip(*new)]
    rich=[tuple(zip(w,menus)) for w in new]
    assert any(val not in persistent_spectra(rich) for row in rich for val in row)
    assert all(set(row)=={0,1} for row in old)

def check_naming(n,k):
    m=build(n,k)
    rows=[m.raw(w) for w in m.extra+m.core(1)]
    # Naming the bearer inside the profile prevents replacement.
    assert not persistent_spectra([tuple(enumerate(row)) for row in rows])

if __name__=="__main__":
    print("n k a lamps worlds(menu) worlds(bare)")
    for n in range(4,13,2):
        for k in range(2,n):
            a,e=parameters(n,k)
            m=build(n,k)
            M,W=audit(m)
            M1,W1=audit(build(n,k,True),True,False)
            check_no_calibration(n,k)
            check_naming(n,k)
            print(n,k,a,M,W,W1,flush=True)
