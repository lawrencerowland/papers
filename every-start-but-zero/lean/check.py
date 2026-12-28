"""Independent finite checks on Day zero. Python 3.10 or later.
These are tests of the recipe. The general result needs proof.
"""
from math import isqrt

SWAP = bytes.maketrans(b'RB', b'BR')
def flip(w):
    return w.translate(SWAP)

def slot(n):
    s = isqrt(n)
    return min(s, n - s*s)

def build(levels):
    # First components of ordered pairs in increasing order of max(i,j).
    scheduled = [i for s in range(levels) for i,j in
                 [(i,s) for i in range(s)] + [(s,j) for j in range(s+1)]]
    assert scheduled[:levels] == [slot(n) for n in range(levels)]
    plain = [b'.']
    def variant(n,a):
        w = plain[n]
        assert 0 <= a < len(w)
        if a == 0:
            return b'R' + flip(w[1:])
        part = len(w)//5
        i, r = divmod(a,part)
        return w[:i*part] + variant(n-1,r) + w[(i+1)*part:]
    for n in range(levels):
        v = variant(n,slot(n))
        plain.append(plain[n] + v + v + flip(v) + flip(v))
    return plain, variant

def aligned_subwords(w,k):
    assert len(w) % k == 0
    for i in range(0,len(w),k):
        yield w[i:i+k]

def valid_blocks(w,plain,n):
    # At every smaller scale test both orientations of the boundary rule.
    for k in range(n+1):
        L = len(plain[k])
        tail = plain[k][1:]
        r = b'R' + flip(tail)
        b = b'B' + tail
        for child in aligned_subwords(w,L):
            if child.startswith(b'R') and child != r:
                return False
            if child.startswith(b'B') and child != b:
                return False
    return True

def full_check():
    p,v = build(9)
    assert p[:2] == [b'.',b'.RRBB']
    print('W0 to W3',*(w.decode() for w in p[:4]),sep='\n')
    print('Lengths', [len(t) for t in p])
    checks = 0
    placements = 0
    for n in range(6):
        L = len(p[n])
        for a in range(L):
            w = v(n,a)
            assert len(w)==L
            assert w[a:a+1] == b'R'
            if a:
                assert w[0:1]==b'.'
                assert v(n+1,a)[:L]==w
            assert valid_blocks(w,p,n)
            checks += 1
            if n:
                old = v(n-1,slot(n-1))
                for form in [w, flip(w)]:
                    assert old in list(aligned_subwords(form,len(old)))
                    placements += 1
    print(checks,'variants checked at all internal scales')
    print(placements,'selected copies checked in two orientations')
    whole=p[-1]
    assert valid_blocks(whole,p,len(p)-1)
    print('Global boundary check through length',len(whole))
    for n in range(1,len(p)):
        pattern=v(n-1,slot(n-1))
        for w in aligned_subwords(whole,len(p[n])):
            assert pattern in list(aligned_subwords(w,len(pattern)))
    print('Required copies found at every aligned block on all nine levels')
    # Check all shifts of the first five nontrivial lengths.
    limit = len(p[5])
    for a in range(1,limit):
        k = next(i for i in range(1,6) if a<len(p[i]))
        f = v(k+1,a)
        assert f[len(p[k]):] == p[k+1][len(p[k]):]
    print('Agreement after the containing prefix for', limit-1, 'positive shifts')
    # Direct forbidden-pair test on two complete levels.
    red = [t for t,c in enumerate(p[6]) if c == ord('R')]
    pairs=0
    for u in red:
        n = next(k for k in range(1,7) if u<len(p[k]))
        for t in range(len(p[n]),len(p[7])-u,len(p[n])):
            if p[7][t:t+1]==b'R':
                assert p[7][t+u:t+u+1]!=b'R'
                pairs+=1
    print(pairs, 'nonvacuous tests of the forbidden red pair')
    # Deliberately leave the colours unchanged after insertion at the origin.
    bad = b'R' + p[2][1:]
    assert not valid_blocks(bad,p,2)
    u = p[2].index(b'R')
    assert bad[u:u+1] == b'R'
    print('Failure with unexchanged tail at offset',u)
    # Change four outer copies to two. One survival claim is then false.
    tiny=b'.RB'
    bad=tiny+tiny+flip(b'R'+flip(tiny[1:]))
    expect=b'R'+flip(tiny[1:])
    assert expect not in list(aligned_subwords(bad,len(tiny)))
    print('A single copy per orientation fails the specified survival test')
    print('Finite checks passed.')

if __name__ == '__main__':
    full_check()
