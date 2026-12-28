"""Finite consistency checks independent of the Lean definitions.
The signatures below range over all possible payloads of one small wheel.
"""
from itertools import product,combinations
from collections import Counter

def check(ok,msg):
    if not ok:
        raise ValueError(msg)

def counts(v,k):
    w=tuple(v)+tuple(v[:k-1])
    return Counter(w[j:j+k] for j in range(len(v)))

def rank(x):
    return (x & -x).bit_length()-1

def mark(q,d,p,k,s,e):
    h=4+2*(k%2)+s
    return [1<=i<=h or (12<=i<=q-6 and
            (((i-p)%2==0) ^ (s!=e and i in (d,d+1)))) for i in range(q)]

def decode(v):
    h=v[1:].index(False)
    tail=v[12:-5]
    flip=any(x and y for x,y in zip(tail,tail[1:]))
    return (h-4)//2,(h%2)^flip

def tiny():
    v='101001000'
    u='101000100'
    check(counts(v,5)==counts(u,5),'five')
    check(counts(v,6)!=counts(u,6) and '101001' in v and '101001' not in u+u,'six')
    check(u not in v+v,'rotation')
    print('Nine places: equal counts through length 5, different at length 6')

def tiles():
    trials=0
    for q in (40,41,52,87):
        for d,p,k,s,e in product(range(20,q-9),range(2),range(2),range(2),range(2)):
            w=mark(q,d,p,k,s,e)
            check(decode(w)==(k,e),'tile decoding')
            check([j for j in range(q-3) if not w[j] and all(w[j+1:j+4])]==[0],'header')
            v=mark(q,d,p,k,s,1-e)
            v[d],v[d+1]=v[d+1],v[d]
            check(v==w,'the change must be one swap')
            trials+=1
    print(trials,'local tile checks')
    tests=0
    for a in range(6):
        q=2*a+50
        for s,e,d,g in product(range(2),range(2),range(a+20,a+30),range(a+20,a+30)):
            left=mark(q,d,0,0,s,e)
            right=mark(q,g,g-d,0,1-s,1-e)
            check(left[d-a:d+a+2]==right[g-a:g+a+2],'matched neighbourhoods')
            tests+=1
    print(tests,'local pair comparisons')

def wheel():
    m=7
    a=5
    q=56
    h=6
    b=2*q*m+9
    # Permit an irregular collection of edges. Every run of seven has one.
    K={i for i in range(b-1) if i%7==2 or i%17 in (0,1,8)}
    edges=[next(d for d in range(a+20,a+21+h) if q*x+d in K) for x in range(2*m)]
    check(any((edges[m+x]-edges[x])%2 for x in range(m)),'mixed parity')
    at=[q*x+d for x,d in enumerate(edges)]
    check(all(j in K for j in at) and all(v>u+1 for u,v in zip(at,at[1:])),'legal')
    def write(bits,align=True,bias=True):
        word=[]
        for c,x in product(range(2),range(m)):
            d=edges[c*m+x]
            shift=d-edges[x] if align else 0
            seed=(x in (0,3,5)) ^ (bool(c) and bias)
            row=mark(q,d,shift,rank(x+1),seed,bits[x])
            word.extend(1+x%3 if y else 0 for y in row)
        return word+[4]+[0]*(b-len(word)-1)
    values=list(product(range(2),repeat=m))
    words=list(map(write,values))
    old=counts(words[0],a+1)
    for w in words:
        check(len(w)==b and w.count(4)==1,'seal')
        check(counts(w,a+1)==old,'cyclic counts')
    pairs=0
    for i,j in combinations(range(len(words)),2):
        w=words[i].copy()
        for x,d in enumerate(at):
            if values[i][x%m]!=values[j][x%m]:
                w[d],w[d+1]=w[d+1],w[d]
        check(w==words[j],'one fixed list for every transition')
        pairs+=1
    print(f'{b} places: {len(words)} payloads with the same length-{a+1} counts, {pairs} pairwise transitions')
    # With opposite headers removed a change can create two defects.
    bad=[counts(write(v,bias=False),a+1) for v in values]
    check(any(x!=bad[0] for x in bad),'common bias mutation not detected')
    print('Identical header guesses in paired tiles: failed as expected')
    # Phase change can preserve totals while losing the particular local matching.
    d,g=25,26
    check(mark(q,d,0,0,0,0)[d-a:d+a+2]!=mark(q,g,0,0,1,1)[g-a:g+a+2],
          'missing alignment undetected')
    print('Omitting phase correction: the stated matching fails')

def sparse():
    trials=0
    for b in [*range(1,304),521,767,1000,5001,9999,12345,100000]:
        q=40
        m=(b-1)//(2*q)
        for c in sorted({*range(0,26),*(b//j for j in range(1,12)),b+1}):
            positions=[x for x in range(1,m+1) if
                       4*x<=c or (rank(x)//2+1)*c>=b]
            check(2*len(positions)<=c,'cost bound')
            if c:
                l=(b-1)//c
                for x in positions:
                    if 4*x>c:
                        check(l<=rank(x) and 4*(x>>l)<=c,'divisibility')
            trials+=1
    print(trials,'length and budget combinations')

def labels():
    for n in range(7):
        j=4**n
        for x in range(1,8*j+1):
            if rank(x)%2==0 and rank(x+j)%2==1:
                check(rank(x)==2*n,'address')
        check(rank(j)==2*n and rank(2*j)==2*n+1,'rank witness')
    print('First seven addresses recovered from pairs of header parities')

if __name__=='__main__':
    tiny()
    tiles()
    wheel()
    sparse()
    labels()
    print('Finite consistency checks passed. General statements require the proofs.')
