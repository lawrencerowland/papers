if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')
"""Check the witnesses in both tables from scratch using only the standard library.
Each table entry is an entire, labelled assignment in little-endian bit order.
Repeated entries are different world labels giving identical lamp colours.
Run python3 frontier.py without -O.
"""
from itertools import combinations,product
from collections import Counter

def six(mode):
    t=(1,2,0,4,5,3)
    A,B=[],[]
    def add(T,x,y,u=1):T.extend([x+8*y,63-(x+8*y)]*u)
    for i,w in enumerate((1,2,2)):
        e=1<<i
        add(A,7-e,0,w)
        add(A,0,7-e,w)
    add(B,0,0);add(B,0,7,4);add(B,1,1)
    for i,j in product((2,4),repeat=2): add(B,i,7-j)
    H=[]
    if mode==0:H=[49]
    else:
        for i,w in enumerate(((1,0,0) if mode==1 else (4,3,3))):
            add(H,1<<i,7-(1<<i),w)
    return t,H+A,H+B,(0,3)

def seven(mode):
    if mode==0:
        t=(1,0,0,1,5,6,4)
        A=[5,5,10,31,47,48,79,80,96,117,122,122]
        B=[0,15,15,21,37,58,69,90,106,112,112,127]
        H=[19,60]
        watch=(0,4)
    elif mode==1:
        t=(1,2,0,4,5,6,3)
        A=[3,5,6,48,48,55,72,79,79,121,122,124]
        B=[0,7,7,49,50,52,75,77,78,120,120,127]
        H=[27,29,30,96,96,103]
        watch=(0,5)
    else:
        t=(1,2,0,0,5,6,4)
        A=[6,6,9,31,47,48,79,80,96,118,121,121]
        B=[0,15,15,22,38,57,70,89,105,112,112,127]
        H=[19,19,37,37,60,60,67,69,90,90,106,108]
        watch=(0,6)
    return t,H+A,H+B,watch

def eight(mode):
    t=(1,2,3,0,5,6,7,4)
    core=[sum(3<<(2*i) for i in range(4) if x>>i&1) for x in range(16)]
    if mode<=1:
        # 1001 has opposite readings at the two initially duplicated contacts.
        H=[0x99,0x66]*(mode+1)
    else:
        # Alternate which group supplies both uniform words.
        H=[p+16*q for p,q in product((9,6),(5,10))]
        H+=[p+16*q for p,q in product((5,10),(9,6))]
    return t,H+[z for z in core if z.bit_count()%4==2],H+[z for z in core if z.bit_count()%4==0],(1,7)

def simpleSeven(mode):
    if mode==0:
        t=(1,2,3,4,5,6,0)
        A=[3,12,22,24,31,48,62,65,79,96,103,105,115,124]
        B=[0,15,19,28,30,54,56,71,73,97,99,108,112,127]
        H=[46]
        watch=(3,6)
    elif mode==1:
        t=(1,2,3,4,5,6,0)
        A=[3,6,12,22,31,39,44,48,62,65,79,88,96,114,115,121,124]
        B=[0,7,15,22,30,38,44,51,60,67,76,89,97,112,114,120,127]
        H=[25,75,101]
        A,B,H=([127-x for x in L] for L in (A,B,H))
        watch=(1,5)
    else:
        t=(1,2,0,0,5,6,4)
        A=[5,6,9,14,19,31,35,47,48,60,67,79,80,96,108,113,118,121,122]
        B=[0,7,13,15,19,30,35,46,52,57,70,75,81,97,108,112,114,120,127]
        H=[25,29,37,43,56,58,69,71,82,90,92,100,102]
        watch=(0,4)
    return t,H+A,H+B,watch

def simpleEight(mode):
    t,A,B,watch=eight(mode)
    if mode==1:
        H=[0x99,0x66,0x96,0x69]
        A=H+A[4:]
        B=H+B[4:]
    return t,A,B,watch

def check(build,mode,distinct=False):
    t,A,B,watch=build(mode)
    S,W=len(t),len(A)
    lamps=range(S)
    sizes={6:(21,22,40),7:(14,18,24),8:(10,12,16)}
    if distinct:
        sizes[7]=(15,20,32)
        assert len(set(A))==len(set(B))==W
    assert S in (6,7,8) and len(B)==W==sizes[S][mode]
    assert A[0]==B[0] and A[0]>0  # designate any red lamp at this common present as Ada
    assert all(0<x<2**S-1 for x in A)
    assert 0 in B and 2**S-1 in B
    assert all(0<=z<2**S for z in B) and all(j in lamps for j in t)
    col=lambda x,i:(x>>i)&1
    def read(x,i):return col(x,i),col(x,t[i])
    def menu(T,i):
        h=Counter(read(x,i) for x in T)
        assert len(h)==4
        if mode==2:assert set(h.values())=={W//4}
        return tuple(sorted(h.items())) if mode else tuple(sorted(h))
    data=[[menu(T,i) for i in lamps] for T in (A,B)]
    assert data[0]==data[1] and len(set(data[0]))==1
    profile=lambda x,i:(read(x,i),data[0][i])
    for j in range(4):
        for sample in combinations(lamps,j):
            hist=lambda T:Counter(tuple(col(x,i) for i in sample) for x in T)
            assert hist(A)==hist(B)
    raw=lambda T:Counter(tuple(profile(x,i) for i in watch) for x in T)
    assert raw(A)!=raw(B) and set(raw(A))!=set(raw(B))
    blue=lambda T:sum(all(read(x,i)==(0,0) for i in watch) for x in T)
    if not (distinct and mode==1 and S==8):assert blue(A)==0 and blue(B)>0
    for T in (A,B):
        old=set.intersection(*({col(x,i) for i in lamps} for x in T))
        new=set.intersection(*({profile(x,i) for i in lamps} for x in T))
        assert (1 in old)==(T is A)
        assert all((col(x,i) in old)==(profile(x,i) in new) for x in T for i in lamps)
    print(S, W, ('menu','counts','balanced')[mode], 'both blue-blue',blue(A),blue(B),
          'watch',watch,'same present',A[0])

if __name__=='__main__':
    for build in (six,seven,eight):
        for mode in range(3):check(build,mode)
    print('Distinct settings')
    for build in (simpleSeven,simpleEight):
        for mode in range(3):check(build,mode,True)
