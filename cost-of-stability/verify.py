"""Rillbank. Bills in half millions unless converted to £m."""
from itertools import product, combinations
def offers(ab,ac,bc):
    prices={1:9,2:9,4:10,8:7,3:ab,5:ac,6:bc,7:18}
    result={}
    for n in range(1,5):
        for subset in combinations(prices,n):
            mask=sum(subset)
            if mask>15 or any(i&j for i,j in combinations(subset,2)):continue
            result[mask]=min(result.get(mask,100),sum(prices[i] for i in subset))
    assert len(result)==15
    return result
def objections(bills,quotes):
    return {k:sum(x for i,x in enumerate(bills) if k&(1<<i))-v for k,v in quotes.items() if k!=15}
q=offers(8,10,12)
assert q[15]==25 and max(objections([6]*4,q).values())==4
assert objections([4,4,9,7],q)[5]==3
def splits(upper,ab,ac,bc):
    # Dene is independent and can contribute seven. The pair bounds
    # hold over the reals. Search a half-million grid only for attainment.
    for a,b in product(range(19),repeat=2):
        c=upper-14-a-b
        if 0<=c<=20 and a+b<=2*ab and a+c<=2*ac and b+c<=2*bc and a+b+c<=36:
            yield a,b,c,14
for ab,ac in product(range(8,13),range(10,15)):
    q=offers(ab,ac,12)
    upper=min(2*q[15],ab+ac+12+14)
    eg=next(splits(upper,ab,ac,12))
    assert max(objections([x/2 for x in eg],q).values())<=0
for bc in range(10,13):
    for k in range(5):
        # AB west + BC west + AC east, allowing one charge to move.
        # Dene can be charged at most 7 in each column.
        ceiling=8+bc+10+14+k
        pairs=((w,e) for w in splits(ceiling,8,14,bc) for e in splits(ceiling,12,10,bc)
               if all(abs(a-b)<=2*k for a,b in zip(w,e)))
        w,e=next(pairs)
        for row,limits in [(w,(8,14,bc)),(e,(12,10,bc))]:
            assert max(objections([x/2 for x in row],offers(*limits)).values())<=0
        print('BC',bc,'authority in time',k,'grant',24-ceiling/2)
        if k==0:assert w==e
        if bc==12:assert 24-ceiling/2==2-k/2
