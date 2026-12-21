"""Worked example from the rounded solid bars of Job 54.
Every bay and roster here is synthetic, including the order of the work.
Python 3.9+, standard library. No network calls, file changes or random input.
"""
from fractions import Fraction as F
from statistics import mean
from collections import Counter, defaultdict
import csv
from pathlib import Path

ROOT=Path(__file__).resolve().parent
CASES={'straight':0, 'early':1, 'late':2048, 'all':4095}
def boundaries():
    with (ROOT/'job54.csv').open(encoding='utf-8-sig',newline='') as f:
        rows=[r for r in csv.DictReader(f) if int(r['item'])<=6]
    levels={}
    for i,label in enumerate(['1','2','3','Roof'],1):
        bars={int(r['item']):tuple(round(F(70*(int(r['solid_x'+j])-568),253))
                 for j in '01') for r in rows if r['level']==label}
        x=sorted({v for seq in bars.values() for v in seq})
        assert len(x)==6
        assert all(bars[t]==(x[t-4],x[t-1]) for t in bars)
        levels[i]=x
    return levels
X=boundaries()
def plan(mask,n=2):
    # mask is a 12-bit number. Its LOW bit changes the reinforcing order
    # in the earliest block. Its HIGH bit changes it in the last block.
    # n is the number of equal-work bays in each two- or four-bay block.
    assert n in (2,4) and 0<=mask<4096
    out={}
    for level,x in X.items():
        for p in range(3):
            swap=mask&(1<<(3*(level-1)+p))
            for tr in range(3):
                a=x[p+tr]; d=F(x[p+tr+1]-a,n)
                for b in range(n):
                    position=b
                    if tr==1 and swap and b in [n//2-1,n//2]:
                        position=n-1-b
                    out[level,tr+4,p*n+b+1]=a+position*d,a+(position+1)*d
    return out
def lags(z):
    # Keys identify the upstream job, so the named trade is the first of the two.
    return {(l,t,j):z[l,t+1,j][0]-z[l,t,j][1] for l,t,j in z if t<6}
def verify(z,n):
    ordinary=plan(0,n)
    assert len(z)==36*n
    assert min(lags(z).values())>=0
    for l in X:
        for t in [4,5,6]:
            old=sorted((v for (i,q,b),v in z.items() if i==l and t==q))
            assert (old[0][0],old[-1][1])==(X[l][t-4],X[l][t-1])
        for j in range(1,3*n+1):
            # Check per-bay start, finish and all processing times.
            assert z[l,4,j]==ordinary[l,4,j] and z[l,6,j]==ordinary[l,6,j]
            if l>1:assert z[l,4,j][0]>=z[l-1,6,j][1]
            for t in [4,5,6]:
                s,e=z[l,t,j];a,b=ordinary[l,t,j]
                assert e-s==b-a>0
    for t in [4,5,6]:
        arr=sorted([v for (l,q,j),v in z.items() if q==t])
        assert all(v==s for (u,v),(s,w) in zip(arr,arr[1:]))
        assert sum(v-u for u,v in arr)==42
    assert max(v for u,v in z.values())==70
    return True

def forward(z,link,d,tau=F(0),vertical=None):
    # Each trade serves its chosen sequence, no job starts earlier than planned.
    # A single transfer acquires d ADDITIONAL model days of waiting.
    # The optional vertical requirement from concrete to forms one level higher
    # is identical across bays. It is an analytical check, not site guidance.
    last=defaultdict(int);ends={};local=None
    for k in sorted(z,key=lambda v:z[v][0]):
        l,t,j=k; s,e=z[k]
        release=0
        if t>4:
            up=(l,t-1,j)
            release=ends[up]+tau+(d if up==link else 0)
        elif l>1 and vertical is not None:release=ends[l-1,6,j]+vertical
        start=max(s,last[t],release)
        if (l,t-1,j)==link:local=start-s
        last[t]=ends[k]=start+e-s
    assert local is not None
    return local,max(ends.values())-70

def thresholds(z,tau=F(0)):
    # Independent calculation. Concrete is continuous. A shift to a reinforcing
    # start moves all remaining reinforcing work. The smallest concrete gap in
    # this suffix is the further waiting time the package can absorb.
    g=lags(z);assert min(g.values())>=tau
    order=sorted([k for k in z if k[1]==5],key=lambda k:z[k][0],reverse=True)
    suffix=F(1000);f={}
    for l,i,j in order:
        c=g[l,5,j]-tau;f[l,5,j]=c
        suffix=min(suffix,c)
        f[l,4,j]=g[l,4,j]-tau+suffix
    return f

def switch(z,link,d):
    # Only for n=2, zero minimum. If blocked on the first job of the
    # affected successor pair, take its partner if released. One change only.
    l,t,j=link
    k=(l,t+1,j);o=(l,t+1,j+1 if j%2 else j-1)
    s,e=z[k]
    if s>z[o][0] or z[link][1]+d<=s or z[l,t,o[2]][1]>s:
        return forward(z,link,d)[1],False
    choice=dict(z);choice[k],choice[o]=z[o],z[k]
    return forward(choice,link,d)[1],True

def formatnum(n):
    return str(int(n)) if n==int(n) else str(float(n))
def tabulate():
    print('MODEL / none of these bay-level inputs is a historical observation.')
    print('Level edges',X)
    for n,tau in [(2,F(0)),(4,F(1))]:
        print('Bays per block',n,'minimum on each horizontal link',tau)
        for name,mask in CASES.items():
            z=plan(mask,n);assert verify(z,n)
            g=lags(z);f=thresholds(z,tau)
            print(' ',name,'count by raw gap',sorted((float(k),v) for k,v in Counter(g.values()).items()))
            print('  mean gap',float(mean(g.values())),'cycle totals',
                  sorted(Counter(float(z[l,6,j][1]-z[l,4,j][0]) for (l,t,j) in z if t==4).items()))
            assert forward(z,next(iter(g)),0,tau)[1]==0
            for d in (1,2,3):
                res=[forward(z,key,d,tau) for key in g]
                assert res==[(max(0,d+tau-g[k]),max(0,d-f[k])) for k in g]
                for vertical in [F(0),F(1),F(3,2)]:
                    assert res==[forward(z,k,d,tau,vertical) for k in g]
                a,b=zip(*res)
                print('  additional hold',d,'next unchanged',a.count(0),'finish unchanged',b.count(0),
                      'mean finish delay',formatnum(mean(b)), 'sum of finish delays',formatnum(sum(b)))
                if n==2:
                    end,swaps=zip(*(switch(z,k,d) for k in g))
                    print('   local switches',sum(swaps),'finish unchanged after switching',end.count(0),
                          'mean shift',formatnum(mean(end)))
        assert Counter(lags(plan(1,n)).values())==Counter(lags(plan(2048,n)).values())
    print('All displayed fixed-order finish shifts agree by forward and threshold tests.')
    print('Also verified with optional vertical lags of 0, 1 and 1.5.')

def exhaustive():
    # Closed-form check using the crew path, only in the specified family.
    # Use exact integer half-day units for speed.
    parts=[]
    for z in (plan(0),plan(4095)):
        g=lags(z)
        jobs=sorted((k for k in z if k[1]==5),key=lambda key:z[key][0])
        r=[(int(2*g[l,4,j]),int(2*g[l,5,j])) for l,t,j in jobs]
        parts.append([r[i:i+2] for i in range(0,24,2)])
    ranges=defaultdict(list)
    for mask in range(4096):
        pairs=[parts[(mask>>i)&1][i] for i in range(12)]
        final=[];starts=[];suffix=1000
        for a,b in reversed([q for pair in pairs for q in pair]):
            starts.extend([a,b])
            suffix=min(suffix,b)
            final.extend([a+suffix,b])
        k=bin(mask).count('1');r=mask.bit_length()
        next_counts=[sum(t>=d for t in starts) for d in (2,4,6)]
        final_counts=[sum(t>=d for t in final) for d in (2,4,6)]
        assert next_counts==[48-2*k,24,2*k]
        assert final_counts==[48-2*k,36-r,24-2*(r-k)]
        assert sum(starts)==168
        ranges[k].append(final_counts)
    print('All 4096 variants checked. Count by number reversed and finish count ranges under 1,2,3 days.')
    for k in sorted(ranges):
        print(k,len(ranges[k]),[(min(a),max(a)) for a in zip(*ranges[k])])

def data():
    yield ['variant','bays_per_block','level_4_is_roof','trade','bay_within_level',
           'start_day','finish_day','wait_to_next_trade','extra_hold_to_finish_limit']
    for n,tau in [(2,F(0)),(4,F(1))]:
        for name,mask in CASES.items():
            z=plan(mask,n)
            g=lags(z);f=thresholds(z,tau)
            for k in sorted(z):
                l,t,j=k; s,e=z[k]
                yield [name,str(n),str(l),str(t),str(j),formatnum(s),formatnum(e),
                       formatnum(g[k]) if k in g else '',formatnum(f[k]) if k in f else '']

def verify_releases():
    # All independent trials for the four named two-bay schedules.
    with (ROOT/'release_tests.csv').open(encoding='utf-8-sig',newline='') as f:
        rows=list(csv.reader(f))
    assert rows[0]==['variant','extra_days_held','level_4_is_roof','bay','from_trade',
                    'planned_wait','next_start_delay_fixed','finish_delay_fixed',
                    'made_switch','finish_delay_with_switch_option']
    expected=[]
    for label,mask in CASES.items():
        z=plan(mask)
        for delay in (1,2,3):
            for link,gap in sorted(lags(z).items()):
                level,trade,bay=link
                wait,finish=forward(z,link,delay)
                optional,changed=switch(z,link,delay)
                expected.append([label,str(delay),str(level),str(bay),str(trade),
                     formatnum(gap),formatnum(wait),formatnum(finish),str(int(changed)),
                     formatnum(optional)])
    assert len(expected)==576 and expected==rows[1:]

def verify_file():
    with (ROOT/'sequences.csv').open(encoding='utf-8-sig',newline='') as f:
        assert list(csv.reader(f))==list(data())
if __name__=='__main__':
    verify_file()
    verify_releases()
    tabulate()
    exhaustive()
