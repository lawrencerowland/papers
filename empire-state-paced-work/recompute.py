"""Recreate the descriptive tests with Python 3.9+ and the standard library.
No network access or file writes. Run after extracting the directory.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from datetime import date,timedelta
from collections import defaultdict
import csv, math, calendar

ROOT=Path(__file__).resolve().parent
def read(filename):
    with (ROOT/filename).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
def show(v):
    return 'empty' if v is None else ' to '.join(f'{str(q)} ({float(q):.4f})' for q in v)

def bars(edge='solid',rounded=True):
    ans=defaultdict(list)
    for r in read('job54.csv'):
        if r[edge+'_x0']=='': continue
        s,t=[F(70*(int(r[edge+'_x'+j])-568),253) for j in '01']
        ans[int(r['item'])].append((round(s),round(t)) if rounded else (s,t))
    return dict(ans)
def series(chart,items=(4,5,6),kind='both',count=4):
    out=[]
    for i in items:
        pts=[]
        for k,(s,t) in enumerate(chart[i][:count]):
            if kind in ('both','start'):pts.append((k,s))
            if kind in ('both','finish'):pts.append((k+1,t))
        out.append(pts)
    return out

def constraints(data):
    # For a row's edges (k,x), eliminate its intercept from |x-a-bk|<=e.
    # The half-range of x-bk at any b is its minimum possible error.
    # Keep the highest intercept for every slope d of (x1-x2)+d*b <= 2e.
    pairs={0:F(0)}
    for line in data:
        for k,x in line:
            for j,y in line:
                d=j-k
                pairs[d]=max(pairs.get(d,F(x-y)),F(x-y))
    return pairs
def feasible(data,e):
    C=constraints(data);e=F(e)
    if C[0]>2*e:return None
    lo=max([F(0)]+[(2*e-a)/d for d,a in C.items() if d<0])
    hi=min((2*e-a)/d for d,a in C.items() if d>0)
    return (lo,hi) if lo<=hi else None
def best(data):
    # Exact worst-case fit from the upper envelope of finitely many straight lines.
    C=constraints(data)
    candidates={F(0)}|{(u-v)/(j-i) for (i,u),(j,v) in combinations(C.items(),2)}
    error=min(max(a+d*b for d,a in C.items())/2 for b in candidates if b>=0)
    return error,feasible(data,error)
def fit(label,data):
    e,span=best(data)
    print(f'{label}: least tolerance {e} = {float(e):.4f}. Optimal period {show(span)}.')
    for tol in (F(1,2),F(1),F(2)):
        print(f'  Under +/- {tol} day: {show(feasible(data,tol))}')
def summary():
    P=bars();R=bars('dotted')
    print('JOB 54 / day-grid boundaries. Zero is the first weekly column left edge.')
    for item in P:
        for name,A in [('Plan',P),('Reported',R)]:
            r=A[item]
            spans=[t-s for s,t in r]
            gaps=[b[0]-a[1] for a,b in zip(r,r[1:])]
            print(item,name,r,'spans',spans,'internal gaps',gaps,'sum of spans',sum(spans),'elapsed',r[-1][1]-r[0][0])
        if item<7:
            print('  Report minus plan at left/right edges',[(s-a,t-b) for (s,t),(a,b) in zip(R[item],P[item])])
    print('Within-level separation, upstream finish minus downstream start. Positive means overlapping ink.')
    for name,A in [('Plan',P),('Reported',R)]:
        for a,b in ((4,5),(5,6),(4,6),(6,7)):
            print(name,a,b,[x[1]-y[0] for x,y in zip(A[a],A[b])])
    print('42 + 2 = 13 + 16 + 15 for concrete. Late start + marked columns + gaps = elapsed from scheduled start to reported finish.')
    assert all(sum(t-s for s,t in P[j])==42 for j in (4,5,6))
    for label,A in [('Solid',P),('Dotted',R)]:
        for mode in ('both','start','finish'):fit(label+' 4,5,6 '+mode,series(A,kind=mode))
        fit(label+' 4,5,6,7 all visible edges',series(A,(4,5,6,7)))
        fit(label+' 4,5,6,7 first three floors only',series(A,(4,5,6,7),count=3))
    for label,x in [('Unrounded solid','solid'),('Unrounded dotted','dotted')]:
        fit(label+' 4,5,6',series(bars(x,False)))
    print('Unrounded spans from independent outer edges')
    for item,t in bars('solid',False).items():print(item,round(float(t[-1][1]-t[0][0]),5))
    print('Uniform work-date tests. Eligible dates counted in half-open intervals. Zero = Sunday in 1926 mapping.')
    assert date(1926,9,12).weekday()==6
    for size in range(4,8):
        hits=[]
        for included in combinations(range(7),size):
            counts=[sum(day%7 in included for day in range(s,t)) for j in (4,5,6) for s,t in P[j]]
            if len(set(counts))==1:
                hits.append(('/'.join('Sun Mon Tue Wed Thu Fri Sat'.split()[w] for w in range(7) if w not in included),counts[0]))
        print(size,'eligible dates in seven. (Excluded columns, count per interval)',hits)
    print('Dates of report boundary and target when anchored to Saturday 27 Nov 1926, right edges, not event dates.')
    for k in (70,72,77):print(k,date(1926,9,11)+timedelta(days=k))

def messina():
    data=read('messina.csv');R=data[:-1];wk=data[-1]
    assert len(R)==6
    print('MESSINA / six daily reports. A blank is unknown.')
    for k in list(wk)[1:]:
        counts=[int(r[k]) for r in R if r[k]]
        print(k,len(counts),'entered. Sum of entries',sum(counts) if counts else 'none','weekly entry',wk[k] or 'blank')
    c=0;need=[]
    for r in R:
        c+=int(r['enclosing'])-int(r['frame_2'])
        need.append(c)
    print('Cumulative excess of enclosing over second framing',need)
    print('Minimum opening lead subject only to non-negative end-of-day balances',max(need))
    print('Net change from daily entries',-need[-1], 'from printed totals',int(wk['frame_2'])-int(wk['enclosing']))
    # If one frame figure alone were five too high, the net balance would fall by 16.
    alt=[[n+5*int(i>=j) for i,n in enumerate(need)] for j in range(6)]
    print('Hypothetical single correction in date order, minimum initial leads',[max(v) for v in alt])
    # Every possible redistribution of five downward corrections (including more than one day).
    from itertools import combinations_with_replacement
    multicase=[[n+sum(k<=i for k in locations) for i,n in enumerate(need)] for locations in combinations_with_replacement(range(6),5)]
    print('Nonnegative distributions of five downward corrections:',len(multicase),
          'range of lower bounds',min(map(max,multicase)),max(map(max,multicase)))
    print('Printed lead at week-end would require at least',176-160,'before the week on totals alone.')
    print('Effort headcounts under rival groupings',50*4,4*50)

def project(x,ticks):
    for m,(left,right) in enumerate(zip(ticks,ticks[1:]),4):
        if left<=x<=right:
            return (date(1930,m,1)-date(1930,4,1)).days+F((x-left)*calendar.monthrange(1930,m)[1],right-left)
    raise ValueError(x)
def steel():
    print('NEW YORK / ERECTION PLANS. Each series represents one plan. Tier centres only.')
    A=(775,858,946,1031,1122,1212,1300);B=(229,355,487,607,733,870,982,1115)
    R=read('steel_tiers.csv')
    def arr(key,ticks):
        return {int(r['tier']):project(int(r[key]),ticks) for r in R}
    H=arr('record_erect_x',A); M=arr('figure3_steel_x',B)
    L=arr('figure3_lower_x',B); U=arr('figure3_upper_x',B)
    for z in R:
        t=int(z['tier'])
        assert abs(float(M[t]-H[t])-float(z['model_minus_record_days']))<.00501
        for s,q in [(H,'record'),(M,'figure3')]:
            assert (date(1930,4,1)+timedelta(days=math.floor(s[t]+F(1,2)))).isoformat()==z[q+'_nearest_date']
    def span(Y,a,b): return Y[b]-Y[a]
    for i,j in [(4,40),(1,44)]:
        print('Tiers',i,'to',j,'historic / later')
        for t in (i,j):print('  tier',t,'days from Apr 1',float(H[t]),float(M[t]))
        h=span(H,i,j); m=span(M,i,j)
        print('  Span',float(h),float(m),'difference',float(m-h),'days. Four-corner tolerance floor',float((m-h)/4))
        print('  Minimal max error if the two calendars differ only by translation, otherwise unrestricted.',
              float(max(M[t]-H[t] for t in range(i,j+1))-min(M[t]-H[t] for t in range(i,j+1)))/4)
        n=range(i,j+1)
        hp=[(t,H[t]) for t in n]; mp=[(t,M[t]) for t in n]
        for k,q in [('Historical drawing',[hp]),('2010 figure',[mp]),('Common spacing, separate offsets',[hp,mp])]:
            e,b=best(q)
            print(' ',k,'least maximum error',float(e),'at b',show(b),'b if +/-3 days',show(feasible(q,3)))
    print('All eight 36-step windows. Difference in elapsed days:',
          [round(float(span(M,i,i+36)-span(H,i,i+36)),3) for i in range(1,9)])
    for move in [0,1,2]:
        stress=L[40-move]-U[4+move]
        print('Move later band inward',move,'tier(s) each end, take inside edges, less historical span, less 4 x 3 days',
              round(float(stress-span(H,4,40))-12,4))
def dessau():
    z=[(i,int(r['grid_boundary'])) for i,r in enumerate(read('dessau_blocks.csv'))]
    print('DESSAU / successive block boundaries. Not multi-trade measurements.')
    print(z,'successive steps',[b-a for (i,a),(j,b) in zip(z,z[1:])])
    fit('Seven boundaries', [z])

def money_and_dates():
    from decimal import Decimal as D
    print('GILLETTE AND HILL / conditional whole-floor example')
    work=[5*7,10*7,5*7,14*7]
    assert work==[35,70,35,98] and 4*7/2==14
    print('Worker-days',work,'minimum whole-floor interval',4*7//2,'steel labour implied',D(work[2])*D("2.25"),'printed 86')
    print('JOB 54 / five selected labour rows. Dollars are nominal.')
    costs=read('job54_labour.csv')
    totals=[0,0,0]
    for x in costs:
        a=int(x['estimate_usd']); b=int(x['probable_final_usd'])
        printed=int(x['printed_saving_usd'] or 0)-int(x['printed_overrun_usd'] or 0)
        assert printed==a-b or (a,b,printed)==(700,880,180)
        totals=[u+v for u,v in zip(totals,[a,b,a-b])]
        print(x['work'],a,b,'calculated difference',a-b,'position in print implies',printed,'running difference',totals[-1])
    assert totals==[8352,6809,1543]
    assert 700*D('1.48')==1036
    print('Five-row budget, projected cost, difference',totals)
    print('Formwork overrun subtotal in print 792. Other visible overruns 106 + 2 + 494 + 10 require a further',792-106-2-494-10)
    fee_net=218230-15000-12352
    print('Preliminary estimate less builder and architect',fee_net,'difference from working budget',fee_net-179593)
    assert fee_net==190878 and fee_net-179593==11285
    print('NEW YORK / elapsed days. Positive savings mean finishing early. Package matching is conditional.')
    rows=read('leading_trades.csv')
    dt=date.fromisoformat
    diffs=[]
    for z in rows:
        act,expected,reference,model=[dt(z[k]) for k in ['reported_1930','contractor_target','reference_2010','reconstructed_2010']]
        diffs.append((expected-act).days)
        print(z['work'],'printed gain',z['printed_days_saved'],'calendar gain',diffs[-1],'model less reference',(model-reference).days)
    assert diffs==[12,4,45,18]
    print('Calendar gain if steel target were 1 September',(date(1930,9,1)-dt(rows[0]['reported_1930'])).days)
    print('Last forms 22 Oct less reference pour',(date(1930,10,22)-dt(rows[1]['reference_2010'])).days)
    print('Positive splits of 39 people over two labelled locations',len(range(1,39)))
    start=date(1930,3,17);opening=date(1931,5,1);hyp=date(1929,11,1)
    for target in [date(1929,10,1),hyp,date(1930,1,22),start,*[date(1931,4,d) for d in (11,20,24)],opening]:
        print('From derrick to',target,(target-start).days)
    print('Demolition to opening',(opening-date(1929,10,1)).days)
    print('Illustrative full interval',(opening-hyp).days,'fraction removed when shifting start',round((start-hyp)/(opening-hyp),6))
    print('NEW YORK / hypotheses about what 43 million included, not matched outturns')
    base=D('43000000');plot=D('14000000');structure=D('27578610.80')
    for label,cost in [('Printed comparison',D('24700000')),('Court original structure',structure),('Gross site and structure before leases',plot+structure)]:
        print(label,cost,'difference',base-cost,'percentage',round(100*(base-cost)/base,5))

if __name__=='__main__':
    summary()
    messina()
    dessau()
    steel()
    money_and_dates()
