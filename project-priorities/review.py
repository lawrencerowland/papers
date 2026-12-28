"""The opportunity cost of setting project priorities.  Economics, 28 December 2026.

Python 3.10+ and the standard library. No files are written.
  python3 -IB review.py              # one pinned METR file
  python3 -IB review.py --runs runs.jsonl
  python3 -IB review.py --paper paper.md  # Table B1 instead
Supply both arguments to verify every row against the original. No models run.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
from hashlib import sha256
import json
from itertools import combinations_with_replacement, product
from pathlib import Path
import re
from urllib.request import urlopen

REV = '52cb829c7a2efb2d659285c4b1768d191d97f8d2'
URL = (
    'https://raw.githubusercontent.com/METR/eval-analysis-public/'
    + REV
    + '/reports/time-horizon-1-1/data/raw/runs.jsonl'
)
HASH = '609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd'


def show(*xs):
    return ' '.join(f'{float(x):.6f}' for x in xs)


def fetch(path):
    if path:
        raw = path.read_bytes()
    else:
        with urlopen(URL, timeout=90) as r:
            raw = r.read()
    if sha256(raw).hexdigest() != HASH:
        raise ValueError('Use the exact March METR file specified in URL.')
    data = [json.loads(line) for line in raw.splitlines()]
    assert len(data) == 24008
    return data


def from_paper(path):
    """Read Table B1a–c in paper.md. Keep each numerator and denominator."""
    pattern = re.compile(r'\s*(?:\|\s*\d+/\d+\s*){6}\|\s*\d+\s*\|\s*')
    rows = []
    count = 0
    for line in path.read_text(encoding='utf-8').splitlines():
        if not pattern.fullmatch(line):
            continue
        *record, tasks = map(int, re.findall(r'\d+', line))
        assert 1 <= tasks <= 170
        rows.extend([tuple(record)] * tasks)
        count += 1
    assert count == 65, 'Expected 65 count records in Table B1'
    verify(rows)
    return rows


def verify(rows):
    assert len(rows)==170 and len(set(rows))==65
    # Check the joint counts too. Swapping GPT columns between two tasks
    # could change the ranking while preserving every overall pass rate.
    canonical = ''.join(','.join(map(str, row)) + '\n' for row in sorted(rows))
    assert sha256(canonical.encode('ascii')).hexdigest() == (
        '71607a59c0ba2ab65a189c590d25c09f82dbc69af20c48c5ea2c8abed3b1f617'
    ), 'The joint task counts differ from the pinned METR panel.'
    assert list(map(sum,zip(*rows)))==[249,1009,670,814,125,812,825,1021,174,1029,934,1153]
    assert sum(sum(r[1::2]) for r in rows)==5838


OLD = ('Claude 4 Opus (Inspect)', 'GPT-5 (Inspect)')
BASE = ('Claude Opus 4.5 (Inspect)', 'GPT-5.1-Codex-Max (Inspect)')
LATE = ('Claude Opus 4.6 (Inspect)', 'GPT-5.3-Codex')
UPDATE = ('GPT-5.2',)
ONE = F(1)


def panel(data, names):
    """Match task id AND version. An entry is a Claude failure or a GPT success."""
    tasks = defaultdict(lambda: defaultdict(list))
    ids = set()
    for r in data:
        if r['alias'] in names:
            assert not r['cloned'] and r['run_id'] not in ids
            assert r['score_binarized'] in (0, 1)
            ids.add(r['run_id'])
            tasks[r['task_id']][r['alias']].append(r)
    counts, family = {}, {}
    dates = {}
    for key, records in sorted(tasks.items()):
        if not all(name in records for name in names):
            continue
        versions = {r['task_version'] for rr in records.values() for r in rr}
        if len(versions) != 1:
            continue
        fam, = {r['task_family'] for rr in records.values() for r in rr}
        row = []
        for name in names:
            col = records[name]
            value = int(name.startswith('GPT'))
            row.extend((sum(r['score_binarized'] == value for r in col), len(col)))
            start, end = dates.get(name, (float('inf'), 0))
            dates[name] = (min(start, min(r['started_at'] for r in col)),
                           max(end, max(r['completed_at'] for r in col)))
        counts[key], family[key] = tuple(row), fam
    print(len(counts), 'versions in', len(set(family.values())), 'families')
    for i, name in enumerate(names):
        first, last = dates[name]
        print(name, sum(v[2*i+1] for v in counts.values()), *(
            datetime.fromtimestamp(t/1000, timezone.utc).date() for t in (first, last)))
    return counts, family, dates


def jobs(rows, surprise=F()):
    """First two coordinates are old pass rates for GPT and Claude respectively.
    The next two are the chance of a claim and success conditional on a claim."""
    return [(F(y, b), 1-F(x, a), F(u,c) if u else surprise, F(v,d))
            for x, a, y, b, u, c, v, d in rows]


def dist(group):
    """M[j] = probability of j failures. W[j] = unconditional probability-weighted
    sum of their second-pass chances on outcomes with exactly j failures."""
    mass, wins = [ONE], [F()]
    for f, h in group:
        mass.append(F())
        wins.append(F())
        for j in reversed(range(len(mass))):
            mass[j] *= 1-f
            wins[j] *= 1-f
            if j:
                wins[j] += f * (wins[j-1] + h * mass[j-1])
                mass[j] += f * mass[j-1]
    assert sum(mass) == 1
    return mass, wins


def capacity(z, mode='list', cap=12):
    """Return expected extra completions at every capacity from zero to cap.
    Process groups of equal scores in order. Within each group, break ties
    uniformly at random. All calculations use rational arithmetic."""
    grouped = defaultdict(list)
    for g, a, f, h in z:
        if not f:
            continue
        key = {'list': g, 'tie': (g, a), 'zero': (g, a if g==0 else 0),
               'rates': h, 'draw': 0}[mode]
        grouped[key].append((f,h))
    before = [ONE]
    marginal = [F()] * (cap+1)
    for key in sorted(grouped, reverse=True):
        mass, wins = dist(grouped[key])
        after = [F()] * min(cap+1, len(before)+len(mass)-1)
        for i, p in enumerate(before):
            if not p:
                continue
            for j, q in enumerate(mass):
                if not q:
                    continue
                after[min(cap,i+j)] += p*q
                if j and wins[j]:
                    for k in range(i+1, min(cap, i+j)+1):
                        marginal[k] += p*wins[j]/j
        before = after
    ans = [sum(marginal[:m+1]) for m in range(cap+1)]
    assert sum(before)==1 and all(0 <= x <= 1 for x in marginal)
    return ans


def compare(z, name, cap=12):
    left, right = capacity(z, cap=cap), capacity(z, 'tie', cap)
    print(name, 'capacity, usual, tie less one place, tie at full capacity, net gain')
    for m in [6,8,10]:
        print(m, show(left[m], right[m-1], right[m], right[m-1]-left[m]))
    return left, right

def lists(rows, surprise=F()):
    # Six task records: first two, middle two, last two. The draw is the same
    # in both arms. Only the vintage of the priority scores changes.
    old = jobs([r[:4]+r[8:] for r in rows], surprise)
    current = jobs([r[4:] for r in rows], surprise)
    assert [j[2:] for j in old] == [j[2:] for j in current]
    return old, current


def update(rows, surprise=F(), cap=12):
    z, y = lists(rows, surprise)
    return capacity(z, 'tie', cap), capacity(y, 'tie', cap)


def update_table(rows, label, cap=12, surprise=F()):
    a, b = update(rows, surprise, cap)
    print(label, len(rows), 'versions. Keep, update at cost, precompute, gross, displaced, net')
    for m in [6,8,10]:
        print(m, show(a[m], b[m-1], b[m], b[m]-a[m], b[m]-b[m-1], b[m-1]-a[m]))
    return a,b


def by_count(z, capacities):
    """Retain total requests as well as expected completions (Appendix B.6).
    v[m][i] is the contribution from outcomes with i requests, not yet
    divided by their probability. Groups are in the order used by capacity."""
    grouped=defaultdict(list)
    for g,c,f,h in z:
        if f:
            grouped[g,c].append((f,h))
    p=[ONE]
    v={m:[F()] for m in capacities}
    for key in sorted(grouped,reverse=True):
        mass, wins=dist(grouped[key])
        n=len(p)+len(mass)-1
        q=[F()]*n
        u={m:[F()]*n for m in v}
        for i,prob in enumerate(p):
            if not prob:
                continue
            for j,w in enumerate(mass):
                if not w:
                    continue
                q[i+j]+=prob*w
                for m in capacities:
                    u[m][i+j]+=v[m][i]*w
                    if i<m and j:
                        u[m][i+j]+=prob*wins[j]*min(j,m-i)/j
        p,v=q,u
    total=capacity(z,'tie',max(capacities))
    assert sum(p)==1 and all(sum(v[m])==total[m] for m in v)
    return p,v


def flexible(rows):
    """Two demand patterns at identical task-level risks. The fee is paid
    in advance for the right to use the list. There is no charge on use."""
    a,b=lists(rows)
    mean=sum(r[2] for r in a)+F(133,50)
    print('Average G3 on the 133 jobs',show(sum(r[3] for r in b if not r[2])/133))
    print('Mean calls per round',show(mean))
    for label,states in [('Separate',[(F(1,50),ONE)]),
                         ('Waves',[(F(),F(4,5)),(F(1,10),F(1,5))])]:
        assert sum(rate*w for rate,w in states)==F(1,50)
        contributions={m:[[F()]*4 for _ in range(len(rows)+1)] for m in (6,10)}
        for rate,w in states:
            old,new=lists(rows,rate)
            prob,a=by_count(old,(6,10))
            q,b=by_count(new,(5,6,9,10))
            assert prob==q
            for m,results in contributions.items():
                for i,cell in enumerate(zip(prob,a[m],b[m-1],b[m])):
                    results[i]=[prior+w*x for prior,x in zip(results[i],cell)]
        def combine(group):
            return tuple(map(sum,zip(*group)))
        for m,all_counts in contributions.items():
            assert sum(i*t[0] for i,t in enumerate(all_counts))==mean
            coarse=[combine(all_counts[:31]),combine(all_counts[31:])]
            print(label,m,'class, probability, old, team, office')
            for name,(q,x,y,z) in zip(['All','Up to 30','Above 30'],[combine(all_counts),*coarse]):
                print(name,show(q,x/q,y/q,z/q))
            fees=[]
            for classes in ([combine(all_counts)],coarse,all_counts):
                without=sum(max(x,y) for q,x,y,z in classes)
                with_access=sum(max(x,y,z) for q,x,y,z in classes)
                fees.append(1000*(with_access-without))
            print('Fee limits (pounds): fixed, split, exact',show(*fees))
            expected={('Separate',6):[172,172,186],('Separate',10):[393,318,318],
                      ('Waves',6):[306,325,331],('Waves',10):[175,53,74]}
            assert list(map(round,fees))==expected[label,m]
            if label=='Waves' and m==10:
                p,x,y,z=coarse[0]
                q,l,t,o=coarse[1]
                assert z>y>x and l>max(t,o,9*q)
                print('Gain, split without office, pounds',show(1000*(y+l-max(x+l,y+t))))


def bounds(rows):
    """Independent tasks. Free dependence of attempts on a task. Conditional
    admission probabilities are invariant to that dependence. Conditional
    second success is the only variable, and the comparison is linear in it."""
    pairs = lists(rows)
    ranges = [[[F(),F()] for _ in range(3)] for _ in range(3)]
    gains = []
    for j, (_,_,f,h) in enumerate(pairs[0]):
        if not f or not h:
            gains.append([F()]*3)
            continue
        terms = []
        for z in pairs:
            # Only j can earn a success. The other tasks can still take places.
            v = [(g,c,t,int(i==j)) for i,(g,c,t,u) in enumerate(z)]
            terms.append(capacity(v,'tie'))
        ds = []
        lo,hi = max(0,f+h-1)/f, min(f,h)/f
        for k,m in enumerate([6,8,10]):
            d = terms[1][m-1]-terms[0][m]
            ds.append(d*h)
            gross = terms[1][m]-terms[0][m]
            time = terms[1][m]-terms[1][m-1]
            for band,coefficient in zip(ranges[k], (d,gross,time)):
                band[0] += min(coefficient*lo,coefficient*hi)
                band[1] += max(coefficient*lo,coefficient*hi)
        gains.append(ds)
    a,b = update(rows)
    for k,m in enumerate([6,8,10]):
        value = sum(g[k] for g in gains)
        net,gross,time = ranges[k]
        assert value==b[m-1]-a[m] and net[0]<=value<=net[1]
        assert gross[0]<=b[m]-a[m]<=gross[1] and time[0]<=b[m]-b[m-1]<=time[1]
        print('Within-task range net, gross, time',m,show(*net,*gross,*time))
        if m<10:
            assert min(gross[0],time[0])>F(1,5)
        else:
            assert time[1]<F(1,5) and net[0]>0
    return gains


def comparisons(rows):
    verify(rows)
    print('Number of first requests',show(sum(j[2] for j in lists(rows)[0])))
    a,b=update_table(rows, 'Main comparison', len(rows)+1)
    print('All capacities giving a strict gain with updating, paying one place',
          [m for m in range(1,len(a)) if b[m-1]>a[m]])
    assert [round(1000*(b[m-1]-a[m])) for m in (6,8,10)]==[-182,99,180]
    for m, expected in zip((6,8,10), (425,319,88)):
        fee = b[m]-max(a[m],b[m-1])
        assert round(1000*fee)==expected
        print('Office ceiling',m,show(fee))
    assert [m for m in range(1,len(a)) if b[m-1]>a[m]]==list(range(8,28))
    # The first record is deliberately kept out of the second screen.
    cut1 = [r for r in rows if r[0]!=r[1] or r[2]]
    cut2 = [r for r in rows if r[4]!=r[5] or r[6]]
    assert (len(cut1),len(cut2))==(146,149)
    update_table(cut1, 'Screen on oldest pair')
    update_table(cut2, 'Screen on middle pair')
    for risk in (F(1,100),F(15,1000),F(2,100)):
        update_table(rows, 'All-pass jobs now fail with probability '+str(risk), surprise=risk)
    print('Task counts for calculations in the text',
          len([r for r in rows if r[8]]), len([r for r in rows if not r[8]]))
    flexible(rows)
    g = bounds(rows)
    print('Original tie-breaking exercise in the appendix')
    _,y = lists(rows)
    c,d = compare(y,'Tie exercise')
    assert d == b[:len(d)]
    compare(lists(cut2)[1], 'screened')
    for risk in (F(1,100),F(15,1000)):
        compare(lists(rows,risk)[1], 'First-failure risk on previously all-pass jobs '+str(risk))
    return g


def empirical(data, printed):
    counts, family, dates=panel(data, OLD+BASE+LATE)
    rows=list(counts.values())
    assert len(rows)==170 and len(set(family.values()))==49
    for first,second in ((OLD,BASE),(BASE,LATE)):
        assert max(dates[x][1] for x in first) < min(dates[x][0] for x in second)
    if printed:
        assert Counter(rows)==Counter(printed)
        print('All task counts and multiplicities agree.')
    terms = comparisons(rows)
    pair=['multiarmed_bandit/explore_first','munge_data/trajectories']
    ids=[list(counts).index(name) for name in pair]
    for name in pair:
        print('A change of order',name,*counts[name])
    for z in lists(rows):
        for j in ids:
            altered=[(g,c,ONE if i in ids else t,int(i==j))
                     for i,(g,c,t,h) in enumerate(z)]
            q=capacity(altered,'tie')
            print('Admission when both apply, capacities 5,6,9,10',show(q[5],q[6],q[9],q[10]))
    z=lists(rows)[1]
    value=capacity([(g,c,t,h if i in ids else 0)
                    for i,(g,c,t,h) in enumerate(z)], 'tie')
    print('Their share of the lost attempt at 6 and 10',show(value[6]-value[5],value[10]-value[9]))
    for j,m in enumerate([6,8,10]):
        print('Largest contributions in absolute value at',m)
        for name,x in sorted(zip(counts,terms),key=lambda t:abs(t[1][j]), reverse=True)[:4]:
            print(name,show(x[j]))
    omit, office=[],[]
    for name in sorted(set(family.values())):
        a,b = update([r for n,r in counts.items() if family[n]!=name])
        office.append(tuple(b[m]-max(a[m],b[m-1]) for m in (6,8,10)))
        omit.append(tuple(b[m-1]-a[m] for m in [6,8,10]))
    for m,vals in zip([6,8,10],zip(*omit)):
        print('Omit each of',len(vals),'families',m,show(min(vals),max(vals)),
              'positive',sum(t>0 for t in vals))
    for m,vals in zip([6,8,10],zip(*office)):
        print('Office ceiling across omissions',m,show(min(vals),max(vals)))
    flips = [name for name, r in zip(sorted(set(family.values())), omit) if r[1]<0]
    print('Families reversing the eight-place gain when omitted', flips)
    assert flips == ['backdoor_image_classifier']
    assert min(r[0] for r in office)>F(1,5)>max(r[2] for r in office)
    assert max(r[0] for r in omit)<0<min(r[2] for r in omit)
    recent, fam2, _ = panel(data, BASE+LATE)
    assert len(recent)==171 and len(set(fam2.values()))==50
    extra, = set(recent)-set(counts)
    assert recent[extra][4]==0 and all(recent[k]==v[4:] for k,v in counts.items())
    compare(jobs(recent.values()), 'Tie exercise on all four-system matches')
    old,_,_=panel(data, OLD+BASE)
    compare(jobs(old.values()),'Tie exercise on preceding generation')
    compare([v for v in jobs(old.values()) if any(v[:2])],'Preceding generation after screen')
    pooled,_,dt=panel(data, BASE+LATE+UPDATE)
    assert dt[UPDATE[0]][1]<min(dt[x][0] for x in LATE)
    compare(jobs([v[:8] for v in pooled.values()]),'Matched without additional information')
    compare(jobs([(x,a,y+g,b+t,u,c,v,d) for x,a,y,b,u,c,v,d,g,t in pooled.values()]),
            'Matched with the additional GPT record')

def decision(values, before, m, r):
    """values: expected ordered values following review. before: known ranking.
    Return baseline, specialist, separate review before fee, net and fee ceiling."""
    assert 0 <= r <= m <= len(values) == len(before)
    b, p, h = sum(before[:m]), sum(values[:m]), sum(values[:m-r])
    fee = p-max(b,h)
    assert fee == min(p-b,p-h)
    return b,h,p,h-b,fee


def account():
    v = [80]*5+[20]*5
    prior = [50]*10
    print('Time available, list, specialist, separate, change, maximum fee')
    for m in range(1,11):
        print(m,*decision(v,prior,m,1))
    assert decision(v,prior,2,1)==(100,80,160,-20,60)
    assert decision(v,prior,6,1)==(300,400,420,100,20)
    assert decision(v,prior,6,3)==(300,240,420,-60,120)
    # The worked example charges 20 once for recording, validates perfectly
    # on reuse, and weights the next date by 0.8.
    a=F(4,5)
    for ms in [(2,2),(6,6),(2,6,2)]:
        gains,prices=zip(*(decision(v,prior,m,1)[3:] for m in ms))
        payoff=[-a**j*(20+max(-gains[j],0))
                +sum(a**k*prices[k] for k in range(j+1,len(ms))) for j in range(len(ms))]
        print('Record once, by starting date',ms,show(*payoff),'or 0')
        if len(ms)==3:
            assert payoff[:2]==[F(72,5),F(112,5)]
    # A fixed procedure versus the freedom to respond to the hours.
    short, long = (decision(v,prior,m,1) for m in (2,6))
    fixed=[F(x+y,2) for x,y in zip(short,long)]
    assert fixed[:3]==[200,240,290] and fixed[2]-max(fixed[:2])==50
    assert fixed[4]==40 and fixed[2]-fixed[4]==250
    # Worked example with two tiers.
    multi=[100]*3+[40]*6+[10]*3
    band=[70]*6+[25]*6
    assert [decision(multi,band,m,1)[3] for m in [4,6,10,12]]==[20,-40,20,-10]
    # The audit bound. Empty slots count as zeros. A counterfactual
    # accepted success remains a success regardless of rank.
    n=0
    for m in range(1,10):
        for r,y,q in product(range(m+1),range(m+1),range(10)):
            best=min(m-r,y+q)
            assert best-y==min(m-y-r,q)
            n+=1
    print('Audit identities',n)
    # Check the single-interval conclusions and the fixed time-share result
    # on small discrete economies. These checks supplement the proofs.
    n=0
    for size in range(2,10):
        for vals in combinations_with_replacement(range(5),size):
            values=vals[::-1]
            mu=F(sum(vals),size)
            for r in range(1,size):
                gains,prices=zip(*(decision(values,[mu]*size,m,r)[3:]
                                   for m in range(r,size+1)))
                assert all(x+z<=2*y for x,y,z in zip(gains,gains[1:],gains[2:]))
                assert all(x>=min(max(prices[:j+1]),max(prices[j:]))
                           for j,x in enumerate(prices))
                n+=1
            for m in range(1,size//2+1):
                for k in range(m+1):
                    assert sum(values[:2*k])<=2*sum(values[:k])
    print('Fixed-cost examples',n)


def delay_example():
    """Rival reading in verification.md. Both jobs get done, but order
    changes delay costs. The office is less accurate than the specialist."""
    urgent, routine = 90, 10
    def losses(hours, review_hours):
        # Excess cost relative to serving the urgent job first without delay.
        wrong = (urgent - routine) * hours
        standing = wrong / 2
        specialist = (urgent + routine) * review_hours
        office = wrong / 4
        return standing, specialist, office, max(0, min(standing, specialist) - office)
    print('Delay example: old, specialist, office excess costs and maximum fee in pounds')
    for hours, pause, expected in [(2, F(1,2), (80,50,40,10)),
                                   (2, F(1,4), (80,25,40,0)),
                                   (1, F(1,2), (40,50,20,20))]:
        result = losses(F(hours), pause)
        assert result == expected
        print(show(*result))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions. Run without -O or -OO.')
    parser=argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--runs', type=Path, help='local copy of the pinned METR runs.jsonl')
    parser.add_argument('--paper', type=Path, help='read Table B1 in paper.md or compare it with --runs')
    args=parser.parse_args()
    account()
    delay_example()
    printed=from_paper(args.paper) if args.paper else None
    if args.runs or printed is None:
        empirical(fetch(args.runs),printed)
    else:
        comparisons(printed)
        print('Dates, family omissions, task names and other model panels require the raw file.')


if __name__=='__main__':
    main()
