"""Independent exhaustive tree and decoder comparisons. No dependencies."""
from collections import defaultdict
from itertools import combinations, permutations
from functools import lru_cache
from fractions import Fraction as F
from decoder import certify, viable_edges

@lru_cache(None)
def size(tree):
    return 1 if not tree else size(tree[1])+size(tree[2])

@lru_cache(None)
def shape(tree):
    if not tree: return '*'
    return '('+''.join(sorted(map(shape,tree[1:])))+')'

def information(tree):
    events={}
    def walk(t,parent):
        if not t: return
        events[t[0]]=(parent,size(t[1]),size(t[2]))
        walk(t[1],t[0]);walk(t[2],t[0])
    walk(tree,None)
    n=len(events)+1
    active=[1]*n
    rows=[tuple(active)]
    parents=[]
    for j in range(1,n):
        parent,a,b=events[j]
        if parent is not None: parents.append(parent)
        active.remove(a);active.remove(b)
        active.append(a+b)
        rows.append(tuple(sorted(active)))
    return tuple(rows),tuple(parents)

def trees(n):
    # Forest identity is the full ranked syntax tree. Unlabelled leaves
    # are empty tuples. No matching or decoder assumptions enter here.
    stage={((),)*n}
    for j in range(1,n):
        out=set()
        for forest in stage:
            for l,m in combinations(range(len(forest)),2):
                new=[t for i,t in enumerate(forest) if i!=l and i!=m]
                new.append((j,forest[l],forest[m]))
                out.add(tuple(sorted(new)))
        stage=out
    return [f[0] for f in stage]

def samples(h):
    # Event j occurs exactly at depth 1/2 + j/(8n).
    # Each active block of size b has area b*x/n at depth x.
    n=len(h[0])
    result=[(F(1),[(F(0),)]*n)]
    for j,row in enumerate(h):
        x=F(1,2)+F(j,8*n)
        result.append((1-x,[(x*a/n,) for a in row]))
    return result+[(F(0),[(F(1),)])]

def matching_check():
    cases=0
    for n in range(4):
        v=set(range(n))
        for mask in range(1<<(n*n)):
            edges={(i,j) for i in v for j in v if mask&(1<<(n*i+j))}
            matches=[set(enumerate(p)) for p in permutations(range(n))
                     if set(enumerate(p))<=edges]
            gold=set().union(*matches) if matches else None
            assert viable_edges(v,v,edges)==gold
            cases+=1
    return cases

def main():
    print("All bipartite graphs of orders 0-3 checked against permutations:",matching_check())
    print(" n    ranked   records   ambiguous   shape-ambiguous   parent sets")
    totals=[0]*5
    for n,expected in enumerate([1,1,2,5,16,61,272,1385,7936],2):
        alltrees=trees(n)
        assert len(alltrees)==expected
        classes=defaultdict(list);shapes=defaultdict(set)
        for t in alltrees:
            obs,par=information(t)
            classes[obs].append(par)
            shapes[obs].add(shape(t))
        ambiguous=diff=checks=0
        for obs,par in classes.items():
            assert len(par)==len(set(par))
            true=tuple(frozenset(col) for col in zip(*par))
            result=certify(samples(obs))
            assert result.parents==true,(obs,true,result)
            assert (result.status=='certified')==(len(par)==1)
            checks+=len(true)
            ambiguous+=len(par)>1
            diff+=len(shapes[obs])>1
        row=[len(alltrees),len(classes),ambiguous,diff,checks]
        totals=[a+b for a,b in zip(totals,row)]
        assert bool(ambiguous)==(n>=5) and bool(diff)==(n>=9)
        print("%2d %9d %9d %11d %17d %13d"%(n,*row))
    print("Totals:",*totals)
    print("Every candidate-parent set equalled its exhaustive counterpart.")
if __name__=='__main__': main()
