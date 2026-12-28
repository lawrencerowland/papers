"""Independent exact arithmetic checks. These cannot verify the geometric construction."""
from fractions import Fraction as F
from itertools import product

def check(p, label):
    if not p:
        raise SystemExit("Failed: "+label)

def ascent(h):
    return sum(max(0,y-x) for x,y in zip(h,h[1:]))

def variation(h):
    return sum(abs(y-x) for x,y in zip(h,h[1:]))

def outward(n,a):
    result=[F(800)]
    for i in range(n):
        result.append(800-F(n+i,100*n))
        result.append(800-F(2*n+2*i+1,200*n)-a)
    return result+[800-F(1,50),F(400)]

# Doubling elevations changes the summits and the pass.
check(2*(412-400)==24 and (2*800,2*400)!=(800,400),"vertical rescaling")
for n,a in [(1,F(6)),(100,F(6)),(101,F(1,200)),(3,F(1,100000))]:
    p=outward(n,a)
    h=p+p[-2::-1]
    bound=400+2*n*a-F(1,100)
    check(ascent(h)>=bound,"sampled dips")
    check(variation(h)==2*ascent(h),"level endpoints")
    if 200*n*a>=1:
        check(ascent(h)==bound,"resolved rise per pulse")
    if n==100:
        check(bound==F("1599.99"),"hundred")
check(400+2*100002*F(1,200)-F(1,100)==F("1400.01"),"centimetre and a kilometre")
matrix=((400,424),(424,400),(412,412))
check(max(map(min,zip(*matrix)))==400 and min(map(max,matrix))==412,"choice order")
for w,A,p,q in product(range(-3,4),repeat=4):
    check(abs(w-A)+abs(A-p)+abs(w-q)>=2*A-p-q,"gate inequality")
# Exact dimensionless checks, separate from the Lean proof for all real inputs.
for t in [F(1,2),F(400,801),F(4,9),F(1,100),F(1,10**9)]:
    for u in [F(i,100) for i in range(101)]:
        z=5*t*u/4+t/320
        check(u*u+(1-z)**2 > (1-t*(1-u))**2,"clearance")
check(425**2+(F(".81")*800)**2<800**2 and 500**2*2<800**2,"gradient slack")
for L,η in product([F("800.0001"),801,900,40000],[F(1,10**6),F(1,10**10)]):
    R=1-(800+4*η)/L
    check(0<R<1 and L*R-η+800-6*η==L-11*η,"two half-walks")
    for i in range(11):
        X=F(i,10)
        c=min(F(4005,10),(400+F(L)/2)/2)
        check(400<c<L/2 and 800-4*η-c*X + c*X-2*η==800-6*η,"late entry")
# A rational opening with J = 221. Both bent walks progress in both coordinates.
c=F(1,221)-1
s=F(21,221)
beta=s/(-c)
check(c*c+s*s==1 and s*s/(1-c*c)==1 and 0<beta<F(1,8),"clear direction")
def warp(x):
    return min(1-x*x,3*x*x)
xs=[F(j,100) for j in range(-100,101)]
for sign in [-1,1]:
    ys=[x+sign*beta*warp(x) for x in xs]
    grid=F(0)
    for x,u,y,v in zip(xs,xs[1:],ys,ys[1:]):
        check(0<v-y and abs((v-y)-(u-x))<=6*beta*(u-x),"track speed")
        if F(1,2)<=abs(x)<1:
            check((x*x-1)*s==sign*c*(y-x),"opening alignment")
        grid+=abs(u-x)+abs(v-y)
    check(grid==4 and ys[0]==-1 and ys[-1]==1,"equal shortest grid length")
    check(ys[50]!=xs[50],"off the Euclidean diagonal")
for n in [1,100,1000,10**6]:
    delta=F(1,n+1)
    a=delta/2
    k=(n+1)**2
    check(400+2*k*a-F(1,100)>400+n,"shrinking heights with growing climb")
for e in [F(1,100),F(1,2),F(1)]:
    check(abs(1+e)+abs(1-e)==2 and (1+e)**2+(1-e)**2>2,"two rulers")
# Two equal length options and a sample of exchange rates.
costs = ((400,412),(412,400))
check(max(min(col) for col in zip(*costs)) == 400, "map first")
check(min(max(row) for row in costs) == 412, "walk first")
for n in (0,9,99,999,9999):
    r=F(1,n+1)
    for D in (2,F(19,7),4):
        for weight in (0,F(1,37),10**9):
            corner=D+400*weight
            candidates=[(D+r,400),(D+r/3,401),(D,401+n)]
            optimum=min(d+weight*b for d,b in candidates)
            check(corner <= optimum <= corner+r, "horizontal shift")
            for b in (400,401,1000+n):
                time=min(t for t,c in candidates if c<=b)
                check(D<=time<=D+r,"fixed climb budget")
# Fix a gap, shrink both error budgets, and allow the angular factor to steepen.
for n, M in product((0,99,999,10**5), (F(0),F(1,2),F(12),F(10**5))):
    r=F(1,n+1)
    K=F(1+n**3)
    a=min(F(1,2),r/2,F(1)/(1+K))
    k=-(-(M+1)//(2*a))
    check(k>=1 and M+1<=2*k*a<=M+2,"frequency window")
    check(a*K<=1 and 2*a<=r and 400+2*k*a-F(1,100)>400+M,"controlled gap")
    check(F("0.36")*F("2.7")<1 and F("2.2")**2+2 < F("2.7")**2,"local radius bound")
# Exact one-dimensional equality in the half-variation estimate.
pulse=[0,F(1,4),0,F(1,4),0]
check(2*ascent(pulse)==variation(pulse)==1, "endpoint correction")
# Upper certificates work entirely in rational arithmetic.
u=F("1.414214")
v=F("0.07522")
check(2 < u*u and 4*u/1000+F(1,1000)**2 < v*v, "rational bridge bound")
check(200+250*(2*u+F(1,1000))+500*v < 945, "one metre allowance")
for L, d in product([801,900,1000,10000],[F(283,100),F(3)]):
    savings=L*d/2-400
    for u in (0, savings/3, savings/2, savings):
        # The first walk has exactly half its saving on either side.
        keep=min(savings/2, max(u,savings-u))
        check(L*d/2-keep == 200+L*d/4, "choose the order after cutting")
print("Independent exact arithmetic and choice-order cases passed.")
