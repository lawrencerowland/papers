"""Independent numerical checks for selected illustrations in Which hill are you on?

Run python3 stress.py with mpmath installed. The estimates are in metres
unless explicitly in map kilometres. This is a diagnostic, separate from
the Lean proofs. Subtract the background symbolically to avoid losing the
bump when both heights round to 400. Compare very flat readings in log odds.
"""
from mpmath import mp
mp.dps=95
q=mp.mpf
pi=mp.pi
u0=q('99.5')
gap=pi/199

def S(x):
    if x<=0: return q(0)
    if x>=1: return q(1)
    return 1/(1+mp.exp(1/x-1/(1-x)))

def B(x):
    return 400*S(x/2)+300*S(4*x)+100*S(x)-800*S(x-1)

def offset(u,k):
    # Signed distance in metres. All examples have k>64.
    x=1/k
    h=1-S(128*x-1)
    return (q('62.5')*h*S(99-u)*(1+S(98-u)/mp.sqrt(k))*mp.sin(mp.sqrt(k))
            if u<99 else 125*h*S(u-99)*mp.sin(k*u))

def W(r):
    return S(1-r*r)

def close(x,y,tol):
    assert abs(x-q(y))<=q(tol),(mp.nstr(x,30),y,tol)

def join():
    # The critical number is estimated numerically. The rational
    # certificate and its rigorous interval are in Water/Number.lean.
    def b(u): return 4*S(u-99)**2
    def T(x): return (1+mp.exp(1/x-1/(1-x)))/(x**-2+(1-x)**-2)
    def F(x,u): return T(x)**2-64*u*u*x*(b(u)-x)
    r=q('.11574561')
    a=q('99.32937313')
    z=q('99.32937314')
    slope=mp.diff(T,r)
    intercept=T(r)-r*slope
    assert intercept>q('187.98926') and intercept+b(a)*slope>q('12.83914')
    assert intercept*(intercept+b(a)*slope)>16*a*a*b(a)**2
    assert F(r,z)<0 and b(z)<q('.125')
    x,u=mp.findroot([F,lambda x,u:mp.diff(lambda y:F(y,u),x)],(r,a))
    assert a<=u<z and q('21.977500')<125*S(u-99)<q('21.977503')
    print('First transition',mp.nstr(u,20),'swing in metres',mp.nstr(125*S(u-99),17))

def bends():
    for n,cm in zip([2000,4000,8000,16000],['25.4','12.7','6.4','3.2']):
        close(mp.ceil(5*1000000/(pi**2*n))/10,cm,'1e-50')
    assert (2*pi*2000+pi/2)**-2*1e9<7
    assert 1000*u0/(512*pi)>60
    close(q(100000)/2048,'48.828125','1e-58')
    for u in map(q,['98','98.5','99.4']):
        for i in range(440,2551):
            X=q(i)/1000
            p=4*X*mp.sin(mp.sqrt(1000/X))
            assert abs(p-offset(u,1000/X))<=q('62.5')-4*X
    print('Turn bounds and common route checked')

def profile():
    h=(17*pi/6)**(-2)
    close(1000*h,'12.62','.005')
    L=9*pi/2
    K=4*L**2
    table=[(L**2,'5.003515','62.5','-37.3084','1.66e-19'),
           (K-q('.01'),'1.250894','.0111','-11.3968','1.31e-84'),
           (K,'1.250879','0','24.0543','1.31e-84'),
           (K+q('.01'),'1.250863','-.0111','37.6324','1.30e-84'),
           (9*L**2,'.555946','-62.5','-.8380','4.14e-193')]
    for u,nm in zip([q(98),q('99.4')],['163.1','37.5']):
        t=1/(20*pi+mp.asin((u-q('98.5'))/q('1.5')))
        assert t>q('.015')>h
        def reading(v): return W(q('0.375')+offset(v,1/h)/q('62.5'))
        diff=abs(reading(u)-reading(99))*B(h)*10**9
        close(diff,nm,'.05')
    for k,x,a,b,height in table:
        close(1000/k,x,'.0000005')
        close(offset(98,k),a,'.00005')
        close(offset(q('99.4'),k),b,'.00005')
        close(B(1/k)/q(height),'1','.004')
    close(mp.cos(q('.994')),'0.54534','.000005')
    print('Marker and five-line table checked')

def candidates():
    k=56*pi
    j=k+q('.005')
    close(1000/k,'5.6841051','.00000005')
    close(1000/j,'5.683944','.0000005')
    close(10**6*(1/k-1/j),'.16154','.000005')
    close(mp.sin(mp.sqrt(k)),'.6423','.00005')
    assert B(1/k)<q('7e-17')
    prior=0
    for h in range(1,57):
        u=99+q(h)/56
        t=1/(20*pi+mp.asin((u-q('98.5'))/q('1.5')))
        assert t>q('.012') and offset(u,1/q('.012'))!=0
        assert abs(offset(u,k))<q('1e-86')
        a=abs(offset(u,j))
        assert prior<a<q('62.5')
        prior=a
    # The other possible third mark in the offline exploration.
    # At h=28 the shift is exactly 62.5 m, since gap*u0=pi/2.
    # Test distances and log odds rather than subtracting tiny fractions.
    close(10**6*(1/k-1/(k+gap)),'.510014','.0000005')
    for delta,zeros in [(q('.005'),0),(gap,29)]:
        bare=[]
        prev=None
        for h in range(1,57):
            u=99+q(h)/56
            d=abs(offset(u,k+delta))
            close(d,125*S(q(h)/56)*mp.sin(delta*u),'1e-86')
            if h==28 and delta==gap:
                close(d,q('62.5'),'1e-86')
                d=q('62.5')
            if d>=q('62.5'):
                bare.append(h)
                continue
            z=(d/q('62.5'))**2
            # log(P/(1-P)) where P=S(1-z).
            odds=1/z-1/(1-z)
            if prev is not None: assert prev>odds
            prev=odds
        assert bare==list(range(57-zeros,57))
    print('56 candidates. Third spot at steps of 0.16154 and 0.51001 mm, ties of 1 and 29.')

def obstruction():
    # Two frames giving exactly the same interior column.
    K=q('321.5')*pi
    assert K>1000 and K*S(100/K)<q('.5')
    a=8*pi+mp.asin(q(2)/3)
    X=q('1.5')/(2*K-a)
    close(X*1000,'0.75219','.000005')
    def local(u,n):
        r=mp.asin((u-q('98.5'))/q('1.5'))+n*2*pi
        return 99+(u-99)*S(2-X*(2*K-r))
    z=(local(u0,4)+local(u0,6))/2
    left,right=[mp.findroot(lambda u:local(u,i)-z,u0) for i in (6,4)]
    close(z,'99.25473','.000005')
    close(left,'99.49090','.000005')
    close(right,'99.50944','.000005')
    assert left<u0<right and abs(local(left,6)-local(right,4))<q('1e-80')
    print('Indistinguishable column at',mp.nstr(X*1000,11),'m')

def marked():
    k=25*pi**2
    close(1000/k,'4.052847','.0000005')
    close(1000/(k+gap),'4.052588','.0000005')
    close(10**6*(1/k-1/(k+gap)),'.2593','.00005')
    assert B(1/k)<q('1.4e-24')
    def shares(u,j):
        return [W(offset(u,z)/q('62.5')) for z in (j,j+gap)]
    A,C=shares(u0,k)
    close(100*A,'26.7','.05')
    close(100*C,'73.3','.05')
    close(A+C,1,'1e-85')
    for m,target in [('.5','2.202e-29'),('.25','3.425e-33'),('.1','4.965e-44'),('.05','1.041e-61')]:
        h=q(m)/4
        E=h*S(h)/8*min(B(1/k),B(1/(k+gap)))
        close(E/q(target),1,'.0005')
        print('Gap',m,'tolerance in metres',mp.nstr(E,12))
    # Use squares on each side of the threshold. The comparison of
    # two nearly saturated fractions can require more than 95 digits.
    ntests=0
    for n in [4,5,6,23,47,101]:
        j=(n*pi)**2
        for i in range(1201):
            u=97+q(i)/400
            x,y,z=[(offset(u,a)/q('62.5'))**2 for a in (j,j+gap,j-gap)]
            if u<u0: assert x+y<1 and z<1
            if u==u0: assert max(x,y,z)<1 and abs(x+y-1)<q('1e-83')
            if u>u0: assert x+y>1
            if u>=99:
                g=S(u-99)
                close((y+z-2*x)/8,(g*g-x/2)*mp.sin(gap*u)**2,'1e-83')
            else: assert z>y>0
            ntests+=1
    print(ntests,'squared-distance tests passed')
    j=(23*pi)**2
    u=(mp.floor(u0*j/pi)+1)*pi/j
    assert u0<u<=u0+q(1)/512
    close(u,'99.50042113','.000000005')
    close(100*shares(u0,j)[0],'20.26','.005')
    A,C=shares(u,j)
    close(A,1,'1e-87')
    assert C==0
    loc=43*pi
    for dial in [u0,u]:
        assert offset(dial,loc)>=q('31.25')
        assert 1/(2*pi+mp.asin((dial-q('98.5'))/q('1.5')))>1/loc
    print('The same change can yield both outcomes with a sum of one')

def last_height():
    # The two blocked frames on page 64. The n=50 sine is exactly
    # zero at both rational settings, prior to numerical evaluation.
    pair=[q('99.92'),q('99.96')]
    for u,turn in zip(pair,[4996,4998]):
        close(u*50,turn,'1e-85')
        assert 1/(2*pi+mp.asin((u-q('98.5'))/q('1.5')))>q('.012')
        assert abs(offset(u,50*pi))<q('1e-85')
    for n in (43,44):
        for u in pair:
            a=offset(u,n*pi)
            assert a>q('62.5') and W(a/q('62.5'))==0
            close(offset(u,44*pi),'124.75' if u==pair[0] else '85.57','.005')
    low,high=[W((50-offset(u,44*pi))/q('62.5')) for u in pair]
    assert low==0
    close(100*high,'83.32272','.000005')
    delta=high*B(1/(44*pi))
    assert delta<q('1e-12')
    print('Blocked pair, separating difference in metres',mp.nstr(delta,11))
    # Rounded margins for the three discarded sets on pages 66-67.
    assert S(q('.9'))>q('.99')
    for x,y in [('.18','.51'),('.30','.79'),('.10','.29'),('.01','.02')]:
        assert mp.sin(pi*q(x))>q(y)
    assert 4*pi/q('1e6')<q('.00002')
    assert q('.1')*(1-q('.36')-q('.60')-q('.02'))-3*q('.00002')>q('.001')
    # Three fixed sites on p. 72. Choose the cheapest pair, then
    # subtract the two phase margins. The last image fits in [-2,2].
    assert (q('.1')+3*q('.06002'))/3 < q('.094')
    assert q('.1')-q('.094')-2*q('.00202')>q('.001')>4/q('1e4')
    # A necessary restriction for this specific construction on p. 69.
    k=(5*pi)**2
    u=q('7853.5')*pi/k
    close(u,'99.99386765','5e-9')
    close(abs(mp.sin(k*u)),1,'1e-85')
    h=2*S(100-u)/10000
    assert 0<h<q('9e-75') and 1000*h/(k*(k-h))<q('2e-76')
    print('Six marks, bound on h for the illustrated choice',mp.nstr(h,11))

def paired_profiles():
    # Use intervals on the concrete example. Directed rounding in mpmath
    # is separate from the proof in Lean of the large-grid result.
    from mpmath import iv
    iv.dps=65
    p=iv.pi
    x=iv.mpf
    def step(t):
        assert t>0 and t<1
        return 1/(1+iv.exp(1/t-1/(1-t)))
    def bound(r,low,high):
        assert x(low)<r and r<x(high),r
    k=(29*p)**2
    d=p/199
    s=iv.sqrt(k+d)
    v=261803*p/k
    assert (261803-29)%2==0 and k>2*61*p+d
    b=iv.sin(s-29*p)
    H=2*step(v-99)*iv.sin(d*v)
    B=b*(1+1/s)
    bound(b,'.00008664005','.00008664006')
    bound(H,'.00008697627','.00008697629')
    bound(B,'.00008759103','.00008759104')
    beta=s*(H/b-1)
    bound(beta,'.35355620','.35355621')
    a=iv.ln((1-beta)/beta)
    u=98-2/(a+2+iv.sqrt(a*a+4))
    bound(u,'97.573787710','97.573787712')
    bound(v,'99.089754021','99.089754023')
    bound(step(98-u)-beta,'-1e-48','1e-48')
    bound(1000/(61*p),'5.21819','5.21820')
    bound(1000/k,'.12047703167','.12047703169')
    bound(10**12*d/(k*(k+d)),'229.14188','229.14189')
    bound(62500*H,'5.43601','5.43602')
    def shifts(j):
        return (62500*(1+beta/iv.sqrt(j))*iv.sin(iv.sqrt(j)),
                125000*step(v-99)*iv.sin(j*v))
    l,r=shifts(61*p)
    bound(l,'61348','61349')
    bound(r,'5.41','5.42')
    assert l>0 and r>0
    for j in (k,k+d):
        l,r=shifts(j)
        bound(l-r,'-1e-48','1e-48')
    j=k+d/2
    l,r=shifts(j)
    bound(-l,'2.71800','2.71802')
    bound(-r,'3.83145','3.83146')
    bound(l-r,'1.11344','1.11346')
    def fraction(c): return step(1-((44000-c)/62500)**2)
    bound(100*fraction(l),'50.86453','50.86454')
    bound(100*fraction(r),'50.85951','50.85952')
    amount=400*step(1/(2*j))+300*step(4/j)+100*step(1/j)
    bound(amount*(fraction(l)-fraction(r)),'2.59e-903','2.60e-903')
    l,r=shifts(k-d)
    bound(l-r,'.00000520','.00000522')
    print('Both cuts, indicated change and intermediate separation checked with intervals.')

def valley():
    # Refine the two sampled peaks in the default view of explore.html.
    # These are local checks and do not prove global optimality.
    beta=55*pi/180
    def ground(r):
        angle=beta+4*pi*S((r*r-345**2)/(350**2-345**2))
        x=r*mp.cos(angle)/1000
        y=r*mp.sin(angle)/1000
        assert x<0 or x>q(1)/64   # unchanged on both intervals of interest
        f=400+400*S(-x)-800*S(-x-1)-400*S(x/2)
        h=f*(1-S(-x)*(y+S(-2*x))**2/80)+B(x)*S(1-256*(y-S(2*x-1))**2)
        return h*S(25*(4-y*y)/36)
    def angle(r): return mp.atan((ground(r)-400)/(3200-r))*180/pi
    for f,x,w,h,d,a in [(angle,'348.7063','.0002','721','2.85','6.42'),
                         (ground,'-1560.8374','.2','799','4.76','4.79')]:
        x,w=q(x),q(w)
        z=mp.findroot(lambda r:mp.diff(f,r),(x-w,x+w))
        assert mp.diff(f,z,n=2)<0
        close(ground(z),h,'.5')
        close((3200-z)/1000,d,'.005')
        close(angle(z),a,'.005')
        print('View at 55 degrees, height and angle',mp.nstr(ground(z),10),mp.nstr(angle(z),9))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Use Python with assertions enabled.')
    join()
    bends()
    profile()
    candidates()
    obstruction()
    marked()
    last_height()
    paired_profiles()
    valley()
    print('All numerical checks passed.')
