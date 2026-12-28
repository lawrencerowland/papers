"""Vector figures for the formal paper and its illustrated companion. Python 3 with ReportLab."""
import sys, math
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

# Prefer embedded, metrically compatible fonts when available.
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
regular, boldface = 'Helvetica', 'Helvetica-Bold'
for sub in ('liberation','liberation2'):
    root = Path('/usr/share/fonts/truetype')/sub
    if all((root/('LiberationSans-'+face+'.ttf')).is_file() for face in ('Regular','Bold')):
        regular,boldface='FigureSans','FigureSans-Bold'
        for name,face in [(regular,'Regular'),(boldface,'Bold')]:
            pdfmetrics.registerFont(TTFont(name,str(root/('LiberationSans-'+face+'.ttf'))))
        break

dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
dest.mkdir(parents=True,exist_ok=True)
ink='#172F3D'; muted='#465E69'; teal='#006D63'; sienna='#AA4827'
paler='#E2EFEB'; faint='#C6D7D6'; paper='#F5F8F6'; brown='#FBE6D6'
cos=math.cos; sin=math.sin; pi=math.pi
def sheet(name,h):
    global c
    c=canvas.Canvas(str(dest/(name+'.pdf')),pagesize=(440,h),invariant=True,initialFontName=regular)
    c.setTitle(name)
    c.setLineJoin(1); c.setLineCap(1)
    c.setFillColor(HexColor(paper)); c.rect(0,0,440,h,stroke=0,fill=1)
def label(x,y,t,col=ink,sz=9,bold=False,align='left'):
    c.setFillColor(HexColor(col)); c.setFont(boldface if bold else regular,sz)
    {'left':c.drawString,'mid':c.drawCentredString,'right':c.drawRightString}[align](x,y,t)
def stroke(col,w,dash=()):
    c.setLineWidth(w);c.setStrokeColor(HexColor(col));c.setDash(list(dash))
def line(pts,col=ink,w=1,dash=(),fill=None):
    stroke(col,w,dash)
    p=c.beginPath();p.moveTo(*pts[0])
    for pt in pts[1:]:p.lineTo(*pt)
    if fill:
        p.close();c.setFillColor(HexColor(fill))
    c.drawPath(p,fill=bool(fill),stroke=bool(w))
def dot(x,y,r=2,col=ink,outline=None):
    c.setFillColor(HexColor(col));stroke(outline or col,.7)
    c.circle(x,y,r,fill=1,stroke=bool(outline))
def arrow(x,y,d,col=ink,l=6):
    line([(x,y),(x-l*cos(d-.4),y-l*sin(d-.4)),(x-l*cos(d+.4),y-l*sin(d+.4))],col,0,fill=col)
def mix(a,b,w):
    return '#'+''.join(f'{round((1-w)*int(a[i:i+2],16)+w*int(b[i:i+2],16)):02x}' for i in (1,3,5))
def xy(x,y,r,t):return x+r*cos(t),y+r*sin(t)

sheet('choice',143)
for j,(title,subtitle,clr,sgn) in enumerate([
    ('Map A','Opening above',teal,1),('Map B','Opening below',sienna,-1),
    ('Mean height','Every ring is closed',ink,0)]):
    x=77+j*143;y=72
    label(x,126,title,clr,10,True,'mid')
    dot(x,y,46,'#FFFFFF',faint)
    for r in (14,21,28,35,42):
        for i in range(88):
            t=2*pi*i/88;tn=2*pi*(i+1)/88
            color=mix('#FFFFFF',clr,.73*(1-sgn*sin((t+tn)/2))/(1.55 if sgn else 1))
            line([xy(x,y,r,t),xy(x,y,r,tn)],color,3.4)
    a=[pi/2,-pi/2,0][j]
    line([(x,y),xy(x,y,47,a)],clr,1.18,(2,2))
    arrow(*xy(x,y,47,a),a,clr)
    dot(x,y,3.3,ink)
    label(x,9,subtitle,muted,9.1,False,'mid')
c.save()

sheet('rings',125)
def graph(t):return 82-13*t - 47*(1-cos(8*pi*t))/2
def ax(t):return 33+374*t
for j in range(5):
    xx=ax(j/4);line([(xx,15),(xx,92)],faint,.55,(2,3))
    label(xx,6,('0.010','0.0125','0.015','0.0175','0.020')[j],muted,8,False,'mid')
line([(17,19),(422,19)],muted,.6);arrow(422,19,0,muted,4.5)
label(429,15,'q',ink,9,True,'mid')
line([(ax(t/400),graph(t/400)) for t in range(401)],teal,2.1)
for j in range(4):
    t=(j+.5)/4;u=(j+1)/4;v=ax(t)
    dot(v,graph(t),2.25,sienna);dot(ax(u),graph(u),2.25,teal)
line([(ax(.125),graph(.125)),(ax(.25),graph(.125))],sienna,.8,(2,2))
line([(ax(.25),graph(.125)),(ax(.25),graph(.25)-4)],sienna,1.1)
arrow(ax(.25),graph(.25)-4,pi/2,sienna,5)
label(ax(.25)+6,44,'rise',sienna,8.2,True)
label(13,109,'AVERAGE HEIGHT',teal,9.2,True)
label(426,109,'Four pulses, vertical scale exaggerated',muted,9,False,'right')
label(36,88,'rim',teal,8.4,True)
label(279,27,'midpoint',sienna,8.3,True)
line([(276,30),(ax(.625)+5,graph(.625)+1)],sienna,.55)
c.save()

sheet('border',151)
box=[(18,16),(137,16),(137,135),(18,135),(18,16)]
line(box,muted,.8,(), '#FFFFFF')
p=[(47.75,45.75),(18,45.75),(18,135),(107.25,135),(107.25,105.25)]
line(p[1:4],teal,3)
line(p[:2],sienna,3);line(p[-2:],sienna,3)
arrow(18,90,pi/2,teal,8);arrow(68,135,0,teal,8)
dot(*p[0],3.4,ink);dot(*p[-1],3.4,ink)
label(55,42,'P',ink,10,True);label(94,101,'Q',ink,10,True)
label(33,53,'1',sienna,9,True,'mid');label(115,118,'1',sienna,9,True)
label(26,93,'3',teal,9,True);label(61,121,'3',teal,9,True)
label(165,126,'HEIGHT ALONG THE ROUTE',muted,9.1,True)
line([(179,34),(421,34)],faint,.7)
line([(179,105),(421,105)],faint,.7,(2,3))
label(176,103,'800 m',muted,8.5,False,'right');label(176,30,'0 m',muted,8.5,False,'right')
line([(181,105),(190,101),(197,81),(204,87),(216,52),(222,63),(235,34)],sienna,1.9)
line([(235,34),(363,34)],teal,2.1)
line([(363,34),(380,66),(388,58),(399,90),(405,88),(415,104),(421,105)],sienna,1.9)
label(298,52,'Level boundary',teal,9.5,True,'mid')
for x,t in [(206,'1 km'),(298,'6 km'),(395,'1 km')]:label(x,17,t,muted,9,False,'mid')
c.save()

sheet('plan',157)
ux=lambda x:83+35*x; uy=lambda y:78.5+35*y
line([(ux(x),uy(y)) for x,y in [(-2,-2),(2,-2),(2,2),(-2,2),(-2,-2)]],muted,.8,(), '#FFFFFF')
for x in (-1,1):
    dot(ux(x),uy(x),35,paler,teal)
    for k in range(7):
        rad=4+2.65*k;stroke(mix('#FFFFFF',teal,.70),.72)
        c.circle(ux(x),uy(x),rad,fill=0,stroke=1)
    line([(ux(x),uy(x)),(ux(x),uy(0))],teal,2.2)
    dot(ux(x),uy(x),2.7)
    label(ux(x)+4,uy(x)+1,('P' if x<0 else 'Q'),ink,8.7,True)
line([(ux(-1),uy(0)),(ux(1),uy(0))],brown,10)
for i in range(-8,9):
    x=i/8.
    line([(ux(x),uy(-.12)),(ux(x),uy(.12))],sienna,1.3)
line([(ux(-1),uy(.04)),(ux(1),uy(.04))],teal,.9)
arrow(ux(-1),uy(-.5),pi/2,teal,7)
arrow(ux(1),uy(.5),pi/2,teal,7)
label(184,134,'THE CHOICE BETWEEN THE SUMMITS',muted,9.2,True)
for j,(head,desc,col) in enumerate([('Leave a summit','Many tiny rises cost almost the full slope.',teal),
                                       ('Join the ridge early','The marked walk crosses more grooves.',sienna),
                                       ('Join the ridge late','Getting there has already cost more height.',sienna)]):
    y=108-39*j
    dot(188,y+3,3,col); label(200,y,head,col,10.5,True);label(200,y-14,desc,ink,9.3)
c.save()

sheet('bridge',114)
label(12,98,'FROM A PULSE START TO ITS MIDPOINT',muted,9.1,True)
for x0,cap,far in [(13,'Stay outside',True),(231,'Enter the central strip',False)]:
    label(x0,79,cap,ink,9.3,True)
    if far:
        pairs=[[40,46,49,54,59],[40,35,34,30,21]]
    else:
        pairs=[[36,43,59,52,43],[36,31,36,29,22]]
    for vals,col in zip(pairs,[teal,sienna]):
        line([(x0+5+36*i,h) for i,h in enumerate(vals)],col,1.9)
        dot(x0+149,vals[-1],2.4,col)
    dot(x0+5,vals[0],2.3,ink)
    label(x0+4,8,'same w',muted,8)
    if far:
        line([(x0+157,21),(x0+157,59)],ink,.7)
        label(x0+162,37,'2h',ink,8.6,True)
    else:
        dot(x0+77,59,2.5,teal);label(x0+83,60,'uncut edge',teal,8.1,True)
    label(x0+147,8,'midpoint',muted,8,False,'mid')
c.save()


# Numerical quadrature is used only for the two explanatory drawings.
steps=4096
def switch(t):
    if t<=0:return 0.
    if t>=1:return 1.
    e=1/t-1/(1-t)
    return 0. if e>700 else 1/(1+math.exp(e))
svals=[switch(i/steps) for i in range(steps+1)]
tab=[0.]
for u,v in zip(svals,svals[1:]):tab.append(tab[-1]+(u+v)/(2*steps))
def prim(x):
    if x<=0:return 0.
    if x>=1:return x-.5
    i=int(x*steps); t=x*steps-i
    return tab[i]*(1-t)+tab[i+1]*t
def rise(e,t):
    return e*(prim((1+e)*t/e)-prim(((1+e)*t-1)/e))
def tent(e,t):
    return rise(e,2*(1+e)*t-e)-rise(e,2*(1+e)*t-1-e)
assert abs(tab[-1]-.5)<1e-9 and abs(tent(.18,.5)-1)<1e-9
sheet('pulse',113)
for x0,hdr,col,fn in [(26,'THE SMOOTH STEP',teal,rise),(246,'A SINGLE GROOVE',sienna,tent)]:
    label(x0,95,hdr,col,9,True)
    x=lambda t:x0+167*t
    y=lambda t:21+62*t
    for z in [0,1]:
        line([(x(z),y(0)),(x(z),y(1))],faint,.7)
        line([(x(0),y(z)),(x(1),y(z))],faint,.7)
        label(x(z),7,str(z),muted,8,False,'mid')
    label(x0-9,80,'1',muted,8)
    if fn==tent:
        label(x(.5),7,'1/2',muted,8,False,'mid')
    line([(x(0),y(0)),(x(.5),y(.5 if fn==rise else 1)),(x(1),y(1 if fn==rise else 0))],muted,.95,(2.8,2.8))
    line([(x(t/200),y(fn(.18,t/200))) for t in range(-10,211)],col,1.9)
    dot(x(.5),y(fn(.18,.5)),2.5,col)
c.save()

def shift(j,u):
    if j==0:return 0.
    if j==3:return 1.
    return rise(1,.5+2*j-3*(u+1))
def rad(j,t):return 11+10.5*(j+shift(j,cos(t)))
sheet('moving',137)
for j in range(3):
    z=(2*j+1-3)/3
    x=76+j*144;y=75
    dot(x,y,53,'#FFFFFF',faint)
    for k in range(3):
        def edgeR(m):return [xy(x,y,rad(m,2*pi*i/256),2*pi*i/256) for i in range(257)]
        line(edgeR(k)+list(reversed(edgeR(k+1))),faint,0,fill=paler if k==j else '#FCFDFC')
    for k in range(4):
        line(edgeR(k),teal if k in (j,j+1) else faint,.8 if k in (j,j+1) else .6)
    for lt in (-1,1):
        t=lt*math.acos(z)
        a,b=rad(j,t),rad(j+1,t)
        col=teal if lt>0 else sienna
        line([(x,y),xy(x,y,54,t)],muted,.6,(2.2,2.2))
        line([xy(x,y,a,t),xy(x,y,b,t)],col,2)
        dot(*xy(x,y,(a+b)/2,t),3.6,col)
    dot(x,y,2.3)
    label(x,6,['Cell 1     u = -2/3','Cell 2     u = 0','Cell 3     u = 2/3'][j],ink,9,True,'mid')
c.save()

# First quadrant of three norm balls through (1,1).
sheet('rulers',139)
for j,title in enumerate(['Euclidean','Coordinate','Maximum']):
    ox,oy=26+145*j,22
    def tr(u,v):return (ox+46*u,oy+46*v)
    if j==0:
        curve=[tr(2**.5*cos(pi*i/240),2**.5*sin(pi*i/240)) for i in range(121)]
    elif j==1:
        curve=[tr(2,0),tr(0,2)]
    else:
        curve=[tr(1,0),tr(1,1),tr(0,1)]
    line([tr(0,0)]+curve+[tr(0,0)],faint,0,fill=paler)
    line([tr(0,2.09),tr(0,0),tr(2.12,0)],muted,.7)
    for r in [1,2]:
        x,y=tr(r,0);line([(x,y-2),(x,y+2)],muted,.6)
        label(x,9,str(r),muted,8,False,'mid')
        x,y=tr(0,r);line([(x-2,y),(x+2,y)],muted,.6)
        label(x-10,y-2.5,str(r),muted,8,False,'mid')
    line([tr(0,0),tr(1.23,1.23)],muted,.7,(2,2))
    if j!=1:
        line([tr(1.75,.25),tr(.25,1.75)],sienna,1,(3,2))
    line(curve,teal,2.1)
    if j==1:
        for pt in [tr(1.6,.4),tr(.4,1.6)]:dot(*pt,2.4,teal)
    dot(*tr(1,1),3.1,ink,'#FFFFFF')
    label(ox+46,124,title,ink,10,True,'mid')
c.save()

sheet('bent',145)
beta=21/220
def profile(x):return beta*min(1-x*x,3*x*x)
def plan(u,v):return (82+55*u,73+55*v)
def diff(u,v):return (296+125*u,73+580*v)
for z in [-1,-.5,0,.5,1]:
    line([diff(z,-.085),diff(z,.085)],faint,.55)
    label(diff(z,0)[0],10,('%g'%z),muted,8,False,'mid')
line([plan(-1,-1),plan(-1,1),plan(1,1),plan(1,-1),plan(-1,-1)],faint,.6)
line([plan(-1,-1),plan(1,1)],muted,.75,(2.1,2.2))
line([diff(-1,0),diff(1,0)],muted,.75,(2.1,2.2))
for sg,col,side in [(1,teal,'A'),(-1,sienna,'B')]:
    xx=[i/200 for i in range(-200,201)]
    line([plan(z,z+sg*profile(z)) for z in xx],col,1.65)
    line([diff(z,sg*profile(z)) for z in xx],col,1.7)
    label(*diff(sg*.49,sg*.07+(.009 if sg==1 else -.020)),side,col,9,True,'mid')
for v in (-1,0,1):
    dot(*plan(v,v),2.8)
    dot(*diff(v,0),2.2)
label(15,14,'P',ink,10,True)
label(143,124,'Q',ink,10,True)
label(50,68,'Pass',ink,8.6,True)
label(296,129,'Offset from the diagonal',ink,9,True,'mid')
label(82,6,'Two routes in plan',muted,8.1,False,'mid')
c.save()

sheet('records',126)
for k,title in enumerate(['Record of the limit hill','Eventual answers']):
    x=38+k*219
    label(x+72,110,title,ink,10,True,'mid')
    line([(x,97),(x,18),(x+160,18)],muted,.8)
    arrow(x,97,pi/2,muted,4);arrow(x+160,18,0,muted,4)
    label(x-20,86,'b',muted,9,True)
    label(x+157,6,'d',muted,9,True)
    y=45
    line([(x,y),(x+43,y)],muted,.65,(2,3))
    line([(x+43,18),(x+43,y)],muted,.65,(2,3))
    label(x-6,y-3,'400',muted,8.4,False,'right')
    label(x+43,6,'Shortest',muted,8.3,False,'mid')
    line([(x+43,y),(x+151,y),(x+151,95),(x+43,95)],teal,0,fill='#D6EAE3')
    line([(x+43,y),(x+151,y)],teal,1.7)
    line([(x+43,y),(x+43,95)],sienna if k else teal,1.65,(3,3) if k else ())
    dot(x+43,y,2.7,'#FFFFFF' if k else teal,sienna if k else teal)
    label(x+97,y+22,'Yes',teal,9,True,'mid')
    label(x+21,y+22,'No',muted,9,False,'mid')
    label(x+97,28,'No',muted,9,False,'mid')
c.save()

# Sinusoidal height losses with a common horizontal span and ordinate scale.
sheet('oscillation',99)
for i,(n,a,col) in enumerate([(4,.5,teal),(8,.25,teal),(16,.25,sienna)]):
    x=13+i*146
    if i:line([(x-12,11),(x-12,88)],faint,.6)
    label(x+61,79,f'{n} dips of {a:.2f} m',ink,10,True,'mid')
    points=[(x+122*t/640,67-74*a*(1-cos(2*pi*n*t/640))/2) for t in range(641)]
    line([(x,30),(x+122,30)],faint,.6,(2,2))
    line([(x,67),(x+122,67)],muted,.6)
    line(points,col,1.1)
    label(x+61,11,f'Total ascent  {int(a*n)} m',col,9.4,True,'mid')
c.save()

# One switch between equal-time routes. Distance and savings are schematic.
sheet('switching',153)
line([(219,13),(219,141)],faint,.55)
label(107,134,'One route chosen in advance',ink,10.2,True,'mid')
label(332,134,'Variation saved on each route',ink,10.2,True,'mid')
def curve(t,sign): return 23+169*t,72+sign*29*sin(pi*t)
line([(23,72),(192,72)],faint,.65,(2,2))
for i,(sign,col) in enumerate([(1,teal),(-1,sienna)]):
    for j in (0,1):
        points=[curve(t/160,sign) for t in range(80*j,80*(j+1)+1)]
        line(points,col,2.35 if i==j else 1.05,() if i==j else (3,2.6))
        if j==i:
            arrow(*curve(.21+.5*i,sign),math.atan2(sign*29*pi*cos(pi*(.21+.5*i)),169),col,5.9)
    dot(*curve(.5,sign),2.6,col)
line([(107.5,99),(107.5,45)],ink,1.35)
arrow(107.5,58,-pi/2,ink,5.5)
label(114,76,'Link',ink,8.8,True)
dot(23,72,3);dot(192,72,3)
label(10,69,'P',ink,9.3,True)
label(199,69,'Q',ink,9.3,True)
label(81,109,'First path',teal,9,True,'mid')
label(132,27,'Second path',sienna,9,True,'mid')
def axisSwitch(t,y): return 257+158*t,28+85*y
line([(257,117),(257,28),(419,28)],muted,.78)
for y,name in [(0,'0'),(.5,'s'),(1,'2s')]:
    line([axisSwitch(0,y),axisSwitch(1,y)],faint,.6,(2,2))
    label(249,axisSwitch(0,y)[1]-3,name,muted,9,False,'right')
line([axisSwitch(.5,0),axisSwitch(.5,1)],ink,.8,(2,2))
line([axisSwitch(0,0),axisSwitch(1,1)],teal,1.85)
line([axisSwitch(j/120,.55*(j/120)+.45*(j/120)**2) for j in range(121)],sienna,1.85)
dot(*axisSwitch(.5,.5),2.8,teal)
dot(*axisSwitch(.5,.3875),2.8,sienna)
label(336,13,'Cut time',ink,8.6,True,'mid')
label(415,13,'d',muted,8.8,False,'mid')
c.save()
