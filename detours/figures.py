"""Draw the paper's vector figures. Run from the detours directory.

Needs Python 3, numpy, contourpy, reportlab and fontconfig with IBM Plex Sans.
The Patterdale graph uses the data embedded in explore.html.
"""
import json
import math as m
import re
import subprocess
import sys
from pathlib import Path

import contourpy
import numpy as np
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

base = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else base / 'figures'
out.mkdir(exist_ok=True, parents=True)
for name, face in [('r', 'IBM Plex Sans'), ('b', 'IBM Plex Sans:style=Bold')]:
    filename = subprocess.check_output(['fc-match', '-f', '%{file}', face], text=True)
    pdfmetrics.registerFont(TTFont(name, filename))
ink, sea, rust, blue = '#143844', '#006959', '#A3401D', '#1C5F79'
dim, hair, white, sky = '#415F66', '#BBCFC9', '#FFFFFF', '#DBEBF2'
sage, sand, yellow, earth = '#DFEBDF', '#F5F2E6', '#FFD983', '#DED9BD'
W = 500
def start(name, h):
    global c,H
    H = h
    c = Canvas(str(out/(name+'.pdf')),pagesize=(W,h),invariant=1, pageCompression=1)
    c.setTitle(name)
    c.setLineJoin(1)
    c.setLineCap(1)
def save():
    c.showPage()
    c.save()
def path(pts,col=ink,width=1,fill=None,dash=(),closed=False):
    p=c.beginPath()
    pts=list(pts)
    p.moveTo(float(pts[0][0]),float(pts[0][1]))
    for x,y in pts[1:]:
        p.lineTo(float(x),float(y))
    if closed: p.close()
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(col))
    if fill:c.setFillColor(HexColor(fill))
    c.setDash(list(dash))
    c.drawPath(p,stroke=int(width>0),fill=int(bool(fill)))
    c.setDash([])
def line(a,b,d,e,col=hair,w=.7,ds=()):
    path([(a,b),(d,e)],col,w,dash=ds)
def box(x,y,w,h,col=sand,edge=None,lw=.65,rad=0):
    c.setFillColor(HexColor(col))
    if edge: c.setStrokeColor(HexColor(edge))
    c.setLineWidth(lw)
    c.roundRect(x,y,w,h,rad,stroke=int(bool(edge)),fill=1)
def circle(x,y,r,col=ink,edge=white,lw=1):
    c.setLineWidth(lw)
    if edge:c.setStrokeColor(HexColor(edge))
    if col:c.setFillColor(HexColor(col))
    c.circle(x,y,r,stroke=int(bool(edge)),fill=int(bool(col)))
def text(x,y,s,sz=10,col=ink,font='r',align='left'):
    c.setFillColor(HexColor(col))
    c.setFont(font,sz)
    getattr(c,{'left':'drawString','right':'drawRightString','mid':'drawCentredString'}[align])(x,y,str(s))
def cap(x,y,s,col=dim,align='left'):
    text(x,y,s,9.1,col,'b',align)
def S(t):
    if t<=0:return 0
    if t>=1:return 1
    return 1/(1+m.exp(min(650,1/t-1/(1-t))))
def clip(x,y,w,h):
    c.saveState()
    p=c.beginPath()
    p.rect(x,y,w,h)
    c.clipPath(p,stroke=0)
def contour(name='crossing'):
    start(name,247)
    box(0,0,500,247,sand)
    pi=np.pi
    def centre(t):
        return 91+64*t+np.sin(pi*np.clip(t,0,1))**2*(43*np.sin(7*pi*t+1.45)+9*np.sin(4*pi*t))
    def pos(t):return 53+391*t
    X=np.linspace(-3,503,820)
    Y=np.linspace(-3,250,403)
    t=(X[None,:]-53)/391
    width=40+49*np.cos(pi*np.clip(t,0,1))**2
    peak=(405+395*np.cos(pi*np.clip(t,0,1))**2)*np.exp(-60*(np.maximum(-t,np.maximum(0,t-1)))**2)
    z=peak*np.exp(-((Y[:,None]-centre(t))/width)**2)
    ct=contourpy.contour_generator(x=X,y=Y,z=z,name='serial',fill_type='OuterOffset')
    clip(0,0,500,247)
    tiers=[0,90,190,290,400,500,600,700,825]
    colours=['#DDECEF','#E3EBDF','#D3E1CB','#BCCFAE','#E6E0BF','#F1E1B6','#F3E9D1','#FCF9F1']
    for a,b,col in zip(tiers,tiers[1:],colours):
        pp,offs=ct.filled(a,b)
        p=c.beginPath()
        for pts,idx in zip(pp,offs):
            for i,j in zip(idx,idx[1:]):
                p.moveTo(*pts[i])
                for v in pts[i+1:j:2]:p.lineTo(*v)
                p.close()
        c.setFillColor(HexColor(col))
        c.drawPath(p,fill=1,stroke=0,fillMode=0)
    for h in range(30,800,30):
        for a in ct.lines(h):
            path(a[::2], '#809886' if h<=400 else '#B29768', .58 if h%90==0 else .28)
    for a in ct.lines(400):path(a,sea,1.25)
    line(pos(0),centre(0),pos(1),centre(1),white,3.2)
    line(pos(0),centre(0),pos(1),centre(1),blue,1.35,(4,3))
    t=np.linspace(0,1,420)
    route=list(zip(pos(t),centre(t)))
    path(route,white,4.2)
    path(route,rust,2.25)
    for i,s in [(0,'P'),(1,'Q')]:
        x,y=pos(i),float(centre(i))
        circle(x,y,5.3,ink,white,1.6)
        text(x,y+11,s,13,ink,'b','mid')
    c.restoreState()
    box(10,210,142,27,'#FDFCF7',rad=4)
    line(20,223.5,40,223.5,rust,2)
    text(48,220,'Following the ridge',10,ink,'b')
    box(351,10,139,27,'#FDFCF7',rad=4)
    line(360,23.5,380,23.5,blue,1.3,(4,3))
    text(388,20,'Cutting across',10,ink,'b')
    save()

def two_walks():
    start('labels',222)
    def draw(y,z,title,col):
        cap(268,y+41,title,col)
        text(494,y+41,f'{4+38.4*z:.2f} km',11,col,'b','right')
        box(266,y-37,230,70,sand,rad=3)
        x=lambda i:272+i*8.76
        pts=[(x(0),y-32)]
        for j in range(1,25):
            s=1 if j%2 else -1
            tip=y+32*.8*z*s
            line(x(j),y-32*s,x(j),tip,'#86B7C5',3.6)
            pts.append((x(j),tip))
        pts.append((x(25),y+31))
        path(pts,col,1.65)
        circle(*pts[0],3,ink)
        circle(*pts[-1],3,ink)
    cap(1,204,'SHORTEST WALK IN KILOMETRES')
    X=lambda z:26+209*z
    Y=lambda k:34+k*3.55
    for k in range(0,41,10):
        line(X(0),Y(k),X(1),Y(k))
        text(19,Y(k)-3,k,9,dim,'r','right')
    for k in range(0,101,25):text(X(k/100),19,k,9,dim,'r','mid')
    text(130,4,'Rise in millimetres',10,dim,'b','mid')
    def rel(z):return z/25+24*S(4*z-3)/25
    path([(X(z),Y(4+38.4*z)) for z in [0,1]],sea,2.3)
    path([(X(rel(z)),Y(4+38.4*z)) for z in np.linspace(0,1,450)],rust,2)
    for v in (0,1):circle(X(v),Y(4+38.4*v),3.2)
    x=X(.03)
    line(x,Y(5.152),x,Y(32.8),ink,1.1,(2,2))
    for k,col in [(5.152,sea),(32.8,rust)]:circle(x,Y(k),3.3,col)
    text(x+10,Y(20),'6.37 times',11,rust,'b')
    draw(161,.03,'ORIGINAL LABELS',sea)
    draw(57,.75,'AFTER RELABELLING',rust)
    save()

def charts():
    start('pairs',212)
    X=lambda k:54+82*(k-1)
    Y=lambda z:30+z*.718
    cap(6,199,'DISTANCE IN KM, SHOWN AS POWERS OF TEN')
    for z in range(0,217,36):
        line(36,Y(z),488,Y(z))
        text(17,Y(z)-4,'10',9,dim,'r','right')
        text(17.5,Y(z)+.3,str(z),7.7,dim)
    for k in range(1,7):
        for d,i,col in [(-9,1,sea),(9,0,rust)]:
            j=k if k%2==i else k-1
            F=10**(6*j*j)
            a,b=m.log10(max(4,F/8)),m.log10(265+6*F)
            xx=X(k)+d
            line(xx,Y(0),xx,Y(a),hair,.75,(1.8,2.5))
            line(xx,Y(a),xx,Y(b),col,2)
            for yy in [Y(a),Y(b)]:line(xx-5,yy,xx+5,yy,col,1.8)
            text(xx,Y(b)+6,'A' if i else 'B',9.6,col,'b','mid')
        text(X(k),15,f'{k}',10,ink,'b','mid')
    text(248,1,'Mark number k',9.7,dim,'b','mid')
    save()

def regular():
    start('slices',143)
    cap(6,130,'A WALK THAT KEEPS COMING BACK')
    cap(271,130,'THE HEIGHT ALONG THE CUT')
    x=113
    line(x,11,x,117,ink,1.1,(3,2))
    gaps=[16,44,72,100]
    for a,b in zip(gaps,gaps[1:]):
        line(x,a+6,x,b-6,blue,5)
    path([(x+57*m.sin(m.pi*(t*3)),16+84*t) for t in np.linspace(0,1,200)],rust,2.2)
    for y in gaps:circle(x,y,3.5,ink)
    text(x+8,110,'cut',9,dim)
    text(5,4,'Four visits force three wet gaps.',10,dim)
    line(248,1,248,117,hair)
    X=lambda r:287+190*r
    Y=lambda r:68+29*m.cos(6*m.pi*r)
    line(272,68,490,68,blue,1.1,(4,2))
    text(265,64,'t',11,blue,'b')
    for j in range(3):
        a,b=(j+.25)/3,(j+.75)/3
        path([(X(r),Y(r)) for r in np.linspace(a,b,50)],sky,0,sky,closed=True)
    path([(X(t),Y(t)) for t in np.linspace(0,1,250)],sea,1.9)
    for i in range(4):circle(X(i/3),Y(i/3),3.4,ink)
    for i in range(3):circle(X((i+.25)/3),68,3.1,rust)
    line(287,23,477,23,ink,.85)
    for a in [287,477]:line(a,20,a,26,ink)
    text(382,6,'Block width w',10,dim,'r','mid')
    save()

def gates():
    start('gates',190)
    cap(2,176,'SUCCESSIVE COMPULSORY CUTS')
    box(0,23,500,140,sky,rad=3)
    c1=lambda t:94+40*m.sin(7*m.pi*t)
    t=np.linspace(0,1,521)
    path([(500*v,c1(v)+20) for v in t]+[(500*v,c1(v)-20) for v in t[::-1]],
         sea,.7,sage,closed=True)
    path([(500*v,c1(v)) for v in t],sea,1.7)
    for i in range(7):
        x=500*(i+.5)/7
        y=c1(x/500)
        line(x,25,x,161,blue,.65,(2.2,2.5))
        line(x,y-20,x,y+20,ink,2.4)
        circle(x,y,3.3,rust)
        text(x,6,str(i),9.7,ink,'b','mid')
    line(71,74,71,114,rust,1.25)
    for y in [74,114]:line(66,y,76,y,rust,1.25)
    box(76,85,34,17,white,rad=2)
    text(93,90,'125 m',9.6,rust,'b','mid')
    text(496,175,'A central stretch of one strip',9.8,dim,'r','right')
    save()

def warning():
    start('warning',155)
    cap(3,141,'A LEVEL REACHES EVERY SQUARE')
    cap(264,141,'A DRY DETOUR AROUND THE CENTRE')
    box(1,2,234,127,sand,rad=3)
    X=106
    for j in [1,2,3,4,5,6]:
        r=24*m.sqrt(j)
        box(X-r,65-r,r*2,r*2,sand if j==6 else '#F6F3E8',None)
    for j in [1,2,3,4,5,6]:
        r=24*m.sqrt(j)
        path([(X-r,65-r),(X+r,65-r),(X+r,65+r),(X-r,65+r),(X-r,65-r)],'#86A29B',.64)
    path([(X+y,65+.018*y*y-0.3*y) for y in np.linspace(-51,62,100)],blue,1.7)
    for j in [1,2,3,4,5,6]:
        r=24*m.sqrt(j)
        half=24/(8*m.sqrt(j))
        xx=X+r
        yy=65+.018*r*r-.3*r
        box(xx-half,yy-half,2*half,2*half,rust,white,.34)
    circle(106,65,3.5,ink)
    cap(96,54,'p',ink)
    text(181,115,'Level t',9.5,blue,'b')
    line(181,111,167,111,blue)
    line(248,0,248,129,hair)
    box(262,2,237,127,sage,rad=3)
    cx=378
    path([(cx-48,17),(cx-48,113),(cx+48,113),(cx+48,17),(cx-48,17)],sea,1.2)
    path([(271,39),(330,54),(378,65),(426,87),(489,102)],ink,1.25,dash=(3,3))
    path([(271,39),(330,54),(330,113),(426,113),(426,87),(489,102)],rust,2.2)
    for x,y in [(330,54),(426,87)]:circle(x,y,3.6,sea)
    circle(cx,65,3.6,ink)
    cap(cx-5,52,'p',ink)
    text(274,64,'Entry',10,dim,'b')
    text(442,71,'Exit',10,dim,'b')
    text(378,24,'Dry perimeter',9.6,sea,'b','mid')
    save()

def gaps():
    start('gaps',145)
    c1=100
    for x in [c1]:
        circle(x,73,68,sand,None)
        circle(x,73,22,sage,sea,1.2)
        circle(x,73,3.7,ink)
        for i,r in enumerate([63,53,43,34,27]):
            phase=0 if i%2==0 else m.pi
            pts=[(x+r*m.cos(t+phase),73+r*m.sin(t+phase)) for t in np.linspace(-2.23,2.23,141)]
            path(pts,blue,3)
        circle(185,73,3.7,ink)
        text(193,70,'Q',10,ink,'b')
        text(x-13,69,'P',10,ink,'b')
    cap(252,124,'UNROLL THE SUCCESSIVE CIRCLES')
    box(251,25,241,84,sand,rad=2)
    for i in range(5):
        y=99-i*16
        if i%2==0:
            line(251,y,332,y,blue,3.1)
            line(412,y,492,y,blue,3.1)
        else:line(291,y,452,y,blue,3.1)
        for x in ([371] if i%2==0 else [271,472]):circle(x,y,3.1,sea)
    for x,s in [(252,'East'),(372,'West'),(490,'East')]:
        text(x,9,s,9.4,dim,'r','mid')
    save()

def profile():
    start('patterdale',220)
    s=(base/'explore.html').read_text()
    field=json.loads(re.search(r'<script type="application/json" id="field">(.*?)</script>',s,re.S)[1])
    here=field['trials'][1]
    _,reading,gap,z=here['data'][here['original']]
    z=np.array(z)/10
    a,b,h=[m.tan(m.radians(max(x[0],x[2]))) for x in reading]
    near=reading[1][1]
    far=reading[1][3]
    virtual=.4/(a-h)
    eye=here['ground']+1.7
    assert 3100.42<virtual<3100.45 and 174.53<gap<174.56
    X=lambda x:34+452*x/8500
    Y=lambda v:26+(v-100)*.31
    for j in (200,400,600):
        line(X(0),Y(j),X(8500),Y(j))
        text(27,Y(j)-3,str(j),9.5,dim,'r','right')
    for j in (0,2,4,6,8):
        text(X(j*1000),10,str(j)+' km',9,dim,'r','mid')
    pts=[(X(0),Y(here['ground']))]+[(X((k+1)*50),Y(v)) for k,v in enumerate(z)]
    path([(X(0),26),*pts,(X(8500),26)],sea,0,'#D4DFC6',closed=True)
    path(pts,'#678056',1.1)
    line(X(0),26,X(8500),26,ink)
    line(X(0),Y(eye),X(8500),Y(eye+8500*b),ink,1.45)
    for x,col in [(0,ink),(near,sea),(far,rust)]:
        circle(X(x),Y(eye+x*b),3.5,col)
    cap(36,53,'PATTERDALE')
    cap(X(near),Y(eye+near*b)+14,'1.956 km',sea,'mid')
    cap(X(far),Y(eye+far*b)+13,'7.470 km',rust,'mid')
    vh=eye-.2+virtual*a
    line(X(virtual),Y(vh-gap),X(virtual),Y(vh),rust,1.16,(3,3))
    circle(X(virtual),Y(vh),5,white,rust,1.4)
    for k in (-1,1):
        line(X(virtual)-2,Y(vh)-2*k,X(virtual)+2,Y(vh)+2*k,rust,1)
    circle(X(virtual),Y(vh-gap),2.5,ink)
    text(X(virtual)+7,Y(vh)-32,'174.5 m of air',10,rust,'b')
    text(X(virtual)-4,Y(vh)+29,'Apparent point at 3.100 km',10,rust,'b','mid')
    line(X(virtual),Y(vh)+6,X(virtual),Y(vh)+23,rust)
    cap(2,206,'HEIGHT AFTER CURVATURE CORRECTION  /  METRES')
    text(492,206,'174.92001° grid',10,dim,'b','right')
    save()

def tangents():
    start('eyes',165)
    cap(2,149,'TWO COMPETING LINES OF SIGHT')
    cap(264,149,'TANGENT AGAINST EYE HEIGHT')
    X=lambda x:20+x*22
    Y=lambda y:14+y*12
    path([(X(x),Y(y)) for x,y in [(0,0),(1.5,0),(2.5,4.6),(3.5,1.1),(5,.6),(8,8),(9.6,5.8),(9.6,0)]],
        '#768866',1,sage,closed=True)
    for dy,col in [(-.78,sea),(.78,rust)]:
        u=2.5 if dy<0 else 8
        m0=.61818-dy/u
        line(X(0),Y(3.05455+dy),X(8.3),Y(3.05455+dy+8.3*m0),col,1.28)
        circle(X(0),Y(3.05455+dy),3.5,col)
    circle(X(2.5),Y(4.6),3.3,sea)
    circle(X(8),Y(8),3.3,rust)
    text(X(2.5),Y(4.6)+14,'Near',10,sea,'b','mid')
    text(X(8)+4,Y(8)-18,'Far',10,rust,'b')
    line(249,3,249,138,hair)
    x=lambda t:380+95*t
    y=lambda k:61+60*k
    for j,s in [(-1,'Low'),(0,'Middle'),(1,'High')]:
        line(x(j),25,x(j),132,hair,.6,(2,2))
        text(x(j),7,s,9.7,dim,'r','mid')
    for v,col in [(1,sea),(.315,rust)]:
        path([(x(j),y(-v*j)) for j in [-1,0,.59 if v==1 else 1]],col,.8,dash=(3,2))
    line(x(-1),y(1),x(0),y(0),sea,2.3)
    line(x(0),y(0),x(1),y(-.315),rust,2.3)
    line(x(-1),y(1),x(1),y(-.315),ink,1.1,(4,2))
    for i,k,col in [(-1,1,sea),(1,-.315,rust),(0,0,ink)]:circle(x(i),y(k),3.7,col)
    line(380,61,380,y(.3425),ink,1)
    text(387,76,'Gap',9.5,ink,'b')
    text(319,116,'Near',9.4,sea,'b')
    text(440,29,'Far',9.4,rust,'b')
    save()



def squares():
    start('squares',210)
    cap(3,198,'THE FIRST 64 BANDS')
    cap(219,198,'MEAN EXTRA DOUBLINGS AT SQUARE COUNTS')
    for j in range(64):
        v=j+1
        k=m.isqrt(v)
        x=(j%8)*23+1
        y=163-(j//8)*22
        active=k*k==v
        col=sea if k%2 else rust
        box(x,y,21.2,20.3,col if active else '#EDF0E9',rad=1.5)
        text(x+10.6,y+6.6,v,10,white if active else dim,'b' if active else 'r','mid')
    for x,col,t in [(3,sea,'A longer'), (93,rust,'B longer')]:
        box(x,3,9,9,col,rad=1)
        text(x+14,3.6,t,9.7,col,'b')
    X=lambda j:246+59*m.log2(j/8)
    Y=lambda q:28+148*q
    for tick,lab in [(0,'0'),(.25,'¼'),(.5,'½'),(.75,'¾'),(1,'1')]:
        y=Y(tick)
        line(246,y,482,y,hair,.7)
        text(238,y-3.1,lab,10,dim,'r','right')
    for j in [8,16,32,64,128]:
        line(X(j),25,X(j),28,dim,.7)
        text(X(j),12,str(j*j),9.6,dim,'r','mid')
    for f,col in [(lambda j:8/j,sea),(lambda j:(1+1/j)/2,rust)]:
        path([(X(j),Y(f(j))) for j in range(8,129)],col,1.55)
        for j in [8,16,32,64,128]:circle(X(j),Y(f(j)),3.25,col,white,.65)
    text(387,118,'1, 2, 3, …',10.6,rust,'b')
    text(359,46,'Eight each',10.6,sea,'b')
    cap(355,.5,'BANDS COUNTED',dim,'mid')
    save()

def midpoint():
    start('midpoints',184)
    cap(2,171,'SHORTEST DISTANCE  /  FACTORS OF TWO ABOVE 1 KM')
    X=lambda j:45+53.5*j
    Y=lambda v:24+3.45*v
    for i in [0,2,4,6,8]:box(X(i)-12,24,24,135,'#f1f3ed',rad=1.4)
    for t in [0,6,12,18,24,30,36]:
        line(29,Y(t),490,Y(t),hair,.55)
        text(22,Y(t)-3,str(t),9.4,dim,'r','right')
    for j in range(9):
        x=X(j)
        text(x,10,str(33+j),10,dim if j%2 else ink,'r' if j%2 else 'b','mid')
        z0=j//2
        for a,col in [(True,sea),(False,rust)]:
            m0=(z0+1 if (j==1 and a) or (j==7 and not a) else z0)
            m1=13*int(m0>=1)+13*int(m0>=4)
            v=m1+m.log2(512+m0)
            lo=Y(v-3)
            hi=Y(v+m.log2(7))
            x1=x+(-4 if a else 4)
            line(x1,lo,x1,hi,col,1.75)
            for y in [lo,hi]: line(x1-2.75,y,x1+2.75,y,col,1.4)
    cap(396,171,'A',sea)
    line(382,174,391,174,sea,2)
    cap(446,171,'B',rust)
    line(432,174,441,174,rust,2)
    text(X(1)+5,114,'A',10,sea,'b')
    text(X(7)-15,146,'B',10,rust,'b')
    save()

def table_pair():
    start('table-pair',151)
    cap(4,138,'IF THE FIRST DISTANCES AGREE WITHIN A FACTOR OF THREE')
    x=lambda a:132+69*m.log2(a)
    for a in [1,2,4,8,16,32]:
        line(x(a),25,x(a),119,hair,.7)
        text(x(a),10,str(a)+'×',10,dim,'b','mid')
    for y,t,s in [(102,'Lower floor','Any match'),(51,'Higher floor','Any match')]:
        text(4,y,t,11,ink,'b')
        text(4,y-16,s,10,dim)
    for y,lvl,goal,alt in [(106,1,3,'Starts here'),(55,32,6,'Must exceed this')]:
        line(x(1),y,x(lvl),y,rust,2)
        circle(x(lvl),y,4.7,rust)
        if lvl==1: text(x(lvl)+9,y-3,alt,10,rust,'b')
        else: text(x(lvl)-6,y+8,alt,10,rust,'b','right')
        line(x(1),y-16,x(goal),y-16,sea,2.5)
        circle(x(goal),y-16,4.4,sea)
        text(x(goal)+9,y-19,'At most '+str(goal)+'×',10,sea,'b')
    line(4,69,494,69,hair,.55)
    save()

def three_lines():
    start('three-lines',198)
    box(0,0,500,198,sand)
    ix=lambda x:26+56*x
    xx=250/60.375
    cap(16,180,'1    WHERE THE LINES ARE',sea)
    text(473,180,'Widths in metres',10,dim,'r','right')
    box(ix(0),134,448,22,sage)
    box(ix(0),134,280,22,'#F4D7B8')
    for x,s in [(0,'0'),(xx,'4.14 m'),(5,'5 m'),(8,'8 m')]:
        col=rust if x==xx else sea if x!=5 else dim
        line(ix(x),131,ix(x),159,col,1.7 if x!=5 else .8)
        if x!=5:circle(ix(x),156,3.6,col)
        text(ix(x),119,s,10,col,'b' if x!=5 else 'r','mid')
    text(43,141,'Bends in the second hill',10.3,rust,'b')
    text(334,141,'The two hills agree',10.3,sea,'b')
    line(15,110,485,110)
    cap(16,94,'2    THE LINE AT 4.14 m',sea)
    text(474,94,'Height above the local background, enlarged',10,dim,'r','right')
    ix=lambda y:250+y
    for y in [-125,0,125]:
        line(ix(y),22,ix(y),68,hair,.7,(2,3))
        text(ix(y),8,'0' if y==0 else ('125 m north' if y>0 else '125 m south'),10,dim,'r','mid')
    line(25,22,475,22,dim,.8)
    for y,col,fill in [(0,sea,sage),(125,rust,'#F4D7B8')]:
        pts=[(ix(y+a),22+44*S(1-256*(a/1000)**2)) for a in np.linspace(-62.5,62.5,241)]
        path(pts,col,0,fill,closed=True)
        path(pts,col,1.8)
    text(169,50,'Reference',10,sea,'b','right')
    line(175,53,216,53,sea,.75)
    for x in (250,375):line(x,73,x,80,ink,.9)
    line(250,76.5,375,76.5,ink,.9)
    box(291,71,43,11,sand)
    text(312.5,73,'125 m',10.8,ink,'b','mid')
    text(441,62,'Winding',10,rust,'b','mid')
    line(411,61,400,61,rust,.75)
    save()

def order_of_choice():
    start('choices',145)
    box(0,0,500,145,sand)
    for j,heading,col,steps in [
        (0,'A    WRITE DOWN THE WALKS FIRST',sea,['List of curves','One survey','A hill for each curve']),
        (1,'B    WRITE DOWN THE SURVEYS FIRST',rust,['List of surveys','One hill','Every entry fails'])]:
        y=87-69*j
        cap(15,y+39,heading,col)
        bounds=[(15,146),(184,287),(325,485)]
        for (lo,hi),s in zip(bounds,steps):
            box(lo,y,hi-lo,29,white,edge=hair,rad=3)
            text((lo+hi)/2,y+10,s,11.5,col,'b','mid')
        for lo in [151,292]:
            line(lo,y+14.5,lo+26,y+14.5,col,1.2)
            path([(lo+22,y+18.5),(lo+26,y+14.5),(lo+22,y+10.5)],col,1.2)
    save()

def survey_choice():
    start('survey-choice',163)
    box(0,0,500,163,sand)
    cap(13,145,'TEST HEIGHTS',sea)
    text(112,145,'First eight, continuing towards 400 m',10,dim,'r')
    cap(482,145,'CAN WE BE SURE?',dim,'right')
    x=lambda i:123+29*i
    for d,v in [(1,122),(0,95)]:
        line(114,v,365,v,hair,.65)
        text(98,v-3,'+16 cm' if d else '400 m',10,dim,'b','right')
    path([(x(i),95+27/2**i) for i in range(8)],rust,1.45)
    for i in range(8):circle(x(i),95+27/2**i,3.25,rust,white,.85)
    text(358,95,'…',12,rust,'b','mid')
    for j,(lab,verdict) in enumerate([('Walk test','No'),('Allow 1 m²','No'),('Halve the error','Yes')]):
        v=72-26*j
        text(98,v-3,lab,10.2,ink,'b','right')
        for i in range(8):
            if j==0:
                text(x(i),v-3,'No',10.4,rust,'b','mid')
            else:
                w=14 if j==1 else 14/m.sqrt(2**i)
                box(x(i)-w/2,v-w/2,w,w,blue)
        text(358,v-2,'…',12,dim,'b','mid')
        if j<2:line(14,v-13,486,v-13,hair,.5)
        text(435,v-3.5,verdict,12,rust if j<2 else sea,'b','mid')
    line(380,9,380,135,hair,.7)
    save()


def chance():
    start('chance',163)
    box(0,0,500,163,sand)
    x=lambda t:49+410*t/4
    y=lambda p:30+112*p
    cap(11,148,'CORRECT DECISIONS',ink)
    for i in range(5):
        v=y(i/4)
        if i==2:line(49,v,459,v,dim,.9,(4,4))
        else:line(49,v,459,v,hair,.6)
        text(40,v-3,str(i*25)+'%',9.6,dim,'r','right')
    for i,v in enumerate(('5 m','50 cm','5 cm','5 mm','0.5 mm')):
        line(x(i),30,x(i),26,dim,.8)
        text(x(i),12,v,10,ink,'b','mid')
    def blocked(t):
        return 1-.95*m.exp(1000*m.log1p(-5*10**(-t)/4000))
    line(x(0),y(.95),x(4),y(.95),sea,2)
    text(451,119,'Walkable hill    95%',10.25,sea,'b','right')
    text(451,92,'Fair guess    50%',9.75,dim,'r','right')
    text(452,45,'Blocked hill    upper bound',10.25,rust,'b','right')
    path([(x(t),y(blocked(t))) for t in np.linspace(0,4,241)],rust,2.15)
    for i,lab in [(0,'72.8%'),(1,'16.2%')]:
        circle(x(i),y(blocked(i)),3.8,rust)
        text(x(i)+9,y(blocked(i))+4,lab,10.7,rust,'b')
    save()


def leg():
    start('leg',176)
    box(0,0,500,176,sand)
    cap(12,158,'THREE TRACKS',sea)
    cap(256,158,'SWAP ONE KILOMETRE',sea)
    line(242,10,242,164,hair,.7)
    a,b = (22,85),(216,85)
    for way,col,km,level in ((1,sea,6,400),(0,blue,4,375),(-1,rust,10,400)):
        path([(22+194*t,85+way*48*m.sin(m.pi*t)) for t in np.linspace(0,1,130)],col,1.9)
        if way:
            pts=[(22+194*t,85+way*48*m.sin(m.pi*t)) for t in np.linspace(.605,.755,50)]
            path(pts,white,7)
            path(pts,col,4.8)
            for v in (pts[0],pts[-1]):circle(*v,2.7,col)
        v=85+48*way
        box(82,v-8,74,16,sand)
        text(119,v-3.5,f'{km} km   ·   {level} m',10.4,col,'b','mid')
    for x,y,l in ((*a,'P'),(*b,'Q')):
        circle(x,y,4.5,ink)
        text(x,y+10,l,11,ink,'b','mid')
    text(12,11,'Distance   ·   lowest point',9.6,dim)
    x=lambda j:295+82*j
    y=lambda h:42+(h-548)*1.27
    for h in (620,590,560,548):
        text(282,y(h)-3.5,str(h),9.6,dim,'r','right')
        line(290,y(h),463,y(h),hair,.65)
    for col,mid in ((sea,590),(rust,548)):
        path([(x(0),y(560)),(x(1),y(mid)),(x(2),y(620))],col,2.4)
        circle(x(1),y(mid),4,col)
    for k,h in ((0,560),(2,620)):
        circle(x(k),y(h),3.5,ink)
    text(x(1)-7,y(590)+5,'Steady',10.2,sea,'b','right')
    text(x(1)+9,y(548)-4,'12 m dip',10.2,rust,'b')
    for j,t in enumerate(('0','500 m','1 km')):
        text(x(j),13,t,9.6,dim,'r','mid')
    save()

def dipprofiles():
    start('bills',135)
    box(0,0,500,135,sand)
    for j,(info,track,bill,col) in enumerate((
        ('A    The higher walk',[800,600,610,500,800],'310 m',rust),
        ('B    Half a metre lower',[800,499.5,499.5,499.5,800],'300.5 m',sea))):
        off=j*245
        text(off+14,115,info,11.3,col,'b')
        x = lambda i:off+25+i*49
        y = lambda h:29+67*(h-500)/300
        line(x(0),y(500),x(4),y(500),hair,.9,(3,3))
        pts=[(x(i),y(h)) for i,h in enumerate(track)]
        path(pts,col,2.2)
        for i,((u,v),h) in enumerate(zip(pts,track)):
            if j and i==2:continue
            circle(u,v,3.4,col)
            if not j and i==1:
                text(u-3,v-14,str(h),10,ink,'r','right')
            elif j and h<500:
                if i==1:text(x(2),v+8,'499.5',10.1,ink,'b','mid')
            else:
                text(u,v+(6 if h>500 else -13),str(h),10,ink,'r','mid')
        text(off+13,10,'Total down   '+bill,10.9,col,'b')
    line(245,11,245,125,hair,.7)
    save()

def swings():
    start('swings',216)
    box(0,0,500,216,sand)
    cap(13,198,'A SMALL PIECE OF THE HILL',dim)
    text(482,198,'Walk from left to right',10,dim,'r','right')
    x=lambda t:100+371*t
    ang=lambda t:6*m.pi*(1-t)
    w=lambda t:m.sin(ang(t))
    u=np.linspace(0,1,901)
    z=lambda t:148+33*w(t)
    line(x(0),148,x(1),148,blue,1.6,(5,3))
    path([(x(t),z(t)) for t in u],sea,2.2)
    text(13,169,'Moving crest',10.5,sea,'b')
    text(13,145,'Straight line',10.5,blue,'b')
    text(13,123,'Across track',9.5,dim)
    for t in [1/12,3/12,5/12,7/12,9/12,11/12]:
        line(x(t),z(t),x(t),25,hair,.65,(1.8,3))
        circle(x(t),z(t),2.8,sea)
    line(12,100,488,100,hair,.7)
    y=lambda v:24+72*v
    line(x(0),24,x(1),24,dim,.7)
    text(13,80,'Height over',10.2,ink,'b')
    text(13,68,'400 m',10.2,ink,'b')
    text(13,49,'Magnified',9.5,dim)
    text(13,36,'vertical scale',9.5,dim)
    e=lambda t:m.exp(-(.75-t/2))
    path([(x(t),y(e(t))) for t in u],sea,2)
    path([(x(t),y(e(t)*S(1-(251*w(t)/256)**2))) for t in u],blue,1.95,dash=(4,2))
    text(x(0),8,'Earlier',9.5,dim,'b')
    text(x(1),8,'Later',9.5,dim,'b','right')
    save()

def passage():
    start('passage',157)
    box(0,0,500,157,sand)
    box(49,22,117,111,sky)
    box(49,62,407,30,sage)
    cap(56,140,'CHANGED ROWS',blue)
    cap(296,140,'TWO SHARED BENDS',ink)
    line(49,77,456,77,dim,.8,(4,4))
    text(472,74,'0',9.5,dim,'r','mid')
    for a,b,c in [(299,91,130),(374,24,63)]:
        line(a,22,a,132,hair,.8)
        line(a,b,a,c,ink,4)
        circle(a,b,2.6,ink)
        circle(a,c,2.6,ink)
    line(166,22,166,132,blue,.7,(4,3))
    path([(49,119),(104,107),(144,127),(189,104),(224,117),(265,90),
          (300,84),(335,112),(374,103),(398,82),(456,117)],rust,2.1)
    path([(49,119),(49,82),(456,82),(456,117)],sea,2.4)
    circle(49,119,4.2,ink)
    circle(456,117,4.2,ink)
    text(33,116,'s',11.4,ink,'b','mid')
    text(471,114,'t',11.4,ink,'b','mid')
    circle(398,82,3.7,sea)
    text(399,66,'z',11.4,sea,'b','mid')
    text(211,126,'Original',10.6,rust,'b','mid')
    text(201,68,'Replacement',10.5,sea,'b')
    text(49,7,'Entry into the box',9.6,dim)
    text(456,7,'Last visit to the exit row',9.6,dim,'r','right')
    save()

def shoulder():
    start('shoulder',169)
    box(0,0,500,169,sand)
    line(250,10,250,159,hair,.75)
    for j,(dx,title,col) in enumerate(((0,'A    At the high point',sea),(53,'B    On the shoulder',rust))):
        off=250*j
        text(off+13,149,title,11.4,col,'b')
        def height(t):
            return 42+45*S((96-abs(t-125))/22)+44*S(1-((t-102-dx)/20)**2)
        curve=[(off+t,height(t)) for t in np.linspace(12,238,541)]
        line(off+102,36,off+102,136,dim,.9,(3,2.2))
        path([(off+12,31),*curve,(off+238,31)],width=0,fill=earth,closed=True)
        water=66
        path(curve,col,2)
        path([(x,min(y,water)) for x,y in curve],blue,2.2)
        line(off+12,water,off+238,water,blue,.95,(3,2.2))
        text(off+13,71,'400',9.6,blue,'b')
        circle(off+102,height(102),4.1,ink)
        line(off+102,36,off+102,height(102)-5,dim,.7,(2,1.7))
        text(off+102,19,'Same position',9.5,ink,'b','mid')
        a=min(x for x,y in curve if y>=water)
        b=max(x for x,y in curve if y>=water)
        line(a,10,b,10,blue,1.4)
        for x0 in [a,b]:line(x0,6,x0,14,blue,1.4)
    save()

def charge():
    start('charge',184)
    box(0,0,500,184,sand)
    x=lambda u:40+367*u/480
    y=lambda v:44+7.35*(v-4)
    cap(14,165,'SCORE ABOVE THE COMMON CLIMB',ink)
    text(480,165,'Equivalent km',10,dim,'r','right')
    for v in [4,8,12,16]:
        line(x(0),y(v),x(480),y(v),hair,.66)
        text(29,y(v)-3,str(v),10,dim,'r','right')
    b,c=2000/13,4000/12
    for u in [b,c]:
        line(x(u),40,x(u),142,dim,.65,(2,2))
    for u in [0,100,200,300,400,480]:
        text(x(u),28,str(u),9.5,dim,'r','mid')
    text(217,9,'Extra map metres charged for a metre of ascent',10.4,ink,'b','mid')
    for cost,h,lo,hi,col,desc in ((4,25,0,b,blue,'4 km'),(6,12,b,c,rust,'6 km'),(10,0,c,480,sea,'10 km')):
        mark=lambda u:y(cost+h*u/1000)
        line(x(0),mark(0),x(480),mark(480),col,1.15)
        line(x(lo),mark(lo),x(hi),mark(hi),col,3.7)
        text(421,mark(480)-3,desc,10.4,col,'b')
    for u,a in [(b,4+25*b/1000),(c,10)]:
        circle(x(u),y(a),4,ink)
        text(x(u)-6,145,str(round(u,1)),10.1,ink,'b','right')
    save()

if __name__ == '__main__':
    for fn in (contour,two_walks,charts,regular,gates,warning,squares,midpoint,table_pair,gaps,profile,tangents,three_lines,order_of_choice,survey_choice,chance,leg,dipprofiles,swings,passage,shoulder,charge):
        fn()
