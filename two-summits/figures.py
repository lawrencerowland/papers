"""Draw all figures in paper.tex with ReportLab, NumPy, contourpy and SciPy.
Run in the directory of this file. Requires IBM Plex Sans Regular and Bold.
Use pdftoppm -r 216 -png -singlefile figures/name.pdf figures/name for web copies.
"""
from pathlib import Path
import subprocess
from terrain import field, row, moments, KNOTS
Path('figures').mkdir(exist_ok=True)
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import math, numpy as np, contourpy
for n,w in [('p','400Regular'),('b','700Bold')]:
    f = subprocess.check_output(['fc-match','-f','%{file}', 'IBM Plex Sans:style='+('Regular' if n=='p' else 'Bold')],text=True)
    pdfmetrics.registerFont(TTFont(n,f))
ink,grey,teal,rust,blue,paper='#183744','#425B65','#00665F','#A03920','#35578C','#FCFDFA'
rule='#C2D4D2'
def start(name,W,H):
    global c
    c=Canvas('figures/'+name+'.pdf',pagesize=(W,H),invariant=1)
    c.setLineJoin(1)
    c.setLineCap(1)
def text(x,y,t,size=9,col=grey,align=0,b=False):
    c.setFont('b' if b else 'p',size)
    c.setFillColor(HexColor(col))
    [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,t)
def line(x,y,a,b,col=rule,l=.55,dash=()):
    c.setLineWidth(l)
    c.setStrokeColor(HexColor(col))
    c.setDash(dash)
    c.line(x,y,a,b)
    c.setDash()
def dot(x,y,col,r=2.8,outline=paper):
    c.setLineWidth(1)
    c.setStrokeColor(HexColor(outline))
    c.setFillColor(HexColor(col))
    c.circle(x,y,r,fill=1)
def path(points,col,l=1,ds=(),fill=None):
    p=c.beginPath()
    p.moveTo(*points[0])
    for a,b in points[1:]:p.lineTo(a,b)
    c.setLineWidth(l);c.setDash(ds);c.setStrokeColor(HexColor(col))
    if fill is not None:c.setFillColor(HexColor(fill));p.close()
    c.drawPath(p,stroke=int(l>0),fill=int(fill is not None),fillMode=0)
    c.setDash()
def dip(y):
    t=1-16*y*y
    if t<=0:return 0
    if t>=1:return 1
    a=math.exp(-1/t)
    return a/(a+math.exp(-1/(1-t)))
def z(x,y,e):
    return 800-10*(x*x+1-x*y*(3-y*y))-80*(1-y*y)**2-e*dip(y)
def sky(x):
    return 800-10*(abs(x)-1)**2
start("same-profile",456,269)
X=lambda t:50+356*(t+1)/2
Y=lambda h:38+(h-350)*.425
for v in [360,450,550,650,710,800]:
    col=rust if v==360 else blue if v==710 else grey
    text(37,Y(v)-3,str(v),9,col,2,v in [360,710,800]);line(X(-1),Y(v),X(1),Y(v),rule)
text(24,241,'m',9,grey,2,True)
for t,name in [(-1,'P'),(0,'Centre'),(1,'Q')]:
    line(X(t),Y(360),X(t),Y(800),rule,.6,(2,2))
    text(X(t),23,name,10,ink,1,True)
    text(X(t),9,('−1 km' if t==-1 else '0' if t==0 else '1 km'),8.8,grey,1)
ts=[i/500 for i in range(-500,501)]
xy=lambda f: [(X(t),Y(f(t))) for t in ts]
path(xy(lambda t:z(t,t,0))+xy(lambda t:z(t,t,350))[::-1],rust,0,fill='#F5DFD0')
path(xy(sky)+xy(lambda t:z(t,t,0))[::-1],teal,0,fill='#D8ECE5')
path(xy(lambda t:z(t,t,350)),rust,2.2)
path(xy(lambda t:z(t,t,0)),blue,1.9,(4,3.1))
path(xy(sky),teal,2.3)
for t in (-1,1):dot(X(t),Y(800),ink,3.4)
for v,col in [(360,rust),(710,blue),(790,teal)]:dot(X(0),Y(v),col,3.1)
line(X(0),Y(790)+3,X(0),244,teal,.8)
text(228,250,'Common skyline   ·   790 m at the notch',10.5,teal,1,True)
line(232,Y(710)-2,287,173,blue,.8)
text(292,170,'Higher pass   710 m',10.4,blue,0,True)
line(232,Y(360)+1,288,66,rust,.8)
text(292,63,'Lower pass   360 m',10.4,rust,0,True)
text(228,113,'350 m',9.3,rust,1,True)
text(228,102,'extra',8.4,rust,1)
text(X(-1),238,'P',9.4,ink,1,True)
text(X(1),238,'Q',9.4,ink,1,True)
c.showPage();c.save()
start('same-map',456,228)
colors=['#1E5757','#337169','#4F8980','#7EA79A','#A5C0A8','#C6D1A9','#DADEB3','#E4D8AA','#E4C496','#DDAE79','#C8895C','#A36143']
lev=[-25,200,350,450,550,650,700,710,740,765,780,790,801]
axis=np.linspace(-2,2,321)
xx,yy=np.meshgrid(axis,axis)
for x0,e,ttl,accent in [(7,0,"A    The higher crossing",blue),(256,350,"B    The lower crossing",rust)]:
    W=190
    X=lambda a:x0+W*(a+2)/4
    Y=lambda b:12+W*(b+2)/4
    zz=800-10*(xx**2+1-xx*yy*(3-yy**2))-80*(1-yy**2)**2-e*np.array([dip(y) for y in axis])[:,None]
    assert zz.max()==800 and zz.min()>=-25 and abs(zz[160,160]-(710-e))<1e-8
    cont=contourpy.contour_generator(x=axis,y=axis,z=zz,fill_type='OuterOffset')
    text(x0,212,ttl,10.8,accent,0,True)
    for l,r,co in zip(lev,lev[1:],colors):
        pa,ix=cont.filled(l,r)
        c.setFillColor(HexColor(co))
        c.setStrokeColor(HexColor(co));c.setLineWidth(.14)
        for pts,idx in zip(pa,ix):
            obj=c.beginPath()
            for a,b in zip(idx,idx[1:]):
                obj.moveTo(X(pts[a,0]),Y(pts[a,1]))
                for x,y in pts[a+1:b]:obj.lineTo(X(x),Y(y))
                obj.close()
            c.drawPath(obj,stroke=1,fill=1,fillMode=0)
    for v in [300,500,650,700,740,780,795]:
        for pts in cont.lines(v):
            path([(X(x),Y(y)) for x,y in pts], '#586759',.34)
    for x in [-2,2]:line(X(x),Y(-2),X(x),Y(2),grey,.5)
    for y in [-2,2]:line(X(-2),Y(y),X(2),Y(y),grey,.5)
    line(X(-2),Y(0),X(2),Y(0),paper,1.1,(3,2))
    line(X(-1),Y(-1),X(1),Y(1),paper,3.3)
    line(X(-1),Y(-1),X(1),Y(1),accent,1.8)
    for t,label in [(-1,'P'),(0,'S'),(1,'Q')]:
        dot(X(t),Y(t),ink,3.1)
        if t!=0:text(X(t)+(-9 if t<0 else 9),Y(t)+6,label,10,ink,1,True)
    c.setFillColor(HexColor(paper));c.roundRect(X(0)+7,Y(0)-14,35,13,2,fill=1,stroke=0)
    text(X(0)+24.5,Y(0)-10,str(710-e)+' m',8.6,accent,1,True)
    text(X(0),1,'Near edge',8.7,grey,1)
for i,col in enumerate(colors):
    c.setFillColor(HexColor(col))
    c.rect(210,12+190*i/12,8,190/12+.1,fill=1,stroke=0)
for i in [1,2,4,6,8,10,12]:
    text(222,max(13,min(195,12+190*i/12-3)),str(800 if i==12 else lev[i]),8.3,grey)
text(210,210,'m',9,grey,0,True)
c.showPage();c.save()
start("same-rays",456,133)
# Section at x = 0. The straight rays are drawn in the same scales as the profiles.
X=lambda y:22+(y+3)*82
Y=lambda h:13+(h-250)*.15
ty=[i/300 for i in range(-600,601)]
points=lambda e:[(X(y),Y(z(0,y,e))) for y in ty]
c.saveState()
clip=c.beginPath();clip.rect(X(-2),Y(250),328,100);c.clipPath(clip,stroke=0)
path(points(0)+[(X(2),Y(0)),(X(-2),Y(0))],teal,0,fill='#D4E9DF')
path(points(350)+[(X(2),Y(0)),(X(-2),Y(0))],teal,0,fill='#93BCB2')
path(points(0),blue,1.4,(3,2.3));path(points(350),teal,1.9)
c.restoreState()
line(X(-2),Y(250),X(2),Y(250),grey)
for y,label in [(-1,'−1'),(0,'0'),(1,'1')]:
    line(X(y),Y(250),X(y),Y(790),grey,.5,(1,2));text(X(y),2,label,8.7,grey,1)
for h in [710,360]:
    line(X(-3),Y(800),X(0),Y(h),rust,1.1)
    dot(X(0),Y(h),rust,2.5)
    if h==710:
        line(X(0)+2,Y(h)+2,X(0)+19,105,rust,.7)
        text(X(0)+21,104,'710 m',8.6,rust,0,True)
    else:
        line(X(0)+2,Y(h),X(0)+17,Y(h)+4,rust,.7)
        c.setFillColor(HexColor(paper));c.roundRect(X(0)+16,Y(h)-3,34,13,2,fill=1,stroke=0)
        text(X(0)+33,Y(h)+.5,'360 m',8.6,rust,1,True)
    dot(X(-1),Y((800+2*h)/3),rust,2.4)
dot(X(-3),Y(800),ink,3.1)
text(10,107,'Eye at 800 m',9,ink,0,True)
dot(X(-1),Y(790),teal,2.8)
text(X(-1),112,'Near rim at 790 m',9,teal,1,True)
line(X(-1),108,X(-1),Y(790)+3,teal,.75)
text(444,112,'Central section   ·   x = 0',8.6,grey,2)
text(431,2,'y  (km)',8.6,grey,2)
c.showPage();c.save()

# Equal exposed areas but different connectivity at the 600 m waterline.
start('islands',456,242)
water='#CFEBEE'
waterline='#26707C'
W=206
axis=np.linspace(-2,2,385)
for x0,t,ttl,accent in [(5,0,"A     A dry crossing",blue),(245,1,"B     Two islands",rust)]:
    X=lambda a:x0+W*(a+2)/4
    Y=lambda b:17+W*(b+2)/4
    zz=field(axis,axis,t)
    cont=contourpy.contour_generator(x=axis,y=axis,z=zz,fill_type='OuterOffset')
    text(x0,230,ttl,11,accent,0,True)
    text(x0+W,230,'10.194 km²',9,grey,2,True)
    lev=[-1,600,640,675,700,710,720,740,760,780,790,801]
    colors=[water,'#507F70','#7FA08A','#A4B68C','#C3C38F','#DED29B','#EBD2A2',
            '#E5BD88','#D49B6B','#B67853','#8C523B']
    for l,r,co in zip(lev,lev[1:],colors):
        pa,ix=cont.filled(l,r)
        c.setFillColor(HexColor(co))
        c.setStrokeColor(HexColor(co));c.setLineWidth(.15)
        for pts,idx in zip(pa,ix):
            obj=c.beginPath()
            for a,b in zip(idx,idx[1:]):
                obj.moveTo(X(pts[a,0]),Y(pts[a,1]))
                for x,y in pts[a+1:b]:obj.lineTo(X(x),Y(y))
                obj.close()
            c.drawPath(obj,stroke=1,fill=1,fillMode=0)
    for v in [600,700,720,740,760,780,790]:
        for pts in cont.lines(v):
            path([(X(x),Y(y)) for x,y in pts],waterline if v==600 else '#756B52',.9 if v==600 else .32)
    for y in [-1.93,1.93]:
        text(X(0),Y(y)-2.2,'Near edge' if y<0 else 'Far edge',7.9,waterline,1)
    line(X(-2),Y(0),X(2),Y(0),paper,1,(2,3))
    pts=[(X(row(y,t)[1]),Y(y)) for y in np.linspace(-1,1,500)]
    path(pts,paper,3.7)
    path(pts,accent,1.9)
    for u,label in [(-1,'P'),(0,''),(1,'Q')]:
        dot(X(u),Y(u),ink,3.2)
        if label:
            text(X(u)+(10 if u<0 else -10),Y(u)-3,label,10.8,paper,1,True)
    text(X(0),3,'Pass at '+('710' if t==0 else '360')+' m',9.4,accent,1,True)
    if t==1:
        text(X(.8),Y(0)-2.6,'600 m',8.1,waterline,1,True)
line(228,16,228,224,rule,.7)
c.showPage();c.save()

# The distribution of changing lengths. Both columns are read from near to far.
start('balance',456,147)
up='#366F73'
down='#AC4A24'
def block(x,y,w,h,col):
    c.setFillColor(HexColor(col))
    c.rect(x,y,w,h,stroke=0,fill=1)
for name,x,w in [('Between the peaks',35,168),('Beyond the far peak',232,210)]:
    text(x,132,name,10,ink,0,True)
    line(x,126,x+w,126,rule)
    for j in range(int(w/42)+1):
        line(x+42*j,39,x+42*j,117,rule,.6,(1.4,2))
for yy,letter,vals,rows in [(90,'A',[2,2,1,4],[up,up,up,down]),
                            (48,'B',[1,1,1,1,3,2],[up,down,down,up,up,down])]:
    text(7,yy+8,letter,13,blue if letter=='A' else rust,0,True)
    x=35
    for j,(v,co) in enumerate(zip(vals,rows)):
        if j==len(vals)-2:x=232
        block(x+1,yy,42*v-2,26,co)
        arrow='↑' if (letter=='A' and j==1) or (letter=='B' and j in [2,3]) else '↓'
        text(x+21*v,yy+9,str(v)+' '+arrow,10.3,paper,1,True)
        x+=42*v
for x,lab,col in [(35,'710 to 720 m     ·     5 lengths',up),(232,'360 to 710 m     ·     4 lengths',down)]:
    block(x,20,10,10,col);text(x+15,21.3,lab,9.5,col,0,True)
text(35,3,'Each unit of length is 125 metres. The arrows show whether the ground rises or falls.',8.9,grey)
c.showPage();c.save()

start('blend',456,144)
# In the left panel the trace follows the crest p(y), starting at the near summit.
X=lambda v:30+176*(v+1)/2
Y=lambda v:28+85*(v-350)/450
text(0,130,'Height on the best route',10.2,ink,0,True)
for z0 in [360,535,710,800]:
    line(X(-1),Y(z0),X(1),Y(z0),rule)
    text(23,Y(z0)-3,str(z0),8.6,grey,2)
for j in [-1,0,1]:
    line(X(j),Y(360),X(j),Y(800),rule,.5,(2,3))
    text(X(j),13,['Near top','Pass','Far top'][j+1],8.4,grey,1)
for v,col,ds in [(1,rust,()),(.5,teal,(2,1.7)),(0,blue,(4,2.4))]:
    path([(X(y),Y(row(y,v)[0])) for y in np.linspace(-1,1,800)],col,1.7,ds)
    dot(X(0),Y(row(0,v)[0]),col,2.7)
for j in [-1,1]:dot(X(j),Y(800),ink,2.5)
line(228,12,228,130,rule,.7)
text(248,130,'Fall in mean square height  (m²)',10.2,ink,0,True)
_,_,gap=moments()
X=lambda v:280+162*v
Y=lambda v:29+82*v/(gap/4)
for y in [0,500,1072.883909]:
    text(272,Y(y)-3,'1,073' if y>1000 else str(y),8.3,grey,2)
    line(X(0),Y(y),X(1),Y(y),rule)
for x,label in [(0,'A'),(.5,'Halfway'),(1,'B')]:
    line(X(x),Y(0),X(x),Y(gap/4),rule,.5,(2,2))
    text(X(x),13,label,8.8,grey,1)
pts=[(X(v),Y(gap*v*(1-v))) for v in np.linspace(0,1,350)]
path(pts,teal,0,fill='#D8ECE5')
path(pts,teal,1.8)
for t,col in [(0,blue),(.5,teal),(1,rust)]:
    dot(X(t),Y(gap*t*(1-t)),col,3.2)
c.showPage();c.save()

start('choices',456,148)
x0=10; W=318
a,b=360.,710.
def num(z):
    return f'{z:,.5f}'.rstrip('0').rstrip('.')
for n,bit in enumerate((1,0,1)):
    q=2**(-2-n)
    y=118-48*n
    block(x0,y,W,10,'#E0E9E6')
    block(x0,y,W*q,10,rust if bit==0 else teal)
    block(x0+W*(1-q),y,W*q,10,rust if bit==1 else teal)
    text(x0,y+14,num(a),8.7,ink)
    text(x0+W,y+14,num(b),8.7,ink,2)
    lo=a+(b-a)*(1-q)*bit;hi=lo+q*(b-a)
    text(342,y+7,['Right quarter','Left eighth','Right sixteenth'][n],9.1,rust,0,True)
    text(342,y-4,num(lo)+'–'+num(hi)+' m',8.1,grey)
    if n<2:
        left=x0+W*(1-q)*bit
        line(left,y-1,x0+45,y-24,rule,.75,(2,2))
        line(left+W*q,y-1,x0+W-45,y-24,rule,.75,(2,2))
    a,b=lo,hi
c.showPage();c.save()

start('third',456,175)
for j,(t,ttl,accent) in enumerate([(0,'A   ·   710 m',blue),(1,'B   ·   360 m',rust),('C','Third   ·   720 m',teal)]):
    x0=7+152*j
    X=lambda v:x0+(v+2)*34
    Y=lambda v:29+112*v/800
    text(x0,160,ttl,11,accent,0,True)
    mid=-.25 if j==2 else 0
    peak=.5 if j==2 else 1
    for v in [-1,mid,peak]:
        line(X(v),Y(0),X(v),Y(800),rule,.55,(2,2))
    points=[(X(y),Y(row(y,t)[0])) for y in np.linspace(-2,2,700)]
    path(points,accent,0,fill=['#E3ECF4','#F8E7D9','#DBECE5'][j])
    for h in [0,360,720,800]:line(X(-2),Y(h),X(2),Y(h),rule,.55)
    path(points,accent,1.5)
    for v in [-1,mid,peak]:dot(X(v),Y(row(v,t)[0]),accent,2.8)
    for v,lab in [(-1,'P'),(peak,'Q′' if j==2 else 'Q')]:
        text(X(v),146,lab,8.6,ink,1,True)
        text(X(v),14,'−1' if v==-1 else ('½' if j==2 else '1'),8.6,grey,1)
    text(x0+68,1,'Depth in km',8.2,grey,1)
    if j==2:
        line(X(.5)+6,Y(800)+8,X(1)-5,Y(800)+8,grey,.7)
        line(X(1)-7,Y(800)+6.4,X(1)-5,Y(800)+8,grey,.7)
        line(X(1)-7,Y(800)+9.6,X(1)-5,Y(800)+8,grey,.7)
        text(X(1),146,'Q',8.6,ink,1,True)
        text(X(1),14,'1',8.6,grey,1)
c.showPage();c.save()
