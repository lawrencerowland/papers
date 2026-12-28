"""Vector figures for From skylines to decisions, in PDF points. Requires ReportLab."""
import math
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as color
from reportlab.lib.units import mm

ink='#172F3D'
teal='#006D63'
rust='#AC431D'
muted='#465E69'
rule='#B6CAC6'
blue='#365D8C'
width=152*mm
def begin(name,H):
    global c
    c=canvas.Canvas(name+'.pdf',pagesize=(width,H),invariant=1,pageCompression=1)
    c.setTitle(name)
    c.setAuthor('Experiments in AI')
    c.setLineCap(1)
    c.setLineJoin(1)
def label(x,y,t,col=muted,s=9,align='left',bold=False):
    c.setFillColor(color(col))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',s)
    {'left':c.drawString,'mid':c.drawCentredString,'right':c.drawRightString}[align](x,y,t)
def line(x,y,u,v,col=rule,w=.5):
    c.setLineWidth(w)
    c.setStrokeColor(color(col))
    c.line(x,y,u,v)
def dot(x,y,r,col,open=False):
    c.setLineWidth(1.15)
    c.setStrokeColor(color(col))
    c.setFillColor(color('#ffffff' if open else col))
    c.circle(x,y,r,stroke=1,fill=1)
def poly(points,col,w=1.4):
    c.setLineWidth(w)
    c.setStrokeColor(color(col))
    p=c.beginPath()
    p.moveTo(*points[0])
    for x,y in points[1:]:
        p.lineTo(x,y)
    c.drawPath(p,stroke=1,fill=0)

def step(t):
    if t<=.001:
        return 0.
    if t>=.999:
        return 1.
    a,b=math.exp(-1/t),math.exp(-1/(1-t))
    return a/(a+b)

def arc():
    begin('annulus',104)
    for a,r in enumerate((.42,.75,1.)):
        x=53+141*a
        y=58
        R=39
        eps=.065
        c.setLineWidth(.5)
        c.setStrokeColor(color(rule))
        c.circle(x,y,R)
        for sx in [-1,1]:
            line(x-27.6,y-27.6*sx,x+27.6,y+27.6*sx,rule,.75)
        c.setStrokeColor(color(muted))
        c.setLineWidth(1)
        c.circle(x,y,r*R)
        phi=.5*math.asin(eps/(r*r))
        for j in range(4):
            p=math.pi*(j+.5)/2
            poly([(x+r*R*math.cos(p+phi*k/30),y+r*R*math.sin(p+phi*k/30))
                  for k in range(-30,31)],teal,3.5)
        label(x+47,y-4,str(round(400*phi/math.pi,1))+'%',teal,10,bold=True)
        dot(x,y,1.5,ink)
        label(x,3,'r = '+str(r),muted,9,'mid')
    c.save()

def opposite():
    begin('opposite',189)
    for j in range(3):
        x=width*(j+.5)/3
        y=111
        a=(1.5,-1.5,0)[j]
        col=(teal,blue,rust)[j]
        label(x,177,['East only','West only','Both maps'][j],col,10,'mid',True)
        cx=lambda v:x+27*v
        cy=lambda v:y+27*v
        c.setFillColor(color('#F3F7F5'))
        c.setStrokeColor(color(rule))
        c.setLineWidth(.6)
        c.rect(cx(-2),cy(-2),108,108,fill=1,stroke=1)
        for w in [-1,1]:
            line(cx(-2),cy(w),cx(2),cy(w))
        line(cx(-2),y,cx(2),y,muted,.8)
        if j<2:
            poly([(cx(v),cy(u)) for v,u in [(-1,-1),(a,-1),(a,1),(1,1)]],col,2.1)
            dot(cx(a),y,3,col,True)
        else:
            line(cx(-1),cy(-1),cx(1),cy(1),col,2.1)
            dot(cx(0),y,3,col,True)
        for v,s in [(-1,'P'),(1,'Q')]:
            dot(cx(v),cy(v),2.7,ink)
            label(cx(v),cy(v)+(6 if v==1 else -13),s,ink,9,'mid',True)
        label(x,42,['400 m','400 m','412 m'][j],col,9.4,'mid',True)
        line(cx(-1.6),10,cx(1.6),10,rule,.7)
        for side,cl in [(1,teal),(-1,blue)]:
            if j<2 and a*side<0:
                continue
            poly([(cx(v/250),10+17*(1-step(((v/250-side*1.5)/.05)**2))) for v in range(-400,401)],cl,1.1)
        dot(cx(a),27 if j<2 else 10,2.4,col)
        if j==2:
            label(x,20,'388',rust,8,'mid',True)
        else:
            label(x,20,'400',col,8,'mid',True)
    c.save()

def missing():
    begin('missing',181)
    x=lambda a:79+338*a
    draw=lambda k,a:1-step((2*(5*a-k))**2)
    for j,t in enumerate('ABCD',1):
        label(x(j/5),170,t,ink,10,'mid',True)
        line(x(j/5),20,x(j/5),165,rule,.55)
    for i in range(1,6):
        y=173-31*i
        col=teal if i<5 else rust
        label(3,y+2,'Map '+str(i) if i<5 else 'Minimum',col,9.3,bold=True)
        label(71,y,'388',muted,8,'right')
        if i<5:
            label(71,y+17,'400',muted,8,'right')
        line(x(0),y,x(1),y,rule,.45)
        poly([(x(a/900),y+(20*sum(draw(k,a/900) for k in range(1,5) if i!=k) if i<5 else 0))
              for a in range(901)],col,1.65)
        if i<5:
            for j in range(1,5):
                dot(x(j/5),y+(0 if j==i else 20),2.6,rust if j==i else teal,False)
    for v,t in [(0,'0'),(.5,'0.5'),(1,'1 km')]:
        label(x(v),3,t,muted,8.4,'mid' if v!=1 else 'right')
    c.save()

if __name__=='__main__':
    arc()
    opposite()
    missing()
