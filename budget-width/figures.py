"""Vector figures for the article, in PDF points. Requires ReportLab."""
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
def segment(x,y,u,col):
    line(x,y,u,y,col,2.1)
    dot(x,y,2.35,col)
    dot(u,y,2.35,col,True)
def bands():
    begin('budget-bands',166)
    label(0,152,'Climb and distance',ink,9.7,bold=True)
    label(width,152,'Budget in metres',ink,9.7,'right',True)
    start=88
    X=lambda t:start+(width-10-start)*(t-400)/130
    for b in [400,420,450,480,510,530]:
        line(X(b),29,X(b),127,rule,.45)
        label(X(b),132,str(b),muted,8.8,'mid')
    for i,centre in enumerate((420,450,480,510)):
        d=7/1.11**i
        y=115-25*i
        label(0,y-3,str(centre)+' m',ink,9.3,bold=True)
        label(75,y-3,f'{d:.3f} km',muted,8.7,'right')
        if i>0:
            segment(X(centre-d),y+4.3,X(centre+d),teal)
        segment(X(centre-2*d if i else centre),y-4.3,X(centre+2*d),rust)
    segment(3,10,23,teal)
    label(30,7,'One fixed observation',ink,9.4)
    segment(187,10,207,rust)
    label(214,7,'Varying readings, fixed true costs',ink,9.4)
    c.save()
def step(t):
    if t<=0: return 0
    if t>=1: return 1
    l=math.exp(-1/t)
    return l/(l+math.exp(-1/(1-t)))
def inverse(u,v):
    phase=-6*math.pi*(1-step((u*u+v*v-.04)/.12))
    cs=math.cos(phase)
    sn=math.sin(phase)
    return 1.5+u*cs-v*sn, u*sn+v*cs
def spiral():
    begin('winding-pass',211)
    label(0,199,'Plan view',ink,10,bold=True)
    label(256,199,'The opening, enlarged',ink,10,bold=True)
    line(232,27,232,191)
    for zoom in (False,True):
        s=166 if zoom else 64
        x0=342-1.5*s if zoom else 83
        y0=108
        X=lambda x:x0+x*s
        Y=lambda y:y0+y*s
        def path(ps,col,w):
            p=c.beginPath()
            p.moveTo(X(ps[0][0]),Y(ps[0][1]))
            for x,y in ps[1:]:
                p.lineTo(X(x),Y(y))
            c.setLineWidth(w)
            c.setStrokeColor(color(col))
            c.drawPath(p)
        for radius,fill in ((.4,'#E8F3F0'),(.2,'#FFFFFF')):
            c.setFillColor(color(fill))
            c.setStrokeColor(color(rule))
            c.setLineWidth(.5)
            c.circle(X(1.5),y0,radius*s,fill=1,stroke=1)
        for sign in [-1,1]:
            pts=[inverse(sign*(.05+.438*i/450),0) for i in range(451)]
            if sign<0 and not zoom: pts.append((-1.245,0))
            path(pts,rust,1.28 if zoom else .69)
        route=[inverse(0,.48*(i/470-1)) for i in range(941)]
        if not zoom:route=[(-1,-1),(1.5,-1)]+route+[(1.5,1),(1,1)]
        path(route,teal,1.5 if zoom else .85)
        dot(X(1.5),y0,1.95,teal)
        if zoom:
            label(X(1.5)-4,y0+5,'400',ink,8.8,'right',True)
        else:
            path([(-1,-1),(1,1)],blue,1.9)
            for r,name in ((-1,'P'),(1,'Q')):
                dot(X(r),Y(r),2.65,ink)
                label(X(r)-7,Y(r)-2,name,ink,10,'right',True)
            label(X(0)-16,y0-11,'388',rust,8.8,'right',True)
    for x,col,t in [(1,blue,'Direct walk'),(103,teal,'Walk with 400 m ascent'),(269,rust,'Crossing at or below 388 m')]:
        line(x,10,x+16,10,col,1.8)
        label(x+22,7,t,ink,9.1)
    c.save()
if __name__=='__main__':
    bands()
    spiral()
