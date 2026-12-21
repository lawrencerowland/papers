"""Regenerate the two vector figures used by the manuscript.
Requires reportlab, numpy, scipy. Fonts fall back to Helvetica if needed."""
from pathlib import Path
from math import pi, sin, cos
import numpy as np
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from verify import Core, ell, L, RHO

base = Path("/usr/share/fonts/truetype/artifacts/ibm-plex-sans")
reg,bold="Helvetica","Helvetica-Bold"
if (base/'IBMPlexSans_400Regular.ttf').exists():
    for name,f in (('Plex','400Regular'),('PlexB','700Bold')):
        pdfmetrics.registerFont(TTFont(name,str(base/('IBMPlexSans_'+f+'.ttf'))))
    reg,bold='Plex','PlexB'

ink,pine,teal,sage,rust,hair,slate,amber,paper = [
    HexColor('#'+x) for x in ('172522','103D37','006752','DAEEE7','AC4422',
                              'B5C9C2','435B56','FCE8D9','F1F6F3')]
white=HexColor('#FFFFFF')
def fig(name,h):
    global c
    c=Canvas(name+'.pdf',pagesize=(480,h),invariant=1)
    c.setAuthor('');c.setCreator('Local figure generator');c.setTitle(name)
    c.setLineCap(1);c.setLineJoin(1)

def line(x,y,X,Y,color=hair,w=.65):
    c.setStrokeColor(color);c.setLineWidth(w);c.line(x,y,X,Y)

def path(points,color=teal,w=1,fill=None):
    p=c.beginPath();p.moveTo(*points[0])
    for pt in points[1:]: p.lineTo(*pt)
    if fill: p.close();c.setFillColor(fill)
    c.setLineWidth(w);c.setStrokeColor(color)
    c.drawPath(p,stroke=int(w!=0),fill=int(fill is not None))

def dot(x,y,r,color=teal):
    c.setFillColor(color);c.circle(x,y,r,stroke=0,fill=1)

def label(x,y,s,size=10,col=slate,b=False,align='centre'):
    c.setFont(bold if b else reg,size);c.setFillColor(col)
    {'left':c.drawString,'right':c.drawRightString,'centre':c.drawCentredString}[align](x,y,s)

def passes():
    fig("passes",158)
    levels = [(0, "0"), (.25, "1/4"), (.5, "1/2"), (.75, "3/4"), (1, "1")]
    y = lambda z: 25 + 108*z
    for centre,s,t,desc in [(131,.25,"Pass at 1/4","Two islands"),
                             (363,.75,"Pass at 3/4","One island")]:
        left,right=centre-89,centre+89
        for z,txt in levels:
            if z==.5:
                c.setDash(3,3)
                line(left,y(z),right,y(z),rust,1)
                c.setDash()
            else:
                line(left,y(z),right,y(z),hair,.6)
            label(left-6,y(z)-3,txt,8.8,rust if z==.5 else slate,z==.5,"right")
        for off,txt in [(-57,"P"),(57,"Q")]:
            x=centre+off
            line(centre,y(s),x,y(1),pine,2.3)
            dot(x,y(1),3.4,pine)
            label(x,y(1)+8,txt,10,pine,True)
            if s<.5:
                dot(centre+off*(.5-s)/(1-s),y(.5),3.15,rust)
        line(centre,y(0),centre,y(s),pine,2.3)
        if s>.5:
            dot(centre,y(.5),3.15,rust)
        dot(centre,y(s),4.2,white)
        dot(centre,y(s),3.1,teal)
        label(centre+9,y(s)-3,t,9,teal,True,"left")
        label(centre,6,desc+" at 1/2",10.2,pine,True)
    line(247,4,247,150,hair,.8)
    c.save()



def sector():
    fig('sector',182)
    ox,oy,R=87,86,72
    xy=lambda p,r:(ox+R*r*cos(p),oy+R*r*sin(p))
    m=Core('power',0.5)
    label(87,169,'The saddle near its centre',10.7,pine,True)
    for k in range(4):
        a=k*pi/2
        fill=sage if k%2==0 else amber
        path([(ox,oy)]+[xy(t,1) for t in np.linspace(a-pi/4,a+pi/4,100)],pine,0,fill)
        path([(ox,oy)]+[xy(t,1) for t in np.linspace(a-ell/2,a+ell/2,80)],pine,0,white)
        col=teal if k%2==0 else rust
        for frac in (.006,.019,.037,.06):
            y=m.lu(np.log(RHO))+np.log(frac)
            v=np.linspace(0,1,411)
            radius=np.exp(m.lq(y,v)/2)/RHO
            assert max(radius)<1
            contour=[xy(a+(t-.5)*ell,r) for t,r in zip(v,radius)]
            q=np.geomspace(frac,1,147)
            pts=[xy(a-pi/4+p*L,(frac/p)**(2/3)) for p in q]
            end=[xy(a+pi/4-p*L,(frac/p)**(2/3)) for p in q[::-1]]
            path(pts+contour+end,col,.82)
        path([xy(a-pi/4,1),(ox,oy)],slate,.65)
    dot(ox,oy,2.1,pine)
    c.setLineWidth(.8);c.setStrokeColor(slate);c.circle(ox,oy,R,stroke=1,fill=0)
    label(87,2,'White sectors supply the missing area.',8.85,slate)
    line(186,4,186,161,hair,.75)
    label(334,169,'Squared radius in one white sector',10.7,pine,True)
    x0,y0,x1,y1=217,36,470,145
    X=lambda x:x0+(x1-x0)*x
    Y=lambda y:y0+(y1-y0)*y/30
    y=m.lu(np.log(.02*RHO))
    v=np.linspace(0,1,1000)
    qa=m.b_over_a(y)*m.q_over_b(y,v)
    path([(x0,y0)]+[(X(t),Y(z)) for t,z in zip(v,qa)]+[(x1,y0)],teal,0,sage)
    for j in (0,10,20,30):
        line(x0,Y(j),x1,Y(j),hair,.55)
        label(x0-5,Y(j)-3,str(j),8.5,slate,False,'right')
    path([(X(t),Y(z)) for t,z in zip(v,qa)],teal,1.8)
    c.setDash(3.2,2.8);line(x0,Y(21),x1,Y(21),rust,.9);c.setDash()
    label(X(.5),Y(21)-12,'Mean = 21',9.4,rust,True)
    for t,s in [(0,'Edge'),(0.5,'Axis'),(1,'Edge')]:
        label(X(t),y0-12,s,8.8,pine)
    label(X(.5),2,'Ratio to the squared radius at the edge',8.85,slate)
    c.save()


if __name__ == "__main__":
    passes()
    sector()
