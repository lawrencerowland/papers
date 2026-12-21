"""Vector diagrams for the manuscript. Run from the project directory."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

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
    c=Canvas(str(Path(__file__).resolve().parents[1]/(name+'.pdf')),pagesize=(480,h),invariant=1)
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


def make_tree(x,y,balanced):
    # Coordinates are exactly depth on the horizontal axis.
    xs=[x+146*t for t in (0,.25,.75,.875)]
    levels=[y+21,y+7,y-7,y-21]
    for yl in levels: dot(x,yl,2.3,slate)
    live={j:(x,z) for j,z in enumerate(levels)}
    pairs=[(0,1),(2,3),(4,5)] if balanced else [(0,1),(4,2),(5,3)]
    marks=[]
    for j,(a,b) in enumerate(pairs,1):
        (xa,ya),(xb,yb)=live.pop(a),live.pop(b)
        xn=xs[j];yn=(ya+yb)/2
        for xx,yy,tag in [(xa,ya,a),(xb,yb,b)]:
            col=teal if tag==4 else slate
            line(xx,yy,xn,yy,col,2.3 if tag==4 else 1.45)
        line(xn,ya,xn,yb,slate,1.45)
        live[3+j]=(xn,yn)
        if j==3:line(xn,yn,x+147,yn,slate,1.45)
        marks.append((xn,yn,j))
    for xn,yn,j in marks:
        dot(xn,yn,5.6,teal if j==1 else pine)
        label(xn,yn-2.7,str(j),7.6,white,True)
def crossing():
    fig("crossings",153)
    label(1,141,"Area in sixths",10.6,pine,True,'left')
    label(268,141,"Between mergers 1 and 2",9,slate,False,'right')
    X=lambda t: 28+407*(t-.25)
    Y=lambda v: 31+58*v
    for v in (.5,1,1.5):
        line(X(.25),Y(v),X(.75),Y(v),hair,.55)
        label(19,Y(v)-3,("%g"%v),8.8,slate,False,'right')
    for t in (.25,.75):
        c.setDash(2,2.1)
        line(X(t),Y(0),X(t),Y(1.76),slate,.66)
        c.setDash()
    line(X(.25)-4,Y(0),X(.75)+3,Y(0),hair,.65)
    for v,lab in zip((.25,1/3,.5,2/3,.75),("1/4","1/3","1/2","2/3","3/4")):
        line(X(v),Y(0)-3,X(v),Y(0),hair,.7)
        label(X(v),16,lab,9,rust if lab in ("1/3","2/3") else slate,lab in ("1/3","2/3"))
    label(X(.5),2,"Depth below the peaks",9.2,pine,True)
    for f,col,name in [(lambda t:t,teal,'A'),(lambda t:3*t*t,rust,'B'),(lambda t:2*t,slate,'C')]:
        path([(X(t),Y(f(t))) for t in [.25+i/300 for i in range(151)]],col,2.2)
        label(X(.75)+7,Y(f(.75))-3,name,9.8,col,True,'left')
    for t,z in [(1/3,1/3),(2/3,4/3)]:
        dot(X(t),Y(z),4.5,white);dot(X(t),Y(z),3.05,pine)
    line(280,2,280,150,hair,.6)
    for mid,bal,cap in [(108,False,"Stay on A"),(32,True,"Change twice")]:
        label(300,mid+33,cap,10.5,pine,True,'left')
        label(472,mid+33,"Two pairs" if bal else "One pair gains a leaf",8.45,slate,False,'right')
        make_tree(306,mid,bal)
    c.save()

def routes():
    fig("routes",123)
    xs=[25,145,265,395]
    yy=[80,50,20]
    for a,s in zip(xs,["At birth","First crossing","Second crossing","Next merger"]):
        label(a if a>30 else 0,108,s,9.6,pine,True,'centre' if a>30 else 'left')
    for y,l in zip(yy,"ABC"):
        line(xs[0],y,xs[-1],y,hair,1.45)
        label(5,y-3.4,l,10.5,pine,True)
        for x in xs:dot(x,y,2.45,slate)
    for i in range(2):
        x=xs[i+1];line(x,yy[i],x,yy[i+1],teal,2.8)
        label(x+10,(yy[i]+yy[i+1])/2-3.3,["A = B","B = C"][i],9,teal,True,'left')
        label(x,5,["1/3","2/3"][i],9,slate,False)
    for i in range(3):
        x,z=xs[i],xs[i+1];y=yy[i];line(x,y,z,y,teal,2.8)
        dot(x,y,3.8,teal);dot(z,y,3.8,teal)
        u=(x+z)*.5
        path([(u-4,y+4),(u+2,y),(u-4,y-4)],teal,2)
    for i,y in enumerate(yy):label(410,y-3.3,"event 2" if i<2 else "event 3",10,slate if i<2 else teal,i==2,'left')
    c.save()

def tree(leafx,pairs,ys,number=True,nine=False):
    d={str(i+1):(a,ys[0]) for i,a in enumerate(leafx)}
    for j,(left,right) in enumerate(pairs,1):
        x,y=d[left];X,Y=d[right]
        g = ys[j]
        mid=(x+X)/2
        z=teal if j==1 else rust if j==2 else pine
        if nine:z=teal if j<=3 else rust if j<=6 else pine
        line(x,y,x,g,z,1.95);line(X,Y,X,g,z,1.95)
        line(x,g,X,g,z,1.95);dot(mid,g,3.35 if not nine else 2.75,z)
        d[''.join(sorted(left+right))]=(mid,g)
    line(mid,g,mid,8,pine,1.95);dot(mid,g,3.1,pine)
    for i,a in enumerate(leafx):
        dot(a,ys[0],2.85 if not nine else 2.3,pine)
        if number:label(a,ys[0]+7,str(i+1),9.5 if not nine else 9.2,pine,True)

def nine():
    fig('nine',136)
    # Leaf order in the right diagram changes to keep the tree planar.
    label(117,123,'Peak 9 joins the balanced four',10.5,pine,True)
    label(363,123,'Peak 9 joins the other four',10.5,pine,True)
    y=[99,89,79,69,59,49,39,26,15]
    for a in y[1:]:
        line(5,a,230,a,hair,.42);line(250,a,475,a,hair,.42)
    joins = [('1','2'),('3','4'),('5','6'),('56','7'),('567','8'),('12','34')]
    for i,order in enumerate(['123495678','123495678']):
        loc=[16+i*244+25.5*order.index(str(a)) for a in range(1,10)]
        extra = [('1234','9'),('12349','5678')] if not i else [('9','5678'),('1234','56789')]
        tree(loc,joins+extra,y,True,True)
    c.save()



def correction_map():
    fig('support',111)
    x0,x1=25,455
    X=lambda z:x0+430*(z-.46)/.33
    line(x0,34,x1,34,slate,1)
    for a,b,col in [(.48,.52,amber),(.73,.77,amber),(.54,.63,sage),(.655,.705,HexColor('#DCE6ED'))]:
        c.setFillColor(col); c.rect(X(a),35,X(b)-X(a),49,fill=1,stroke=0)
    for x,s in [(.5,'1/2'),(.75,'3/4')]:
        xx=X(x)
        c.setDash(2,2)
        line(xx,28,xx,86,rust,.8)
        c.setDash()
        label(xx,16,s,9.4,slate,True)
        label(xx,95,"Event 2" if x<.6 else "Event 1",10.2,pine,True)
    label(X(.585),95,"Cuts in I",10.2,teal,True)
    label(X(.68),95,"Correction",10.2,pine,True)
    for a,b in [(.54,.63),(.655,.705)]:
        line(X(a),31,X(a),36,hair,.7);line(X(b),31,X(b),36,hair,.7)
    for j,intervals in enumerate([[ (.54,.63) ],[(.54,.573),(.597,.63)],[(.54,.555),(.558,.573),(.597,.612),(.615,.63)]]):
        for a,b in intervals:line(X(a)+1,75-15*j,X(b)-1,75-15*j,teal,3)
    label(X(.68),62,"Adjust",9,slate,True)
    label(X(.68),49,"H",10.2,pine,True)
    label(470,6,"Height",9.5,slate,True,'right')
    c.save()

def sparse_map():
    fig('exponents',108)
    label(6,93,"All positive integers",10,pine,True,'left')
    label(473,93,"Divergent reciprocal sum",9.5,teal,False,'right')
    label(6,44,"Powers of two",10,pine,True,'left')
    label(473,44,"Convergent reciprocal sum",9.5,rust,False,'right')
    for y,co,vals in [(75,teal,range(1,33)),(27,rust,[1,2,4,8,16,32])]:
        XX=lambda v: 10+457*(v-1)/31
        line(10,y,467,y,hair,.75)
        for x in vals:dot(XX(x),y,2.7,co)
        for x in ([1,4,8,16,24,32] if y>40 else vals):
            label(XX(x),y-14,str(x),8.7,slate,False)
    c.save()

if __name__=="__main__":
    correction_map()
    sparse_map()
    nine()
    crossing()
    routes()
