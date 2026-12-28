"""Build the three comparison diagrams using ReportLab."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

W,H=454,112
g=canvas.Canvas("pairs.pdf",pagesize=(W,H),invariant=True)
g.setTitle("A fixed response with three different matches")
ink='#192D36'
muted='#49606B'
line='#BFCDCD'
map_colour={'R':'#AB4232', 'G':'#1C6853','B':'#335E98'}

def label(x,y,s,size=9,font='Helvetica',colour=ink,center=True):
    g.setFillColor(HexColor(colour))
    g.setFont(font,size)
    (g.drawCentredString if center else g.drawString)(x,y,s)

def pair(x,y,s):
    for d,letter in zip([-11,11],s):
        g.setFillColor(HexColor(map_colour[letter]))
        g.circle(x+d,y,9,fill=1,stroke=0)
        label(x+d,y-3.1,letter,8.7,'Helvetica-Bold','#FFFFFF')

def rule(x1,y1,x2,y2):
    g.setStrokeColor(HexColor(line))
    g.setLineWidth(.62)
    g.line(x1,y1,x2,y2)

width=W/3
for k,(name,match,result) in enumerate([('red','RB','yes, no'),('green','BG','no, yes'),('blue','GR','no, no')]):
    x=(k+.5)*width
    if k: rule(k*width,6,k*width,H-6)
    label(x,96,'Is it '+name+'?',11,'Helvetica-Bold')
    label(x-36,76,'First tray',8.3,colour=muted)
    label(x+36,76,'Second tray',8.3,colour=muted)
    pair(x-36,57,'RG')
    pair(x+36,57,match)
    label(x,54,'=',11,'Helvetica',muted)
    rule(x-57,37,x+57,37)
    label(x,21,'Both give',8.5,colour=muted)
    label(x,8,result,10,'Helvetica-Bold')
g.showPage()
g.save()
