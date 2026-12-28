"""Rebuild with Python 3, reportlab and matplotlib. Optional font root in PAPER_FONTS.
Run python3 reading.py [output.pdf]. The original uses IBM Plex Sans and Fraunces.
"""
from pathlib import Path
import sys, os, math
from math import pi, cos, sin, exp
import matplotlib as mpl
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

out = Path(sys.argv[1]) if len(sys.argv)>1 else Path("paper.pdf")
root=Path(os.environ.get("PAPER_FONTS","/usr/share/fonts/truetype/artifacts"))
alt=Path(mpl.get_data_path())/"fonts"/"ttf"
portable=not (root/"ibm-plex-sans/IBMPlexSans_400Regular.ttf").exists()
for name,path,fall in [
    ("P","ibm-plex-sans/IBMPlexSans_400Regular","DejaVuSans"),
    ("B","ibm-plex-sans/IBMPlexSans_700Bold","DejaVuSans-Bold"),
    ("I","ibm-plex-sans/IBMPlexSans_400Regular_Italic","DejaVuSans-Oblique"),
    ("F","fraunces/Fraunces_400Regular","DejaVuSerif")]:
    chosen=root/(path+".ttf")
    fm.registerFont(TTFont(name,str(chosen if chosen.exists() else alt/(fall+".ttf"))))
fm.registerFontFamily('P',normal='P',bold='B',italic='I',boldItalic='B')
mpl.rcParams['mathtext.fontset']='stix'
parser=MathTextParser("path")
COLORS={}
def C(col):
    if col not in COLORS: COLORS[col]=HexColor('#'+col)
    return COLORS[col]
ink="172E39"; body="1B3540"; slate="46616C"; teal="006B63"; rust="A64521"; gray="C6D6D4"
fog="EDF5F2"; peach="FBF0E6"; white="FFFFFF"; sand="EDD9BB"; sky="33608A"
W,H=A4; L=48; D=W-2*L
cv=canvas.Canvas(str(out),pagesize=A4,pageCompression=1,invariant=1)
cv.setTitle("How many metres are in doubt?")
cv.setAuthor("ChatGPT, under the direction of Lawrence Rowland")
cv.setSubject("Certifying a walk under a hard ascent limit. Illustrated working paper, 27 December 2026.")
def bar(x,a,w,h,col):
    cv.setFillColor(C(col));cv.rect(x,a,w,h,fill=1,stroke=0)
def line(x,a,X,A,color=gray,w=.65):
    cv.setStrokeColor(C(color)); cv.setLineWidth(w);cv.line(x,a,X,A)
def dot(x,a,r,col,fill=None,w=1):
    cv.setStrokeColor(C(col));cv.setFillColor(C(fill or col));cv.setLineWidth(w)
    cv.circle(x,a,r,stroke=1,fill=1)
def text(x,a,s,face='P',size=11,col=body,pos='left'):
    if portable and face in ("P","B","I"): size*=.875
    if fm.stringWidth(s,face,size)>D+2: print("wide",s)
    cv.setFillColor(C(col));cv.setFont(face,size)
    getattr(cv,dict(left='drawString',right='drawRightString',middle='drawCentredString')[pos])(x,a,s)
def label(x,a,s,col=teal,pos='left',size=9):
    text(x,a,s,'B',size,col,pos)
num=0
def page(part,title,sz=26.3):
    global y,num
    num+=1
    cv.bookmarkPage("p%d"%num);cv.addOutlineEntry(title,'p%d'%num,level=0)
    label(L,H-36,'EXPERIMENTS IN AI     /     MATHEMATICS',teal)
    text(W-L,H-36,"LANDSCAPES     /     "+part,'B',9,slate,'right')
    line(L,H-46,W-L,H-46)
    y=H-63
    while fm.stringWidth(title,"F",sz)>D: sz-=.25
    text(L,y-sz,title,"F",sz,ink)
    y-=sz+16
def end(tag):
    assert y>48,(num,y)
    print(f"page {num:2d}   space {y-59:5.1f}    {tag}")
    line(L,47,W-L,47)
    folio="ILLUSTRATED PAPER   /   %02d"%num
    tag=tag.replace("Formal statements    /    ","Lean 4   /   ").replace("Formal statement    /    ","Lean 4   /   ").replace("    ·    ","  ·  ")
    room=D-fm.stringWidth(folio,"B",8.9)-17
    tag_size=min(9,room/fm.stringWidth(tag,"P",1))
    assert tag_size>=7.5
    text(L,30,tag,"P",tag_size,slate)
    text(W-L,30,folio,'B',8.9,teal,"right")
    cv.showPage()
def part(s,x,a,w,sz=11.75,ld=16.2,col=body,face="P"):
    if portable: sz*=.89
    p=Paragraph(s,ParagraphStyle("p",fontName=face,fontSize=sz,leading=ld,textColor=C(col),
                     splitLongWords=False,allowWidows=True,allowOrphans=True))
    _,h=p.wrap(w,H)
    p.drawOn(cv,x,a-h)
    return h
def para(s,sz=11.75,ld=16.2,gap=9,col=body):
    global y
    y-=part(s,L,y,D,sz,ld,col)+gap
def lead(s,gap=14):
    para(s,13.65,18.5,gap,teal)
def note(s,gap=10):
    para(s,10.2,13.7,gap,slate)
def head(s):
    global y
    y-=18
    text(L,y,s,"B",13.35,teal)
    y-=7
def skip(h):
    global y
    y-=h
def box(s,col=teal,shade=fog,sz=12.2,gap=12):
    global y
    st=ParagraphStyle("box",fontName="P",fontSize=sz*(.885 if portable else 1),leading=sz*1.39,textColor=C(ink))
    p=Paragraph(s,st); _,h=p.wrap(D-34,H);h+=21
    bar(L,y-h,D,h,shade);bar(L,y-h,3,h,col)
    p.drawOn(cv,L+17,y-h+11);y-=h+gap
def mathdraw(form,x,a,sz=16,col=ink):
    w,h,dep,glyphs,rects=parser.parse("$"+form+"$",dpi=72,prop=FontProperties(size=sz))
    if w>D-12:
        return mathdraw(form,x,a,sz*(D-14)/w,col)
    ll=x-w/2; yy=a-h+dep
    for f,s,c,u,v in glyphs:
        nf='math'+Path(f.fname).stem
        if nf not in fm.getRegisteredFontNames():
            fm.registerFont(TTFont(nf,str(f.fname)))
        if f.get_char_index(c)==0: print("missing",chr(c))
        text(ll+u,yy+v,chr(c),nf,s,col)
    for u,v,xw,xh in rects: bar(ll+u,yy+v,xw,xh,col)
    return float(h)
def eq(s,sz=16.8,gap=12,col=ink):
    global y
    y-=2
    y-=mathdraw(s,W/2,y,sz,col)+gap
def tbl(rows,cols,high=(),rh=24,sz=11.2):
    global y
    assert abs(sum(cols)-D)<.1
    for i,r in enumerate(rows):
        light=i in high
        if i==0 or light or i%2==0:bar(L,y-rh,D,rh,ink if i==0 else (fog if light else 'F6F8F7'))
        x=L
        for j,(s,w) in enumerate(zip(r,cols)):
            f='B' if i==0 or light else 'P'; k=sz-1 if i==0 else sz
            if fm.stringWidth(s,f,k*(.875 if portable else 1))>w-12: print("cell",num,s,w)
            text(x+9,y-(rh+k*.68)/2,s,f,k,white if i==0 else (teal if light else body))
            x+=w
        y-=rh
    line(L,y,W-L,y);y-=12
def link(s,url):
    return '<a color="#006B63" href="'+url+'"><u>'+s+'</u></a>'
def bands():
    global y
    x0=L+130; X=W-L-14; u=lambda b:x0+(b-400)*(X-x0)/30
    top=y-19
    for b in [400,402,406,410,414,416,420,426,430]:
        z=u(b);line(z,top-131,z,top-8,"DCE6E4")
        text(z,top,str(b),'P',9.3,slate,'middle')
    label(L,top,'CLIMB LIMIT  /  m',slate)
    for i,(title,lo,hi,col) in enumerate([('A     6.30 km',402,414,rust),('B     6.15 km',402,414,rust),('C     5.50 km',416,426,teal)]):
        v=top-24-i*28
        text(L,v-4,title,'B',11,ink)
        line(u(lo),v,u(hi),v,col,3.1);dot(u(lo),v,3.3,col);dot(u(hi),v,3.4,col,white,1.6)
    v=top-119;line(L,v+21,W-L,v+21,gray)
    text(L,v-4,"In doubt","B",11,ink)
    for lo,hi,col in [(402,414,rust),(416,426,teal)]:
        bar(u(lo),v-10,u(hi)-u(lo),20,col);label((u(lo)+u(hi))/2,v-3,str(hi-lo)+" m",white,"middle",10.3)
    y=top-145

page('ROUTE CHOICE','How many metres are in doubt?',31.8)
para("ChatGPT, under the direction of Lawrence Rowland    ·    27 December 2026",10.65,14,4,slate)
note("An illustrated introduction. "+link("Read the formal companion","https://science.experimentsin.ai/papers/budget-width/")+" or "+link("try measuring a route","https://science.experimentsin.ai/skyline/essai-07/")+".",10)
lead("You need a walk between two summits. It must stay within your climb limit and be no more than 10% longer than the shortest walk that meets it. Which route should you measure first?")
para("You know a 7 km route that climbs exactly 400 m. The map offers three shortcuts. A and B each climb somewhere between 402 and 414 m. C climbs between 416 and 426 m. Treat every combination of those readings as possible.")
bands()
note("Each line shows the climb limits at which that route can prevent a guarantee. A full dot includes the endpoint. A hollow dot leaves it out. The two spans together cover 22 m of possible limits.")
para("At <b>412 m</b>, only the long route is certain to fit. But if A fits, 7 km exceeds 1.10 × 6.30 km. B would also spoil the guarantee. Measure either one and it might come back too high, leaving the other in doubt. Two readings settle it. At <b>414 m</b>, B is certain to fit and needs no further checking.")
head("If you have to survey before you know the limit")
para("Measure C and you resolve ten metres of limits, whatever the reading. Measure A alone and B can still spoil the same twelve metres. With two readings, measure A and B together. They resolve twelve metres, more than either pairing with C.")
box("<b>The best single measurement is absent from the best pair.</b> For one reading, what matters is the range of limits it settles on its own.")
para("The same way of counting gives a sharp bound for any number of listed routes. On a smooth hillside, the range of doubt still shrinks in proportion to survey error, even when a single extra centimetre of allowed climb can save kilometres of walking.",11.7,16.1)
end("An illustrative route table   ·   Distances in kilometres, total climbs in metres")

page("NAMED ROUTES   /   1","When can you promise one walk?")
lead("Choose the route before the unknown climbs are revealed. Its climb must fit in every possible case. Its distance must compete with the best affordable route in each of those same cases.")
para("Take finitely many named routes. Route <i>i</i> has known distance <i>d</i><sub>i</sub> &gt; 0 and an unknown total climb in the closed interval [<i>l</i><sub>i</sub>, <i>u</i><sub>i</sub>]. All combinations are allowed. There is also a fallback of length <i>M</i> &gt; 0 climbing exactly 400 m. Let <i>b</i> ≥ 400 be the climb limit and <i>R</i> ≥ 1 the permitted distance factor.")
head("1    Compare the shortest certain route with every possible one")
para("Write <i>s</i>(<i>b</i>) for the least of <i>M</i> and the distances with upper climb endpoint at most <i>b</i>. Call route <i>i</i> a threat if it could fit and would make even this shortest certain route too long.")
eq(r"\ell_i\leq b \qquad\mathrm{and}\qquad R\,d_i<s(b).")
para("<b>Proof.</b> Give every route its highest climb. Any recommendation that always fits must be at least as long as <i>s</i>(<i>b</i>). Now give every route its lowest climb. A threat makes that length unacceptable. Conversely, in the absence of threats, the shortest certain route works against every route that could possibly fit.")
head("2    Turn that test into an interval for each route")
para("If <i>R d</i><sub>i</sub> ≥ <i>M</i>, the fallback always meets the comparison with <i>i</i>. Otherwise the threat starts when <i>i</i> could fit and ends as soon as any sufficiently short route certainly fits. Its interval is")
eq(r"J_i=\left[\,\max(400,\ell_i),\ \min_{j:\,d_j\leq R d_i}u_j\,\right).",18)
para("The minimum includes <i>i</i> itself. Read a reversed or zero-width interval as empty. Equality at the right endpoint is decisive. A route that climbs exactly the limit is affordable, and a route exactly <i>R</i> times as long is acceptable.")
box("<b>Exact test.</b> The union of the intervals <i>J</i><sub>i</sub> is precisely the set of climb limits for which no single recommendation works. Count overlaps only once. Throughout, width means length along the axis of climb limits.")
para("For example, at 416 m, B is still the shortest certain route at 6.15 km. C can now fit, and 1.10 × 5.50 = 6.05 km. That difference of just 100 m is enough to put the guarantee in doubt again.")
note("This is a worst-case guarantee. It needs no probabilities. Correlations that exclude endpoint combinations can change the answer.")
end("Formal statements    /    RouteClaim.exact_risk    ·    Route.Design.solution_iff")

page("NAMED ROUTES   /   2","The value of a measurement")
lead("Measure one route and learn its total climb exactly. What can you be certain of gaining before you know the answer?")
para("<b>Theorem 1.</b> Choose a set <i>E</i> of routes to measure. The largest possible remaining set of doubtful limits, ordered by inclusion, is")
eq(r"\mathcal{D}(E)=\bigcup_{i\notin E}J_i.",19)
para("<b>Proof.</b> A measured route either fits or misses. If it fits, it is itself a certain alternative. If it misses, it cannot threaten. The other routes keep their lower endpoints, and no route’s upper endpoint can rise. Every remaining threat therefore lay in its old interval. When all measurements return their upper endpoints, every unmeasured threat survives throughout that interval. This proves equality in the worst case.")
head("Three consequences")
para("<b>For one specified limit</b>, count the intervals that contain it. Measuring exactly those routes works. If a procedure leaves one of them unread when all readings come back high, that route still threatens. The count is necessary even if each choice can depend on the previous answers.")
para("<b>For one reading across all limits</b>, the guaranteed gain equals the width on which the chosen route is the only threat. This explains why either of the two longer intervals on page 1 is individually worth zero in the worst case.")
para("<b>For several readings</b>, take the list an adaptive procedure would select if all readings came back high. Using that fixed list can do no worse in the worst case. The proof works for any penalty that increases when the unresolved set grows.")
tbl([("Routes read","Worst width left","Guaranteed gain"),
     ("None","22 m","0 m"),("A or B alone","22 m","0 m"),("C alone","12 m","10 m"),
     ("A and B","10 m","12 m"),("A and C, or B and C","12 m","10 m"),("All three","0 m","22 m")],
    [188,152,D-340],high=(3,4),rh=22.7)
note("Every entry was checked using exact fractions. The criterion changes with the question. If the limit is already known to be 412 m, reading C cannot help.")
end("Formal statements    /    needed    ·    one_reading    ·    high_exact    ·    fixed_suffices")

page("NAMED ROUTES   /   3","How wide can the doubtful set be?")
lead("Keep the distances and the widths of the climb intervals. Let an adversary slide those intervals up and down the scale, with no lower endpoint below 400 m. There is an exact worst case.")
para("A long list of uncertain options need not produce a wide range of doubt. Once a useful shortcut becomes safe, only substantially shorter routes can cause trouble later. This lets us discard most of the list.")
head("Theorem 2    Add the widths along one decreasing sequence")
para("Let <i>w</i><sub>i</sub> be the width of route <i>i</i>’s climb interval. Start at the fallback length <i>M</i>. Choose successive routes subject to")
eq(r"R\,d_{i_1}<M,\qquad R\,d_{i_{j+1}}<d_{i_j}.",18)
para("The largest possible width of the doubtful set is the greatest sum of the <i>w</i><sub>i</sub> along such a sequence, with the empty sum allowed. For a current length <i>v</i>, this gives the finite recursion")
eq(r"V(v)=\max\!\left(\{0\}\cup\{\,w_i+V(d_i):R\,d_i<v\,\}\right).",16.5)
para("<b>Upper bound.</b> Among the candidates with <i>R d</i><sub>i</sub> &lt; <i>v</i>, choose the one with the earliest lower endpoint. No candidate threatens before it. Up to its upper endpoint we can lose at most its width. From there it is safe, so a new threat must have <i>R d</i><sub>j</sub> &lt; <i>d</i><sub>i</sub>. Repeat with this shorter length. Strict decrease terminates the argument.")
para("<b>Attainment.</b> Choose a maximising sequence. Place its climb intervals end to end, starting at 400 m, and put all other intervals higher. Inside each half-open interval the new candidate could fit. Earlier routes and the fallback are too long, and later candidates are still uncertain or unavailable. The whole sum is lost.")
box("<b>For the three shortcuts</b>, A then C is allowed because 1.10 × 6.30 &lt; 7 and 1.10 × 5.50 &lt; 6.30. B then C also works. A then B fails. The largest sum is 12 + 10 = 22 m. The layout on page 1 already reaches it.")
tbl([("Current distance","Qualifying shortcuts","Maximum further width"),("7.00 km","A, B or C","22 m"),("6.30 or 6.15 km","C","10 m"),("5.50 km","None","0 m")],[146,165,D-311],rh=20.4,sz=10.6)
note("The recursive formula here is a way to compute the proved maximum. Sorting by distance lets each entry use only values already calculated.")
end("Formal statement    /    RouteClaim.sequence    ·    Route.Design.chain_law")

page("UNIFORM ERROR   /   1","A bound independent of the route count")
lead("Suppose every kilometre of walking adds at most one metre to the error in the estimated total climb. With distances between 5 and 7 km, the sharp worst-case width at 10% is about 34.82 m.")
para("In general take a nonempty finite list, with 0 &lt; <i>m</i> ≤ <i>d</i> ≤ <i>M</i> and <i>m</i> &lt; <i>M</i>. Each measured climb <i>c</i> stands for [<i>c</i> − α<i>d</i>, <i>c</i> + α<i>d</i>], independently, with lower endpoint at least 400 m and α &gt; 0. This time we count only limits for which some listed route is certainly affordable. We need no separate fallback.")
head("Theorem 3    The least upper bound")
para("For <i>R</i> &gt; 1 choose the unique integer <i>k</i> ≥ 0 with <i>mR</i><super>k</super> &lt; <i>M</i> ≤ <i>mR</i><super>k+1</super>. Put <i>q</i><sub>j</sub> = <i>M</i>/<i>R</i><super>j</super>. Over all such lists, the supremum of the width on which no single route works is")
eq(r"2\alpha\sum_{j=1}^k q_j=\frac{2\alpha M}{R-1}\,(1-R^{-k}).",20,13,teal)
para("<b>Upper bound.</b> On counted limits a hypothetical fallback of length <i>M</i> adds no advantage. Apply Theorem 2. The <i>j</i>th chosen distance is strictly below <i>q</i><sub>j</sub> and contributes twice α times that distance. At most <i>k</i> routes qualify. Sum the geometric progression. If <i>M</i>/<i>m</i> is an exact power of <i>R</i>, the strict inequality removes the last term.")
para("<b>Approaching the bound.</b> Take <i>r</i> just above <i>R</i>, with <i>mr</i><super>k</super> ≤ <i>M</i>. For <i>j</i> = 0 through <i>k</i> set")
eq(r"d_j=M/r^j,\qquad c_j=400+2\alpha M(j+1).",16.7)
para("The intervals have disjoint interiors. Throughout the half-open interval for <i>j</i> ≥ 1, the preceding route is certainly available but is too long by the strict ratio <i>r</i> &gt; <i>R</i>. Every one of these intervals is lost. Let <i>r</i> decrease to <i>R</i>.")
box("<b>Arithmetic.</b> Here <i>k</i> = 3. Twice the sum of 6.3636, 5.7851 and 5.2592 km, at 1 m/km, gives 34.82 m to two decimals. With <i>r</i> = 1.11 the construction already loses 34.21 m. The bound is a supremum.",sz=11.55)
skip(1)
label(L,y-9,"A NEAR-WORST LIST    /    r = 1.11",slate)
def ladderplot(top):
    length=lambda i:7/(1.11**i)
    X=lambda b:L+14+(b-407)*(D-28)/55
    for j in range(4):
        d=length(j); c=414+14*j; col=slate if j==0 else rust
        a=top-43
        bar(X(c-d),a-8,X(c+d)-X(c-d),16,gray if j==0 else col)
        text(X(c),a-3.3,("%.3f km"%d),"B",9.8,ink if j==0 else white,"middle")
        text(X(c),a+13,"%d m"%c,"P",9.5,col,"middle")
        text(X(c),a-23,("First safe route" if j==0 else "%.2f m lost"%(2*d)),"P",9.2,col,"middle")
ladderplot(y-10)
skip(91)
note("Measured climbs are marked above each interval. Doubt starts only once there is a certain route.")
end("Formal statements    /    RouteClaim.worst    ·    Route.Bands.sharp")

page("UNIFORM ERROR   /   2","A planner can find the walk")
lead("The previous bound assumed access to an entire list. We can achieve the same width guarantee by asking a planner a few ordinary questions. In the 5 to 7 km example, three are enough.")
para("One question names a threshold <i>w</i>. The reply gives a route, its distance <i>d</i> and measured climb <i>c</i>, minimising the score below. Subscript + means take the larger of the expression and zero. All ties work. Assume the stated minima exist.")
eq(r"P_w(d,c)=d+\frac{(c-w)_+}{\alpha}.",18)
head("1    Find a distance target with a binary search")
para("A route could fit if <i>c</i> − α<i>d</i> ≤ <i>b</i>. The following number bounds every such distance from below, since the maximum then equals <i>d</i>.")
eq(r"L=\min_{(d,c)}\,\max\left(d,\ \frac{d+(c-b)/\alpha}{2}\right).",18)
para("Set <i>w</i> = <i>b</i> + α<i>q</i>. A score below <i>q</i> requires both <i>d</i> &lt; <i>q</i> and <i>d</i> + (<i>c</i> − <i>b</i>)/α &lt; 2<i>q</i>. Thus the minimum score is below <i>q</i> exactly when <i>L</i> &lt; <i>q</i>. Search the decreasing scales on page 5 for the largest index 1 through <i>k</i> passing this test. Default to index 0. Write <i>U</i> for that scale.")
para("Then <i>U</i> ≤ <i>RL</i>. Either the next scale is at most <i>L</i>, or the last scale is at most <i>Rm</i>. There are <i>k</i> + 1 outcomes, so <i>t</i> comparisons suffice when <i>k</i> &lt; 2<super>t</super>.")
head("2    Ask for one walk that meets both requirements")
para("Set <i>w</i> = <i>b</i> − α<i>U</i>. A score at most <i>U</i> is equivalent to <i>d</i> ≤ <i>U</i> and <i>c</i> + α<i>d</i> ≤ <i>b</i>. Accept exactly then. Every acceptance is sound. The default scale succeeds if there is a certain route within <i>M</i>.")
head("3    Locate every possible refusal")
para("At any other selected scale <i>q</i>, we have <i>L</i> &lt; <i>q</i>. The minimiser for <i>L</i> gives <i>d</i> &lt; <i>q</i> and <i>c</i> + α<i>d</i> &lt; <i>b</i> + 2α<i>q</i>. Let <i>G</i>(<i>q</i>) be the infimum of <i>c</i> + α<i>d</i> over <i>d</i> ≤ <i>q</i>. Refusal requires <i>b</i> ≤ <i>G</i>(<i>q</i>). Hence")
eq(r"G(q)-2\alpha q < b \leq G(q).",17,10,teal)
box("<b>Try 435 m on the list on page 5.</b> The first two scores are both about 6.306. That misses 5.785 and beats 6.364. The final threshold is 435 − 6.364 = 428.636 m. It returns the 6.306 km route. Even its high climb is only 434.306 m.",sz=11.5,gap=8)
note("Sum those widths over the k scales. The planner never needs G. This second proof of the upper bound is the one used in Lean. It counts calls to an exact optimiser, with no claim about their runtime.")
end("Formal statements    /    RouteClaim.planner    ·    Route.Bands.checked    ·    off_bands")

page("SMOOTH HILLS   /   1","From a route list to a hillside")
lead("On a real surface a single misplaced contour affects many walks. Independent errors are a poor description. A bound on how fast the map error changes gives a guarantee for every walk at once.")
para("Use a 4 km square [−2, 2]². A smooth height function is positive inside and zero at the rim. Its only local maxima are two 800 m summits at <i>P</i> = (−1, −1) and <i>Q</i> = (1, 1). A journey joins them at ground speed at most one. Duration <i>d</i> is in kilometre units. Waiting is allowed. Total climb counts every rise, via the supremum over finite partitions.")
para("Use Euclidean distance or any norm <i>N</i> unchanged by sign changes and swapping coordinates, with <i>N</i>(1, 0) = 1. Every duration is at least <i>m</i> = 2<i>N</i>(1, 1). Write <i>f</i> for the true hill, <i>h</i> for the survey and <i>e</i> = <i>h</i> − <i>f</i>. Suppose for every pair of ground points")
eq(r"|e(x)-e(y)|\leq 2\beta\,N(x-y),\qquad 0<\beta\leq\alpha.",17.5)
para("<b>Why the climb error is at most β<i>d</i>.</b> On any partition the absolute changes in <i>e</i> sum to at most 2β<i>d</i>. Since <i>e</i> vanishes at both summits, positive and negative changes balance. The extra climb can be at most the sum of the positive changes. Take suprema and exchange the two hills.")
para("For example, if the error can change by at most 2 m per kilometre, a 6 km walk can accumulate at most 12 m of absolute changes in the error. At most 6 m can all go the same way. This is why β, half the rate, appears in the allowance.")
head("Theorem 4    One walk works on every compatible hill")
para("Run the planner on <i>h</i> with allowance β. Take <i>M</i> ≥ <i>m</i> and enough scales that <i>M</i> ≤ <i>mR</i><super>k+1</super>. Every acceptance yields a single physical walk, affordable and within factor <i>R</i> of every affordable competitor on <b>each</b> hill satisfying the same error bound relative to <i>h</i>.")
para("<b>Proof.</b> The accepted route has measured climb plus β<i>d</i> at most <i>b</i>. Every affordable competitor on a compatible hill has measured climb minus its own allowance at most <i>b</i>. Page 6 compares the chosen distance against all such competitors. No one has to identify the true hill.")
box("<b>Existence matters.</b> Journeys of bounded duration can wait and have a common speed bound. Compactness gives a uniformly convergent subsequence. Each finite ascent sum passes to the limit, so a climb upper bound is preserved. This yields shortest walks and the minima used by the planner.",sz=11.4)
note("For the price minima, compare with a straight journey to bound duration. Smoothness on the compact square bounds the climb for bounded durations. The formal route pairs may record an upper bound on measured climb.")
end("Formal statements    /    Route.charge_error    ·    real_walk    ·    RouteClaim.walk")

page("SMOOTH HILLS   /   2","One bound covers every allowed survey")
lead("Fix the true hillside first. Allow the survey, its stated error and the way a planner breaks ties to change with the climb limit. How much of the range could ever be refused?")
para("Count only limits that admit a true walk by <i>M</i>. Let <i>C</i>(<i>q</i>) be the minimum true climb achievable by duration <i>q</i>, using waiting if needed. Omit durations below the direct distance. The set of possible refusals is covered by the following intervals, defined entirely on the true hill.")
eq(r"[C(M),\ C(M)+2\alpha M]",17.2,8)
eq(r"[C(q_j)-2\alpha q_j,\ C(q_j)+2\alpha q_j]\qquad (1\leq j\leq k).",17.2,12)
head("Proof")
para("<b>First interval.</b> If there is no certain survey route by <i>M</i>, try a true walk attaining <i>C</i>(<i>M</i>). Its measured climb is at most <i>C</i>(<i>M</i>) + β<i>M</i>. Adding the allowance again would certify it if <i>b</i> reached <i>C</i>(<i>M</i>) + 2β<i>M</i>. True feasibility supplies the lower endpoint.")
para("<b>Remaining intervals.</b> Otherwise page 6 locates a refusal at some <i>q</i> = <i>q</i><sub>j</sub>. A certain survey walk by <i>q</i> would have passed the last test, so the previous argument gives <i>b</i> ≤ <i>C</i>(<i>q</i>) + 2β<i>q</i>. The short offer from step 3 transfers to a true walk of climb below <i>b</i> + 2β<i>q</i>. Thus <i>C</i>(<i>q</i>) &lt; <i>b</i> + 2β<i>q</i>. Enlarge β to α.")
head("The total width grows at most linearly with the error")
eq(r"\left|\{\mathrm{possible\ refusals}\}\right|\ \leq\ 2\alpha M+4\alpha\sum_{j=1}^{k}M/R^j.",18.5,11,teal)
para("<b>Example.</b> In Euclidean distance take <i>M</i> = 4 km, <i>m</i> = 2√2 km and <i>R</i> = 1.10. Three scales suffice. At α = 1 m/km the bound is 47.79 m, rounded up. At α = 0.5 m/km it is 23.90 m, rounded up.")
para("Overlaps only improve the estimate. Formally, the bound holds for outer measure, so the union over all possible surveys creates no measurability assumption.")
box("<b>What this means.</b> Halving the error halves this upper bound at fixed distances and tolerance. A refusal can be cautious. To prove that some limits really are impossible, we still need a pair of hills on which every common recommendation fails.",col=rust,shade=peach)
note("The 34.82 m supremum concerns independent route tables. The coefficient above applies to the continuous hill problem and to the specified planner. Its optimal value remains open.")
end("Formal statements    /    RouteClaim.range    ·    Route.Bands.only_inside    ·    estimate")

page("SMOOTH HILLS   /   3","When does a better map settle it?")
lead("Suppose a walk can come as close as you like to the best distance while keeping a little climb in reserve. That small margin is exactly what makes reliable route choice possible.")
para("Fix a hill, a norm and a feasible limit 0 &lt; <i>b</i> &lt; 800. Let <i>D</i> be the shortest affordable duration, with <i>D</i> ≤ <i>M</i>. Call <i>b</i> <b>regular</b> if, for each <i>q</i> &gt; <i>D</i>, some walk by <i>q</i> climbs strictly less than <i>b</i>. The margin may shrink as <i>q</i> decreases to <i>D</i>.")
head("Theorem 5    Three equivalent ways to recognise regularity")
para("Each property below is equivalent to regularity when it holds <b>for every</b> factor <i>R</i> &gt; 1. The permitted error can depend on <i>R</i>. Closeness uses the bound on page 7.")
para("<b>A.</b> Every sufficiently accurate survey succeeds with the two questions below.<br/><b>B.</b> One affordable walk is within factor <i>R</i> on all sufficiently close hills.<br/><b>C.</b> Each close hill has some affordable walk of duration at most <i>RD</i>.")
para("<b>Regularity gives A.</b> Choose <i>D</i> &lt; <i>q</i> &lt; <i>RD</i> with a climb <i>c</i> &lt; <i>b</i> by <i>q</i>. No walk fits <i>b</i> by <i>q</i>/<i>R</i>. Closedness gives an <i>a</i> &gt; <i>b</i> that still fails there. Take β so small that <i>c</i> + 2β<i>q</i> ≤ <i>b</i> and <i>b</i> + 2β<i>M</i> ≤ <i>a</i>.")
para("First ask at <i>w</i> = <i>b</i> + β<i>M</i> with rate 1/β. The true walk by <i>M</i> incurs no fee on the survey, so the winning score <i>v</i> is at most <i>M</i>. Every possibly affordable walk of duration at most <i>M</i> also incurs no fee. Longer walks already exceed <i>v</i>. The winner transfers back to the true hill with climb at most <i>b</i> + β(<i>M</i> + <i>v</i>). Thus <i>v</i> ≥ <i>q</i>/<i>R</i>, or it would contradict the choice of <i>a</i>. Ask next at <i>w</i> = <i>b</i> − β<i>Rv</i>. Our walk by <i>q</i> is safe and within <i>Rv</i>, so this test succeeds.")
para("<b>A gives B, and B gives C.</b> Use the true hill itself as the survey, then compare its common recommendation with the true optimum.")
para("<b>C gives regularity.</b> Let <i>S</i> be the smooth step on page 10. For small ε &gt; 0 replace each height <i>v</i> by")
eq(r"v+\varepsilon\{v-800S(v/(800-b))\}.",16.5,9)
para("The expression added to <i>v</i> has bounded derivative proportional to ε on [0, 800]. Hence the change is increasing for small ε and the new hill is arbitrarily close. It fixes 0 and 800. Any walk fitting <i>b</i> stays above or at 800 − <i>b</i> in the new heights, hence also in the old. There the change multiplies rises by 1 + ε. Use C with <i>R</i> = <i>q</i>/<i>D</i>. The old climb is at most <i>b</i>/(1 + ε).",11.5,15.3)
note("The comparison class here fixes the summits and rim. The height change may move the pass level.")
end("Formal statements    /    RouteClaim.criterion    ·    survey_brackets    ·    genuine_criterion")

page("SMOOTH HILLS   /   4","A shortcut that opens at 412 m")
lead("Two summits stand at 800 m. A walker crossing at 388 m must regain at least 412 m. There is a higher pass at 400 m, reached by a winding approach. Its extra distance is the price of saving climb.")
def step(t):
    if t<=0:return 0.
    if t>=1:return 1.
    a=exp(-1/t);return a/(a+exp(-1/(1-t)))
def inv(z,n):
    t=-2*pi*n*(1-step((abs(z-1.5)**2-.04)/.12))
    return 1.5+(z-1.5)*complex(cos(t),sin(t))
def poly(fn,zz,color,width=1.1):
    path=cv.beginPath()
    for j,z in enumerate(zz):
        point=fn(z)
        (path.lineTo if j else path.moveTo)(*point)
    cv.setLineWidth(width);cv.setStrokeColor(C(color));cv.setLineCap(1)
    cv.drawPath(path,fill=0,stroke=1);cv.setLineCap(0)
def mapview(top,n=3):
    mid=top-94
    def left(z):return L+101+61*z.real,mid+61*z.imag
    def right(z):return L+381+161*(z.real-1.5),mid+161*z.imag
    cv.saveState()
    for transform,r in [(left,.4),(right,.4)]:
        x,y0=transform(1.5);rr=transform(1.5+r)[0]-x
        cv.setFillColor(C(fog));cv.setStrokeColor(C(gray));cv.setLineWidth(.6)
        cv.circle(x,y0,rr,stroke=1,fill=1)
        cv.setFillColor(C(white));cv.circle(x,y0,rr/2,stroke=1,fill=1)
        for s in (-1,1):
            row=[inv(1.5+s*(.05+.44*i/1200),n) for i in range(1201)]
            poly(transform,row,rust,.92 if transform==right else .62)
        path=[inv(1.5+complex(0,i/3200),n) for i in range(-1568,1569)]
        poly(transform,path,teal,1.22 if transform==right else .87)
        dot(x,y0,2.75,teal)
    poly(left,[-1.52,1.01],rust,1.1)
    poly(left,[complex(-1,-1),complex(1.5,-1),complex(1.5,-.489)],teal,1.6)
    poly(left,[complex(1,1),complex(1.5,1),complex(1.5,.489)],teal,1.6)
    poly(left,[complex(-1,-1),complex(1,1)],sky,2.1)
    for q,name in [(-1,'P'),(1,'Q')]:
        a,b=left(q+1j*q);dot(a,b,3,ink);label(a-9,b-4,name,ink,'right',10)
    label(L+4,mid+79,"PLAN VIEW",slate)
    label(L+381,mid+92,"THE OPENING  /  ENLARGED",slate,"middle")
    for i,(cc,tx) in enumerate([(sky,"Diagonal"),(teal,"400 m walk"),(rust,"Low crossing line")]):
        a=[L+6,L+134,L+302][i];b=mid-92
        line(a,b,a+18,b,cc,2.1);text(a+24,b-3.6,tx,"B",10,cc)
    line(L+248,mid-79,L+248,mid+78,gray)
    cv.restoreState()
mapview(y)
skip(206)
note("A plan detail for three turns, with the central feature enlarged at right. Green shows one feasible walk. The theorem on page 11 bounds every affordable walk, including any shorter ones.")
head("Build a smooth hill before twisting it")
para("Let <i>S</i> be zero up to 0, one from 1 onwards, and in between set <i>S</i>(<i>t</i>) = exp(−1/<i>t</i>)/(exp(−1/<i>t</i>) + exp(−1/(1 − <i>t</i>))). Take 0 ≤ ε ≤ 1. Define")
eq(r"A_{\pm}(x)=800-0.001(x\mp1)^2,\qquad E(x)=S((x+2)/0.4)\,S((2-x)/0.4),",14.8,8)
eq(r"V(x)=388-\varepsilon+(12+\varepsilon)\left[1-S\!\left((x-1.5)^2/0.0025\right)\right].",15.3,9)
para("For <i>y</i> ≥ 0 the height is <i>E</i>(<i>x</i>) times the expression below. For <i>y</i> ≤ 0 replace <i>y</i> by −<i>y</i> and use the minus sign on <i>A</i>.")
eq(r"V+(A_+-V)S(y)-A_+ S(y-1).",16.1,9)
para("The formula is smooth across zero because the step is flat at its ends. Each half rises from the middle to its summit row and falls to zero at the rim. On the rows only the stated peaks are local maxima. Crossing the middle row forces a height at most 400 m. Following the two summit rows and the vertical at <i>x</i> = 1.5 attains this pass, with total climb 400 m. The diagonal descends to 388 − ε and rises again.")
para("Along the diagonal, <i>V</i> is constant and <i>E</i> = 1. The rising step and the increase of <i>A</i> towards its peak give monotonicity on each half. On the green walk the short losses along the summit rows join the same descent and ascent, so they add no extra climb.")
end("Construction    /    Sill    ·    Summits    ·    Direct    ·    Aisle    ·    Through")

page("SMOOTH HILLS   /   5","Why every low-climb walk is long")
para("Identify the plane with the complex numbers. Put <i>o</i> = 1.5 + 0<i>i</i>, <i>r</i> = |<i>z</i> − <i>o</i>| and take a positive integer <i>n</i>. Evaluate the preceding hill at the point")
eq(r"W(z)=o+e^{i\theta}(z-o),\quad \theta=2\pi n\left[1-S\!\left(\frac{r^2-0.04}{0.12}\right)\right].",17,12)
para("Call the result <i>f</i><sub>ε</sub>. The inverse has angle −θ, since the radius is unchanged. This smooth change fixes the summits, rim, diagonal and central disc. Pull the 400 m walk back by the inverse. It still has finite duration and the same climb.")
head("Theorem 6    A compulsory distance on both approaches")
eq(r"b<412+\varepsilon\quad\Longrightarrow\quad d\ \geq\ 1.6n+2.6\ \mathrm{km}.",18,11,teal)
para("<b>Proof.</b> Every affordable walk stays strictly above 388 − ε, since it must regain 800 m. Thus whenever the transformed ordinate <i>Y</i> = Im <i>W</i>(<i>z</i>) vanishes, the radius is below 0.05. Split the walk at one such crossing. Approach it from each summit in turn, reversing the second part.")
para("Up to first reaching radius 0.2, <i>Y</i> is negative from <i>P</i> and positive from <i>Q</i>. Choose σ = +1 or −1 respectively. The following angle is continuous because the argument is taken in the right half-plane.")
eq(r"\phi=\theta-\arg\!\left(\sigma i\,(W(z)-o)\right).",16.6,9)
para("The angle begins below π/2 and reaches at least 2π<i>n</i> − π/2. By continuity it hits π/2 + <i>j</i>π in order for <i>j</i> = 0 to 2<i>n</i> − 1. Substitution gives <i>z</i> − <i>o</i> = −σ(−1)<super>j</super><i>r</i> at each mark. Opposite sides cost at least 0.4 km per change, for every allowed norm.")
para("The first mark is inside radius 0.4 on the horizontal axis, costing at least 2.1 km from <i>P</i> and 1 km from <i>Q</i>. Each last mark lies at least 0.15 km horizontally from the crossing. Add the two approaches.")
eq(r"2.1+1+2\{0.4(2n-1)+0.15\}=1.6n+2.6.",16.4,10)
box("<b>Three turns.</b> At ε = 0 the Euclidean shortest walk at 412 m is the 2.83 km diagonal. Cut the limit by a centimetre and every affordable walk takes at least 7.4 km. The 400 m pass is still available.",sz=11.8)
note("The red line on page 10 is the image of the low parts of the middle row under the inverse twist. Inside the annulus the green walk threads between two red arms. The argument counts forced changes of side for every walk, without assuming that a shortest walk follows either arm.")
end("Formal statements    /    RouteClaim.growth    ·    Gate.count_marks    ·    Gate.long")

page("SMOOTH HILLS   /   6","How large can the exception be?")
lead("There are two different questions here. How quickly does the troublesome range shrink as the map improves? And which exact limits can stay troublesome however good the map becomes?")
head("Theorem 7    The linear order cannot be improved")
para("Fix <i>R</i> &gt; 1. Choose <i>n</i> with 1.6<i>n</i> + 2.6 &gt; 4<i>R</i>. Take the reference hill <i>f</i><sub>0</sub> from page 11. For any chosen finite derivative order there is a constant κ &gt; 0 such that, at every 0 &lt; α ≤ 1, the hill <i>f</i><sub>κα</sub> is within α through that order and satisfies the survey bound with β = α.")
eq(r"f_{\varepsilon}-f_0=\varepsilon(f_1-f_0).",18,10)
para("<b>Proof.</b> The formula is affine in ε. Bound derivatives of the fixed difference on the compact square, including the first derivative for the slope bound. Choose κ small enough for all these bounds at once. Each allowed norm dominates both coordinate displacements.")
para("On [412, 412 + κα) the diagonal is optimal on the reference hill, with duration at most 4. On the other hill every affordable walk exceeds 4<i>R</i>. Both hills have the same 400 m pass and a walk with 400 m of climb. Even if given both maps, a planner cannot recommend one walk meeting the guarantee on both. With <i>M</i> = 4 this loses an interval of width κα, matching the order on page 8.")
head("Theorem 8    One countable set suffices for all the norms")
para("For one norm, failure of regularity leaves a gap from the optimum <i>D</i> to some longer duration at which strictly less climb is still impossible. Pick a rational <i>q</i> inside the gap. Then <i>C</i>(<i>q</i>) equals <i>b</i>. There are only countably many such values.")
para("To cover all norms choose 1 &lt; <i>r</i> with <i>r</i>² &lt; <i>R</i>. For each positive integer <i>n</i> record the integer parts of <i>N</i>(<i>n</i>, <i>i</i>) for 0 ≤ <i>i</i> ≤ <i>n</i>. There are finitely many records. Between samples, the triangle inequality gives a discrepancy at most 3/<i>n</i> on (1, <i>t</i>) for 0 ≤ <i>t</i> ≤ 1. Norms with the same record agree within a factor <i>r</i> when <i>n</i>(<i>r</i> − 1) ≥ 3.")
para("Exclude the critical values above for one representative per record at every resolution. The union is countable. For a representative with optimum <i>D</i>, choose <i>D</i> &lt; <i>q</i> &lt; <i>RD</i>/<i>r</i>² with climb to spare. Retiming gives a walk by <i>rq</i> in a matching norm. A competitor there by <i>rq</i>/<i>R</i> would return to the representative by <i>r</i>²<i>q</i>/<i>R</i> &lt; <i>D</i>, so the upper climb gap in the page 9 proof is uniform too. Take the smallest tolerance over the finitely many representatives.")
note("A feasible duration v in any one norm gives a common reference duration 2v. The exceptional set depends only on the hill. The positive tolerance may also depend on the climb limit, reference duration and factor.")
end("Formal statements    /    RouteClaim.lower_order    ·    Gate.interval    ·    RouteClaim.countable")

page("POINT SURVEYS","Even exact readings can miss the change")
lead("Choose any detour factor first. There is one smooth hill on which, however many individual points you inspect, another hill can match all your readings and still force a longer walk by more than that factor at 412 m.")
para("<b>Theorem 9.</b> Fix <i>R</i> &gt; 1 and the page 11 reference hill with <i>n</i> &gt; 6<i>R</i>. Then choose any finite set of sites, any finite derivative order <i>m</i> and any tolerance ρ &gt; 0. There is a second hill agreeing in height and <b>every derivative</b> at those sites. Across the whole square it is within ρ through order <i>m</i>, with error drift at most ρ in every allowed norm. Both retain their summits, 400 m pass and a 400 m walk.")
head("Proof    Move the dip just beyond the sampled points")
para("Use the coordinates (<i>x</i>, <i>y</i>) after applying <i>W</i>. Choose 0 &lt; <i>a</i> &lt; 0.05 so every positive sampled <i>y</i> exceeds 2<i>a</i>. Start with the untwisted column on page 10 at ε = 0. With 0 &lt; δ &lt; <i>a</i>, put χ(<i>y</i>) = 1 − <i>S</i>((<i>y</i> − <i>a</i>)/<i>a</i>) and <i>p</i>(<i>x</i>) = (<i>V</i>(<i>x</i>) − 394)/6. Before multiplying by <i>E</i>, add")
eq(r"\chi(y)\left\{(A_+-V)\,[S(y-\delta)-S(y)]+\varepsilon\,p(x)\,S(y/\delta)\right\}.",15.6,10)
def pointstrip(top):
    A=L+72
    def loc(v): return A+v*124
    bar(A,top-36,248,23,peach)
    line(L,top-36,W-L,top-36,slate,.75)
    for v,tx in [(0,'0'),(.56,'δ'),(1,'a'),(2,'2a')]:
        x=loc(v)
        line(x,top-40,x,top-13,rust if v==.56 else slate,1)
        text(x,top-52,tx,'B',10.2,rust if v==.56 else ink,'middle')
    for v in [-.42,0,2.21,2.6,3.18]:dot(loc(v),top-36,3.5,teal)
    label(loc(1.38),top-28,"ALTERED STRIP",rust,"middle",9.4)
    label(loc(2.62),top-22,"SAMPLED SITES",teal,"middle",9.4)
    text(loc(.54),top-7,"new dip","B",9.4,rust,"middle")
    text(W-L,top-54,"transformed y","I",9.5,slate,"right")
pointstrip(y-3)
skip(76)
para("<b>The readings.</b> The addition vanishes for <i>y</i> ≤ 0 and for <i>y</i> ≥ 2<i>a</i>. Smoothness gives equality of every derivative even along the edge <i>y</i> = 0. First make δ small in the shift term. Then, keeping δ fixed, make ε small in the last term. Smooth dependence on a compact set gives uniform closeness through order <i>m</i> and also order one.")
para("<b>The hill.</b> Choose ε positive, at most 1 and smaller than the minimum of <i>S</i>(<i>y</i>) − <i>S</i>(<i>y</i> − δ) on [δ, 2<i>a</i>]. From δ upwards the altered column increases up to the summit row. It blends two increasing curves, moving weight from the lower to the higher. Below δ on the positive side, the column is <i>V</i> + ε<i>p S</i>(<i>y</i>/δ). It slopes up or down. Where <i>p</i> vanishes, moving towards the opening raises it. At zero the south side still rises away from the row. No extra peak appears.")
para("<b>The walk.</b> The opening at <i>x</i> = 1.5 remains monotone on the north approach. Away from |<i>x</i> − 1.5| &lt; 0.05, the row <i>y</i> = δ is now below 388. Coming backwards from <i>Q</i>, a 412 m walk must therefore enter radius 0.1 to reach that row. The marks on page 11 alone cost 0.4(2<i>n</i> − 1) &gt; 4<i>R</i>. The original diagonal costs at most 4 km.")
note("The alternative hill can depend on the sites. The result concerns finite point observations. A measurement of total climb along an entire route carries different information.")
end("Formal statements    /    RouteClaim.sites    ·    Gate.Sample.point_limit")

page("APPENDIX   /   A","What can a price reveal?")
lead("Instead of measuring a known route, you might ask a planner for its cheapest one. What you can guarantee depends on how it charges for climbing. The following results concern lists of options.")
para("Start with exact distances and climbs. At a limit of 412 m consider these three choices. Charges are expressed in equivalent kilometres.")
tbl([("Distance","Total climb","Score at 0.25 km per excess metre"),
     ("8 km","424 m","11 km"),("12 km","400 m","12 km"),("10.5 km","412 m","10.5 km")],
    [104,118,D-222],high=(3,))
para("With <b>any linear charge</b> per metre of climb the third score exceeds the mean of the first two by 0.5 km. The third route can never win. Of those seen, only the 12 km route fits. It is 14.3% too long. Charging for climb above 412 m makes the hidden route win outright, as the table shows.")
head("Two questions match a complete record under bounded charges")
para("Allow any nondecreasing fee <i>p</i> whose increments are bounded by those of a known nondecreasing <i>g</i> with <i>g</i>(<i>b</i>) = 0. A complete record identifies all winning pairs for every such fee. Suppose the minima below exist and the first score <i>L</i> is nonnegative. Ask first with <i>u</i> = 0, then with <i>u</i> = (<i>R</i> − 1)<i>L</i>, always minimising")
eq(r"d+\max\{g(c),-u\}.",18.1)
para("<b>Why it works.</b> Every affordable distance is at least <i>L</i>. Conversely, a pair (<i>s</i>, <i>b</i>) with <i>s</i> &gt; <i>L</i> can be added unseen. After subtracting <i>p</i>(<i>b</i>), the first winner’s score under any allowed fee is at most <i>L</i>. Thus a displayed affordable distance <i>d</i> is guaranteed against every list with this record precisely when <i>d</i> ≤ <i>RL</i>.")
para("Any affordable winner for any fee satisfies <i>d</i> + <i>g</i>(<i>c</i>) ≤ <i>L</i> by the increment bound. If it also meets <i>d</i> ≤ <i>RL</i>, its second score is at most <i>L</i>. An unaffordable winner cannot score below <i>L</i>. Give affordable ties priority and the second question succeeds exactly when the complete record could supply such a winner.")
note("With g(c) = (c − 412)/12 and L between 5 and 7 km, four fixed allowed fees are necessary and sufficient to relax a promised 10% guarantee to 11%. The covering test is 7 ≤ 5(0.11/0.10)<super>n</super>. The lower example uses four pairs. See Count.lean and Four.lean.")
end("Formal statements    /    RouteClaim.two_tests    ·    presets    ·    Route.three_fail")

page("APPENDIX   /   B","Three questions or nine?")
lead("Now use measured climbs again. Ask for 11% whenever the complete price record would support 10%. Three questions chosen in sequence suffice. A fixed list needs nine just to show a suitable choice.")
para("Assume <i>b</i> = 412 m, α = 1 m/km, and 5 ≤ <i>L</i> ≤ 5.4 km for the quantity on page 6. Use nondecreasing fees with slope at most one in these units. The promise means some safe route has <i>d</i> ≤ 1.10<i>L</i>. This is stronger than the existence of a good route if the actual list were fully known.")
para("<b>Why this promise?</b> The fee with threshold 412 + <i>L</i> has minimum <i>L</i>. Apply the invisible-pair argument on page 14 at this shifted threshold. Any (<i>s</i>, 412 + <i>L</i>) with <i>s</i> &gt; <i>L</i> can be hidden and could fit. Hence no larger lower bound on possible distances follows from all the winning pairs.")
head("Two probes and a final choice")
para("Take the midpoint <i>D</i> of the current interval [<i>A</i>, <i>B</i>] for <i>L</i>. Query the score on page 6 at <i>w</i> = 412 + <i>D</i>. Its minimum <i>v</i> is nonincreasing and 1-Lipschitz in <i>D</i>. At <i>D</i> = <i>L</i> it equals <i>L</i> by the definition of the minimum. If <i>v</i> ≥ <i>D</i>, set <i>z</i> = min(<i>v</i>, <i>B</i>). If <i>v</i> &lt; <i>D</i>, set <i>z</i> = max(<i>v</i>, <i>A</i>). Respectively, the new intervals are")
eq(r"[(D+z)/2,\ z]\qquad\mathrm{or}\qquad [z,\ (D+z)/2].",17)
para("These follow by comparing <i>v</i> with the fixed point <i>L</i>. Each interval has at most one quarter the old width. After two questions the width is at most 0.025 km. With <i>U</i> equal to 1.10 times the new upper endpoint we have 1.10<i>L</i> ≤ <i>U</i> ≤ 1.11<i>L</i>. The last test on page 6 now works. An acceptance is sound even when the promise fails.")
head("Why fixed prices cost more")
para("A fixed final test covers all <i>L</i> with 1.10<i>L</i> ≤ <i>U</i> ≤ 1.11<i>L</i>. Successive such intervals cover [5, 5.4] exactly when the number <i>n</i> of tests satisfies")
eq(r"5.4\leq 5(1.11/1.10)^n,\qquad n_{\min}=9.",17.8,11,teal)
para("Even arbitrary fees cannot reduce that count. For each <i>L</i>, some fixed fee must make (1.10<i>L</i>, 412 − 1.10<i>L</i>) competitive with all unsuitable rivals. Otherwise add a cheaper rival for each fee and a possibly affordable route ( <i>L</i>, 412 + <i>L</i> ). No winning choice works. For two levels <i>L</i> ≤ <i>H</i>, the same fee can pass this test only if 1.10<i>H</i> ≤ 1.11<i>L</i>.")
note("For the last inequality, swap the targets’ climb readings. Offer distances 1.11L + δ at the lower climb and 1.10L + δ at the higher climb. The first is too long for L, the second unsafe for H. Adding the two score comparisons cancels both fees. Let δ decrease to zero. See Presets.lean for the full domain checks.")
end("Formal statements    /    RouteClaim.adaptive    ·    preset_display    ·    Route.Fixed.eight_fail")

page("APPENDIX   /   C","Why the extra percentage point helps")
lead("At the exact 10% target, no fixed finite number of adaptive questions always succeeds across finite lists of unrestricted size. Even returning every tied winner can leave two possible lists requiring different choices.")
para("<b>Statement.</b> Keep the measured setting on page 15. Allow any real fee <i>p</i>(<i>c</i>) added to distance, chosen from all previous replies. For each deterministic strategy and each <i>n</i>, two lists with at most <i>n</i> + 3 pairs give identical winning sets for all <i>n</i> questions. Each has a 10% solution. No common pair works even at factor")
eq(r"1.10+0.08/9^n.",19,10,teal)
head("Proof of the obstruction")
para("Start with (7, 405) and an interval [<i>A</i>, <i>B</i>] = [5, 5.4]. Reserve two groups of possible additions. In the high group distance is in [<i>A</i>, <i>B</i>] and climb is 412 + <i>t</i>. In the low group distance is in 1.1[<i>A</i>, <i>B</i>] and climb is 412 − 1.1<i>t</i>. Use only endpoints of the finitely many descendant intervals for <i>t</i>, including the current endpoints.")
para("At each question take three subintervals of width <i>w</i> = (<i>B</i> − <i>A</i>)/9 starting at offsets 1.5<i>w</i>, 4.75<i>w</i> and 8<i>w</i>. In each group, at least two subintervals can be made invisible to this price by adding a cheaper pair. The pair must have page 6 value at least the subinterval’s upper endpoint, and if safe must be longer than 1.1 times that endpoint.")
para("<b>Pairwise check.</b> Take starts <i>C</i> &lt; <i>E</i>. Within each group, select the climb reading with least fee in each subinterval and swap those readings. In the high group pair the later reading with distance max(<i>A</i>, 2(<i>C</i> + <i>w</i>) − <i>E</i>) and the earlier one with <i>E</i> + <i>w</i>. Their sum is below <i>C</i> + <i>E</i>, so at least one beats the corresponding group minimum. Both meet the required bounds for the subinterval they challenge.")
para("In the low group use the same distance strictly between 1.1(<i>C</i> + <i>w</i>) and 1.1(<i>C</i> + <i>E</i>)/2 for both swaps. The same sum argument works. The two sets of at least two subintervals intersect. Keep one common interval and add just the cheaper of its two blocking pairs. Every future addition loses strictly at this price, preserving even the ties.")
para("After <i>n</i> rounds, <i>B</i> − <i>A</i> = 0.4/9<super>n</super>. Add (<i>A</i>, 412 + <i>A</i>) and one of (1.1<i>A</i>, 412 − 1.1<i>t</i>) for <i>t</i> = <i>A</i> or <i>B</i>. The latter is the only suitable pair in each list, because all previously safe choices exceed 1.1<i>B</i> and the first addition could fit at distance <i>A</i>. Indeed (1.1 + 0.08/9<super>n</super>)<i>A</i> ≤ 1.1<i>B</i> since 0.08<i>A</i> ≤ 0.44. The two target pairs differ and were invisible throughout.")
note("A different question can evade this obstruction. If the free allowance may depend on distance, one query minimising d + (c − b − αd)<sub>+</sub>/(2α) returns L exactly. One final test then suffices.")
end("Formal statements    /    RouteClaim.paired    ·    Adversary.indistinguishable    ·    adjusted_two")

page("SOURCES   /   REVIEW","What the results depend on")
lead("The landscape question is how much a way of observing the ground lets you recover. Here the object recovered is a defensible decision. Different observations can leave different decisions in doubt.")
tbl([("Observation","What it can settle","Location"),
     ("Named route climbs","Exact value of a list of readings","2–4"),
     ("Independent intervals","Sharp width at a distance factor","5–6"),
     ("Error in slopes","Common walk outside a small set","7–12"),
     ("Finite point readings","An exact limit can remain undecided","13"),
     ("Prices on total climb","Guarantees under stated promises","14–16")],
    [146,254,D-400],rh=23.6,sz=10.85)
head("Connections and prior work")
base="https://github.com/lawrencerowland/papers/tree/a7f2a2f186fffa48d9d90aec85f7612349b35330/"
para("The preceding study, "+link("The price of one more metre",base+"climb-prices")+", supplies the walking model and asks what a record of winning walks can hide. The "+link("earlier two-summit work",base+"two-summits")+" supplies the class of smooth hills. The present examples preserve specified summit and pass information. They make no claim of matching height distributions, outlines or entire price histories.",11.35,15.5)
para("A. Kumar and A. Vladimirsky, "+link("An efficient method for multiobjective optimal control and optimal control subject to integral constraints","https://arxiv.org/abs/0901.3977")+", study continuous control with a remaining budget and discontinuous value functions.",11.35,15.5)
para("I. Diakonikolas and M. Yannakakis, "+link("Small approximate Pareto sets for bi-objective shortest paths and other problems","https://arxiv.org/abs/0805.2646")+", and A. Herzel et al., "+link("One-exact approximate Pareto sets","https://arxiv.org/abs/1908.10561")+", give background on approximating trade-offs and retaining an exact constraint.",11.35,15.5)
para("T. Erlebach, M. S. de Lima, N. Megow and J. Schlöter, "+link("Learning-augmented query policies","https://arxiv.org/abs/2011.07385")+", consider obtaining exact values from uncertain data. Here a route measurement resolves one climb and the loss is measured over the limits still undecided.",11.35,15.5)
head("Proof and review status")
para("The "+link("proof guide","https://github.com/lawrencerowland/papers/blob/main/route-certificate/verification.md")+" links the original question, 19 separately stated claims and Lean 4 proofs. The project rebuilt with pinned dependencies. All 594 axiom reports passed the standard allowlist and all 40 altered statements failed with type mismatches. The example was also checked with rational arithmetic.",11.35,15.5)
note("ChatGPT prepared the mathematics, code, diagrams and text. Two separate AI readings addressed the question and the definitions. Independent human review and any assessment of priority remain outstanding. The examples are mathematical constructions. They offer no navigation advice.")
end("Working paper    /    27 December 2026    ·    Experiments in AI")
cv.save()
