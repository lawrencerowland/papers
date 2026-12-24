# What can a skyline tell us about a climb?

*An upper envelope, a crossing and a photograph*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 24 December 2026

**Working paper · Awaiting independent review**

[Typeset paper](paper.pdf) · [Proof guide](verification.md) · [Lean project](lean/) · [Citation](cite.bib)

**Abstract.** Seen across a valley, a continuous edge can belong to several ridges. We formalise the classical composite profile and its perspective counterpart in Lean 4. Two terms relate the slope of an outline to the slope of a walk. One accounts for lateral travel. The other measures how much ground fills the view above the walker. For any smooth outline we construct smooth hills with that very outline and identical grades along every parallel section. Yet the greatest shortfall below the outline on every crossing between their rims can be any prescribed nonnegative number.

## 1   A summit changes places

On the way up the Zmutt glacier, John Ruskin watched a line on the Matterhorn as it “gradually lost its steepness”. His drawings carry the same letters from one viewpoint to the other. Look for *b*, part way down the mountain as seen from Zermatt. From the glacier it appears above *a*.

<p align="center"><img src="figures/zermatt.jpg" width="43%" alt="From Zermatt, a is highest and b is on the right flank."> <img src="figures/zmutt.jpg" width="51%" alt="From the Zmutt glacier, b now appears higher than a."></p>

*John Ruskin, Modern Painters IV (1856), part V, chapter XIV, figures 33 and 32, here in that order. The letters name points on the mountain. Neither drawing settles their true elevations.*

Looking at Lake District ridges, Lawrence Rowland asked a related question. Can the hillside look steeper in profile than it feels underfoot because different parts of the hill supply the difficult sections? There are two geometries to separate. A distant side view combines **heights**. A view from a particular eye combines **angles**. Even a single level edge can slope in the second view.

Monkhouse and Wilkinson describe constructing a composite profile from parallel sections [2]. Terrain visibility uses a maximum elevation angle [3]. The aim here is to formalise these familiar observations and ask precisely what can be recovered from each.

<!-- page -->

## 2   The outline and the walk

Let $x$ be horizontal distance across the picture, $y$ horizontal depth, and $h(x,y)$ elevation. In a level parallel projection all depths at one $x$ fall in one image column. Assume a fixed nonempty compact depth set $D$ and continuity in $y$. Treat ground as solid below its graph.

**Proposition 1.** The upper boundary of the projection is

$$S(x)=\max_{y\in D}h(x,y).$$

At a height $z$ the column meets ground exactly when $z\le S(x)$.

*Proof.* Compactness and continuity give a maximiser. If the column meets ground then $z\le h(x,y)\le S(x)$ for some $y$. Conversely, use a maximising depth. This also handles a tie. $\square$

Write $[g]=(g(b)-g(a))/(b-a)$ for $a<b$. If depths $u,v$ attain the respective endpoint maxima, then

$$[h(\cdot,u)]\le [S]\le [h(\cdot,v)].$$

Indeed, replace the height at $b$ in the first quotient by its maximum. In the last quotient replace the subtracted height at $a$ by its maximum. At an interior point where both $S$ and an active profile $h(\cdot,u)$ are differentiable, their derivatives agree. Their difference is nonnegative nearby and has a minimum of zero there. This needs no smooth choice of depth. At a switch there may be a corner.

**Proposition 2.** For a route $y=y(x)$ put $H(x)=h(x,y(x))$ and $F=S-H$. Thus $F\ge0$ is the vertical gap filled by other ground. If the route has positive horizontal map length $L$ on the interval, then

$$[S]=\frac{L}{b-a}\frac{H(b)-H(a)}{L}+[F].$$

At a differentiability point let $\alpha$ be the signed profile angle and $\theta$ the signed climbing angle, both measured from the horizontal. With equal physical units along all three axes,

$$\tan\alpha=\sqrt{1+y'^2}\,\tan\theta+F'.$$

*Proof.* Subtract $S=H+F$ at the two ends and divide by $b-a$. For the local formula suppose $S,y$ and the terrain are differentiable at the relevant points. The chain rule gives $H'=h_x+h_y y'$. The map speed is $\sqrt{1+y'^2}$, so the grade is $H'$ divided by that speed. Differentiate $S=H+F$ and substitute. $\square$

The gap can grow or shrink. There is no rule that the view must exaggerate every walk. A route can even descend while the outline rises.

<!-- page -->

## 3   A crossing the skyline cannot reveal

**Theorem 3.** Prescribe an outline $S$ and a number $d\ge0$. On the strip $-1\le y\le1$ set

$$h_d(x,y)=S(x)-d(1-y^2).$$

Every such surface has outline $S$. All its sections at fixed depth have the same secant grades as $S$. If $S$ is smooth, the surface is smooth. Nevertheless, for every continuous crossing $(X(t),Y(t))$ in the strip from $Y(0)=-1$ to $Y(1)=1$,

$$\max_{0\le t\le1}\{S(X(t))-h_d(X(t),Y(t))\}=d.$$

*Proof.* The subtracted term is nonnegative and vanishes on both rims. On a fixed section it is constant, so it cancels in differences. Smoothness follows by composition. The shortfall is at most $d$. The intermediate value theorem forces the crossing through $Y=0$, where the shortfall equals $d$. Backtracking makes no difference. $\square$

In particular, let $S=c$ be constant. Between any two fixed points on opposite rims the highest attainable minimum elevation is $c-d$. Every crossing encounters that height and a straight segment suffices. The crossing cost can change while all the longitudinal grades stay zero. This is a statement about a strip with prescribed endpoints. It imposes no fixed distribution of heights.

### From one eye

Let the eye have elevation $E$. On bearing $\phi$ write $p_\phi(r)$ for terrain height at horizontal range $r$. For a continuous profile on a compact interval $0<a\le r\le b$, the upper elevation angle is

$$A(\phi)=\arctan\!\left(\max_{a\le r\le b}\frac{p_\phi(r)-E}{r}\right).$$

The ratio is the tangent of elevation and arctangent is increasing. A higher summit at greater range may lose to a lower shoulder.

**Corollary 4.** Even this angular outline leaves arbitrary interior relief undetermined. On a sector with $a<b$, put $y(r)=2(r-a)/(b-a)-1$. For any prescribed tangent profile $T(\phi)$, take

$$p_\phi(r)=E+r\{T(\phi)-d(1-y(r)^2)\}.$$

Subtract $E$ and divide by $r$. The maximum is $T(\phi)$ at either end, by the same argument as above. At the middle range $r_m=(a+b)/2$ the ground is lower by $r_m d$ than when $d=0$. Here $d$ measures a tangent difference. In the strip it measured a height.

<!-- page -->

## 4   The line in a photograph

“An apparent slope, however steep, so that it does not overpass the vertical, *may* be a horizontal line” [1, p. 232].

Take a level rectilinear camera with square pixels and optical axis bisecting two bearings. Their offsets are $-\delta,+\delta$ with $0<\delta<\pi/2$. Let horizontal ranges be $r,s>0$ and elevations relative to the eye be $z,w$. Write $A_1,A_2$ for their elevation angles.

**Proposition 5.** The signed image grade $m$ and horizontal map separation $D$ satisfy

$$m=\frac{\tan A_2-\tan A_1}{2\sin\delta}
=\frac{w/s-z/r}{2\sin\delta},\qquad
D^2=(s-r)^2+4rs\sin^2\delta.$$

*Proof.* A point $(X,Y,Z)$ projects to $(fX/Y,fZ/Y)$, where $Y$ is forward distance and $f>0$ is focal length. The two horizontal coordinates in space are $(-r\sin\delta,r\cos\delta)$ and $(s\sin\delta,s\cos\delta)$. Thus the image run is $2f\tan\delta$ and the rise is $f(w/s-z/r)/\cos\delta$. Divide. In plan, square and add the two coordinate differences to obtain $D^2$. $\square$

For the ground chord grade $g=(w-z)/D$, collecting terms gives

$$m=\frac{Dg-(s-r)(w/s+z/r)/2}{(s+r)\sin\delta}.$$

When $r=s$ this reduces to $m=g$. At unequal ranges take $r=1$, $s=2$, $z=w=4k\sin\delta$. The edge is level and $m=-k$ for any $k>0$. Interchanging the near and far ends reverses the sign. This is one precise sense of Ruskin’s observation.

### A Lake District check

From the southbound Youth Hostel stop in Patterdale, the model skyline at grid bearings $175^\circ$ and $176^\circ$ comes from ranges 1,966 m and 2,097 m. The elevation angles are $3.3005^\circ$ and $3.8846^\circ$. Proposition 5 gives an apparent $30.4^\circ$. The terrain rises 29.03 m over 135.35 m in plan, giving $12.1^\circ$ end to end. Both points are on the same shoulder. Immediately to their left the source changes by over 5 km in range.

![The same points give an image tilt of 30.4 degrees and an end-to-end ground angle of 12.1 degrees.](figures/angles.png)

The calculation uses a 1.70 m eye above modelled bare earth. Subtracting $kr^2$ at each range changes the image grade by $-k(s-r)/(2\sin\delta)$, here with $k=1/(2R)$ and Earth radius $R=6371$ km. The ground chord uses uncorrected heights. A chord need not be a walkable path.

*Terrain © Environment Agency copyright and/or database right 2022. All rights reserved. Contains OS data © Crown copyright and database right 2026. [OGL v3](https://www.nationalarchives.gov.uk/doc/open-government-licence/version/3/). [Location © OpenStreetMap contributors](https://www.openstreetmap.org/copyright).*

<!-- page -->

## 5   Can one walk all the steep bits?

Consider three 100 m spans A, B and C starting at $x=130,390,705$ m. On them the near, middle and far sections have the following signed gains in metres.

$$
\begin{array}{c|rrr}
 &\text{A}&\text{B}&\text{C}\\ \hline
\text{Near}&58&-25&40\\
\text{Middle}&35&58&-20\\
\text{Far}&31&41&58\\ \hline
\text{Outline}&58&58&58
\end{array}
$$

Use linear sections on each span, with respective starting triples $(46,34,27)$, $(145,145,128)$ and $(205,255,255)$. Join successive affine extensions across each gap by a smooth transition from weight zero to one, flat at both ends. At depth $-1\le y\le1$, mix the three profiles with weights

$$n=y^2(1-y)/2,\qquad u=1-y^2,\qquad v=y^2(1+y)/2.$$

These nonnegative weights sum to one and select the three pure profiles at $-1,0,1$. The maximum is therefore the largest of the three. Check the endpoints of each affine span to obtain the outline row. On B, 83 m of growing gap turns a 25 m descent into a 58 m apparent ascent.

No **fixed-depth** section gains 50 m on two spans. On A such a gain requires $58n+35(1-n)\ge50$, hence $n>1/2$. On B the analogous bound is $58u+41(1-u)\ge50$, so $u>1/2$. On C it is $58v+40(1-v)\ge50$, so $v>1/2$. Two such weights cannot coexist.

A walker **can** take all three climbs. Hold depth at $-1,0,1$ on A, B and C respectively and use the same smooth transitions to change depth in the gaps. This is different from following the skyline everywhere. The accompanying construction proves that a continuous walk across the hill must miss the outline somewhere by at least $100/27$ m. The [proof guide](verification.md) identifies the precise path statements and the extra assumptions in the example.

### Sources and scope

[1] John Ruskin, [*Modern Painters*, IV](https://www.gutenberg.org/files/31623/31623-h/31623-h.htm#fig_32), 1856, part V, ch. XIV, pp. 180–182, and [ch. XVI, p. 232](https://www.gutenberg.org/files/31623/31623-h/31623-h.htm#page232). Public-domain figures via Project Gutenberg.

[2] F. J. Monkhouse and H. R. Wilkinson, [*Maps and Diagrams*](https://ignca.gov.in/Asi_data/17654.pdf#page=92), Methuen, 1952, 1958 reprint, pp. 71–72, “Composite Profiles”.

[3] Laura Toma, [*Visibility on terrains*](https://tildesites.bowdoin.edu/~ltoma/teaching/cs3225-GIS/fall16/Lectures/gis_vis.pdf#page=62), Bowdoin College, Algorithms for GIS, horizon slides.

Lawrence Rowland supplied the observation and directed the enquiry. ChatGPT wrote the paper, proofs and calculations. No priority is claimed. Lean checks the mathematical statements. The [Patterdale calculation](patterdale.py) is separate numerical evidence.
