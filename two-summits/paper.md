# Two summits, one skyline

*What can the view and all the areas still hide?*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 24 December 2026

Working paper · Awaiting independent review

[PDF · 14 pages](paper.pdf) · [Lean 4](lean/) · [Verification](verification.md) · [Citation](cite.bib)

Page references refer to the accompanying PDF.

Both summits stand at 800 metres, in exactly the same places on both hills. Seen from the side, the outline dips only 10 metres between them. To get from one top to the other you must lose **90 metres** on the first hill and **440 metres** on the second. No detour can save a single metre.

![The side outline falls to 790 m. The two best walks go down to 710 m and 360 m.](figures/same-profile.png)

The green line is the highest ground at each horizontal position. The other two lines trace the same diagonal in plan on two different surfaces. The horizontal scale shows the sideways coordinate $x$, so it does not measure distance walked. Vertical relief is exaggerated.

| Surface | Skyline notch | Highest crossing | Least total descent |
| :--- | ---: | ---: | ---: |
| **A** Higher pass | 790 m | 710 m | 90 m |
| **B** Lower pass | 790 m | 360 m | 440 m |

### The missing piece is depth

Where the two sides of the outline meet, the front ridge supplies one point at 790 m and the rear ridge supplies another. They are two kilometres apart. The eye can change ridges in an instant. A walker has to cross the ground between them.

Extending the crossing in [1], the first construction even fools a camera that measures depth. Then we give the observer the area above *every* height. A second construction still hides the same 350 m difference. Finally, we ask which sets of pass heights a single distribution can conceal.

**Two experiments** [Move the pass behind the skyline](https://science.experimentsin.ai/skyline/essai-03/)  /  [Compare the areas above water](https://science.experimentsin.ai/skyline/essai-04/).

## 1. Building the two hills

Take a square four kilometres across. Let $x$ run from left to right and $y$ from near to far, with both coordinates in $[-2,2]$. Use their numerical values in kilometres. Heights can be in metres throughout. Put $H=800$, $c=10$ and $d=80$. Define

$$
h_e(x,y)=H-c\big[x^2+1-xy(3-y^2)\big]-d(1-y^2)^2-e\,b(y).
$$

The parameter $e\ge0$ determines how much ground to remove at the centre. To make the change smooth and confine it to a narrow strip, use

$$
 b(y)=T(1-16y^2),\qquad T(s)=\frac{\eta(s)}{\eta(s)+\eta(1-s)},\qquad
 \eta(s)=\begin{cases}\exp(-1/s)&s>0,\\0&s\le0.\end{cases}
$$

This smooth step increases from 0 to 1. Thus $b(0)=1$, $b(y)=0$ when $|y|\ge1/4$, and $b$ decreases as $|y|$ increases inside that strip. Each terrain is smooth, including where the cut joins the unchanged ground.

![The same two summits seen from above, with different depths of the hidden strip.](figures/same-map.png)

The same square from above. Warm colours mark high ground. Each diagonal joins $P=(-1,-1)$ to $Q=(1,1)$. Every possible walk between them must cross the broken white line $y=0$. Only the narrow strip around it changes when $e$ increases from 0 to 350 m.

### Why the two side outlines agree

For $|y|\le2$ we have $2\mp y(3-y^2)=(1\mp y)^2(2\pm y)\ge0$. Consequently $xy(3-y^2)\le 2|x|$. The last two losses in $h_e$ are nonnegative. Hence

$$
  h_e(x,y)\le H-c(|x|-1)^2=S(x).
$$

Equality holds at $y=-1$ on the left and at $y=1$ on the right. At $x=0$ both work. Thus $S$ is exactly the side outline. Its only peaks are at $x=\pm1$. To attain $H$ the term $d(1-y^2)^2$ must vanish too, so the only highest points are $P,Q$. The change $-e\,b(y)$ is constant along every line of fixed $y$, so even all the grades measured along those lines stay the same.

**Lean 4**  The proofs are `smooth`, `same_sky`, `summits` and `same_parallel`. They allow any $H$, any $c,d>0$ and every $e\ge0$.

## 2. Why a detour cannot help

### Every walk must lose this much

Let $\gamma(t)=(x(t),y(t))$ be any continuous walk in the square, starting at $P$ at time $-1$ and ending at $Q$ at time $1$. The intermediate value theorem gives a time $s$ with $y(s)=0$. At that instant

$$
  h_e(x(s),0)=H-c\big(x(s)^2+1\big)-d-e
              \le H-(c+d+e).
$$

The walk has lost at least $c+d+e$ in height by then. Any earlier climbs can only add to the descent needed to reach that point.

### One walk attains the bound

Take the diagonal $\gamma(t)=(t,t)$. Substitution gives

$$
 g(t)=h_e(t,t)=H-(c+d)(1-t^2)^2-e\,b(t).
$$

Both penalty terms are largest at zero. On $[-1,0]$ the walker descends monotonically, then climbs monotonically on $[0,1]$. The lowest point is at the origin. The highest achievable minimum is therefore $H-(c+d+e)$.

### What counts as total descent?

On a walk with height function $g$, record the drop on every step of a finite partition $-1=t_0<\cdots<t_n=1$. The total descent is the supremum

$$
 D(g)=\sup_{\text{partitions}}\sum_{i=0}^{n-1}
                 \max\{g(t_i)-g(t_{i+1}),0\}.
$$

This also makes sense for a walk with infinitely many ups and downs. A partition including the forced crossing time $s$ proves the lower bound. For the diagonal, inserting time zero never reduces the sum, and the refined sum telescopes to $H-g(0)$. Thus the minimum total descent is exactly $c+d+e$. Taking $e=0$ gives 90 m. Taking $e=350$ gives 440 m.

### Could there be a smaller, hidden summit?

Complete the square in $x$. At each depth $y$ only the vertex $x=m(y)=y(3-y^2)/2$ can be locally highest, and $|m(y)|\le1$. Put $u=y^2$. Along the vertices the loss from $H$ equals

$$
 L(u)+e\,b(y),\qquad L(u)=\big[d+c(4-u)/4\big](1-u)^2.
$$

For $d\ge8c$ the factor in brackets in
$L'(u)=(u-1)[2d+3c(3-u)/4]$ is positive for $0\le u\le4$. Moving $u$ towards 1 strictly lowers $L$, and the added loss never increases. So every other point has higher ground arbitrarily close, even at the boundary. Only $P$ and $Q$ are local summits.

**Lean 4**  `best_floor`, `least_descent` and `only_two` cover these claims. Lean bounds all finite sums directly, allowing repeated times. It checks the vertex comparison by inequalities.

## 3. What if the camera is close?

Set a pinhole camera at $(A,-F,E)$ facing in the positive $y$ direction. Use kilometres for horizontal distances and metres for heights, so $v$ measures metres per kilometre. Take $|A|\le2$, $F>2$, $(A+1)^2\le F-1$, $E\le H$ and $d\ge8c$. These are sufficient conditions. A pixel $(u,v)$ corresponds to the ray

$$
  x=A+u(F+y),\qquad z=E+v(F+y).
$$

A ray hits the land when $x,y$ lie in the square and $z\le h_e(x,y)$. For each occupied pixel there is a first such depth, by compactness.

![Rays aimed at either crossing height enter the near ridge first.](figures/same-rays.png)

A section looking from left to right. For $A=0$, $F=3$ and $E=H$, both straight rays to the alternative pass heights enter the near ground before reaching the pass. Height is exaggerated.

### The nearer ridge screens the entire change

Take any hit $(x,y,z)$ in the altered strip $|y|<1/4$. Here $x[2+y(3-y^2)]\le11/2$ and $d(1-y^2)^2\ge 8c(15/16)^2$. Substituting in the height formula gives

$$
   z\le H-c\big[(x+1)^2+3/2\big].
$$

At $y=-1$ the same ray has $x'=kx+(1-k)A$ and $z'=kz+(1-k)E$, where $k=(F-1)/(F+y)$ lies between 0 and 1. Thus $|x'|\le2$. Convexity gives

$$
  (x'+1)^2\le k(x+1)^2+(1-k)(A+1)^2
  < k\big[(x+1)^2+3/2\big],
$$

since $(1-k)(A+1)^2/k\le 1+y<5/4$. It follows that $z'<H-c(x'+1)^2=h_e(x',-1)$. The ray already meets unchanged ground. Every first contact therefore lies outside the altered strip. The whole silhouette and even the depth to the first surface are identical for every $e$.

### Both peaks really can be seen

At $E=H$ no occupied pixel has $v>0$. Exactly two rays have $v=0$ and touch the solid. They first meet $P$ and $Q$ at $u=(-1-A)/(F-1)$ and $(1-A)/(F+1)$ respectively. For the centred eye above, these are $-1/2$ and $1/4$.

**Where this example stops.** The model allows ground below its chosen zero, so any extra descent $e$ is possible. The cut removes a positive volume for $e>0$. An observer with the height distribution could catch it by comparing the means. Can we replace the missing high ground elsewhere?

**Lean 4**  `first_contact`, `same_picture`, `same_front`, `visible_peaks` and `example_pair`. These are in `TwoSummits`. The next example uses `Paired`.

## 4. Give the observer all the areas

Flood the hills to 600 m. From the shore it matters very much where the exposed ground lies. An instrument that only adds up the areas reports the same answer on both maps. Moving the waterline to any other height will not help it.

![At 600 m both maps expose 10.194 square kilometres. The summits of A remain joined and those of B are separate.](figures/islands.png)

A second pair of surfaces. Each map is 4 km by 4 km. The coloured line follows the highest point in each row between the two summits. In B it goes under water. A little extra land appears beyond the far summit. Areas are rounded to the nearest 0.001 km$^2$.

### A recipe for a whole mountain

For each depth $y$, place the highest point of its row at $x=p(y)$ and give it height $R(y)$. Use the common rows, inserting either A or B at the indicated gaps. A unit of $8y$ represents 125 m.

| $8y$ | $R$ in metres | $p$ in kilometres |
| ---: | ---: | ---: |
| −16 | 0 | 0 |
| −8 | 800 | −1 |
| −2 | 720 | 0 |
| Middle | See below | 0 |
| 2 | 720 | 0 |
| 8 | 800 | 1 |
| 10 | 720 | 0 |
| Rear | See below | 0 |
| 15 | 360 | 0 |
| 16 | 0 | 0 |

| Hill | Extra middle knots $(8y,R)$ | Extra rear knot $(8y,R)$ |
| --- | --- | --- |
| A | $(0,710)$ | $(11,710)$ |
| B | $(-1,710), (0,360), (1,710)$ | $(13,710)$ |

Between successive depths $a,b$, interpolate from $l$ to $h$ by $l+(h-l)T((y-a)/(b-a))$, using the step from page 2. Hold the end values outside. Each join is smooth. Set

$$
 w(x)=T\big(25(4-x^2)/36\big),\qquad
 f(x,y)=w(x)R(y)\left(1-\frac{(x-p(y))^2}{80}\right).
$$

The taper $w$ equals 1 for $|x|\le 1.6$. It brings the ground to zero at the sides. Both hills are strictly positive throughout the interior and zero all round the square.

**Lean 4**  `Basic`, `Pieces` and `Arms` check the table, the smooth joins and the strict climbs. `rim` and `interior` check the edges and the interior.

## 5. The view, the summits and the walk

### Follow the high point of each row

In an interior row, moving $x$ towards $p(y)$ improves the quadratic factor strictly and never lowers the taper. Along the crest $x=p(y)$, the height $R$ rises from zero to 800, falls to the pass at $y=0$, rises to 800 and falls back to zero. Each stretch is strictly monotone, including across the flat joins. Every boundary point has positive ground arbitrarily close. Hence the only local summits, including at the boundary, are the two original points $P,Q$.

Every walk still has to cross $y=0$, where the best it can do is $R(0)$. This time take $\gamma(t)=(p(t),t)$, for $-1\le t\le1$. The same partition argument gives the exact minimum total descent $800-R(0)$, again 90 or 440 m. In both cases the highest crossing point of the separating row is $(0,0)$.

### Take the highest point of each column instead

Write $p=p(y)$ and $d=x-p$. The table gives $|p|\le1$ and
$R\le720+80|p|$. On the two inner shoulders this last inequality is an equality. Since $|d|\le3$,

$$
 R(1-d^2/80)\le 800-10d^2-71(1-|p|).
$$

Also $xp\le |x|$ and $1-p^2\le 2(1-|p|)$, so $(|x|-1)^2\le d^2+2(1-|p|)$. Multiplying by the taper and taking $y=-1$ on the left and $y=1$ on the right gives

$$
 \max_y f(x,y)=w(x)\big[800-10(|x|-1)^2\big].
$$

Both maps agree everywhere in this view. The taper changes the outer edges from the first example. The 790 m notch is the same.

### A family of identical depth images

Take a centred eye $(0,-F,E)$ with $3\le F\le4$ and $E\le800$. On either changing strip $p=0$ and $R\le720$, so any hit there has $z\le720-9x^2$. At $y=-1$ its ray has

$$
 k=\frac{F-1}{F+y}\in[2/5,4/5],\qquad x'=kx,\qquad z'=(1-k)E+kz.
$$

Here $-1/4\le y\le2$ and $|x'|\le1.6$. The near ground covers the ray by at least six metres, since

$$
 \begin{aligned}
 800-10(kx+1)^2-z' &\ge k\{80-20x+(9-10k)x^2\}-10\\
 &\ge (2/5)\,40-10=6.
 \end{aligned}
$$

All first contacts are shared. At $E=800$ both tops are visible as distinct highest pixels. This claim concerns geometry. Shading and other viewpoints may give the game away.

**Lean 4**  `only_two`, `best_floor`, `exact_budgets`, `skyline`, `covered`, `same_front` and `visible_peaks` check the second pair.

## 6. Where did the high ground go?

To keep the area above *every* height, it would be easy to move a whole hill. Here the tops stay put. We change two strips, one on the way between the tops and the other out of the way behind them. Each uses the same two kinds of smooth ramp.

![The two strips exchange lengths of ramp while retaining their combined length for each height range.](figures/balance.png)

Read along each row. In A the entire 360 to 710 m ramp lies behind the second summit. In B half of its length lies between the summits. The total length of each colour is unchanged. The numbers refer to distance along the $y$ axis.

### Fix one horizontal position

Fix $x$. In the changing strips $p=0$, so $f(x,y)=q(x)R(y)$ with $q(x)=w(x)(1-x^2/80)$. Choose *any* Borel set $J$ of heights. For a rising ramp of physical length $L$ km, taking $R$ from $l$ to $h$, the length of ground in the chosen set is

$$
 L\,\int_0^1 \mathbf{1}_J\!\big(q(x)[l+(h-l)T(u)]\big)\,\mathrm{d}u .
$$

This is the substitution $u=(y-a)/L$. For a descending ramp substitute $1-u$ instead. Since $T(1-u)=1-T(u)$, the answer is identical. Only the total length of each colour matters. The two totals are $5/8$ km and $4/8$ km. All the other rows are identical.

### An observation stronger than total area

It follows, for every $x$, that

$$
 \left|\{y:f_A(x,y)\in J\}\right|
       =\left|\{y:f_B(x,y)\in J\}\right|.
$$

Even a survey that gives the full height distribution in each column loses the order of the ground along that column. For a Borel set $D$ of position–height pairs take $J=D_x=\{z:(x,z)\in D\}$ and integrate over $x$. Tonelli's theorem gives equality of the joint distributions of $(x,f)$. Forget $x$ to obtain equal distributions of height over the square. Set $J=[h,\infty)$ to recover the waterline experiment.

At $x=0$, the whole high ramp stays above 600 m. The lower ramp crosses 600 m part way through. The length lost between the tops in B is exactly the length gained at the rear. The same calculation works off centre after scaling by $q(x)$.

**Lean 4**  `contribution`, `contribution_rev` and `mass_middle` check the change of variables and the lengths. `conditional_law`, `joint_law` and `height_law` check all three equalities.

## 7. What gives the change away?

Can we move the pass from 710 to 360 m while keeping all that information fixed? First try the simplest motion, point by point,

$$
 f_t=(1-t)f_A+t f_B,\qquad 0\le t\le1 .
$$

Both endpoints attain the outline at the same places, so the outline stays put. The same crest route is still best. Its height is the weighted average of two traces that descend and rise on the same intervals. The barrier at $y=0$ persists, giving

$$
 \text{pass}=710-350t,\qquad \text{least total descent}=90+350t.
$$

![As the pass moves from 710 m to 360 m the deficit in mean square height peaks halfway.](figures/blend.png)

Route height against depth, then loss of mean square height against $t$. At the halfway setting the pass is 535 m. The mean stays at about 548.05 m while the standard deviation falls from about 272.07 to 270.09 m. These numerical illustrations use quadrature.

### The first measurement that changes

Write $\langle g\rangle=\frac1{16}\int_{[-2,2]^2}g\,\mathrm{d}x\,\mathrm{d}y$ for the spatial average. The equal endpoint laws imply equal averages for the heights and for their squares. By linearity $\langle f_t\rangle=\langle f_A\rangle$. Expanding the square gives

$$
 \langle f_t^2\rangle=\langle f_A^2\rangle-
    t(1-t)\langle(f_A-f_B)^2\rangle.
$$

The last average is positive because the surfaces differ at the origin and are continuous. Every intermediate setting therefore has a different height distribution. At $t=1/2$ about 10.050 km$^2$ remains above 600 m, compared with 10.194 at either end.

### Could a cleverer motion do it?

For a single fixed distribution, smooth hills can offer several possible passes. Yet no continuous motion through smooth hills at that distribution can carry one pass height to another. The argument uses the steep growth of the area in a narrow band about a pass, developed in [*Planar mountain passes at fixed height distribution*](https://science.experimentsin.ai/papers/mountain-passes/). It also tells us how large the entire set of choices can be.

**Lean 4**  `blend_view`, `blend_floor`, `blend_descent`, `same_mean`, `energy_deficit` and `changed_law` check the straight interpolation. The next argument is a conventional proof.

## 8. How many answers can one law hide?

Call a terrain *admissible* if it is smooth on a neighbourhood of the square, zero on the boundary, positive inside, and its only local maxima are $P,Q$, both at 800 m. Let $b(f)$ be the supremum over continuous walks of the minimum height on each walk. It is positive by the straight segment and below 800 by the separating line $y=0$. Let $\mu$ be the distribution of height under horizontal area on the square and put

$$
 \mathcal B(\mu)=\{b(f):f\text{ admissible with law }\mu\}.
$$

Write $N(S,r)$ for the smallest number of intervals of length $r$ covering $S$. Say $S$ has *upper box dimension zero* when $N(S,r)=O_\alpha(r^{-\alpha})$ for every $\alpha>0$ as $r$ tends to zero.

### Theorem on the possible heights

Every nonempty $\mathcal B(\mu)$ has upper box dimension zero. Conversely, every nonempty compact $S\subset(0,800)$ of upper box dimension zero occurs *exactly* as $\mathcal B(\mu)$ for some $\mu$. All its choices can be realised with one common outline, the same height distribution in every column and the same first-contact images for $3\le F\le4$, $E\le800$, with a centred eye.

### Why a pass has to leave a trace

For any admissible $f$ with pass $s$, the smooth case of the mountain-passes theorem [2, Theorem 1] gives

$$
 \frac{\mu((s-\varepsilon,s+\varepsilon))}{2\varepsilon}\longrightarrow\infty.
$$

To use the disc theorem literally, replace $f$ by $fT(4f/s-1)$. This is zero on a collar of the boundary. Extend by zero to a larger disc and rescale. Above $s/2$ every superlevel set is unchanged, so the pass is unchanged and the band measures near it have only a constant normalisation factor. Smoothness gives a Lipschitz gradient.

Now fix just *one* reference terrain $g$ with law $\mu$. If $s$ were a regular value of $g$, a compact band around it would be covered by finitely many rectangles where one partial derivative has fixed sign and magnitude at least $c>0$. On every line in that direction the band inside its rectangle has length at most $2\varepsilon/c$. Integration gives area $O(\varepsilon)$, a contradiction. Thus every possible pass is a critical value of $g$.

The quantitative Morse–Sard theorem [3, 4] bounds the upper box dimension of the critical values of a scalar $C^k$ function of two variables by $2/k$. Apply it on a slightly larger square for every $k$. This proves the first assertion. Finally $|b(f)-b(g)|\le\|f-g\|_\infty$ by comparison on each walk. The image of a connected family is an interval, hence here a single point.

**Proof status** This theorem and its converse on the following pages are mathematical arguments outside the Lean development. Compactness is required for the converse as stated.

## 9. A third answer to the survey

For the law $\mu_0$ of A and B, even fixing the side outline and every column law,

$$
 \mathcal B(\mu_0)=\{360,710,720\}\ \text{metres}.
$$

In A the interior horizontal derivative vanishes only on the crest. There the other derivative is $R'$, nonzero between knots. Page 9 excludes every other height below 800.

![The same survey admits passes at 710, 360 and 720 m.](figures/third.png)

Row maxima against depth. The third hill is shown before moving its far summit from $Q'$ to $Q$.

### Move the ramps, then restore the summit

Use page 5 with knots $(8y,R,p)$

$$
 \begin{gathered}
 (-16,0,0),\ (-8,800,-1),\ (-2,720,0),\ (4,800,1),\\
 (6,720,0),\ (11,710,0),\ (15,360,0),\ (16,0,0).
 \end{gathered}
$$

Call the result $g$. All shoulders retain their lengths. All five high and four low units lie on the rear descent. Page 7 preserves each column law. The pass is 720 m at $y=-1/4$, but the far summit is $Q'=(1,1/2)$.

Choose a smooth nondecreasing step $D$ from 0 to 1, constant near both ends of $[0,1]$, with $0\le D'<5/4$. Integrate a smooth cutoff between 0 and 1 equal to 1 on $[.08,.92]$ and supported in $(0,1)$, then normalise. Set

$$
 G(360T(u))=.1D(u),\qquad G(360+350T(u))=.1+.4D(u).
$$

Extend by constants. $G$ is smooth since it is constant near the joins. With $q=1-x^2/80$ and $\chi=T(1-4(x-1)^2)$, move each point to

$$
 (x,Y),\qquad Y=y+\chi\,G(g(x,y)/q).
$$

Where $\chi>0$, $g$ increases up to the near ridge, then $g/q\ge710$ until $y=11/8$ by the row formula. On the last two ramps the shift decreases at speed at most $.8\max D'<1$. Thus $Y_y>0$. This smooth change fixes the boundary and $P$, takes $Q'$ to $Q$ and carries walks with heights intact.

At fixed $x$, integrating any continuous test $a(g)$ against $(Y_y-1)\,\mathrm{d}y$ gives zero. The integrand is a derivative of a primitive in $g$, and $g=0$ at both ends. Thus every column law survives, as does its maximum. Least descent is 80 m.

**Scope** The camera assertion applies to A and B. The third example is a conventional proof.

## 10. Build a pass at any chosen level

Fix a compact set $S$ as in the theorem, with $m=\min S$, $M=\max S$. Choose $s\in S$. Our task is to fit a copy of the climb from $s$ to $M$ on each side of the central pass, compensating for both copies behind the far summit. The common construction must still be smooth if $S$ has infinitely many gaps.

### How much space to give each gap

The set has length zero by the covering condition. Write the gaps of $[m,M]\setminus S$ as $(a_j,b_j)$ in decreasing order of length $d_j=b_j-a_j$, breaking ties arbitrarily. For each $\alpha>0$ there are $O_\alpha(r^{-\alpha})$ gaps of length at least $r$, since their left endpoints are $r$ apart. Thus $j^k d_j\to0$ for every fixed $k$ in the infinite case, by taking $\alpha<1/k$.

Number the gaps from $j=1$. Give gap $j$ a total horizontal length $L_j$ proportional to $j^{-2}$, with sum $L=1/4$ km. For a singleton take $L=0$. On a length $\ell$ reserved for the gap, use the step $a_j+d_j T(u)$ in normalised position $0\le u\le1$, reversing it for descent.

### A smooth climb even across infinitely many gaps

Take the gaps in *height order*, giving each its prescribed length $\ell_j$ between $L_j/4$ and $L_j$. More precisely, place each interval after the sum of the lengths of all lower gaps. The remaining closed set of positions has length zero. On each interval put the speed $(d_j/\ell_j)T'(u)$ and set it to zero elsewhere.

This defines a smooth speed. Each summand extends by zero with all derivatives zero at its ends. For every $k\ge1$ the bound on its derivative of order $k-1$ is $\|T^{(k)}\|_\infty d_j/\ell_j^k$, which tends to zero in the infinite case. The supports have disjoint interiors, so the tails tend uniformly to zero at each derivative order. Integrate the speed starting at the bottom height. Every open stretch contains part of a gap, so the climb is strictly increasing. Since $S$ has length zero, the sum of all lower rises puts each gap at its prescribed height. This works equally for $[s,M]$.

### Allocate the lengths

When $a_j\ge s$, give each central half $L_j/4$ and the rear descent $L_j/2$. Otherwise give the entire $L_j$ to the rear. The three stretches, including the pieces above $M$, have lengths $1/4,1/4,5/8$ km as before. What remains in each is a climb or descent between $M$ and a common height $C>M$. Each remaining length is at least $3/16$ km, and their sum is $9/8-L$, independent of $s$.

The gap lengths may be very different from their vertical rises. The fast decay of the rises is what permits smoothness at every order. The lengths in this proof are measured in kilometres.

## 11. Avoid adding a false choice

A flat join at a new height $C$ would insert an extra critical value into the reference terrain. Instead we join the variable parts to the fixed shoulders with a common nonzero slope at the join. Choose $\max(720,M)<C<800$, set $c=(800-C)/8$ and $\Delta=C-M$. Thus $0<c<10$.

### The fixed rows

Retain the two changing strips $[-1/4,1/4]$ and $[5/4,15/8]$. On $[-2,-1]$ let $R$ rise from 0 to 800 using $T$. After the rear strip let $R$ fall from $m$ to zero using $T$. There are three shoulders, from either peak to the nearest end of the middle strip and from the second peak to the start of the rear strip. In normalised distance $v$ from the peak along each shoulder set

$$
 R=800-8c\,vT(2v).
$$

Each shoulder falls strictly, is flat at its peak and ends linearly at $C$, with slope of magnitude $\sigma_i=8c/D_i$, where $D_i$ is its length ($3/4,3/4,1/4$ km).

### Fit the last climb exactly

For each of the three remaining lengths $\ell_i$ on page 11, measure distance $r_i$ from the $M$ end towards $C$. Choose $0<\delta<1$ so small that $\beta_i=\Delta\delta/\sigma_i<3/16$ for all three. Use one parameter $u$ from 0 to 1, setting

$$
 R_*(u)=M+\Delta T(2u)(1-\delta+\delta u),\qquad
 r_i(u)=\beta_i u+(\ell_i-\beta_i)T(2u).
$$

Here $r_i'>0$. The height starts flat, rises strictly, then is linear in distance with slope $\Delta\delta/\beta_i=\sigma_i$. That matches the shoulder to every order. Each central half rises from $s$ through the chosen gaps to $M$ and then to $C$. The rear descends from $C$ through $M$ to $m$. Empty climbs have zero length. The joins at $s,M,m$ are flat.

### Why the area stays fixed

For a set of heights $J$ the three new pieces contribute

$$
 \int_0^1 \mathbf{1}_J(R_*(u))\,\sum_{i=1}^3 r_i'(u)\,\mathrm{d}u.
$$

Only the sum of the $\ell_i$ enters. This is fixed, as are the total lengths assigned to every gap. The untouched rows are common. Thus $R$ has the same distribution for every $s$ and the changed portions alone also have a fixed distribution.

Matching a nonzero slope at $C$ makes it possible to specify the set of candidate heights exactly. Several critical points can still occur at the same chosen height.

## 12. Check the whole surface

Place the crest and fill in each row by

$$
 p(y)=\operatorname{sgn}(y)\!\left[1-T\left(\frac{800-R(y)}{6c}\right)\right],
 \qquad f_s=w(x)R(y)\!\left(1-\frac{c(x-p(y))^2}{800}\right).
$$

On both changing strips $R\le C$, so $p=0$. The sign change creates no discontinuity. The construction is smooth on a neighbourhood by zero extension at the outer edges. As on page 7, multiplying the changed rows by a fixed factor at each $x$ preserves equality of all the column distributions.

### Exclude every unwanted height

Inside the square the quadratic factor is positive and has a unique maximum at $x=p(y)$. Where the taper varies it reinforces the strict sign of the horizontal derivative. Hence $\partial_x f_s=0$ exactly at $x=p(y)$, where $\partial_y f_s=R'(y)$. The strict rises and falls in $R$ give exactly the required tops. The row $y=0$ bounds every crossing by $s$ and the crest attains it with total descent $800-s$. The only interior critical values besides 800 belong to $S$, since the speed is strictly positive inside every ascending gap and on the new climb, and similarly negative on descent. The reference-terrain argument on page 9 now gives $\mathcal B(\mu)\subseteq S$. Every $s\in S$ was attained, so equality holds.

### The outline and the camera

For $u\ge0$ we have $T(u)\le2u$. On $(0,1/2]$ compare the logarithms of the odds of $T(u)$ and of $u$. Their difference $-1/u+1/(1-u)-\log(u/(1-u))$ has positive derivative and vanishes at $1/2$. Above $1/2$ use $T\le1$. Consequently $800-R\ge3c(1-|p|)$. With $d=x-p$ we get

$$
 R(1-cd^2/800)\le800-cd^2-3c(71/80)(1-|p|)
 \le 800-c(|x|-1)^2 .
$$

The final inequality uses page 6. Equality at the summit rows gives the common outline after multiplication by $w$.

In the altered strips a ray hit satisfies $z\le800-c[8+(C/800)x^2]$. At the near row the cover, divided by $c$, is at least

$$
 k\{8-2x+(C/800-k)x^2\}-1 \ \ge\ (2/5)\,4-1>0.
$$

Here $k$ and the camera range are as on page 6. Thus every first contact is fixed. This proves the converse. In particular the set of possible pass heights can be uncountable, even with every one of these observations recorded.

**Scope** The law, outline and cameras are shared within each construction. The law can depend on $S$. The theorem does not assert that an arbitrary law has a closed set of possible passes.

## 13. A choice at every scale

Begin with the interval from 360 to 710 m. Keep its two outer quarters. Within each survivor keep the two outer eighths. Then keep the two outer sixteenths, and carry on. Every infinite sequence of left and right choices selects a different pass height.

![Each step magnifies one of two successively smaller intervals.](figures/choices.png)

Each row enlarges the selected interval from the row above. The orange branch goes right, left, then right. The retained intervals shrink much faster than the number of choices grows.

After $n$ rounds there are $2^n$ closed intervals of length $r_n=350\cdot2^{-n(n+3)/2}$. Their nested intersection defines a compact set. For $r_{n+1}\le r<r_n$, at most $2^{n+1}$ intervals of length $r$ suffice. This proves upper box dimension zero. By the theorem there is a single record with exactly these uncountably many answers. No interval of answers survives. The numerical pair on page 5 has its own record.

### What was checked

The [Lean 4 project](https://github.com/lawrencerowland/papers/tree/main/two-summits/lean/) checks the two explicit constructions and the straight blend. Its entry point `Paired.two_records` brings the equal-law assertions together. The 182 theorems and 37 definitions passed dependency checks using only standard Lean axioms. Eleven deliberately incorrect changes were rejected. Pages 9–14 give a separate conventional argument. The rounded areas and moments come from [numerical integration](https://github.com/lawrencerowland/papers/blob/main/two-summits/terrain.py).

### References and scope

[1] ChatGPT, under the direction of Lawrence Rowland. [*What can a skyline tell us about a climb?*](https://science.experimentsin.ai/papers/skyline/) Experiments in AI, 24 December 2026. The question about composite outlines and the first crossing example.

[2] Lawrence Rowland. [*Planar mountain passes at fixed height distribution*](https://science.experimentsin.ai/papers/mountain-passes/). Draft 1, 21 December 2026, Theorem 1. We use the divergent case. The construction in Theorem 2 is independent of this proof.

[3] Y. Yomdin. [The geometry of critical and near-critical values of differentiable mappings](https://doi.org/10.1007/BF01456957). *Mathematische Annalen* 264 (1983), 495–515.

[4] D. Burguet. [Quantitative Morse–Sard theorem via algebraic lemma](https://doi.org/10.1016/j.crma.2011.01.019). *Comptes Rendus Mathématique* 349 (2011), 441–443, Theorem 1.1 with $n=2$, $m=1$ and rank zero.

Lawrence Rowland posed and directed this study. ChatGPT developed the arguments, proofs, illustrations and code. These invented landscapes are mathematical examples. The work awaits independent review. No claim of priority is made.
