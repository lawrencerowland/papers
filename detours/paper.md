<a name="p1"></a>

# How fast can detours grow?

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 26 December 2026

**Working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/detours/) · [PDF](paper.pdf) · [Field notebook](https://science.experimentsin.ai/skyline/essai-06/) · [Verification](verification.md)

Section numbers match the PDF pages. [The results](#p4) · [Every dip](#p49) · [The same routes](#p61) · [Patterdale](#p76) · [Checks and limits](#p79)

You can see the next summit. You know how low you have to go. How much does that tell you about the distance left to walk?

![Contours between two peaks. A winding red route follows the crest while a dashed blue shortcut cuts across lower slopes.](figures/crossing.png)

A sketch map. The direct line cuts across lower ground. As water rises, more of the bends in the ridge become compulsory.

Anyone who has raced a mountain marathon knows the temptation. The ridge takes you away from the next control. You can cut a corner if you are willing to lose a little height. How much distance does that little bit of height buy you?

Imagine the water rising towards the highest pass between two summits. The length of the shortest dry walk can tend to infinity. On any one smooth hill it grows more slowly than every inverse power of the height left. Yet no single slower rate covers all hills.

**Now count every dip.** Two smooth hills can offer exactly the same summit-to-summit routes at every water level. The area above every height agrees, and so do the skylines from all round. On one hill you can cross with 400 m of climbing. On the other, even getting close to 400 m can take you arbitrarily far out of your way.

### Would you run another 100 metres?

On the 2017 Original Mountain Marathon, Green stayed high round Greenup Edge and Red dipped into Greenup Gill. [Sam Atkinson](https://theomm.com/decisions-decisions/) estimates 5.3 km with 475 m of climb for Green and 5.2 km with 560 m for Red. Green took 4 min 6 sec less on the leg. You can price those 85 m in the notebook. The teams and ground differed too.

[Try a race leg (p. 2)](#p2) / [The results (p. 4)](#p4) / [Same routes (p. 61)](#p61) / [Reading order (p. 80)](#p80) / [Patterdale (p. 76)](#p76)

**Working paper** ChatGPT, under the direction of Lawrence Rowland. The question grew out of a view towards Kirkstone Pass from Patterdale and a familiar choice in mountain marathons. Do you go round the hollow or climb out again?

<a name="p2"></a>

## 2. Who gets the extra climb?

Two controls are both at 800 m. Your partner knows the shortest distance for every possible low point. Can they tell you how far you must run if you can afford 404 m of climbing?

![Three tracks link the same pair of controls. A kilometre of steady climbing and one interrupted by a dip can trade places.](figures/leg.png)

A toy network. Choose one of three tracks. All three connect the same controls. The little profiles are enlargements of a single kilometre on the way back up.

### Give your partner a perfect set of answers

The 4 km shortcut goes down to 375 m and straight back up. The 6 and 10 km tracks both reach 400 m. The shortest dry distance is 4 km at any floor up to 375 m, then 6 km through 400 m. Above 400 m there is no route.

Now exchange the two marked kilometres, keeping their endpoints at 560 and 620 m. One climbs steadily. The other drops 12 m before climbing. Every answer above stays right. Even the amount of track in every height band stays the same.

### Spend the 404 metres

The shortcut needs 425 m. One higher route needs 400 m. The other needs 412 m. Put the dip on the long track and you can take the 6 km one. Move it to the 6 km track and you have to run 10 km. At a budget of 412 m you can take the 6 km track either way.

**Is it just the restriction to tracks?** Let the runner go anywhere on a smooth hillside. The discrepancy can grow without bound, even with one common route that stays at 400 m or higher. See [p. 49](#p49) for the argument, [p. 61](#p61) for the same routes and [p. 67](#p67) to put a price on climbing.

**Try it** Open “Every dip” in the field notebook. You can move the dip, change the budget, lengthen the long track or charge for every metre climbed. This example uses a network with no junctions between the two controls. It is a written calculation.

<a name="p3"></a>

## 3. What can three millimetres do?

Draw the same contour lines on two maps. Keep the bottom line at 399.800 m. Change the numbers above it. Compare the walks when each map says 399.803 m.

![The same 24 gates, relabelled. At a 3 mm rise the two distances are 5.15 and 32.80 km, a factor of 6.37 apart.](figures/labels.png)

A finite example with 24 gates. Each blue stroke blocks part of a cut. You may touch the tip. Both maps give 4 km at the bottom mark and 42.4 km at the top.

### Walk it out

Start at $(-1,-1)$ and end at $(1,1)$ in kilometres. Read the pictures from left to right along the second coordinate. At 24 successive cuts you must reach alternately $x\ge b$ and $x\le-b$. Every path has to meet those cuts in order at least once. Adding the changes along and across the map gives at least

$$
2+(1+b)+23(2b)+(1+b)=4+48b .
$$

Joining the tips attains the bound. With $z$ the fraction of the original 100 mm rise and $b=0.8z$, the distance is $4+38.4z$ km.

### Change the scale

Label the first 75 mm of rise as 3 mm. To do this smoothly set $q=z/25+24S(4z-3)/25$, with the increasing step $S$ on [p. 11](#p11). At the new reading $q=.03$ we have $z=.75$. The original map gave $5.152$ km at that reading. The relabelled map gives $32.8$ km. Match the *physical contour* instead and the two routes agree exactly.

**Try it** Select “Between marks” in the notebook. This calculation is exact for the finite gate model. The general theorem uses a smooth two-summit hill and infinitely many scales.

<a name="p4"></a>

## 4. What can a survey recover?

The first question was whether the slope you see belongs to a single climb. For a reading order from Ruskin to the pass, see [p. 80](#p80).

### A How long can the detour get? [p. 7](#p7)

On any fixed smooth hill the shortest distance grows more slowly than every inverse power of the height left below the pass. There is no single slower rate which bounds all hills. If the area in a band centred on the pass shrinks at *any* positive power of its width, a finite walk reaches the pass level.

### B Can two matching hills keep changing places? [p. 18](#p18)

Yes. The same pair can take turns being longer by arbitrarily large factors. A single reference survey can imitate any smooth hill to within fixed factors at a specified sequence of heights approaching the pass. Each imitation may use a different hill with that survey.

### C How often can the two walks disagree? [p. 21](#p21)

Group successive heights into bands. Two fixed hills can hide large discrepancies in any prescribed bands if the total number of extra doublings requested grows more slowly than the band count. Try the same positions with two different demands on [p. 22](#p22).

### D Can we choose the readings to trust? [p. 26](#p26)

A sudden closure leaves an area signature at its precise height. The same argument controls very rapid continuous increases. It lets us construct a continuous distance curve which escapes any preassigned countable catalogue, even when each entry allows every possible hill with that distribution. Only the contour labels need to change.

### E Can one survey fit a list of walks? [p. 38](#p38)

Yes, if you write down the walks first. Even exact measurements on finitely many north–south lines can miss the difference between a finite walk and no path at all ([p. 42](#p42)).

### F What would settle it? [p. 45](#p45)

Increasingly accurate maps just above the pass suffice. With finitely many off-pass maps and lines, even a randomised survey cannot beat a fair guess on every hill ([p. 47](#p47)). See also wet ground alone ([p. 69](#p69)) and Patterdale ([p. 76](#p76)).

### G What if we count every climb back up? [p. 49](#p49)

The same growth limit holds. Even the same dry routes at every floor can hide an arbitrarily large extra journey. Try [p. 2](#p2), [p. 61](#p61) and the price per metre on [p. 67](#p67).

**Reading the evidence** The distance theorems A–G and the three-eye geometry have Lean 4 proofs. The one-sided counterexample has a written proof. Patterdale is a numerical experiment. See the checks on [p. 79](#p79).

<a name="p5"></a>

## 5. The rules of the walk

Work on the square $D=[-2,2]^2$ in kilometres. Heights are in metres. A terrain is a smooth real function $f$ on the plane, zero on the rim of $D$ and positive inside. Its only local maxima relative to $D$ are

$$
P=(-1,-1),\qquad Q=(1,1),\qquad f(P)=f(Q)=800 .
$$

Throughout, smooth means $C^\infty$. Write $D_f(t)=\{p\in D:f(p)\ge t\}$. A walk may touch the waterline. The pass height is

$$
s_f=\sup_{\gamma:P\leadsto Q}\ \min_{v\in[0,1]} f(\gamma(v)),
$$

over all continuous paths in $D$. There is no requirement that a path realise the supremum.

### A ruler and a clock

Use map distance $|x-x'|+|y-y'|$. A trip of budget $d$ at floor $t$ is a path in $D_f(t)$ taking $P$ to $Q$ in time $d$ at speed at most one in this distance. Waiting is allowed. Denote feasibility by $C_f(t,d)$. This measures horizontal length, with no extra charge for climbing. The length of a rectifiable route is the sum of the variations of its two coordinates.

Write $s=s_f$. For *positive* clearance $\delta$ put

$$
L_f(\delta)=\inf\{d:C_f(s-\delta,d)\}.
$$

An exact crossing of finite length means $C_f(s,d)$ for some $d$. We use this test at zero clearance, avoiding the infimum of an empty set.

### Why use this ruler?

A diagonal can cost 4 km even though its Euclidean length is $2\sqrt 2$ km. The Euclidean length lies between the chosen length divided by $\sqrt2$ and the chosen length. Finiteness, growth orders and unbounded ratios therefore survive the change. In G2 the equality of shortest distances uses this ruler. In G3 ([p. 61](#p61)) the very same routes work, so that equality also holds for Euclidean distance.

**Units** The height distribution $\mu_f(B)=\operatorname{area}\{p\in D:f(p)\in B\}$ is an area measure of total mass $16$ square kilometres. It can have atoms. No density is assumed.

<a name="p6"></a>

## 6. A shortest walk exists below the pass

A connected patch at the pass can fail to contain a path. At every strictly lower floor we can choose a shortest finite walk.

### 1 Get a finite trip

If $t<s$, some continuous path has minimum strictly above $t$. Uniform continuity along the path and of $f$ on the square lets us subdivide finely enough for each straight chord to stay above $t$. The square is convex. Parametrise the resulting polygon at unit speed.

### 2 Pass to a limit without guessing the path

The pairs $(t,d)$ for which $C_f(t,d)$ holds form a closed set. Indeed, let $(t_j,d_j)$ tend to $(t,d)$ through feasible pairs. Hold each walker at $Q$ after arrival. A common finite time interval suffices and all paths are 1-Lipschitz into a compact square. A subsequence converges uniformly. Its limit stays at or above $t$, starts at $P$ and reaches $Q$ at $d$, since at time $d$ the $j$th walker is within $|d_j-d|$ of $Q$. This proves closedness.

Apply it with $t=s-\delta$ fixed and $d_j$ tending down to the infimum. In particular $L_f(\delta)\ge4$ and a shortest trip exists. Each subarc uses exactly its allotted length, since any saving shortens the whole trip.

### 3 What happens at the limit?

The same argument with $t_j\uparrow s$ and fixed $d$ gives

$$
C_f(s,d)\quad\Longleftrightarrow\quad L_f(\delta)\le d
                              \quad\text{for every }\delta>0 .
$$

It is enough to use any sequence of positive clearances tending to zero, by monotonicity. Thus if no finite trip works at $s$, $L_f(\delta)$ tends to infinity. A continuous path of infinite length might still exist at $s$.

**Lean 4** `shortest` and `budget_test`. The underlying proof of closedness in `Water.Detour.book` uses compactness of a product of copies of the square. No optimal route at the pass is assumed.

<a name="p7"></a>

## 7. A long route needs a lot of level ground

Cut the map with one straight line. If the shortest route crosses it again and again, there has to be a reason the walker cannot simply follow the cut.

![A path crosses the same cut four times. The height profile along the cut shows three wet hollows separating the four visits.](figures/slices.png)

Four visits to a vertical cut, ordered by position on the cut. On the right, black points are visits, blue patches fall below the floor, and the three orange points are distinct contacts with it.

### 1 Count only what the ruler needs

Fix $t<s$ and take a shortest trip at $t$. Choose a finite partition of its time interval. For a vertical cut $x=b$, count the partition steps with endpoints strictly on opposite sides. Ignore the finitely many cuts through partition points. The integral of this count over $b$ equals the sum of the absolute horizontal changes. Each step contributes exactly its projected width.

### 2 Try to save distance

From each counted step take one hit on the cut. Between two selected hits in time the route goes off the cut. Going directly along it would strictly save distance if that segment were dry. Thus the hits are distinct and any two have wet ground between them on the cut.

### 3 Reorder the visits

Sort the selected hits by position along the cut. In each gap take a point below $t$, then a point at $t$ between the lower endpoint of the gap and that wet point. The latter choices are distinct, even when a visit itself lies exactly at $t$. A block of $k$ gaps therefore provides $k$ distinct zeros of $f-t$ on the cut.

**Lean 4** The finite partition and shortcut argument is inherited from `Water.Detour`. `Blocks` and `Scan` use it without requiring any cut to have finitely many intersections with the full path.

<a name="p8"></a>

## 8. From repeated crossings to area

### 4 Apply Rolle’s theorem repeatedly

For a positive integer $k$, choose $M>0$ bounding the absolute pure $k$th derivatives of $f$ in both coordinate directions on $D$. If the block has width $w$, each derivative of order $j<k$ of the restriction of $f-t$ has a zero in that block. This follows by repeated Rolle. Starting with order $k-1$, bound a function by its derivative bound times the distance to one zero. Iterating gives, everywhere in the block,

$$
|f-t|\le M w^k .
$$

### 5 Account for every full block

Write $b_n=M(4\cdot2^{-n})^k$ and define the nonnegative weight

$$
P_k(t,z)=\sum_{n\ge0}2^n\mathbf{1}_{\{|z-t|\le b_n\}} .
$$

Some $n\ge0$ has $4\cdot2^{-n-1}<w\le4\cdot2^{-n}$. The integral of $P_k(t,f)$ along this block is at least $2^nw>1$. Use consecutive blocks of $k$ gaps, sharing endpoints only. After the last full block there are fewer than $k$ further gaps. Counting the first visit as well, the number of selected hits is at most

$$
k\left(1+\int_{-2}^{2}P_k(t,f(b,y))\,\mathrm{d} y\right).
$$

### 6 Add the two directions

Integrate this inequality over the four kilometres of vertical cuts. Use the horizontal cuts for the other coordinate. Each double integral is $\int P_k(t,z)\,\mathrm{d}\mu_f(z)$ by the definition of the height measure. Now take the supremum over finite partitions, refining two partitions together if necessary. The length of the shortest trip at $t$ is at most

$$
k\left(8+2\int P_k(t,z)\,\mathrm{d}\mu_f(z)\right). \tag{1}
$$

The right side is allowed to be infinite. We next average over $t$.

**Lean 4** `Rolle`, `Blocks` and `Scan`. The bound uses one derivative order at a time, with no assumed rate of growth for the derivative bounds as $k$ increases.

<a name="p9"></a>

## 9. Average over the possible floors

Write $A(r)=\mu_f([s-r,s+r])$. At every floor $s-\delta<t<s$ the shortest trip costs at least $L_f(\delta)$. So the *same* number $L_f(\delta)$ is bounded above by (1) for every such $t$. No measurable choice of minimising path is needed.

### 7 Estimate one term

Fix $n$ and write $b=b_n$. For height $z$ the set of floors with $|z-t|\le b$ occupies at most $\min(\delta,2b)$ of our interval. It occupies none if $|z-s|>\delta+b$. By Tonelli’s theorem, the $n$th term of the integrated weight contributes at most

$$
2^n\min(\delta,2b)\,A(\delta+b).
$$

### 8 Sum the series

Suppose $A(r)\le C r^\alpha$ for all $r>\delta$, where $0<\alpha\le1$, and choose $k$ so that $k\alpha\ge2$. Because $(1+\delta/b)^\alpha\le1+\delta/b$, we have

$$
\min(\delta,2b)(\delta+b)^\alpha
 \le b^\alpha\big(\delta+2b\cdot\delta/b\big)=3\delta b^\alpha .
$$

Also $2^n b_n^\alpha=(M4^k)^\alpha 2^{(1-k\alpha)n}$. Its sum is at most $2(M4^k)^\alpha$. Divide the integrated version of (1) by $\delta$ to obtain

$$
\boxed{\quad L_f(\delta)\le k\big[8+12C(M4^k)^\alpha\big].\quad} \tag{2}
$$

### 9 Use only the size of the square

For any $p>0$ take $\alpha=\min(1,p/2)$. We can always use $C=16/\delta^\alpha$ since $A\le16$. Fix $k$ and $M$ for this $\alpha$. Multiplying (2) by $\delta^p$ and letting $\delta$ decrease to zero proves

$$
\lim_{\delta\downarrow0}\delta^p L_f(\delta)=0
                          \qquad (p>0). \tag{3}
$$

**Lean 4** `rate`, using `Window`, `Average` and `Distance`. The dependence of the constants on the chosen hill is essential.

<a name="p10"></a>

## 10. When can you finish at the pass?

Failure to finish in finite length requires an extraordinary concentration of land at nearly the pass height.

### A two-sided test

Assume that, for some $\alpha>0$ and finite $C$, the area at heights between $s-r$ and $s+r$, including the endpoints, satisfies

$$
A(r)\le C r^\alpha
$$

for all sufficiently small $r>0$. Reduce $\alpha$ to at most one, first restricting to $r<1$. Increase $C$ to cover the remaining radii by the total area bound. Now (2) gives a single distance budget valid at every positive clearance. Closedness on [p. 6](#p6) gives a finite trip at $s$.

In the opposite direction, if no finite trip works at $s$, for *each* exponent $\alpha>0$, each $C>0$ and each proposed cutoff $r_0>0$ there must be some $0<r<r_0$ with $A(r)>C r^\alpha$. This is a statement about arbitrarily small bands. It does not require that every sufficiently small band satisfy the reverse inequality.

### Compare two sorts of flatness

An ordinary planar saddle looks locally like $s+x^2-y^2$. In a fixed neighbourhood its band area has order $r\log(1/r)$. Indeed the change of variables $(u,v)=(x+y,x-y)$ reduces the count to integrating a constant times $\min(1,r/|u|)$ across a box. This local contribution is bounded by a constant times $\sqrt r$, despite its infinite limiting area per metre.

The older mountain-pass theorem detects a pass from the divergence of area per metre. Here we need much more for a finite crossing to fail. The condition concerns the *whole* law. A second part of the hill, or an exact plateau, can add area without obstructing the route.

### Does the wet side tell the same story?

Excluding land at and above $s$ changes the answer. The distinction is made precise on [p. 69](#p69).

**Lean 4** `two_sides` and `heavy`. The saddle calculation explains scale and is independent of the formal proof.

<a name="p11"></a>

## 11. Build a hill that folds back on itself

We shall use one surface twice. First let its high ridge turn endlessly. Then set the number of turns in successive strips ourselves.

Start with the smooth functions

$$
E(v)=\begin{cases}\exp(-1/v)&v>0,\\0&v\le0,\end{cases}
 \qquad S(v)=\frac{E(v)}{E(v)+E(1-v)}.
$$

The step $S$ goes from zero to one on $[0,1]$, with positive derivative inside and all positive-order derivatives zero at the ends. Put

$$
\begin{aligned}
 T(x)&=S\big(25(4-x^2)/36\big), & W(x)&=S(1-256x^2),\\
 \ell(y)&=-S(-2y),& R(y)&=F(y)+B(y),
\end{aligned}
$$

$$
\begin{aligned}
 F(y)&=400+400S(-y)-800S(-y-1)-400S(y/2),\\
 B(y)&=400S(y/2)+300S(4y)+100S(y)-800S(y-1).
\end{aligned}
$$

On positive rows move the centre $c(y)$ of a narrow ridge. Use

$$
c(y)=S(2y-1)+\tfrac18[1-S(128y-1)]\,v(y),\qquad |v(y)|\le1 .
$$

The value on nonpositive rows is immaterial since $B=0$ there. Our starting surface is

$$
g_v(x,y)=T(x)\left[F(y)\left(1-\frac{S(-y)}{80}(x-\ell(y))^2\right)
                 + B(y)W(x-c(y))\right]. \tag{4}
$$

The taper $T$ is one for $|x|\le1.6$. The bump $W$ vanishes for $|x|\ge1/16$.

### Why there are exactly two summits

The row maximum $R$ takes values $0,800,400,800,0$ at $y=-2,-1,0,1,2$. In the intervening intervals it goes strictly up, down, up, down. On negative rows move towards $\ell(y)$ to improve height. On positive rows move towards $c(y)$ inside the bump. Outside it, decreasing $y$ slightly raises the background. On each crest follow increasing $R$.

At $y=0$ a move to small negative $y$ improves every interior point, since $(1+w)(1-9w/80)>1$ for $w=S(-y)\in(0,1]$. The rim is zero and the interior positive. This proves the maximum assertion for continuous centres on positive rows.

**Lean 4** Formula (4) uses the earlier `Water.Last.raw` row profile. `Ridge` checks the maxima and positivity for the varying centre. Smoothness of our chosen surfaces follows next.

<a name="p12"></a>

## 12. An infinite number of bends

### A fixed template

Set $v(y)=\sin(1/y)$ for $y>0$. This gives the hill used for the catalogue theorem. The centre has no limit as $y\downarrow0$, but the height does. Every derivative of the oscillatory term is bounded near zero by an inverse power of $y$ times $\exp(-1/(4y))$, with constants depending on the derivative and a bounded range of $x$. This follows by the product and chain rules from $B$ in (4). Each derivative extends by zero, including after one more division by $y$.

### A design with a choice in each strip

Write $1/(4y)=n+\theta$ with $n$ a nonnegative integer and $0\le\theta<1$. Choose nonnegative integers $N_n$ and set

$$
\psi(\theta)=(\theta-\tfrac14)S(16\theta-3)S(13-16\theta),
 \qquad v(y)=\sin(4\pi N_n\psi(\theta)). \tag{5}
$$

Here $\psi$ is zero in neighbourhoods of both ends and equals $\theta-1/4$ on $[1/4,3/4]$. Each strip therefore joins the next smoothly, even if the frequencies are very different.

Require that $N_n$ be *subexponential*. For each $c>0$ we have $N_n\le e^{cn}$ eventually. Equivalently, for each integer $j\ge1$,

$$
|4\pi N_n|^j\le e^{n/2}
                \quad\text{for all sufficiently large }n .
$$

For the forward implication take $c<1/(2j)$ and absorb the fixed factor. Conversely take $j$ so large that $1/(2j)<c$.

### Why the infinitely many joins are harmless

Inside one strip each fixed-order derivative of the moving term is bounded by a constant times

$$
e^{-1/(4y)}(1+y^{-m})(1+|4\pi N_n|^j)
$$

for suitable integers $m,j$. Each differentiation of $\theta$ costs powers of $1/y$. All derivatives of the fixed cutoffs are bounded. The display tends to zero faster than any power of $y$ because $1/(4y)\ge n$. Extending derivatives at zero as for the template proves smoothness of (4).

**Lean 4** `Pulse`, `Damp`, `Glue` and `Build`. The proof factors out the flat exponential and differentiates inside each strip.

<a name="p13"></a>

## 13. Which level is the pass?

At 400 m the two summits always belong to one connected set. On the winding examples there is no continuous route through it.

### The bar

Every walk crosses $y=0$, where the height is $400T(x)\le400$. The left crest $(\ell(y),y)$ for $-1\le y\le0$ joins $P$ to a horizontal bar $[-1,1]\times\{0\}$ at height 400. The right crest $(c(y),y)$ for $0<y\le1$ joins $Q$ to arbitrarily near that bar. Its closure is compact, connected, meets the bar and stays at or above 400 by continuity. The union gives the asserted connected set.

Every floor strictly below 400 works. Follow the left crest, then take $x=0$ up to a sufficiently small positive row and traverse that row to its centre. All the way across, the background is at least the chosen floor because $F(y)\to400$ and $T=1$ here. Finish up the right crest. Hence the pass is exactly 400.

### The last visit

Suppose a continuous walk stayed at or above 400. Look at the last time it touches $y=0$. Immediately afterwards it must pass through every sufficiently small positive row, and the *first* visits to these rows after that time tend back to it. Otherwise a positive row already reached sooner would be skipped, contrary to continuity.

Since $F(y)<400$ for $y>0$, the walker must satisfy

$$
|x-c(y)|<\tfrac1{16}.
$$

For the template the centre takes values $1/8$ and $-1/8$ on rows arbitrarily near zero. The same is true for (5) if infinitely many $N_n$ are nonzero, as we check on [p. 15](#p15). The two permitted intervals are separated by $1/8$ km, contradicting continuity at the last visit.

### The quiet comparison

For $v=0$ the two crests join at $(0,0)$. Each coordinate increases weakly along the walk, so the map length is exactly 4 km. This is the reference hill before the common change of coordinates.

**Lean 4** `RidgePass`, `Marks` and `Survey`, extending `Water.Last`. In the obstructed cases total descent budgets strictly greater than 400 m are feasible, and 400 m is unattainable.

<a name="p14"></a>

## 14. Keep the survey fixed

Could a sufficiently careful survey detect all those bends? Here is one precise list of observations that can miss every one.

### Every height and every column

In (4) all changes come from translating a bump on a constant background. A change requires $0<y<1/64$, $|x|\le3/16$. The bump is fully contained in the interval where $T=1$. Its translation preserves the distribution of heights across that row. Swap the two coordinates, making the rows north–south columns. By integration, the total area in every set of heights also agrees.

### A common screen for the cameras

Identify the exchanged plane with the complex plane. In kilometres let $p=.345$, $q=.350$ and evaluate every exchanged terrain at

$$
z\exp\left(4\pi i\,S\left(\frac{|z|^2-p^2}{q^2-p^2}\right)\right). \tag{6}
$$

This smooth bijection has inverse given by the opposite rotation. It is the identity inside $p$ and outside $q$. All differences lie inside radius $.25$ at heights at most 600. Changes on the annulus are identical for all hills, so the column comparisons survive. Both summits are fixed.

Before the twist the positive real radius from $p$ to $q$ lies on a common crest of height at least 700. A straight segment from outside the square to any disputed point must pass through the annulus. Its argument changes by at most half a turn there, while (6) adds two full turns. The segment therefore reaches this common high ground. That happens within $.60$ km of the disputed point on a segment longer than $1.75$ km.

### Two kinds of agreement

A solid consists of the vertical intervals from zero to the terrain. For an exterior eye between 0 and 800 m the line to a disputed hit is still at most 700 m high at the screen and is blocked earlier. First hits agree. The same holds from a higher eye if its ray drops at most 1 m per horizontal km, or its height in metres is no greater than its distance from the square in km. In the latter case the slope down to a disputed hit satisfies the same limit. For silhouettes alone, start at a disputed hit and go along the ray in whichever direction does not increase height, towards the eye or on to the far side. The ray meets common ground at the screen or the common base sooner. Thus every exterior ray hits both solids or neither.

**Lean 4** `Survey` uses the earlier screen proof. “Same record” includes the height law, column laws, all exterior silhouettes and the first-hit tests in `Spiral.SameImages`. It does not include arbitrary overhead depth maps.

<a name="p15"></a>

## 15. Each bend costs at least 125 metres

Let $f_N$ denote (4)–(5) after the exchange and twist. Take a strip $n\ge32$ with $m=N_n\ge1$. The amplitude factor in square brackets in $c(y)$ is one. Mark the following $m+1$ rows in it,

$$
\theta_i=\tfrac14+\frac{i+\tfrac{1}{2}}{4m},\qquad
     y_i=\frac{1}{4(n+\theta_i)},\quad i=0,\ldots,m .
$$

They lie in the linear part of $\psi$. Thus $4\pi m\psi(\theta_i)=\pi(i+\tfrac{1}{2})$ and the centres alternate between $1/8$ and $-1/8$ km.

![A narrowing corridor swings either side of the centre. Marked cross sections force a walker to change direction.](figures/gates.png)

Green shows the maximum possible width of the dry corridor when the background is wet. Only the marked cuts are needed. Actual openings may be narrower. The scale along the walk is greatly enlarged.

If the background at such a row is under water, every crossing of it must satisfy $|x-c(y_i)|<1/16$. Consecutive permitted intervals are separated by at least $1/8$ km. A path can revisit a row, but the intermediate value theorem selects visits in the required order. To see this after the twist, map the path back to its original coordinates. All dry points at the marked cuts lie in the untouched core, so the original transverse displacement still costs at least that much on the final map.

### The water marks

Write $y_n^*=1/(4n)$ and $d_n=400S(1/(8n))$. This is how far below 400 m the background lies at $y_n^*$. At clearance $d_n$ all marked cuts in strips $32,\ldots,n-1$ are compulsory, since each has $y>y_n^*$. Within each strip traverse the marks in reverse index order on the way from $P$ to $Q$. The time intervals used by successive strips can be chosen disjoint except for endpoints. Hence

$$
L_{f_N}(d_n)\ \ge\ \tfrac18\sum_{j=32}^{n-1}N_j. \tag{7}
$$

**Lean 4** `Gates`, `Marks`, `Range`. This is a bound on every feasible walk, regardless of doubling back.

<a name="p16"></a>

## 16. An explicit way through

To see how close our lower estimate is, we need to produce one walk with a controlled length.

### Go straight while you can

Follow the first crest to the origin. In the original coordinates stay at $x=0$ up to $y_n^*$. This is dry at clearance $d_n$ because $F(y)\ge400-d_n$ throughout. At the join, $\psi(0)=0$ and the crest runs through $x=0$. Follow the crest from there to $Q$.

### Pay for the bends

Between $y_n^*$ and $1/64$ the twist is inactive on this route. On each whole strip $\psi$ has variation at most 3. Indeed, $\theta-1/4$ varies by one, both cutoffs are monotone with variation at most one, and the three factors have absolute value at most one. Since sine is 1-Lipschitz the transverse distance from that oscillation is at most

$$
\frac18\cdot4\pi N_j\cdot3\ \le\ 6 N_j .
$$

The monotone fade $1-S(128y-1)$ adds at most $1/8$ over all these strips together. Total longitudinal travel in the core is $1/64$ km.

### Allow for the common twist

Each outer arc has coordinate length at most 2 before twisting. The radius is monotone on each arc, so the rotation angle has total variation at most $4\pi$. For two successive original positions $p,q$ of coordinate norm at most 2, inverse rotation costs at most

$$
2\|p-q\|_1 + 8|\phi(p)-\phi(q)|.
$$

Apply the triangle inequality, first moving at fixed angle, then rotating the second point. Sine and cosine each change by at most the angle difference. This gives at most $4+32\pi <132$ per outer arc. Combining the three parts and rounding upwards gives

$$
L_{f_N}(d_n)\le 265+6\sum_{j=16}^{n-1} N_j . \tag{8}
$$

**Lean 4** `Place`, `Ends`, `Tick`, `Strip`, `Upper`. The constants are intentionally generous. Lengths are in km and the $d_n$ are in metres.

<a name="p17"></a>

## 17. One survey at every marked height

Fix the observations of the quiet hill once and for all. Which lists of walking distances can other hills with that record imitate?

Let $F_n$ be a nondecreasing sequence of nonnegative integers. The following are equivalent.

1. For every $c>0$, $F_n\le e^{cn}$ for all sufficiently large $n$.
2. There is one admissible $g$ with the reference record of [p. 14](#p14), pass 400 m and

    $$
    F_n/8\le L_g(d_n)\le265+6F_n \qquad(n\ge33). \tag{9}
    $$

### Design the list

Set $A_n=0$ up to and including 32, $A_n=F_n$ thereafter, and $N_n=A_{n+1}-A_n$. The counts are subexponential by applying the assumption at half the proposed exponent. The sums in (7) and (8) both telescope to $F_n$. If $F_n\to\infty$, infinitely many strips have bends, so the resulting hill has no continuous walk at 400 m.

### Why faster lists are impossible

The explicit step gives $d_n\to0$ and $d_n\ge e^{-8n}$, since the denominator in $S$ is at most 2. Hence (3) implies $e^{-8pn}L_g(d_n)\to0$ for every $p>0$. Take $p=c/16$ and use the lower bound in (9).

### Now start with any hill

For any admissible $f$, with its own pass, put $F_n=\lceil L_f(d_{\max(33,n)})\rceil$. This is nondecreasing and satisfies the same growth condition. Since $L_f\ge4$, (9) yields a matching $g$ with

$$
\tfrac18 L_f(d_n)\le L_g(d_n)\le 74 L_f(d_n),\qquad n\ge33 .
$$

For the upper bound use $265+6(L_f+1)\le74L_f$. By [p. 6](#p6), an exact finite budget transfers in either direction, with factors 74 and 8 respectively.

**Lean 4** `all_targets` and `any_hill`. The reference survey is chosen before $f$. The imitating hill $g$ may depend on $f$. The sampled statement alone makes no promise between the marks.

<a name="p18"></a>

## 18. Which hill would you rather cross?

At the first mark Hill A is more than 461 times as long a walk as Hill B. At the second mark the choice reverses. It keeps reversing.

![Two sets of distance bounds alternate in the lead as the clearance shrinks. The distance axis is logarithmic.](figures/pairs.png)

Each small bar joins the proved bounds. Successive ticks on the vertical scale multiply the distance by $10^{36}$. The two bars at each mark have a small horizontal offset for legibility.

For the $k$th displayed mark take $n=32+k^4$, $k=1,2,\ldots$. At any index $n\ge33$ choose the largest $j$ with $32+j^4\le n$ having odd parity for A and even parity for B. Use $j=0$ if there is none. Set $F_n=10^{6j^2}$ for each hill. These sequences are nondecreasing and subexponential since $j^2\le\sqrt n$.

At the displayed mark the leading hill uses $j=k$ and its rival $j=k-1$. Divide the lower bound in (9) for one by the upper bound for the other. As $265+6F\le271F$ for $F\ge1$, we get

$$
\frac{L_{\mathrm{longer}}(d_n)}{L_{\mathrm{shorter}}(d_n)}
                \ \ge\ \frac{10^{6(2k-1)}}{2168}.
$$

The lead changes sides while *both* distances increase weakly. The record, summits, pass and failure of an exact continuous crossing agree throughout.

**Lean 4 and the notebook** `two_hills` and `alternate`. Try “Two hills”. Even the first clearance is only about $2.42\times10^{-112}$ m. These are mathematical tests of a bound, far outside the resolution of terrain data.

<a name="p19"></a>

## 19. No common subpower bound

Every hill obeys (3). No single function obeying (3) can be an upper bound for them all, even up to a constant depending on the hill.

Let $R$ be any real function of positive clearance satisfying $\delta^p R(\delta)\to0$ for all $p>0$. It need be neither monotone nor measurable. Consider the intervals and demands

$$
I_n=[e^{-16(n+1)},e^{-16n}],\qquad D_n=\sup_{\delta\in I_n}|R(\delta)|.
$$

For large $n$ the supremum is finite. For every $p>0$ we eventually have $|R(\delta)|\le\delta^{-p}$ on $I_n$, so $D_n\le e^{16p(n+1)}$. Choose

$$
N_n=\lfloor n(1+D_n)\rfloor+1 .
$$

Take any positive values for finitely many undefined early terms. The counts are subexponential. For a proposed $c>0$, use $16p<c/2$ and absorb the polynomial factor for large $n$.

### Why it works throughout each interval

In strip $n\ge32$ the marked rows satisfy $y>1/(4(n+1))$. Their background deficit exceeds $400 S(1/(8(n+1)))$, which is at least $200e^{-8(n+1)}$. This exceeds $e^{-16n}$. Consequently the entire group of $N_n$ bends is compulsory at *every* clearance in $I_n$.

Taking just that one strip gives

$$
\frac{L_{f_N}(\delta)}{1+|R(\delta)|}
          \ \ge\ \frac{N_n}{8(1+D_n)}>\frac{n}{8}
                     \qquad(\delta\in I_n).
$$

These intervals cover a whole punctured neighbourhood of zero. The ratio tends to infinity. Increasing any of the counts while retaining subexponential growth preserves this lower estimate.

**Lean 4** `Schedule`, `Ceiling` and `Extend`. In particular a bound growing like any fixed power of $\log(1/\delta)$ can be exceeded, within the same reference record.

<a name="p20"></a>

## 20. Make both hills outrun the forecast

Fix the function $R$ of [p. 19](#p19), a tolerance $\varepsilon>0$ and any finite set $X$ of north–south columns. We can choose a single pair $f,g$ with the same reference record and pass 400 such that

$$
\frac{L_f(\delta)}{1+|R(\delta)|},\
 \frac{L_g(\delta)}{1+|R(\delta)|}\longrightarrow\infty,\qquad
 \limsup_{\delta\downarrow0}\frac{L_f}{L_g}
 =\limsup_{\delta\downarrow0}\frac{L_g}{L_f}=\infty .
$$

The two heights differ everywhere by less than $\varepsilon$, and coincide pointwise on $X$. All dry sets outside the open $\varepsilon$-band around 400 agree, hence the distances agree for $\delta\ge\varepsilon$.

### 1 What changing a late strip can affect

If two designs agree up to a sufficiently late index, any change is confined to $0<x<\rho$ after exchange and both heights there at any disputed point lie within $\rho/2$ of 400. This holds for any given $\rho>0$, uniformly in the later counts, by (4) since $y\to0$ before exchange, $F\to400$, $B\to0$ and $T=1$ at a discrepancy. The twist is inactive there. Choose $\rho\le\varepsilon$ smaller than every positive member of $X$. This fixes the requested observations.

### 2 Choose comparisons which cannot be undone

Begin both lists with the design for $R$. At stage $i\ge1$ increase the late counts of the first by taking their maximum with the design on [p. 19](#p19) for the current second hill’s $L$. This is allowed by (3). Choose $\delta<1/i$ where the first costs more than $i$ times the second. Keep enough initial entries of both lists fixed forever to preserve the dry sets at that $\delta$. Then use the same procedure to give the second hill its turn.

### 3 Check smoothness of the final pair

Increase the fixed initial lengths strictly. Make each stage’s changes late enough that every changed frequency satisfies the exponential bound of [p. 12](#p12) for $j\le i$. Each entry eventually stops changing. For a fixed $j$, earlier stages give subexponential lists and every later change obeys that bound. The limiting lists work and the selected inequalities persist.

**Lean 4** `reversals`. The factor and the clearance of a comparison can vary. The two hills do not vary. No exact continuous walk exists on either one.

<a name="p21"></a>

## 21. How many readings can go wrong?

The marked heights on [p. 17](#p17) get closer and closer to the pass. A walk can change a great deal between two of them. How often can this catch us out?

Given any hill $f$, take the single comparison hill $g$ of [p. 17](#p17). Choose any fixed $b>1$. Count the whole band $[d_{n+1},d_n]$ as missed if, at *even one* clearance $\delta$ in it,

$$
L_f(\delta)>8b L_g(\delta)
          \quad\text{or}\quad L_g(\delta)>74b L_f(\delta).
$$

Among the first $N$ bands starting at $n=33$, the fraction missed tends to zero. The hill $g$ works for every such $b$. The exceptional bands may depend on $b$ and $f$.

### A miss must be paid for

Put $p_n=L_f(d_n)$. In any band both distances lie between their respective endpoint costs. In particular

$$
p_n\le L_f(\delta)\le p_{n+1},\qquad
     p_n/8\le L_g(\delta)\le74 p_{n+1}.
$$

Either kind of miss forces $p_{n+1}>b p_n$. Every other band still has $p_{n+1}\ge p_n$. If we missed $M_N$ bands, multiplication gives

$$
M_N\log b\le \log p_{33+N}-\log p_{33}.
$$

By (3) and $d_n\ge e^{-8n}$, $\log p_n=o(n)$. Divide by $N\log b$ to conclude.

### What do we mean by most?

Each step on the numbered scale counts once, even though the bands get very narrow in metres. These are approximately equal steps on a logarithmic clearance scale, since $\log d_n=-8n+O(1)$. The conclusion measures a fraction of bands. It gives no bound on the worst miss.

**Lean 4** `whole_bands` and `Bands.count`. On [p. 36](#p36) we ask whether the exceptions can be chosen before we know the hill.

<a name="p22"></a>

## 22. The same eight places

Allow a severe detour only in bands numbered $1,4,9,16,\ldots$ Which of these two requests can a pair of smooth hills meet forever?

This time check at *every other* mark. Band 1 runs from mark 33 to 35 and contains mark 34. At the end checks allow a factor of 64 either way. At each coloured band choose which walk must be longer at the inside mark. Each extra doubling multiplies 64 by two.

![Eight selected positions allow the lead to change. Two demands at those positions have different long-run averages.](figures/squares.png)

Left, choose either leader at each coloured position. Right, the mean requested extra doublings per band, counting all bands through $N=m^2$. Green repeats eight each time. Orange requests $1,2,3,\ldots$ Successive labelled counts quadruple.

### Repeat eight each time

In the first 64 bands this asks for $8\times8=64$ extra doublings. At each coloured reading the longer walk must be at least $64\times2^8=16{,}384$ times the other. It works. Through band $N$ there are $m=\lfloor\sqrt N\rfloor$ requests, with average $8m/N\to0$.

### Ask for one, then two, then three

This asks for just $1+\cdots+8=36$ extra doublings in the same 64 bands. Yet it cannot continue forever. The mean $m(m+1)/(2N)$ tends to $1/2$. The next page proves that this distinction settles the question.

**Lean 4** `same_positions` and `prescribed`. Try “Rare detours” in the notebook. The colours and the order of the demands may be changed before choosing the two hills.

<a name="p23"></a>

## 23. Which detours can we prescribe?

Number the bands from $j=1$. Put $a_j=33+2(j-1)$. The checks are at $d_{a_j}$ and $d_{a_j+2}$. The inside reading is $d_{a_j+1}$, with no claim that it is halfway in metres. Write $X\sim_D Y$ if $X\le DY$ and $Y\le DX$.

Choose any sequence of nonnegative integers $e_j$ and designate a longer walk in each band for which $e_j>0$. Put

$$
c_j=\begin{cases}0&e_j=0,\\e_j+12&e_j>0.\end{cases}
$$

**There are two fixed hills with the reference record satisfying all the following requirements if and only if**

$$
\boxed{\displaystyle\quad
                 \frac1N\sum_{j=1}^N e_j\longrightarrow 0 .\quad} \tag{A}
$$

### The requirements

Both have pass 400, a connected dry link there and no continuous crossing there. For every $j$,

1. At the check $d_{a_j}$, the two shortest distances agree within a factor 64.
2. If $e_j>0$, at $d_{a_j+1}$ the designated walk costs at least $64\cdot2^{e_j}$ times the other.
3. At every clearance from $d_{a_j+2}$ to $d_{a_j}$ the two costs agree within a factor $64\cdot2^{c_j}$. In particular an unrequested band stays within 64 throughout.

The constants allow room for the construction. A request specifies a lower bound at the interior mark, with a separate upper bound on the surrounding band. The chosen leader may change elsewhere.

### A consequence about positions alone

Put $e_j=1$ on any selected set of bands and zero elsewhere. Exactly those bands can have a discrepancy of at least 128 in the prescribed direction, with the other bands bounded by 64, precisely when the selected fraction tends to zero. Allowing different strengths requires the full sum in (A).

**Lean 4** `Pattern.prescribed`. The statement file uses $i=j-1$. For necessity only the end checks and the inside demands are needed, even on hills with unrelated records.

<a name="p24"></a>

## 24. Count the extra doublings

### Why the average must go to zero

Write $X_j,Y_j$ for the two costs at the start of band $j$. Suppose the first walk must be longer at the inside mark. Since neither distance can decrease as the water rises,

$$
X_{j+1}\ge64\cdot2^{e_j} Y_j\ge2^{e_j}X_j,\qquad Y_{j+1}\ge Y_j .
$$

The second inequality for $X$ uses the check at the start. If the second walk must be longer, exchange the roles. With no request both costs are still nondecreasing. In every case

$$
\sum_{j=1}^{N} e_j\le
       \log_2\frac{X_{N+1}Y_{N+1}}{X_1 Y_1}=o(N),
$$

by the same smooth growth bound used on [p. 21](#p21). This proves necessity.

### How to pay for an arbitrary list satisfying (A)

Give the two hills identical integer targets at each check,

$$
T_j=(512+j-1)2^{c_1+\cdots+c_{j-1}} .
$$

At the inside mark of a requested band, give the designated hill $T_{j+1}$ already. The other keeps $T_j$. In a band without a request both keep $T_j$ until the next check. Extend both lists constantly before mark 33.

Each list is nondecreasing. Since $c_j\le13e_j$, its logarithm is $o(j)$ by (A). The index of a mark grows linearly in $j$. Therefore both lists meet the subexponential condition of [p. 17](#p17). They both tend to infinity even if the list of requests ends, thanks to the initial linear factor.

Apply (9) to each list, with the same reference record. Both give connected dry links with no continuous crossing at 400. Whenever the target is $T$, the resulting distance lies between $T/8$ and $265+6T\le7T$, since $T\ge512$.

**Lean 4** `Quotas`, `Between` and `Tally`. The estimate uses the product of the two distances, so that a change of leader cannot cancel the cost of a previous increase.

<a name="p25"></a>

## 25. Make one hill turn first

There is a simple freedom in the construction. Move one increase in walking distance forward by a single mark. The other hill catches up at the next check.

![Four bands of clearances with checks at their ends and separated cost ranges inside the first and fourth.](figures/midpoints.png)

The first four bands when $e_1=e_4=1$ and $e_2=e_3=0$. Shaded columns are checks. Bars show guaranteed cost intervals, with a small horizontal offset. Read 6 on the scale as $2^6=64$ km. Hill A turns first at 34. Hill B turns first at 40.

### Check the three requirements

At a check the common target gives a ratio at most $7\times8=56<64$. At a requested inside mark the ratio in the designated direction is at least

$$
\frac{T_{j+1}/8}{7T_j}
           \ge\frac{2^{e_j+12}}{56} > 64\cdot 2^{e_j}.
$$

Throughout any band the shorter distance is at least $T_j/8$ and the longer at most $7T_{j+1}$. Thus the ratio in either direction is at most

$$
56\,\frac{T_{j+1}}{T_j}
          =56\left(1+\frac1{512+j-1}\right)2^{c_j}
          \le64\cdot 2^{c_j}.
$$

This proves sufficiency, including the uniform control in all the uncoloured bands. The two constructions use a fixed pair throughout the infinite list.

**Lean 4** `Pattern.produce` and `Pattern.necessary`. Each mark represents a positive clearance. Both hills continue to change at scales well beyond any physical terrain model.

<a name="p26"></a>

## 26. When a shortcut closes

You can still get to the next control. The little traverse that saved you two kilometres has just gone under water. Could an area survey have warned you?

Say a shortcut *closes* at $0<t<800$ if for some $d$ and $u>0$,

$$
C_f(t,d)\quad\text{and}\quad \neg C_f(w,d+u)\ \text{ for every } w>t .
$$

This includes a jump below the pass. It also includes the end of all routes at a pass admitting a finite trip. For a finite height law $\mu$ put

$$
\mathcal E_\mu=\left\{t:\ \frac{\mu((t-r,t+r))}{2r}
                         \longrightarrow\infty\ \text{ as }r\downarrow0\right\}.
$$

**Every closure on every hill of law $\mu$ lies in $\mathcal E_\mu$.** This one set has Lebesgue measure zero by differentiation of finite measures on the line. It can carry area mass. Membership alone does not tell us which shortcuts actually close.

![Small patches distributed around a critical point and an alternative route around a slow patch.](figures/warning.png)

Left, a level line supplies a point on every small perimeter around a critical point. We count tiny patches around those points. Right, if a perimeter misses the level, we may be able to skirt the centre cheaply.

### A connection with the earlier pass paper

There, a bound $M\omega(r)$ on changes of gradient gave an area per unit height at an interior pass at least of order $\int_{r_\varepsilon}^{R} \,\mathrm{d} r/\omega(r)$, where $\int_0^{r_\varepsilon}\omega=\varepsilon$. With $\omega(r)=r$ this is logarithmic. Can we detect losing a *short* route even when a long one survives? Here we work with smooth hills and square perimeters.

**Lean 4** `warning` in `Claim.lean`. For the earlier circle argument, the hypotheses on $\omega$ and the sharp order in the divergent case, see *Planar mountain passes at fixed height distribution*, §§3–4.

<a name="p27"></a>

## 27. Count the patches or go around

Measure radius in the maximum norm, so a ball of radius $r$ is an open square of side $2r$. Keep the original length ruler for walking. Choose $K\ge1$ bounding the Lipschitz constant of the derivative $Df$ in the corresponding operator norm on $D$. Let $Z$ consist of the points of height $t$ with $Df=0$. All lie in the interior.

### 1 When there must be a lot of area

Suppose $Z$ is infinite, or some $p\in Z$ has a point of height $t$ on every sufficiently small perimeter about it. Fix $N$ and take $\varepsilon>0$ small. Write

$$
u=\sqrt{\varepsilon/K},\qquad a_i=\sqrt{i+1},\qquad r_i=\frac{u}{8a_i}
                    \qquad (0\le i<N).
$$

In the first case take $N$ fixed distinct points $q_i$ of $Z$. In the second take $q_i$ of height $t$ on the perimeter of radius $a_i u$ around $p$. In either case the squares of radii $r_i$ about $q_i$ lie inside $D$ and are disjoint for all sufficiently small $\varepsilon$. In the second case use

$$
a_{i+1}-a_i=\frac1{a_{i+1}+a_i}\ge\frac1{4a_i}.
$$

Each square lies within $2a_i u$ of a critical point. There $\|Df\|\le2K a_i u$, so the height differs from $t$ by at most $2K a_i u r_i=\varepsilon/4$. Adding their areas gives

$$
\frac{\mu_f((t-\varepsilon,t+\varepsilon))}{2\varepsilon}
       \ge\frac1{32K}\sum_{i=0}^{N-1}\frac1{i+1}.
$$

As $N$ was arbitrary the density tends to infinity, even if the required smallness of $\varepsilon$ depends on $N$.

### 2 Otherwise we can avoid every critical contact

Now $Z$ is finite. About each of its points take an arbitrarily small perimeter missing level $t$, away from both summits. If a dry trip hits the centre, replace everything between first entry and last exit by a perimeter arc. Its entry is dry, so the whole connected perimeter lies strictly above $t$. This adds at most $8r$ at radius $r$ and introduces no new contact. We avoid $Z$ at arbitrarily small total cost.

**Lean 4** `Squares`, `Packed`, `Free`, `Perimeter` and `Avoid`. The first case requires a bound for all sufficiently small bands once $N$ has been fixed.

<a name="p28"></a>

## 28. Raise the whole walk a little

Write $v(x)=(f_x(x),f_y(x))$. For small $w>0$ move the trip point by point by the map

$$
U_w(x)=x+w v(x).
$$

Both summits are fixed. The dry set is a compact subset of the interior since $t>0$. Thus the moved trip stays in $D$ for sufficiently small $w$. The map multiplies walking length by at most $1+2Kw$, since each component of $v$ changes by at most $K$ times the maximum-norm displacement.

### The gain in height

Along a segment from $x$ to $x+h$ the derivative differs from $Df(x)$ by at most $K\|h\|_\infty$. Substituting $h=w v(x)$ in the first-order estimate gives

$$
\begin{aligned}
 f(U_w(x))-f(x)
 &\ge w\big(f_x(x)^2+f_y(x)^2\big)-K w^2\|v(x)\|_\infty^2\\
 &\ge (1-Kw)w\|v(x)\|_\infty^2 .
\end{aligned} \tag{10}
$$

Take $Kw<1$. Every point formerly on level $t$ now lies strictly higher, since the repaired walk avoids $Z$. Every point already higher stays higher. The moved trip is compact, so its minimum is strictly greater than $t$.

If $t\notin\mathcal E_{\mu_f}$, first make the total cost of repairs less than $u/2$ and then choose $w$ small enough that the new cost is at most $d+u$. This rules out a closure and proves the warning on [p. 26](#p26).

### What is still missing?

A rapid continuous increase may have no jump anywhere. And the argument has so far picked a different rise in water level for each walk, depending on places visited along the way. To compare hills from a catalogue, we need a rise that works for *all* their walks at once.

**Lean 4** `Vector`, `Upward` and `Closure`. The arc repair spends a small absolute distance. The uphill map spends a small fraction of the cost.

<a name="p29"></a>

## 29. One rise for many different hills

Give me the area figures and a bound on the slopes and their variation. At an ordinary height I can raise the water by the same positive amount on every matching hill.

Say $K$ controls a hill if $K\ge1$, $\|Df\|\le K$, $Df$ is $K$-Lipschitz on $D$ and the ball of radius $1/K$ about every point of $D_f(200)$ lies in $D$. Every hill has some such $K$, by smoothness, compactness and the zero rim.

Fix a finite law $\mu$, a bound $K\ge1$, a fraction $\eta>0$ and $200<t<400$ outside $\mathcal E_\mu$. There is $t'>t$ such that on *every* hill controlled by $K$ with law $\mu$, for *every* budget $d$,

$$
C_f(t,d)\ \Longrightarrow\ C_f(t',(1+\eta)d). \tag{11}
$$

The rise can be tiny. The statement applies whenever the original walk exists.

### Choose the scale from the area data

Write $a_i=\sqrt{i+1}$ and $H_N=\sum_{i=0}^{N-1}1/(i+1)$. Choose $N$ and $0<u<1$ so that

$$
K(a_N u+u)<1,\qquad 8N a_N u\le\eta/2,\qquad
 \mu((t-2Ku^2,t+2Ku^2)) < u^2 H_N/16.
$$

Indeed for some finite $B$ the symmetric density is at most $B$ at arbitrarily small radii. Take $H_N>64KB$ and use one such radius $2Ku^2$ small enough for the first two constraints.

### How many almost flat patches can there be?

Call $p\in D$ troublesome if $t\le f(p)\le t+u^2$ and $\|v(p)\|_\infty\le u$. A mark $q_i$ is a point in the same height band within $a_i u$ of some troublesome $p_i$. Around $q_i$ use radius $r_i=u/(8a_i)$. The square lies in $D$ by the first constraint. Throughout it

$$
\|Df\|\le2u+2K a_i u\le4K a_i u .
$$

Consequently $|f-t|\le u^2+4K a_i u r_i <2Ku^2$. There cannot be $N$ such disjoint squares indexed by $0\le i<N$, since their areas would sum to $u^2 H_N/16$.

**Lean 4** `Uniform`, `Thin` and `Scarce`. We bound the size of patches in the plane from the area of a band on the height axis.

<a name="p30"></a>

## 30. Remove all the slow spots

There are two ways to use the count on [p. 29](#p29).

### One centre and many perimeters

About each troublesome point, at least one perimeter of radius $a_i u$ for $0\le i<N$ misses the *entire* band $[t,t+u^2]$. Otherwise mark one point in the band on each perimeter. Their small squares are disjoint by the spacing calculation on [p. 27](#p27).

### Many centres

There cannot be $N$ troublesome points mutually at distance at least $u$. Otherwise take them as their own marks. Their small squares have radii at most $u/8$ and again are disjoint.

### Repair the trip

If the walk contains a troublesome point, take one of its perimeters missing the band. Neither summit lies inside or on it, since the centre has height at most $401$ and the variation out to the perimeter is less than $1$ by $K a_N u<1$. The entry is dry, so the whole perimeter lies above $t+u^2$. Replace the portion from first entry to last exit as before.

No troublesome point is introduced. All remaining ones on the trip are at distance at least $u$ from that centre. After fewer than $N$ repairs the trip is clear, at a total extra cost of at most $\eta/2$ km.

### Move uphill

Choose $w>0$ with $Kw<1$, $K^2 w<1$ and

$$
(1+2Kw)(1+\eta/2)\le1+\eta .
$$

The displacement is at most $wK$, within the prescribed margin. By (10), each surviving point either starts above $t+u^2$ or gains at least $(1-Kw)wu^2$. Thus take

$$
t'=t+\min\{u^2,(1-Kw)wu^2\}.
$$

Since $d\ge4$, the final cost is at most $(1+2Kw)(d+\eta/2)\le(1+\eta)d$. Every choice was independent of the particular hill and walk.

**Lean 4** `Boundary`, `Clean` and `Lift`. Equation (11) is `uniform` in the statement file.

<a name="p31"></a>

## 31. Between the marks

A single survey was enough at the marked heights on [p. 17](#p17). Give the surveyor a whole library of height distributions, and ask for a comparison at *every* sufficiently small clearance. The answer changes.

Fix any countable list $\mu_0,\mu_1,\ldots$ of finite height measures. Each entry allows *every* hill of that law with pass 400. We may choose a different comparison hill from the library for each terrain we are asked to imitate. Once chosen, the comparison hill and the factor must stay fixed as the water rises.

### The result

Start with *any* hill $f$ of pass 400 with no finite trip at 400. For every tolerance $\varepsilon>0$ there is a smooth strictly increasing function $h:\mathbb{R}\to\mathbb{R}$, fixing $0,400,800$, with

$$
|h(t)-t|<\varepsilon,\qquad h(t)=t\ \text{if }|t-400|\ge\varepsilon .
$$

The new hill $F=h\circ f$ has the same pass and no finite trip there. It escapes the entire list. For each allowed comparator $g$ and every $C,a>0$ there exists $0<\delta<a$ such that

$$
L_F(\delta)>C L_g(\delta)
       \quad\text{or}\quad L_g(\delta)>C L_F(\delta). \tag{12}
$$

One direction suffices. This theorem makes no promise of repeated changes of leader against a given comparator.

### What has changed?

At corresponding heights $D_F(h(t))=D_f(t)$, so *all* routes and budgets match. Strict increase preserves the maxima and gives the same pass by continuity. In (12) we ask the hills about the same *numerical* heights. The relabelling is allowed to change the area figures. Include the original law in the list if desired.

The effect persists on a hill whose distance varies continuously below the pass. The little experiment on [p. 3](#p3) shows the mechanism at a single scale.

**Lean 4** `catalogue` and `continuous_case`. A list of laws is much more permissive than a list of individual terrains. The laws must be specified before the relabelling is chosen.

<a name="p32"></a>

## 32. Set two traps for each comparison

Put $r=\min\{1,\varepsilon/3\}$ and $c=400-r$. Make two strictly increasing lists $x_j$ and $y_j$ tending to 400, starting at $x_0=y_0=c$. We shall arrange $h(x_j)=y_j$. For pair $n\ge0$ use indices $j=2n+1$ and $j+1$.

### 1 On the original hill, find a large increase

Choose $x_j$ above the preceding entry and above $400-1/(n+1)$ but below 400. Let $d_n$ be the shortest cost there. Choose $x_{j+1}\in(x_j,400)$ at which even $(n+1)d_n$ is insufficient. Otherwise closed feasibility ([p. 6](#p6)) would give a finite trip at 400. Finish the entire $x$ list first.

### 2 On every competing hill, limit the increase

Visit the laws in order $0\,/\,0,1\,/\,0,1,2\,/\,\ldots$, one per pair. If pair $n$ visits $i$, choose $y_j$ above the preceding entry, as close as desired to 400 from below and outside $\mathcal E_{\mu_i}$. Such points exist in every open interval by the null-set result. Also require $y_j>400-1/(n+1)$.

Apply (11) at $y_j$ with $K=n+1$ and $\eta=1$. Put $y_{j+1}$ strictly between $y_j$ and the smaller of 400 and the resulting raised floor. For every eligible competitor with that law and control, the cost at the second height is at most twice that at the first.

![The two costs can be within a factor of three at the lower floor, but the upper bounds for one and lower bounds for the other separate at the higher floor.](figures/table-pair.png)

Distances in units of the first cost on the relabelled hill, with successive ticks doubling. For $n+1=32$, a comparator within a factor three at the lower floor can cost at most six units at the higher one. More than 32 units are needed there.

**Lean 4** `Pairs` and `Tables`. Lean enumerates pairs of natural numbers to revisit each entry arbitrarily late. Any schedule with that property works.

<a name="p33"></a>

## 33. Fit a smooth height scale

The pairs can be extremely close together. We must fit them all and keep every derivative under control at 400.

For each $j\ge0$ define a step on the original height interval,

$$
P_j(t)= S\left(\frac{t-x_j}{x_{j+1}-x_j}\right),\qquad
     H(t)=c+\sum_{j\ge0}(y_{j+1}-y_j)P_j(t).
$$

These transitions are known once the $x$ list has been fixed. For each $j\ge1$ choose $b_j>0$ small enough that

$$
b_j\max_{0\le k\le j}\sup_t |P_j^{(k)}(t)| \le 2^{-j}.
$$

When choosing the lower $y_j$ of a pair on [p. 32](#p32), impose one extra condition,

$$
400-y_j<\min\{b_j,b_{j+1}\}.
$$

It bounds *both* increments starting at $j$ and $j+1$, since all entries remain below 400. For every fixed derivative order, the tail is now uniformly bounded term by term by a summable series. Thus $H$ is smooth, including at the accumulation point.

By telescoping, $H=c$ on the left of $c$, $H=400$ on the right of 400, and $H(x_j)=y_j$. Between consecutive knots precisely one step is strictly increasing. Complete the function on the two outer intervals by taking

$$
h(t)=H(t)-(c-t)S\left(\frac{c-t}{r}\right)
              +(t-400)S\left(\frac{t-400}{r}\right).
$$

The function $zS(z/r)$ is strictly increasing for $z\ge0$, so $h$ is smooth and strictly increasing everywhere. It equals the identity below $c-r$ and above $400+r$. Since it fixes 400, no displacement exceeds $2r<\varepsilon$. Its inverse is continuous. We have no need for a differentiable inverse.

**Lean 4** `Allowance`, `Interpolation`, `Ordered` and `Relabel`. In the formal series a common smooth cutoff above 400 and a compensating last step give the same function.

<a name="p34"></a>

## 34. Why one pair defeats a whole hill

Fix an entry $i$, a competitor $g$ with that law, and $C,a>0$. Every smooth hill has some control bound $K_g$. Take a late visit $n$ to entry $i$ such that

$$
n+1\ge\max\{K_g,2C^2\},\qquad 400-y_{2n+1}<a .
$$

The same hill is controlled by every larger bound. Let $D^-,D^+$ be the costs on $F$ at the lower and higher of the two $y$ levels. Write $G^-,G^+$ for the costs on $g$. By construction and the match of routes under $h$,

$$
D^-=d_n,\qquad D^+>(n+1)d_n,\qquad G^+\le2G^- .
$$

If $G^-\le C D^-$ and $D^+\le C G^+$, then

$$
D^+\le C G^+\le 2 C G^-\le 2 C^2 D^-\le(n+1)d_n ,
$$

a contradiction. Hence (12) holds at one of the two clearances. Every comparison hill faces its own arbitrarily late visits. This proves the theorem.

### Why the order of the choices matters

A single entry might describe uncountably many terrains. We never enumerate them. Instead, as we revisit the entry we allow larger and larger bounds on slope, changes of slope and proximity to the edge. That is enough to include any particular smooth hill eventually.

A list of area surveys can therefore cover the distance orders at the marked heights and still fail between them. The gap does not rely on measuring the area badly. The figures may be exact at every height. It arises because (11) restricts how quickly distance can increase at a precisely specified place on the height scale.

**Scope** `Compare` and `Catalogue` prove (12). The result concerns one fixed comparator over a whole interval of clearances. It does not apply to choosing a fresh hill at each reading.

<a name="p35"></a>

## 35. The distance can change continuously

Use the raw terrain (4) with $v(y)=\sin(1/y)$, before exchanging the coordinates or applying the twist. It has no continuous crossing at 400 by [p. 13](#p13). We show its distance is continuous for every $\delta>0$.

### Look for a stationary point below 400

Take $0<f(x,y)<400$.

**Negative rows.** Away from $x=\ell(y)$ the horizontal derivative points strictly towards $\ell$. The quadratic factor increases in that direction and the taper is nondecreasing there. On the crest we can have height below 400 only for $y<-1$, where $\ell=-1$ and $R'(y)>0$.

**The middle row.** At $y=0$ the height is $400T(x)$. In the stated range $T'(x)\ne0$.

**Positive rows.** Off the bump, including its edge, the surface touches the smooth lower bound $T(x)F(y)$ and has the same derivative there. Its $y$ derivative is negative. Within the bump $T=1$ and the horizontal derivative is nonzero except at the centre. There a crest below 400 requires $y>1$, with $c=1$ and $R'(y)<0$.

### Pass from slopes to distances

At any floor in $(0,400)$ a shortest trip can be pushed strictly higher at arbitrarily small extra cost by (10). Hence the distance cannot jump as we raise the water. As we approach a floor from below, closed feasibility on [p. 6](#p6) gives the opposite continuity. At floors at or below zero the diagonal costs 4 km and even has a positive minimum height.

Finally $h$ is a homeomorphism of the line. For $F=h\circ f$,

$$
L_F(\delta)=L_f\big(400-h^{-1}(400-\delta)\big).
$$

Thus the relabelled hill also has continuous distance and no continuous crossing at 400. Even if $h'$ vanishes, the identity still holds.

**Lean 4** `Tangents`, `West`, `East`, `Continuity` and `EveryHeight`. The statement concerns continuity on the open set of positive clearances.

<a name="p36"></a>

## 36. Choose the readings before the hill

The exceptions on [p. 21](#p21) are rare. Can we agree in advance to ignore them and trust every remaining reading?

Allow the surveyor to attach to each entry $\mu_i$ a set $A_i$ of *absolute floors* to keep. Require only

$$
|A_i\cap(z,400)|>0 \qquad \text{for every }z<400. \tag{B}
$$

Here $|\cdot|$ is Lebesgue outer measure on the height axis. A set of retained floors may occupy a tiny fraction of each interval, or consist of an arbitrarily sparse succession of whole bands. The isolated marks of [p. 17](#p17) by themselves do not satisfy (B).

### Even this freedom is insufficient

Use the continuous example of [p. 35](#p35). We can choose *one* arbitrarily small relabelling for all these entries, giving a hill $F$ with this property. For every entry $i$, every competing hill $g$ of law $\mu_i$ and pass 400, every $z<400$ and every $C>0$, an open interval $I\subset(z,400)$ meets $A_i$ in positive measure and has either

$$
\begin{aligned}
    &L_F(400-w)>C L_g(400-w) &&\text{for all }w\in I, \quad\text{or}\\
    &L_g(400-w)>C L_F(400-w) &&\text{for all }w\in I.
\end{aligned}
$$

The direction is fixed throughout that interval. Neither the interval nor the direction has to be shared by all competitors.

### Two different promises

If we first see the hill, one reference survey works throughout a fraction of single-step bands tending to one, with fixed factors. If we decide which whole bands to trust first, *any* infinite selection can fail as a universal guarantee. The set of trusted readings can even be different for each survey. These conclusions are consistent because the order of the choices has changed.

**Lean 4** `selected_floors`. The candidate list can include the law of the reference hill. A law which no admissible hill has is harmless. The constructed hill’s own law must escape the list, since it could otherwise match itself.

<a name="p37"></a>

## 37. Put the disagreement inside a test

Modify the choice of the pair of new labels on [p. 32](#p32). At visit $n$ to entry $i$ write $A=A_i$. Take the support $R$ of line measure restricted to $A$. Every open neighbourhood of a point in $R$ meets $A$ in positive measure. Its complement meets $A$ in measure zero, since it is covered by countably many rational open intervals of zero restricted measure.

### 1 Find a starting height

The points of $R$ isolated from the right form a countable set. Indeed, for each such point choose a short open interval on its right containing no point of $R$. The chosen intervals are disjoint, so we can assign distinct rationals to them.

By (B) we may take $s\in R$ arbitrarily close to 400 from below, outside this countable set and the null set $\mathcal E_{\mu_i}$. Impose all the lower cutoffs used in picking the lower label, including those on [p. 33](#p33) and $400-1/(n+1)$. By (11) pick $s<t<400$ so a competitor controlled by $n+1$ can reach $t$ at most doubling its cost at $s$.

### 2 Leave space on both sides of the new labels

There are points of $R$ arbitrarily close to $s$ on its right. Choose two in $(s,t)$ and put both new labels $u<v$ strictly between those two points. Then $(s,u)$ and $(v,t)$ each meet $A$ in positive measure. The interpolation is unchanged.

### 3 Compare the two walks

Write $D(w)=L_F(400-w)$ and $G(w)=L_g(400-w)$. Use a late enough visit that $s>z$, $n+1\ge2C^2$ and $g$ is controlled by $n+1$. If $G(s)>C D(u)$, then $G>C D$ throughout $(s,u)$ by monotonicity. Otherwise

$$
C G(t)\le2C G(s)\le2C^2 D(u)\le(n+1)D(u)< D(v).
$$

Now $D>C G$ throughout $(v,t)$. Thus even the retained readings detect the failure.

**Lean 4** `Retain`, `Selected`, `Catalogue` and `EveryHeight`. If the selected readings are dense, the open-interval conclusion for their closure gives failures at selected points even when the set itself has measure zero.

<a name="p38"></a>

## 38. Which list do you write first?

A four-kilometre walk and one that grows without limit cannot stay within a fixed factor of one another. Could the *same survey* explain both?

![Choosing walks first admits a shared survey and a hill per walk. Choosing the surveys first lets one hill escape all of them.](figures/choices.png)

Both lists can be countably infinite. In A each hill has the survey in the middle. In B each entry allows every hill having that height distribution and pass 400 m.

### A The walks come first

Write down any countable list of distances $R_i(\delta)$ in km. On $\delta>0$ each is continuous, at least 4 and nonincreasing in $\delta$. As $\delta\downarrow0$ assume $\delta^p R_i(\delta)\to0$ for every $p>0$. Examples are $4$, $4+\log(1+1/\delta)$ and all positive integer powers of the logarithm added to 4, with $\delta$ measured in metres.

There is one survey of the kind on [p. 14](#p14) for which *each* curve has a hill $g_i$ of pass 400 satisfying, for all sufficiently small $\delta>0$,

$$
R_i(\delta)/8\ \le\ L_{g_i}(\delta)\ \le\ 74 R_i(\delta).
$$

The upper factor drops to 8 where $R_i(\delta)\ge200$. The threshold may depend on the curve and the chosen hill. The comparison holds between marks too. If $R_i$ is unbounded, the hill has no continuous crossing at 400. Otherwise it has a finite one. All these hills have continuous distance on $\delta>0$.

### B The surveys come first

Now pick the height distributions first. We can find one distance curve that defeats *every* entry, even if its distance must grow more slowly than a given function tending to infinity. It comes from an actual smooth hill.

**Lean 4** `chosen_curves` and `slow_failure`. The choice of one survey in A depends on the whole list. Giving the surveyor all hills of each law in B only makes the negative statement stronger.

<a name="p39"></a>

## 39. Put all the walks on one scale

We need marks close enough together to follow even the steep parts of every curve, yet sparse enough to build one smooth height scale.

Write $t=\log(1/\delta)$ for $\delta\le1$ and $u_i(t)=\log R_i(e^{-t})$. Each $u_i$ is continuous, nonnegative, nondecreasing and $o(t)$ as $t\to\infty$. Indeed, $R_i(e^{-t})\le e^{pt}$ eventually for each $p>0$.

### Start counting each group late enough

Set $A_j(t)=(j+1)\sum_{i=0}^j u_i(t)$. Pick $T_j\ge j+1$ so that

$$
\sum_{\ell=0}^j A_\ell(t)\le\frac{t}{j+1}
                              \qquad(t\ge T_j).
$$

This is possible for each finite sum. With $[z]_+=\max\{z,0\}$ define

$$
U(t)=\sqrt t+\sum_{j\ge0}[A_j(t)-A_j(T_j)]_+ .
$$

Only finitely many terms can contribute on a bounded interval. Thus $U$ is continuous, strictly increasing and unbounded from $U(0)=0$. For large $t$ let $j$ be the last index with $T_j\le t$. Then $U(t)\le\sqrt t+t/(j+1)$. Since $j\to\infty$, $U(t)=o(t)$.

### Read off the marks

Choose $U(t_n)=n$ and put $a_n=e^{-t_n}$. We have $t_n/n\to\infty$. For fixed $i$ choose any $j\ge i$. Once $t_n\ge T_j$, one term in the sum gives

$$
(j+1)\big(u_i(t_{n+1})-u_i(t_n)\big)\le U(t_{n+1})-U(t_n)=1 .
$$

All other changes are nonnegative. Letting $j$ be arbitrarily large shows the increments tend to zero. Their averages do too, so $u_i(t_n)=o(n)$. Thus for each fixed curve

$$
\frac{R_i(a_{n+1})}{R_i(a_n)}\longrightarrow1
               \quad\text{and}\quad \log R_i(a_n)=o(n).
$$

The first limit will control every gap. The second lets us put enough bends into a smooth surface.

**Lean 4** `Curves`, `Starts`, `Pace` and `ReadingTimes`. No derivatives of the proposed distance curves are needed.

<a name="p40"></a>

## 40. Move the marks, then add the bends

### Choose a single smooth relabelling

Let $f_0$ be the quiet hill after (6). Given $\varepsilon>0$, use [p. 33](#p33) to send $400-d_n$ to $400-a_n$ for every sufficiently late $n$. Start both lists at $c=400-\min\{1,\varepsilon/3\}$ and start the matching pairs above $c$. Here is why that interpolation still works with the new labels already fixed.

For $n\ge1$ we have $d_n\ge200e^{-8n}$ and $d_{n+1}\le400e^{2-8(n+1)}\le100e^{-8n}$ by the two terms of the denominator of $S$. Hence $d_n-d_{n+1}\ge e^{-8n}$. The order-$k$ derivative of a step in the series is bounded, after weighting by its output increment, by

$$
C_k e^{8kn}e^{-t_n}.
$$

This is summable since $t_n/n\to\infty$. The first interval causes no problem. Thus $h$ is smooth, strictly increasing, the identity outside the $\varepsilon$ neighbourhood of 400 and moves every height by less than $\varepsilon$.

### Choose a hill for each curve

Fix $R=R_i$. Use (9) with $F_n=\lceil1.01 R(a_n)\rceil$, resetting any finite initial segment to zero. It is still nondecreasing and subexponential. Relabel this hill by the same $h$ to obtain $g$. All these hills share the survey of $h\circ f_0$. The distributions agree under composition. For the rays, the changed points still have heights at most 600 and the screen at least 700, since $h$ fixes both bounds. Thus the screen proof applies afresh.

For every late $n$, the cost at $a_n$ lies between $1.01R(a_n)/8$ and $271+6.06R(a_n)$. For $a_{n+1}\le\delta\le a_n$, use monotonicity at both ends and $R(a_{n+1})\le1.001R(a_n)$. We obtain

$$
\frac{1.01}{8\cdot1.001}R(\delta)\le L_g(\delta)
                    \le 271+6.06\cdot1.001 R(\delta).
$$

This gives the stated factors for $R\ge4$ and $R\ge200$. Unbounded counts force infinitely many bends. Bounded costs give a finite walk by [p. 6](#p6). The stationary point test on [p. 35](#p35) works for every smooth design on positive rows. A diffeomorphism preserves it. Continuity after $h$ follows by the inverse height formula there.

### A finite survey after choosing the scale

The initial zero counts can be extended as far as we like. This puts every change in a strip $0<X<\eta$ in the final coordinates, with both heights within $\eta/2$ of 400, for any $\eta>0$. Indeed the bounds in (4) are independent of the centre and $h$ is continuous at 400. Choose $\eta$ smaller than every positive first coordinate among finitely many spot checks and every gap from 400 among finitely many other floors. Then all spots and all those dry maps match, for every curve. We are free to choose the imitations after the tests.

**Lean 4** `Gaps`, `StepWidths`, `Compression`, `ScaleChange`, `Itinerary`, `Travel`, `CommonRecord`, `OrdinaryLevels`, `Reference` and `OneSurvey`. The reference still has a 265 km budget at 400 by (8) and closedness.

<a name="p41"></a>

## 41. Even a very slow escape works

Perhaps the surveyor was beaten only because we allowed the detours to grow too fast. Let the surveyor set the speed limit as well.

Choose any function $G(\delta)$ tending to infinity as $\delta\downarrow0$. It may oscillate. Keep all the laws and all the sets of retained floors from [p. 36](#p36). We can meet the full conclusion there with

$$
L_F(\delta)\longrightarrow\infty ,
        \qquad   L_F(\delta)/G(\delta)\longrightarrow0 .
$$

For example, take $G(\delta)=\log(1+\log(1+1/\delta))$. One can ask for even slower divergence.

### One extra restriction on the new labels

Use the original sinusoidal hill $f$ from [p. 35](#p35). Choose the entire list of old labels $x_j$ as on [p. 32](#p32). Every one is below 400. For each $j\ge1$ choose $r_j>0$ such that

$$
G(\delta)\ge(j+1)L_f(400-x_{j+1})\qquad(0<\delta<r_j).
$$

This uses a finite cost at one fixed floor at a time. When placing a new pair $y_j,y_{j+1}$, require $400-y_j<\min\{r_j,r_{j+1}\}$ in addition to the previous conditions. We can demand this already at $s$ on [p. 37](#p37). It constrains both labels and leaves all the comparison arguments intact.

### Check every clearance

For $\delta$ small put $y_j\le400-\delta<y_{j+1}$. Then $0<\delta<r_j$ and

$$
L_F(\delta)\le L_f(400-x_{j+1})\le G(\delta)/(j+1).
$$

As $\delta\downarrow0$ we have $j\to\infty$. The distance still diverges by [p. 6](#p6), since the relabelling fixes the dry set at 400 and it admits no continuous crossing. The cost is continuous at every positive clearance.

The requirement is slow growth *relative to one given function*. There can be no single divergent distance slower than every divergent function. Once you know the distance you could take its square root.

**Lean 4** `slow_failure`, using `UnderBudget`, `Retain` and `Slower`. The counterexample in B need not preserve the survey of its original hill.

<a name="p42"></a>

## 42. What if you measure the real gradient?

From the valley floor you see an outline. Suppose instead you walk up the hill with an instrument and measure the slope itself.

![Three parallel survey lines cut a ridge. Only the middle sample passes through the altered ground.](figures/three-lines.png)

Three north–south lines on the model hill. At 0 and 8 m the profiles agree. On the line marked 4.14 m (rounded) the crest moves sideways by 125 m. Narrow the altered strip just enough and this third line agrees too. Try “Real gradient” in the notebook.

### Here is what even a careful survey can miss

Take $f_0$, the quiet hill with the screen of [p. 14](#p14), *without* relabelling. It has a finite walk at 400 m. Choose any finite collection of north–south lines. On each line measure every height and all derivatives exactly, including derivatives across the line. Also take the entire dry map at any finite number of heights other than 400. Choose an order $m$ and a tolerance $\varepsilon>0$.

There is a smooth second hill with the same summits, pass, survey of [p. 14](#p14) and all these exact readings. Over the *whole square* its heights and derivatives through order $m$ differ by less than $\varepsilon$ in the chosen units. Its dry maps agree at every height at least $\varepsilon$ away from 400. Its distances agree for every $\delta\ge\varepsilon$.

Yet at 400 the summits belong to a connected set with *no continuous walk* between them. The shortest distances below it vary continuously and diverge more slowly than any one benchmark $G$ given in advance.

### What would settle the question?

An exact gradient field at every point and one summit height determine the map by integration along straight lines. An exact dry map at 400 also settles the crossing question. The precision and the exceptional floor both matter.

**Lean 4** `spot_checks` and `actual_gradients`. The theorem permits any finite number of columns. The drawing uses the particular counts on [p. 44](#p44).

<a name="p43"></a>

## 43. Hide the bends closer to the pass

### 1 Make the distance grow as slowly as required

Given $G(\delta)\to\infty$, let $F_n$ be the largest integer $j\in[0,n]$ such that

$$
G(\delta)\ge(j+1)^2
                  \qquad(0<\delta\le d_{\max(1,n-1)}).
$$

Use zero if none qualifies. The sequence is nondecreasing, tends to infinity and is at most $n$. Each fixed $j$ eventually qualifies. Take the winding hill $f_*$ from (9) for this sequence. For each $k\ge33$ build $g_k$ by the same rule with counts $[F_n-F_k]_+$ in place of $F_n$.

For fixed $k$ these counts are unbounded, so [p. 13](#p13) excludes a continuous crossing at 400. All the surveys agree. For $d_{n+1}\le\delta\le d_n$ and large $n$,

$$
0\le\frac{L_{g_k}(\delta)}{G(\delta)}
       \le\frac{265+6F_{n+1}}{(F_{n+1}+1)^2}\longrightarrow0 .
$$

The distances are continuous by the argument on [p. 40](#p40).

### 2 Identify two fixed surfaces on opposite sides

Write $(X,Y)$ for the final map coordinates in km. The increments in (9) vanish for strips $n<k$ and are the original ones for $n\ge k$. All differences are inside the untwisted core. Thus

$$
g_k=f_* \text{ for } X<1/(4k),\qquad
       g_k=f_0 \text{ for } X>1/(4k).
$$

The equalities extend with all derivatives to the joining line by continuity. Also $f_*=f_0$ for $X\le0$, including all derivatives there. For each fixed $X$ the whole column eventually agrees exactly with $f_0$ to every order.

### 3 Control the entire map at once

On the shrinking strip, each derivative difference is the restriction of the *fixed* continuous difference between $f_*$ and $f_0$. This vanishes at $X=0$, giving uniform convergence by compactness, simultaneously through any fixed order. At changed points $|Y|\le3/16$, so both heights approach 400 uniformly by (4). Hence the off-pass dry sets, and therefore their walking distances, eventually agree exactly. Take $k$ large enough for all the finite tests together.

### What if you choose the next line after seeing the last?

Run any deterministic procedure using exact columns and off-pass dry maps on $f_0$. If it stops after finitely many queries, choose $k$ matching that finite list. The first answer is the same, so it makes the same second choice, and so on. It stops with the same verdict on two different crossing outcomes. This deduction also allows the original common survey at the outset.

**Lean 4** `SlowWalks`, `Instruments`, `Seams`, `TailStrip`, `Gradients` and `Indistinguishable`. For the procedure see `Fieldwork.play` and [p. 47](#p47).

<a name="p44"></a>

## 44. Five metres of map, 125 metres of bend

How can a sideways movement of 125 metres hide in a change of height smaller than an atom? The question is which side of 400 m each point lies on.

In the notebook use $N_n=0$ for $n<k$ and $N_n=1$ thereafter, with $k\ge33$. Take $X=1/(4(n+\theta))$ km. For $n\ge k$ the choices $\theta=3/8,5/8$ give $c(X)=1/8,-1/8$ km by (5). The reference has $c=0$ here. Along each cut in the original coordinates the permitted interval at 400 has half-width at most $1/16$ km. The forced visits are in the untwisted core ([p. 15](#p15)).

### Bound the differences over the entire square

The two maps differ only inside $0<X<1/(4k)$. Throughout this strip the difference, in the final coordinates, is

$$
B(X)\big[W(Y-c(X))-W(Y)\big],\quad
 B(X)=400S(X/2)+300S(4X)+100S(X).
$$

For $0<z\le1/2$, $S(z)\le e^{2-1/z}$ and

$$
S'(z)=S(z)(1-S(z))(z^{-2}+(1-z)^{-2})
                  \le 2 z^{-2}e^{2-1/z}\le8.
$$

Symmetry gives the same derivative bound everywhere. Put $J=e^{2-1/(4X)}$. Then $B\le800J$ and $|B'|\le1950 X^{-2}J$ by applying the middle bound at each argument. Also $|W'|\le256$, $|\psi'|\le257$ and $|c'|\le257\pi/(8X^2)$ by (5). Differentiating the difference bounds either slope component by

$$
21\,000\,000\,X^{-2}J .
$$

Indeed the $X$ coefficient is at most $1950+800\cdot256\cdot257\pi/8$, while the $Y$ bound is $2\cdot800\cdot256J$. Both estimates are largest at the outer edge, since $z^2e^{-z}$ decreases for $z\ge k$.

### What the sliders show

We have the following bounds at every point of the map, with $\Delta$ denoting the winding value minus the reference value.

$$
|\Delta f|\le800e^{2-k}\ \text{m},\qquad
  |\Delta \partial_i f|\le 21\,000\,000(4k)^2e^{2-k}\ \text{m/km}.
$$

At $k=50$ the strip is 5 m wide and these bounds are below $1.15\cdot10^{-18}$ m and $1.20\cdot10^{-9}$ m/km. At $n=60$, $\theta=3/8$, the bump rises only $4.99\cdot10^{-24}$ m above the local background, to three significant figures.

**Written calculation** The illustration uses one turn per strip. The proof on [p. 43](#p43) can wait much longer between turns. These are ideal mathematical surfaces. The scales have no claim to physical realism.

<a name="p45"></a>

## 45. What would settle it?

Imagine that you can map every dry patch when the water is just *above* the pass. Neither hill is crossable there. Can the maps nevertheless settle the question at 400 metres?

![Shrinking offsets from the pass distinguish questions that determine the walk from those that can miss it.](figures/survey-choice.png)

Start 16 cm above the pass. Halve the gap each time. The walk test always says no. Blue squares show the area allowed to change on each map. In the last row that allowance starts at 1 m$^2$ and halves at every step. Only that row forces a finite walk at 400 m.

### Give the surveyor two kinds of evidence

Keep the reference $f_0$, common record, finite set of exact columns, derivative order and positive tolerance of [p. 42](#p42). Choose a budget $d$ that works on $f_0$ at 400 m. For instance, 265 km suffices. Add any number of checks of either kind, even infinitely many.

**Maps.** For each $(a,e)\in M$, compare $g$ with $f_0$ at level $a$. The total area that is dry on just one map may be at most $e$. In symbols, $|D_g(a)\triangle D_{f_0}(a)|\le e$. Count changes in both directions. A total area figure alone loses their locations.

**Walks.** For each $t\in T$, ask whether a walk at that floor is possible within $d$ km. The two answers must agree. The budget stays fixed.

### Exactly when does every matching hill have a finite walk at 400?

At least one of the following conditions is necessary and sufficient.

$$
\begin{aligned}
 &\text{for every }r>0,\ \text{some }(a,e)\in M
                \text{ has } |a-400|<r\ \text{and }e<r, \\
 &\text{for every }r>0,\ \text{some }t\in T
                \text{ has }400-r<t\le400 .
\end{aligned}
$$

The map height can approach from either side. A walk test must reach 400 or approach from below. In the positive case even the original budget $d$ works.

**Lean 4** `decides` and `Readings.settles`. Heights are numerical values in metres and areas in km$^2$. Using two separate positive tolerances in the first condition is equivalent by taking their minimum. Try “Full maps” in the notebook.

<a name="p46"></a>

## 46. A missing point leaves a patch

### 1 Why a map from above can tell you

Consider *any* two admissible hills $f,g$ and any level $0<s<800$. Suppose $p$ is dry on $f$ and wet on $g$. We have $f(p)\ge s>g(p)$. If $f(p)=s$, then $p$ cannot be a local maximum. Choose a nearby point $q$ where $f(q)>s$, close enough that $g(q)<s$ still. If $f(p)>s$ just take $q=p$.

The rim has height zero, so $q$ is interior. By continuity a whole open square about $q$ and a height margin $w>0$ satisfy

$$
f>s+w,\qquad g<s-w
$$

throughout the square. For every $a$ with $|a-s|<w$, all of this square belongs to the disagreement. Its area is positive. The first condition of [p. 45](#p45) with $s$ replacing 400 supplies a map inside that height interval with a smaller allowance. This is impossible. Interchange the hills to conclude $D_f(s)=D_g(s)$, down to the last point.

### 2 Why the walking test works from below

If $d$ works at 400 on $f_0$, it works at all lower floors. The second condition gives matching affirmative answers arbitrarily close to 400 or at 400 itself. Thus $d$ works at every lower floor on $g$, by monotonicity. Apply closedness ([p. 6](#p6)). Above 400 the answer would always have been no.

### 3 If both conditions fail

There are $u,v>0$ such that maps less than $u$ metres from 400 allow at least $u$ square kilometres of error. All walk tests at or below 400 are at least $v$ metres below. Choose a hill from [p. 43](#p43) with all changes in $0<X<\rho$, both heights within $\rho/2$ of 400 there wherever they differ, and $0<\rho\le\min(u/4,v)$.

The maps farther away agree exactly. The others disagree on at most $4\rho$ square kilometres, by the width of the strip. Every tested floor below the pass has identical dry sets. Above it no walk works. Thus this *one* alternative even passes all the comparisons at every budget. At 400 it has no continuous crossing. We can still impose the finite column and derivative tests and the slow divergence on [p. 43](#p43).

### Even a map at every height

Allow one square metre of disagreement per map, at every level, and no walk tests. A strip a quarter of a millimetre wide across a four-kilometre map has area one square metre. All the hidden changes can be fitted inside an even narrower strip. In contrast, the maps at $400+1/n$ metres with allowances $1/n$ square metres suffice. No particular rate of improvement is needed.

**Lean 4** `dry_limit`, `budget_limit`, `still_ambiguous`. The exact two-way criterion compares with the specified reference hill. The argument about recovering the dry set applies to any admissible pair.

<a name="p47"></a>

## 47. Can a surveyor beat a coin toss?

Let the surveyor see the first result before deciding where to look next. Allow as many readings as it takes. Even let the surveyor choose at random.

### What counts as being right?

Keep the common record of [p. 14](#p14). Each extra reading returns either an entire north–south line with all derivatives or the complete dry map at *any one height except 400*. The question is whether there is a finite walk at 400. There is no distance limit. Only a correct verdict returned in finitely many steps counts. We assume the verdict events are measurable.

**The best success probability guaranteed on every hill is exactly one half.** In fact no rule beats one half on each hill even if the margin can vary with the hill. The hill is fixed *before* the random choices. This says nothing about average success on real mountains.

### 1 Use the same random choices on both hills

Fix any divergent benchmark on [p. 43](#p43). Use the resulting sequence $g_k$ of hills with no crossing. We can choose this sequence before seeing the survey rule. Imagine writing all the rule’s random choices on a tape. With the tape fixed it is deterministic.

Let $E$ be the tapes on which the rule returns yes on $f_0$. Fix one such tape. Only finitely many lines and maps were needed. Each agrees exactly on every sufficiently late $g_k$, by [p. 43](#p43). The first answer agrees, so the next request agrees. By induction the whole run up to that verdict is repeated. The cutoff can depend on the tape.

### 2 Choose a single hill before the draw

Let $E_N$ consist of tapes in $E$ that give yes on *every* $g_k$ with $k\ge N$. These sets increase to $E$. Consequently

$$
\Pr(E_N)\ \uparrow\ \Pr(E).
$$

If the reference gets yes with probability at most a half, we are done. Otherwise choose $N$ with $\Pr(E_N)>1/2$. Then the fixed hill $g_N$ receives the wrong answer more than half the time. A fair coin without a single reading attains one half on every hill.

### What this means for a 95 per cent result

If the rule says yes 95% of the time on the reference, one fixed hill with no walk receives yes more than 94% of the time. Any target below 95% works in place of 94%. This is why knowing that each particular pair of hills can be distinguished does not give a reliable rule for the whole family.

**Lean 4** `random_choices`, `success_bound` and `fair_guess`. Lean proves the common-tape lower bound even for outer measures. The probability interpretation here uses measurable verdicts.

<a name="p48"></a>

## 48. How many lines could miss the turn?

Suppose a thousand north–south lines agree perfectly. If you usually say yes, how often could that be wrong?

![The blocked hill’s chance of a correct verdict falls from 72.8 per cent to 16.2 per cent as a hidden strip shrinks from 5 m to 50 cm. The walkable hill stays at 95 per cent.](figures/chance.png)

One rule, with 1,000 independent lines across 4 km. Say no on detecting a difference. If every line matches, say yes with probability 95% using a fresh coin. The orange curve gives the surveyor the benefit of every hit. Labels are rounded.

### For this particular rule

Let $w$ be the width in metres of a strip containing all differences. Choose $N$ lines independently and uniformly across the map. The probability that all miss the strip is

$$
m=(1-w/4000)^N .
$$

The reference always matches. On the blocked hill, a miss by all $N$ lines guarantees a match. Thus the rule in the diagram is right 95% of the time on the reference and at most $1-0.95m$ of the time on the blocked hill. With $w=0.5$ m the latter is at most 16.2%. Try “Chance” in the notebook.

### For any rule using just these random lines

Use the same positions and random choices on both hills. If every line misses, the rule must fail on at least one hill. The two error probabilities therefore sum to at least $m$. To be right at least 95% of the time on each, $m\le0.1$ is necessary. For $0<w<4000$ we need

$$
N\ \ge\ \left\lceil\frac{\log(0.1)}{\log(1-w/4000)}\right\rceil .
$$

Even a five-metre strip requires at least 1,841 such lines. At half a metre the figure is 18,420. A deliberately placed line could distinguish a known pair at once.

**Scope** These numerical bounds use independent uniform lines. The proof on [p. 47](#p47) covers adaptive choices too. Comparing two inputs with almost indistinguishable observations is classical. See B. Yu, [*Assouad, Fano, and Le Cam*](https://web.stanford.edu/class/stats300a/REFS/yu1997assouad.pdf) (1997).

<a name="p49"></a>

## 49. The price of climbing back up

I can tell you every shortest distance for the walk that keeps its feet dry. What happens to the distance if you count every metre of climbing instead?

![Two walks between summits of equal height. Repeated dips add more ascent to the route with the higher low point.](figures/bills.png)

Heights in metres. Both walks start and end at 800 m. The one that stays higher descends further. The half-metre difference is too small to see at this scale.

For a continuous walk $\gamma$ write $h=f\circ\gamma$. Count all the drops by

$$
V^-(h)=\sup_{u_0<\cdots<u_n}
       \sum_{i=0}^{n-1}\max\{h(u_i)-h(u_{i+1}),0\},
$$

taking all finite partitions from start to finish. This includes every descent, however small. Since the summits have equal heights, on each partition the upward sum equals the downward sum. Both suprema are half the total variation, possibly infinite.

On A, $200+110=310$. On B, $800-499.5=300.5$. For a 500 m pass with one extra metre to spend, A passes the floor test and fails the 301 m bill. B passes both. In this example the runner may choose only between these two walks.

### Ask for the shortest trip under that bill

Use the square, ruler, clock and two summits from [p. 5](#p5). The infimum possible descent is $800-s_f$ by the earlier [*Which hill are you on?*](https://science.experimentsin.ai/papers/which-hill/) For $\delta>0$, define

$$
{L^{\downarrow}}_f(\delta)=\inf\{d:\text{a trip of duration }d
             \text{ has }V^-(f\circ\gamma)\le 800-s_f+\delta\}.
$$

There is no floor condition here. A partition through any one point forces the height there to be at least $s_f-\delta$. Hence $L_f(\delta)\le{L^{\downarrow}}_f(\delta)$.

**Lean 4** `Descent.Check.sample` tests the original partition definition on three profiles. `count_drops` proves the inequality and existence of a minimiser for every positive allowance. Waiting does not affect the bill.

<a name="p50"></a>

## 50. The distance table can be identical

One hill has a finite walk with the best possible bill. The other can make you run as far as you like just to get close to it.

### G1 The speed limit

For each smooth hill and every $p>0$,

$$
\lim_{\delta\downarrow0}\delta^p{L^{\downarrow}}_f(\delta)=0 .
$$

The proof is on [p. 51](#p51)–[53](#p53). The estimate still leaves room for a remarkable disparity between hills.

### G2 What can be hidden

Fix one smooth hill $f$ with the survey record of [p. 14](#p14), pass 400 m, and one trip $T$ of duration $d\le267$ km at unit speed or slower. It spends exactly 400 m of descent on $f$. These choices can be made *before* you give me a rate $R$.

Take any real function $R$ with $\delta^p R(\delta)\to0$ for all $p>0$. For example, $R(\delta)=\exp\sqrt{\log(1/\delta)}$ near zero. I can make a second smooth hill $g$ with the same summits, the same pass, height distribution, column distributions, exterior silhouettes and the stated first contacts. Further,

$$
\boxed{\quad C_f(a,l)\ \Longleftrightarrow\ C_g(a,l)
                   \quad\text{for every floor }a\text{ and distance }l.\quad}
$$

This includes exactly 400 m. Even $T$ itself stays dry at that level on $g$. Yet no continuous walk on $g$ spends only 400 m of descent, even if we allow infinite length. With positive allowances the two distances satisfy

$$
{L^{\downarrow}}_f(\delta)\le d,\qquad
 \frac{{L^{\downarrow}}_g(\delta)}{1+|R(\delta)|}\longrightarrow+\infty .
$$

One fixed $g$ works throughout the limit. We can choose it arbitrarily close to $f$ through any fixed finite number of derivatives ([p. 60](#p60)).

### What the table leaves out

It answers whether *some* walk fits each pair of limits. It does not give the height profile along any individual walk. G2 uses the sum of horizontal changes. G3 on [p. 61](#p61) gives identical routes with a different order of choices. Growth orders and the failure at equality survive with ordinary straight-line map distance.

**Lean 4** `dip_rate`, `both_rates` and `same_walks`. The number 267 is a convenient upper bound on one constructed walk. It is neither a shortest distance nor an estimate of a race leg. The only local maxima are the two summits.

<a name="p51"></a>

## 51. Keeping an account along the walk

Two facts let us shorten a trip. We can keep track of its spending at every instant, and a monotone shortcut never costs extra descent.

### A running total

A height record $h$ on $[0,d]$ costs at most $b$ if and only if there is a nondecreasing account $w$, taking values in $[0,b]$, such that

$$
h(u)-h(v)\le w(v)-w(u) \qquad (u\le v).
$$

Sum over a partition for one direction. For the other, take $w(v)$ to be the supremum of downward sums ending at $v$. Each is at most $b$, since one can append the rest of the walk. Appending $v$ to partitions ending at $u$ proves the inequality. No differentiability of the walk is used.

### A shortest trip exists

Fix a continuous height field and one feasible bill $b$. Extend the walker and its account constantly outside the trip interval. Record the walker at every real time in the compact square and the account in $[0,b]$. The possible records form a compact product before we impose conditions.

The start, the speed bound, the account inequalities and

$$
\|\gamma(t)-Q\|_1\le |t-d|\qquad(t\in\mathbb{R})
$$

are closed conditions on the records together with $d\ge0$. The last forces arrival at $d$. Projection along a compact factor is closed, so the set of feasible durations is closed. Its nonnegative infimum is feasible. For the hills here, every strictly positive allowance has a finite trip by the earlier strict-budget result and a change of clock.

### A shortcut rule

A segment from height $a$ to height $c$ costs at least $(a-c)_+$. If the height along the straight chord is monotone, that chord costs exactly $(a-c)_+$. The square is convex. Replace the old segment, then join the three accounts by adding their end values. On a shortest trip such a replacement cannot strictly reduce distance.

**Lean 4** `Expense`, `ExpenseLimit`, `ExpenseJoin`, `ExpenseChord`, `Reclock` and `DescentWalk`. With the same endpoints, running a trip on another nondecreasing clock cannot increase its bill.

<a name="p52"></a>

## 52. Tilt the hill by a tiny amount

Counting crossings of a fixed height no longer does the job. A cut might stay dry yet contain an expensive dip. Count contacts with a fixed *slope* instead.

Use the auxiliary height

$$
g_t(x,y)=f(x,y)-t(x+y),\qquad |t|\le\eta .
$$

On a trip of length at most $r$ the change of bill in either direction is at most $\eta r$. Indeed the sum of the absolute changes of $x+y$ is at most $r$. The tilt is a tool for finding a route. It need not preserve the summits or any survey.

### The obstruction on a cut

Fix $t$ and any feasible bill for $g_t$. Choose a shortest trip. As on [p. 7](#p7), take one visit to a vertical cut from each partition step straddling it. Between two such visits the trip leaves the cut. A straight chord along it would strictly save horizontal travel and would use no more vertical travel. Thus its height cannot be monotone, by [p. 51](#p51).

The visits are distinct. On the chord, the continuous function $y\mapsto g_t(x,y)$ cannot be injective, since a continuous injection on an interval is strictly monotone. Rolle between equal values gives a point strictly inside the chord with

$$
\partial_y f(x,y)=t .
$$

Sort the visits by position. There is one such mark in each gap. Horizontal cuts work with $\partial_x f$.

### One slope controls every bill

Use the counting argument of [p. 8](#p8) with these two derivatives as the fields. Let $\nu$ be the sum of their two distributions under area, of mass $32$. Choose $0<\alpha\le1/2$, $k\alpha\ge2$ and $M>0$ bounding their pure $k$th derivatives. At a given $t$ every shortest duration is at most

$$
k\Big(8+2\int P_k(t,z)\,\mathrm{d}\nu(z)\Big).
$$

Average over $-\eta<t<0$ as on [p. 9](#p9). For $u>\eta$, $\nu([-u,u])\le(32/\eta^\alpha)u^\alpha$. Some $t$ works simultaneously for every feasible bill with bound

$$
k\big[8+12(32/\eta^\alpha)(M4^k)^\alpha\big]+1
            \le H(\eta):=C\eta^{-\alpha} \quad(0<\eta\le1).
$$

**Lean 4** `Tilt`, `ExpenseCount` and `TiltScan`. The average controls a single measurable upper bound depending on $t$. No choice of a measurable family of shortest walks is required.

<a name="p53"></a>

## 53. Get rid of the original distance

A long walk makes even a slight tilt expensive. Start with a tilt so small that its cost is harmless. Then work back in steps.

Take any trip of duration $r$ and bill at most $b$ on $f$. At tilt scale $\eta$ choose the slope from [p. 52](#p52). The trip costs at most $b+\eta r$ on the auxiliary hill. Minimise distance there under that bill and return to $f$. This produces a trip with

$$
\text{duration}\le H(\eta),\qquad
       \text{bill}\le b+\eta\big(r+H(\eta)\big).
$$

The occurrence of $r$ on the right seems to defeat a uniform conclusion.

### A geometric sequence of tilts

Since $\alpha\le1/2$, $H(\eta/4)\le2H(\eta)$. If $r\le H(\eta/4^n)$ we claim that some trip has duration at most $H(\eta)$ and bill at most

$$
b+6\eta H(\eta).
$$

For $n=0$ keep the trip. For $n+1$, use the induction hypothesis with $\eta/4$. The first shortening costs at most $6(\eta/4)H(\eta/4)\le3\eta H(\eta)$. Its duration is at most $2H(\eta)$. The displayed transfer at scale $\eta$ costs at most another $3\eta H(\eta)$. This proves the claim. Every finite $r$ fits for some $n$.

### Choose the scale

Given $p>0$, take $0<2\alpha<\min(p,1)$ and $\eta=\delta^2$. The additional cost is at most $6C\delta^{2-2\alpha}$, eventually at most $\delta/2$. Start with a finite trip spending at most $800-s_f+\delta/2$. We obtain

$$
0\le\delta^p{L^{\downarrow}}_f(\delta)
                     \le C\delta^{p-2\alpha}\ \longrightarrow\ 0 .
$$

Even the shortening step itself is uniform in $b$ and $r$ for any fixed smooth field on the square. It uses the summit assumptions only to supply the starting trip at the specified bill.

### How old is this question?

M. de Berg and M. van Kreveld, [*Trekking in the Alps without freezing or getting tired*](https://doi.org/10.1007/PL00009159), Algorithmica **18** (1997), 306–323, compute minimum total ascent or descent on polyhedral terrain. For a related minimum of total variation along paths in an image, see [*Image editing using level set trees*](https://www.cs.technion.ac.il/wp-content/ron-kimmel/papers/Conference/DubrovinaHershkovitzKimmel_ICIP2014.pdf) (ICIP 2014), equation (1). The question here is how much map distance it takes to *approach* the minimum on a fixed smooth hill.

**Lean 4** `shorten_all` and `dip_rate`. By $L_f\le{L^{\downarrow}}_f$, the earlier examples already rule out a universal subpower bound. The next construction keeps $L_f$ bounded, indeed identical on two hills.

<a name="p54"></a>

## 54. A straight way through the bends

Before, a bend pushed the runner right off the straight line. Now we let the two sides just overlap. The line stays open. From time to time it runs over the crest and down the other side.

![Three oscillations in a strip make the straight line rise and fall while a winding route climbs steadily.](figures/swings.png)

Three waves in the central half of a strip. Below, the straight walk keeps dipping and the crest climbs steadily. The graph shows the limiting shape after dividing excess height by $300e^{1-n}$, with $n$ the strip number. The troughs are positive.

### Change one number

Keep (4), (5) and the common screen (6) from [p. 11](#p11)–[14](#p14). Replace $1/8$ in the centre formula by

$$
A=251/4096,\qquad \text{just below }1/16=256/4096.
$$

Smoothness, the two summits, the 400 m pass and all the survey equalities follow as before. In the core, physical coordinates are $(y,x)$ with $x$ transverse. For $0\le y\le1/128$ and $|x|\le3/16$ the height is simply

$$
F(y)+B(y)W(x-c(y)),\qquad |c(y)|\le A .
$$

Here $F=400-400S(y/2)$ and $B=400S(y/2)+300S(4y)+100S(y)$.

Throughout these rows $x=0$ is dry at 400. Indeed $1-256A^2\ge2y$, so $W(-c)\ge S(2y)$. For $0<y\le1/128$, $S(y/2)\le S(y)S(2y)$ and $B\ge400S(y)$, enough to pay the deficit in $F$. For the step inequality use $e^{-1/u}\le S(u)\le e^{2-1/u}$ for $0<u\le1/2$.

**Lean 4** `DipRidge`, `DipCorridor` and `DipStrip`. The diagram uses $q=1/(4y)=n+\theta$, with $\theta$ decreasing from $3/4$ to $1/4$. The normalised limit on the crest is $e^{-\theta}$ and on the axis it is $e^{-\theta}W(c)$.

<a name="p55"></a>

## 55. Why a small cut costs descent

On the straight crossing you have already spent 400 m getting to the pass. Each little dip on the way up now comes out of the extra allowance.

Fix strip $n\ge32$, with $q=1/(4y)=n+\theta$, $0\le\theta\le1$. Suppose $m=N_n\ge1$. As in [p. 15](#p15), use the $m+1$ rows

$$
q_i=n+\tfrac14+\frac{i+1/2}{4m},\qquad 0\le i\le m .
$$

There $c=(-1)^i A$. On the journey from $P$ to $Q$ select visits in ascending $y$, hence descending $i$. Continuity gives them in order, regardless of backtracking. Use the first coordinate after applying (6) to read $y$ anywhere on the map.

### Assume two successive visits take less than $1/2048$ km

A bill at most $400+\delta$ forces height at least $400-\delta$. Take $0\le\delta\le e^{-16n}$. Through this strip $400S(y/2)\ge400e^{-8q}>\delta$. A dry visit therefore needs the bump. It has $|x-c|<256/4096$ and lies in the untwisted core. This follows first in the original coordinates, then in the physical ones by (6).

The opposite centres are $\pm251/4096$. At one visit $x>-5/4096$, at the other $x<5/4096$. The assumed length leaves less than $2/4096$ for lateral movement, so at both visits $|x|\le7/4096$. Between them some row has $c=0$. At a visit there $|x|\le9/4096$.

### Compare heights, in time order

Write $q_*$ for the middle row and $q_+$ for the later extreme. There

$$
\begin{aligned}
 h_* &\ge400+100e^{-q_*},\\
 h_+ &\le400+800e^{-6-q_+}.
 \end{aligned}
$$

The estimates are proved on [p. 56](#p56). Since $q_*\le n+1$ and $q_+\ge n$, we have $h_*-h_+>\delta$. Before reaching the middle, the walker crossed $y=0$ at height at most 400. The account therefore exceeds $400+\delta$, a contradiction.

**Lean 4** `DipLevels`, `DipTurns` and `DipSequence`. A single partition can include the bar, the middle and the later visit. There is no assumption about where a shortest walk turns.

<a name="p56"></a>

## 56. Make the discrepancy as large as desired

### Check the two estimates

For the rows in question,

$$
300S(4y)\le B(y)\le800S(4y),\qquad 400S(y/2)\le 50e^{-q}.
$$

Use monotonicity and $400e^{2-8q}\le50e^{-q}$ for $q\ge32$. At the intermediate row $1-256x^2\ge1/2$, so $W(x)\ge1/2$. The extra height is at least $(150-50)e^{-q_*}$. At the later extreme $|x-c|\ge61/1024$, so $1-256(x-c)^2\le1/10$ and $W(x-c)\le e^{-8}$. Now $B\le800e^{2-q_+}$ gives the second estimate. The difference exceeds $e^{-16n}$ since $800e^{-5}+1<100$.

### Choose the number of bends

Summing the $m$ disjoint trips between visits on [p. 55](#p55) gives

$$
{L^{\downarrow}}_g(\delta)\ge N_n/2048
                  \qquad(0<\delta\le e^{-16n}) .
$$

Start with one reference sequence $N^0_{32}=1$, all other entries zero. For each integer $k\ge0$ let $G_k$ copy it for $n<\max(2049,k)$. Thereafter use

$$
\begin{aligned}
 M_n&=\sup\{|R(u)|: e^{-16(n+1)}\le u\le e^{-16n}\},\\
 N_n&=\lfloor n(1+M_n)\rfloor+1 .
 \end{aligned}
$$

Set $M_n=0$ on any unbounded early window. For each $b>0$, eventually $|R(u)|\le u^{-b}$ throughout the window. Thus $M_n\le e^{16b(n+1)}$ eventually. Taking $b$ arbitrarily small proves subexponential growth, as required on [p. 12](#p12).

For fixed $k$ and sufficiently small $\delta$, choose its window $n$. The lower bound gives

$$
\frac{{L^{\downarrow}}_{G_k}(\delta)}{1+|R(\delta)|}>
                  \frac{n}{2048}\longrightarrow\infty .
$$

This is a limit throughout the positive allowances, even if $R$ is irregular. The choice of 2049 makes space for the two common bends used below. These are mathematical scales, far beyond surveying precision.

**Lean 4** `Schedule`, `DipSequence` and `DipPair`. In Lean the real supremum of an unbounded set is zero. Only bounded late windows enter the estimate.

<a name="p57"></a>

## 57. Who can finish on 400 metres?

We still owe the reader a specific walk and a proof that no infinitely long walk can evade the extra charge on the other hill.

### Walk the reference ridge

In the coordinates of (4) follow $(\ell(y),y)$ up to $y=0$ and $(c(y),y)$ from there to $y=1$ on the reference. Apply the coordinate exchange and inverse of (6) to put the path on the map. It is continuous, since near zero this particular centre is identically zero. Its height is the row maximum, decreasing from 800 to 400 and then increasing to 800. The bill is 400.

On every $G_k$ the same path lies at the same heights except possibly in $0<y\le1/8192$. There it travels along $x=0$, which stays dry at 400 by [p. 54](#p54). The path was chosen once for all rates $R$.

### A generous distance bound

Without the oscillation both original coordinates are nondecreasing, with total change 4 km. Squared radius first decreases and then increases, so the angle in (6) has variation at most $8\pi$. A bound for distance after rotation is twice the original length plus eight times the angle variation. This follows by adding and subtracting the first rotated point at the second angle and bounding the changes in sine and cosine by the angle change. Thus $8+64\pi\le264$ suffices.

The one active strip is untwisted. Its additional variation is at most $4\pi A\cdot3\le3$, since the three factors of $\psi$ in (5) each have magnitude and variation at most one on $[0,1]$. This proves the $267$ bound.

### Why even continuity cannot save the bill

On a $G_k$ suppose a walk costs at most 400. At the last visit to $y=0$ all 400 m have been spent, so the height must be nondecreasing thereafter. In the original coordinates choose a short time interval after that visit in which $x$ stays within $1/4096$ of its initial value. It reaches some positive row. Inside this interval lie visits to two opposite extremes of a sufficiently late strip. The lateral range is below $2/4096$. The argument of [p. 55](#p55) forces a further drop, a contradiction.

**Lean 4** `DipReference`, `DipFootpath`, `DipRuler`, `DipRunner` and `DipContinuous`. The final argument only invokes continuity, with no speed bound.

<a name="p58"></a>

## 58. Why two bends keep the table fixed

The last task is the most delicate. We must match dry walks even if they can cut a corner away from the centre. Knowing that one route stays open is insufficient.

### The easy floors

Take the reference and any $G_k$. They share strip 32, including its two opposite extremes. Put

$$
h=1/8192,\qquad m=79/65536,\qquad
 K=\{(y,x):0\le y\le h,\ |x|\le3/16\}.
$$

All changes lie inside $K$, strictly below the row $h$, since the plans agree through strip 2048. In $K$ all heights are at least $400-\delta_0$, where $\delta_0=400S(h/2)>0$. The dry sets therefore agree for floors at or below $400-\delta_0$. Neither hill can be crossed above 400.

### A shared passage through the changes

It remains to consider $400-\delta$ with $0\le\delta<\delta_0$. In $K$ every point with $|x|\le m$ stays at or above 400 on both hills. Indeed

$$
A+m=\frac{4095}{65536},\qquad
         1-256(A+m)^2\ge2h .
$$

Apply the step estimate on [p. 54](#p54). In the entire core rectangle up to $y=1/128$, a dry point can slide along its row towards $x=0$ without getting wet. Both ends of the slide are dry, and the bump on each row has interval superlevel sets.

### The bends force the walker into range

On each row $h\le y\le1/128$, the background alone is too low, so any dry visit must be in the core. At the two marked extremes of strip 32, $1/160\le y\le1/128$. A dry visit there needs

$$
|x-c(y)|<A+m .
$$

Otherwise the bump is at most $S(y/8)$ since $1-256(A+m)^2\le y/8$. Here $B\le400$, $S(y/8)\le S(y/2)/2$, and $\delta<\delta_0\le200S(y/2)$. These inequalities put the height strictly below the floor. Hence one shared bend forces $x>-m$, the other $x<m$. By continuity there is a visit with $|x|\le m$.

**Lean 4** `DipAnchors`, `DipStrip` and `DipClosest`. The two bounds on the same number $1-256(A+m)^2$ are used in different rows. The step bounds follow from the elementary exponentials on [p. 54](#p54).

<a name="p59"></a>

## 59. Match an arbitrary walk, both ways

![A replacement line through a strip runs between the first entry into a box and the last visit to its exit row. The original walk crosses two shared bends.](figures/passage.png)

A schematic map with distance along the rows shown vertically. The original crosses both narrow openings. The replacement uses its closest approach $z$ to the axis. The two end slides together cost no more than the original lateral travel.

### 1 Take a piece out

Let any trip on one hill meet the floor in question. For the row coordinate $Y$ use the first coordinate after applying (6). It runs from $-1$ to $1$, and is the first physical coordinate in the core. The trip must enter $K$, since a visit to $Y=h$ must be in the core. Take its first entry time $s$ and its last visit time $t$ to $Y=1/128$. Keep the parts before $s$ and after $t$. Their heights agree on both hills, including the endpoints by continuity. Between $s$ and $t$ both common bends must be visited.

### 2 Replace it

Write $x_u$ for the second physical coordinate at time $u$. Choose $r\in[s,t]$ minimising $|x_u|$ and put $z=x_r$. We know $|z|\le m$. Moreover $z$ lies between zero and every $x_u$ in the interval, since a change of sign would force a zero.

Slide from $x_s$ to $z$, go straight at $z$ to row $1/128$, and slide to $x_t$. Both end slides are dry by [p. 58](#p58). The straight part is dry up to $h$ by the shared passage. Above $h$ each row has a dry visit on the old trip, at a point unchanged on the second hill. Project that visit towards zero as far as $z$.

### 3 Keep the same distance budget

Write $y_s,y_t$ for the physical first coordinates at the ends. By the two speed bounds split at $r$, the replacement costs

$$
|x_s-z|+(y_t-y_s)+|z-x_t|\le t-s .
$$

Any saved time can be spent waiting. Interchange the hills to prove the converse. This proves the table equality on [p. 50](#p50), even at the pass.

**Lean 4** `DipEnds`, `DipChannel`, `DipReroute` and `DipPair`. This is where the chosen map ruler matters. Here only the distances are matched. See [p. 61](#p61) for the whole lower map.

<a name="p60"></a>

## 60. Can a survey spot the extra climb?

Give the surveyor the complete table, plus the route $T$ and the assurance that it stays dry at 400 m. Ask whether any walk can keep the total descent to 400 m.

### What else can be identical?

Fix $R$ and use the very same sequence $G_k$ as on [p. 56](#p56). Differences are confined, for $k\ge2049$, to physical first coordinates in $(0,1/(4k)]$. Every fixed north–south line eventually agrees exactly, with all derivatives. This includes the line at zero by continuity of each derivative from the left.

There is more. Compare with the fixed smooth hill made using the new plan at *every* strip. On the changed side, up to $1/(4k)$, $G_k$ equals that hill. On the other side it equals $f$. Derivatives agree at the join by continuity. Since the two fixed hills agree on the negative side, all their derivatives agree at zero. Uniform continuity on the square now gives

$$
\max_{0\le j\le l}\ \sup_{p\in D}
       \|\mathrm D^j G_k(p)-\mathrm D^j f(p)\|\longrightarrow0
                    \quad\text{for each fixed finite }l .
$$

On the changed rows both profiles are between $F(y)$ and $F(y)+B(y)$, tending to 400. Hence for any $\varepsilon>0$, eventually *all* dry maps at levels $|a-400|\ge\varepsilon$ agree exactly.

### The same random choices

As on [p. 47](#p47), let a rule request whole lines with all derivatives and whole dry maps at heights other than 400, adaptively. The common table and route can be built into the rule. On each random tape on which it returns yes on $f$, it used finitely many readings. That tape gives the same answers on all sufficiently late $G_k$.

If the rule succeeds on $f$ with probability greater than $1/2$, some common tail already has a set of such tapes of probability greater than $1/2$. On *every* hill in that tail its success is then strictly less than $1/2$. A fair guess achieves $1/2$ throughout. Here the question is about paying for every dip. Both hills have a finite dry crossing.

**Lean 4** `DipClose`, `DipInstruments`, `same_walks` and `bill_test`. Assume measurable verdicts and count only correct finite returns. The Lean bound even allows outer measure for the reference event. The heights along the entire route are not supplied.

<a name="p61"></a>

## 61. Give the runner the whole dry map

Suppose you could trace any route you liked on one map, put the paper down on the other and walk exactly the same line. Could they still give you different bills?

![The top of the ridge slides above the same 400 metre shoulder while the lower terrain and the width of the dry strip agree.](figures/shoulder.png)

The same cut across the hill, with the height differences exaggerated. The blue line is the height clipped at 400 m, the bar the dry ground at that height. Sliding the top of the ridge alters the height of the black point and leaves both blue marks alone.

### G3 The same routes at every floor

Yes. Choose any $R$ as on [p. 50](#p50). There exist two smooth hills $f,g$ with only the two 800 m summits and pass 400 m, matching one another on every survey in [p. 14](#p14). For *every point* of the map,

$$
\boxed{\ \min\{f(p),400\}=\min\{g(p),400\}.\ }
$$

There is a fixed walk spending exactly 400 m of descent on $f$ that stays dry at 400 m on $g$. No continuous walk spends so little on $g$. Counting every dip, we have

$$
{L^{\downarrow}}_f(\delta)\le264,\qquad
 \frac{{L^{\downarrow}}_g(\delta)}{1+|R(\delta)|}\longrightarrow+\infty
                       \qquad(\delta\downarrow0).
$$

The walk and its clock can be fixed before $R$. Here *both hills* may depend on $R$. In G2 the reference hill itself was fixed in advance. Once chosen, the hills stay put as the allowance shrinks.

### Take an ordinary ruler

Through 400 m the dry sets coincide. Higher up, neither hill admits a crossing. Thus the very same summit walks are available at every floor. Even their Euclidean lengths agree route by route. The bill discrepancy survives by the factor $\sqrt2$ on [p. 5](#p5).

**Lean 4** `all_dry` proves the clipped identity, equal dry sets through 400 m, crossing table and bill conclusions. The Euclidean deduction above is a written corollary. Neither hill is a model of any particular fell.

<a name="p62"></a>

## 62. Slide the high part of the ridge

Instead of moving a ridge over the valley floor, give it a broad flat shoulder just above the pass. There is room on top for a much narrower ridge to move.

Return to the coordinates of (4) on [p. 11](#p11). The $x$ direction cuts across a row. Write $N_n$ for the plan on [p. 56](#p56), now using its formula for *every* $n$. Use $v$ from (5) on positive rows and zero elsewhere. The shoulder moves with

$$
w=\tfrac{251}{4096}\,[1-S(256y-1)]\,v(y).
$$

Its top is flat across the row, although it rises as $y$ increases. Put

$$
\begin{aligned}
 B_0(y)&=[1-S(64y-1)]\,[400S(y/2)+100S(y)],\\
 U_w(x)&=S\big(64(1-256(x-w)^2)\big).
 \end{aligned}
$$

Give the narrower ridge its own centre $z$ and an adjustable width. For any smooth $\lambda$ with $0\le\lambda\le1$ let

$$
\begin{aligned}
 z &= S(2y-1)+\lambda(y)w,\\
 K &=256+(3840+2^{34}w^2)[1-S(128y-1)],\\
 V_z(x)&=S\big(1-K(x-z)^2\big).
 \end{aligned}
$$

In (4) replace the single term $B(y)W(x-c(y))$ by

$$
B_0(y)U_w(x)+[B(y)-B_0(y)]V_z(x).
$$

Apply the same exchange of coordinates and twist (6). Only the choice of $\lambda$ varies within this family.

### The two choices

For $f$ take $\lambda=0$. For the comparison $G_k$, $k=0,1,2,\ldots$, put

$$
j=4k,\qquad \lambda(y)=S\big(1+2j(1-jy)\big).
$$

We may take $g$ to be *any one* of the $G_k$. With $k=0$ the narrow crest follows the shoulder throughout the bends. With large $k$ it follows it only extremely close to the pass. This lets us match more survey readings as well.

**Lean 4** `BankShape` and `BankParts`. Outside $0<y<1/32$ the original quiet surface is unchanged. Within it $0\le B_0<B$. The shoulder centre vanishes for $y\ge1/128$.

<a name="p63"></a>

## 63. Why the lower map cannot change

The width adjustment does one job. Even when the shoulder has swung furthest from the axis, the narrow ridge fits entirely on the flat part.

### 1 Check the fit

Only rows $0<y\le1/128$ can differ between two choices of $\lambda$. On these rows $z=\lambda w$ and $K=4096+2^{34}w^2$. If $V_z(x)>0$ then $|x-z|<1/\sqrt K$. Thus

$$
\begin{array}{ll}
 |w|\le 1/32 &\Longrightarrow\quad |x-w|<1/64+1/32,\\
 |w|> 1/32 &\Longrightarrow\quad |x-w|<1/4096+251/4096.
 \end{array}
$$

Indeed $|z-w|\le |w|$ and in the second case $2^{34}w^2>2^{24}$. In either case $|x-w|\le252/4096$. This puts $U_w(x)=1$ and the taper is one.

### 2 Check the waterline

Where either narrow ridge is positive, both surfaces have the form

$$
400+100S(y)+300S(4y)V_z(x).
$$

They exceed 400 even if one of the $V_z$ values vanishes. Elsewhere the two heights are identical. This proves the clipped identity before and after the common coordinate change.

### 3 Check the survey

Within each row the two narrow ridges are translates of the same function. The whole of each positive part sits on the same constant background $400+100S(y)$. For any measurable height range, remove the contribution of that background on the occupied interval and add back the elevated values. Both terms have the same integral in the two positions. This counts even the height of the flat part correctly.

The change lies in $|x|\le3/16$, $0<y\le1/128$, with heights below 600. Exchanging the coordinates gives the column laws and integration gives the area law. The annulus of (6) lies outside the changes and the common high crest is untouched. So the same screen argument gives all the exterior silhouettes and the restricted first contacts of [p. 14](#p14).

**Lean 4** `BankLaw`, `BankMap` and `BankViews`. The equality concerns the distributions of heights along each north–south line. Their order along the line can change.

<a name="p64"></a>

## 64. A shoulder without extra summits

A level shelf would give us infinitely many local maxima if it were flat in both directions. We need a way up from every point on it.

### Smoothness at the pass

The functions $B$ and $B_0$ each have $E(4y)$ as a factor with smooth quotient across zero. Indeed $E(y)=E(4y)^4$ and $E(y/2)=E(4y)^8$, and the denominator of $S$ stays positive. What remains is smooth as a function of $x,y$ and a separate variable $v\in[-1,1]$. Substituting (5) gives the same derivative bounds as on [p. 12](#p12). The large constant in $K$ changes those bounds by fixed factors at each order. Subexponential growth of the plan is enough.

### A way up from the shoulder

Only $0<y\le1/32$ needs a new argument. Where the added profile vanishes, decrease $y$ a little to increase $F$. The profile cannot become negative. Where it is positive the taper is one.

- If $V_z>0$, move towards $z$. The narrow term grows strictly unless already centred. Throughout the move $U_w$ is one by [p. 63](#p63), or for $y\ge1/128$ the two bumps are concentric and $U_w$ cannot decrease.
- If $V_z=0$ and $0<U_w<1$, move towards $w$. The broad term increases.
- If $V_z=0$ and $U_w=1$, then $y<1/64$. Otherwise $K=256$ and $w=z=0$, so $V_z$ would be positive. Move to slightly larger $y$ keeping $x-w$ fixed. The base of the crest $400+100S(y)$ grows strictly.

On the crest the height $F+B$ increases up to $y=1$. Follow it locally. The argument at zero from [p. 11](#p11) is unchanged. This leaves precisely the two marked maxima. The rim and positivity conditions follow as in (4).

### One walk chosen in advance

Use $x=\ell(y)$ for $-1\le y\le0$ and $x=S(2y-1)$ for $0\le y\le1$. On $f$ this follows the maximum of each row, falling from 800 to 400 and rising to 800. Apply the exchange and inverse twist. The estimate of [p. 57](#p57) without the extra oscillation gives $8+64\pi\le264$. The clipped identity keeps this walk dry on every $G_k$. The bar at $y=0$ prevents a higher crossing.

**Lean 4** `BankSmooth`, `BankAlong`, `BankSteps`, `BankSummit`, `BankMaxima`, `BankPass` and `BankRunner`. The flat top of a single row introduces no extra summit in the plane.

<a name="p65"></a>

## 65. What forces a detour?

A runner who cuts straight across the bends will keep dry. But each time the narrow ridge sweeps through that line, the runner gains height and promptly loses it again.

Fix $G_k$. In a strip $n\ge\max(256,4k)$, we have $\lambda=1$, $w=Av$ and $z=w$, with $A=251/4096$. Suppose the bill is at most $400+\delta$ with $0\le\delta\le e^{-16n}$. As on [p. 55](#p55), the background alone is too low. Every visit to such a row must have $|x-w|<1/16$. This follows from the broad support and the fit of the narrow ridge. Such points are in the untwisted core.

### A single estimate for two sorts of walk

For any continuous walk on $[0,d]$ let $\tau>0$ be such that in less than $\tau$ units of time its second physical coordinate changes by at most $1/2048$. Uniform continuity supplies $\tau$. For a unit-speed trip we may take $\tau=1/2048$.

Use the $N_n+1$ successive visits from [p. 55](#p55). If two consecutive visits occur less than $\tau$ apart, the opposite extremes force $|x|\le7/4096$ at both visits. Between them a row with $w=0$ is visited with $|x|\le9/4096$. Compare this middle height with the later extreme, writing $q=1/(4y)$ at each.

- At the middle, $K=4096$ and $1-Kx^2\ge1/2$, so $V_z\ge1/2$. The height is at least $400+100e^{-q}$.
- At the later extreme $|x-w|\ge61/1024$, so $V_z=0$. The height is at most $400+100S(y)\le400+800e^{-6-q}$, since $S(y)\le e^{2-4q}$.

As on [p. 56](#p56), the drop exceeds $\delta$ after 400 m have already been spent getting to the bar. Thus every interval takes at least $\tau$ and

$$
d\ge N_n\tau .
$$

When $\delta=0$ one fixed $\tau$ must work for all late strips, impossible since $N_n>n$. For $\delta>0$ use the strip with $e^{-16(n+1)}\le\delta\le e^{-16n}$. As soon as $n$ is large enough,

$$
{L^{\downarrow}}_{G_k}(\delta) \ge N_n/2048
                    > n(1+|R(\delta)|)/2048 .
$$

This proves G3. The threshold can depend on $k$.

**Lean 4** `BankLevels`, `BankWalk`, `BankTurns`, `BankCount` and `BankRate`. Positive allowances admit finite trips by [p. 51](#p51).

<a name="p66"></a>

## 66. The surveyor may ask for 400 metres

For the dry crossing, the exact 400 m map answers the question at once. For total descent, that same map can leave the question wide open.

### Free information

Fix $R$. Give the surveyor the clipped field, every survey on [p. 14](#p14), and the walk with its guarantee of dry feet. All these data agree on $f,G_0,G_1,\ldots$ of G3. We ask whether there is any continuous walk with a descent bill of at most 400 m.

### What changes as $k$ increases?

For $k\ge1$ the formula on [p. 62](#p62) follows $G_0$ for $y\le1/(4k)$. Wherever $0<\lambda<1$ we have

$$
k-1/8<1/(4y)<k .
$$

Here the fractional part exceeds $7/8$, so (5) vanishes and $w=0$. Consequently $G_k$ equals $f$ beyond the join. These statements hold in the physical first coordinate as well, because all differences lie in the untwisted core.

As on [p. 60](#p60), the two fixed smooth functions agree on the negative half-plane, hence to every order at the join in the limit. Thus $G_k\to f$ uniformly through each finite derivative order on the square. Every fixed north–south line eventually agrees exactly, with all derivatives. Above $400+\varepsilon$ all dry maps eventually agree for any $\varepsilon>0$, since even the row maximum tends to 400.

### Allow an adaptive choice of any heights

Let the rule ask for a north–south line with all derivatives, or for a whole dry map at *any* one height, as often as it likes. On each tape on which it halts on $f$, the finitely many replies are eventually identical on the comparisons. In particular it may ask for 400 itself. The common answer there can be supplied directly.

The argument of [p. 60](#p60) now gives the same sharp limit. If the chance of a correct answer on $f$ exceeds half, it is strictly below half on every sufficiently late $G_k$. Only a correct finite return counts. This is a worst-case statement. A single well-placed measurement can still distinguish a given known pair.

**Why not give every map at once?** Above 400, all the maps together would determine every remaining height. Finitely many requests on an individual run are a different observation.

**Lean 4** `BankSplice`, `BankLimit`, `BankFull`, `BankMeter`, `all_dry` and `all_heights_test`. Assume measurable verdicts for probabilities, as on [p. 60](#p60).

<a name="p67"></a>

## 67. How far would you run to save a climb?

You could spend the last 12 metres of climb, but are they worth it? Put a price on each metre and let the runner choose.

![Three straight lines give the prices of three tracks. Their lower envelope picks the least expensive track as climbing becomes dearer.](figures/charge.png)

The tracks on [p. 2](#p2), with the dip on the 6 km track. The heavy line marks the cheapest choice. All three pay for the first 400 m of climb, so the graph leaves that common charge out. The large prices make the switches visible.

Let $b$ be total ascent in metres and $d$ map distance in kilometres. Minimise

$$
d+\lambda b,\qquad \lambda>0,
$$

over all summit trips. Total descent gives the same answer since the two controls are level. If you charge 10 horizontal metres per metre of ascent then $\lambda=0.01$. The 4 km shortcut wins easily. At 400 horizontal metres per metre of ascent the three scores after removing $400\lambda$ are 14, 10.8 and 10 km. Move the dip and the 6 km track wins.

### A price and a cap can select different routes

Consider three abstract choices $(d,b)=(1,12),(4,11),(5,10)$. An 11 m cap picks the middle one. No positive price picks it. Up to $\lambda=2$ the first beats it, and from $\lambda=2$ the last beats it. At 2 the first and last tie.

### G4 Which way do optimal routes move?

On our smooth hills a cheapest walk exists at each positive price. Raise the price from $\lambda$ to $\mu$. Choose *any* minimiser $(d,b)$ at the first price and $(t,c)$ at the second. Then

$$
d+\lambda b\le t+\lambda c,\quad
 t+\mu c\le d+\mu b
 \quad\Longrightarrow\quad c\le b,\quad d\le t.
$$

Indeed addition gives $(\mu-\lambda)(c-b)\le0$. Use the first inequality again. The next page asks how far $t$ can go.

**Lean 4** `priced_walk`, `tradeoff` and `Price.three`. For weighted length and ascent on polyhedral terrain see S.-W. Cheng and J. Jin, [*Shortest paths on polyhedral surfaces and terrains*](https://doi.org/10.1145/2591796.2591821), STOC 2014, 373–382. The exchange rates here are illustrative, with no claim to predict race times.

<a name="p68"></a>

## 68. Every cheapest route can get long

Even if you can choose freely at every tie, there are two hills with the same dry routes where your best distances grow further and further apart as climbing becomes dearer.

### Why a cheapest route exists

Start with any feasible pair with score $J$. It suffices to minimise on $[0,J]\times[0,J/\lambda]$. The feasible pairs here form a closed set. In the compactness argument of [p. 51](#p51), keep the account in the fixed interval $[0,J/\lambda]$ and require every entry to be at most the variable $b$. Each of these extra inequalities is closed. Project the records onto $(d,b)$ and minimise the continuous score. A minimiser cannot have slack in either budget, since both coefficients are positive.

### G5 The exact comparison with a cap

Fix a smooth hill $f$, let $m=800-s_f$ and take any cheapest $(d,b)$. We have $b\ge m$. A walk with bill at most $m+1/\lambda$ gives

$$
d\ \le\ d+\lambda(b-m)\ \le\ {L^{\downarrow}}_f(1/\lambda)+1.
$$

By G1 on [p. 50](#p50), the right side is $o(\lambda^p)$ as $\lambda\to\infty$ for every $p>0$. In particular it is eventually below $\sqrt{\lambda}$, so $b-m\le1/\sqrt{\lambda}$. Hence for all sufficiently large prices, simultaneously for *every* minimiser,

$$
\boxed{\quad {L^{\downarrow}}_f(1/\sqrt{\lambda})\ \le\ d\ \le\ {L^{\downarrow}}_f(1/\lambda)+1 .\quad}
$$

It is the distance and the score *after* subtracting the unavoidable charge $\lambda m$ which grow slowly. The whole score includes that charge.

### How far apart?

Name any real function $R(\lambda)=o(\lambda^p)$ for every $p>0$. Apply G3 on [p. 61](#p61) with the benchmark $R(1/\delta^2)$. This is allowed since $\delta^p R(1/\delta^2)\to0$, using exponent $p/2$. On the first hill the walk spending 400 m gives $d\le264$ for every price. On the second, put $\delta=1/\sqrt\lambda$ in the lower bound above. Every cheapest distance on that hill satisfies

$$
\frac{d}{1+|R(\lambda)|}\longrightarrow+\infty .
$$

Both hills stay fixed as the price varies. At a particular finite price the result makes no prediction of a large detour.

**Lean 4** `PriceClosed`, `PriceChoice`, `PriceLimit`, `PriceRunners`, `price_limit` and `priced_pair`. The comparison uses exactly the clipped maps and common surveys of G3.

<a name="p69"></a>

## 69. What if you count only wet ground?

Use $s=s_f$ and $\mu=\mu_f$. Write $A_-(h)=\mu([s-h,s))$. Land at the pass is excluded. *Which hill are you on?* proves that a finite crossing is forced if

$$
\int_{z<s}(s-z)^{-1/2}\,d\mu(z)<\infty.
$$

In particular it is enough that $\sum_{j\ge0}2^j A_-(4^{-j})$ converge. To see this, put heights with deficits between $4^{-j-1}$ and $4^{-j}$ in one bin. Their weight is at most $2^{j+1}$. Deficits above one cost at most the area of the map.

### A sharp distinction

Consider the proposed test for all sufficiently small $h>0$,

$$
A_-(h)\ \le\ C\,\frac{\sqrt h}{(1+\log(1/h))^\beta}.
$$

If $\beta>1$, the series converges by comparison with the $p$-series. The borderline $\beta=1$ allows a hill with *no continuous crossing* at $s$. Consequently even $A_-(h)=O(h^\alpha)$ for every $\alpha<1/2$ together is insufficient. For the area test using *both* sides of the pass, any positive power suffices ([p. 10](#p10)).

### Why this can happen

Imagine a set of concentric ditches. Each has a dry way through, alternately on opposite sides of the hill. Almost all the ground around the ditches is just *above* the pass. Each wet strip is exceptionally thin. The crucial trick is to vary its depth along the ditch so that a single band of heights samples very little of its length at once.

![Alternating gaps in concentric circles around P, then the same openings drawn as straight lines with alternating ends blocked.](figures/gaps.png)

Successive openings on opposite sides. Widths and heights are exaggerated. The limit circle is dry but the walker cannot reach it from the outside at exactly 400 m.

**Scope** The counterexample that follows is a separate construction with two summits. It makes no claim to share the camera or survey record of the winding ridges. The demonstration is a written proof.

<a name="p70"></a>

## 70. Two summits and a circle

Use coordinates on the open square obtained by putting $u(x)=x/(4-x^2)$ and taking polar coordinates $(r,\theta)$ of

$$
\frac32\big(u(x)+u(y)+2/3,\ u(y)-u(x)\big).
$$

The map before passing to polar coordinates is a diffeomorphism onto the plane. It sends $P$ to the origin and $Q$ to $(2,0)$. On compact annuli both area and length change by bounded factors.

Use the functions $E$ and $S$ defined earlier. For $r\le1$ put $f=400+400S(1-r)$. The inner summit has height 800 and the circle $r=1$ has height 400. For $1<r\le2$ start with

$$
f_0=400+(1-\lambda)E(r-1)+300\lambda S(r-1),\qquad
 \lambda=S(10(r-1)-1).
$$

Both contributions being blended increase strictly and $300 S(v)\ge150 E(v)$ on $(0,1]$. Thus $f_0$ increases strictly to 700. For $r>2$ take $f_0=700\exp(-(r-2)E(r-2))$, strictly decreasing to zero. For all $r>1$ add

$$
50(1+\cos\theta)S(2r-3)(1-S(2r-4)).
$$

This term increases weakly up to $r=2$ and decreases weakly thereafter. It selects the only outer summit, $Q$, at 800. Beyond $r=5/2$ the height depends only on $r$. There is a single regular circle at height 400 there, since $700\exp(-E(1/2)/2)>400$. Its contribution to $A_-(h)$ is $O(h)$ by the mean value theorem.

### Check the edges

The joins at 1 and 2, and the radial expression at the origin, are smooth by flatness of the step. In the original square all derivatives at the rim vanish. Indeed, each derivative of the coordinate map grows at most polynomially in $1+r$, since $u(x),u(y)=O(1+r)$. The outer radial tail and all its derivatives decay exponentially there. Extend by zero outside. All further changes are made in $1<r<1.1$.

<a name="p71"></a>

## 71. How the openings alternate

Here $t=1/(r-1)$ and the unmodified height is $400+e^{-t}$. For each integer $n\ge 12$ work in $|t-n|<1/3$. Take a smooth $0\le\chi\le1$ supported in $(-1/3,1/3)$, equal to one on $[-1/4,1/4]$. Such a cutoff is a product of two rescaled steps. Put $w=t-n$, $b(w)=(1-w^2)\chi(w)$, and $\phi=\theta-n\pi$ modulo $2\pi$. With $B=e^n$, define

$$
\begin{aligned}
 v(\phi)&=\sqrt{\sin^2(\phi/2)+e^{-8B}},&
 D(\phi)&=\exp[-\exp(B(1+v(\phi)))],\\
 c(\phi)&=S(2(1+\cos\phi)),&
 a(\phi)&=c(\phi)(1+D(\phi)).
\end{aligned}
$$

Replace the height inside the strip by

$$
400+e^{-t}\,[1-b(w)a(\phi)] .
$$

The strips are disjoint. At each fixed order the derivatives of $D$ are bounded by $C_k e^{C_k B}\exp[-\exp B]$. Indeed each differentiation costs a bounded number of factors of $B$, $1/v\le e^{4B}$ and $\exp(B(1+v))\le e^{3B}$. Consequently all derivatives of $a$ are bounded uniformly in $n$. Taking derivatives in $r$ costs powers of $t$, which $e^{-t}$ absorbs. The perturbation extends smoothly and flatly to the circle.

Where $b>0$, the height increases strictly with $|\phi|$ from 0 to $\pi$, since $D$ decreases strictly and $c>0$ before $\pi$. At $\pi$ the unchanged height increases outwards. At $b=0$ the radial derivative is positive because $b'=0$. There are no new maxima. Points of the limiting circle have higher neighbours inside.

At $t=n$, staying dry requires $|\phi|>2\pi/3$ because $c=1$ on the complement and $D>0$. The allowed arcs alternate between two separated sectors. Along a path starting outside, the first times reaching the successive circles increase to a limit. The corresponding positions cannot converge. Yet every lower floor works. Cross finitely many ditches at $\phi=\pi$, changing angle between strips, then follow a radius through the tail where all deficits tend uniformly to zero. The circle itself bounds the pass above. Hence $s=400$.

<a name="p72"></a>

## 72. Count the ground just below 400 m

Fix one strip and restrict to $a>1$. By symmetry take $0\le\phi\le\pi$. Write $q=1-1/a$, $U=\log(1/q)$ and $V=\exp(B(1+v))$. Then $0<q\le D=e^{-V}$. We claim, with an absolute constant,

$$
\big|\{\phi:a>1,\ j\le U<j+1\}\big|\le \frac{C}{B j}
       \qquad (j=1,2,\ldots).
$$

On $a>1$ we have $c>1/2$, so $\phi$ is bounded away from $\pi$ uniformly. For $\phi\ge e^{-4B}$ this gives $v'=\sin(\phi)/(4v)\ge c_0>0$. Write $d=a-1\le D<1/e$. Then

$$
U'=\frac{-a'}{a d}\ge\frac{B v' V D}{(1+D)d}
             \ge \frac{B v'}{4}\, U .
$$

The last step uses that $x\log(1/x)$ increases up to $1/e$, so $V D\ge d\log(1/d)$, and $U\le 2\log(1/d)$. Integrate on the interval in question. On the remaining arc of length $e^{-4B}$, $c=1$ and $U=V+\log(1+D)\le e^{2B}$. Its entire length meets the same bound.

### Integrate the widths

Within this strip wet ground requires $w^2<q$, so $|w|<1/4$ and $\chi=1$. The deficit is $e^{-n-w}a(q-w^2)$. Put $\ell=\log(1/h)$ and $m=\ell-n$. By subtracting square roots, the length in $w$ with deficit in $(0,h]$ is at most

$$
C\min\{\sqrt q,e^n h/\sqrt q\}
       = C e^{n/2}\sqrt h\, e^{-|U-m|/2}.
$$

The angular claim bounds the integral of the last exponential by $C/[B(1+\max(m,0))]$. Indeed sum $e^{-|j-m|/2}/j$ over $j\ge1$. For $m>2$, split at $m/2$ and bound the lower part by $e^{-m/4}(1+\log m)$ and the upper by a geometric sum times $2/m$. For $m\le2$ use a constant.

The area factor is $O(n^{-2})$ since $|dr|=t^{-2}|dw|$. Using $(1+\ell)/(1+\max(m,0))\le n+1$ for $\ell\ge0$, summation gives

$$
A_-(h)\le O(h)+
  \frac{C\sqrt h}{1+\ell}\sum_{n\ge12}\frac{n+1}{n^2}e^{-n/2}.
$$

This proves the claimed borderline example.

<a name="p73"></a>

## 73. Raise your eyes

A strip of the skyline looks like one climb. Lower your head a little, then stand up. Does the same piece of rock still supply the outline?

Fix a bearing and a horizontal eye position. The possible sources form a compact nonempty scene with continuous ranges $r_i>0$ and heights $z_i$. A correction depending only on range may already be included in $z_i$. For eye elevation $E$ the tangent of the horizon angle is

$$
M(E)=\max_i m_i(E),\qquad m_i(E)=\frac{z_i-E}{r_i}.
$$

For the moment the scene is fixed. We change only the height of the eye. Each source gives a straight line of slope $-1/r_i$. Their upper envelope is convex. A nearby source loses apparent height faster.

![Two lines exchange the lead as the observer rises. A chord between two observations conceals the change of source.](figures/eyes.png)

Two sources on one bearing. At a tie the maximum changes hands. The dashed chord in the right panel joins the two outer readings. Its midpoint can be above the actual envelope.

### What two readings tell us

Let $E<H$, with winners $i$ at $E$ and $j$ at $H$. Test each winner at the other eye height. Since $M(H)\ge m_i(H)$ and $M(E)\ge m_j(E)$,

$$
\frac{H-E}{r_j}\le M(E)-M(H)\le\frac{H-E}{r_i}
 \quad\Longrightarrow\quad
 r_i\le\frac{H-E}{M(E)-M(H)}\le r_j. \tag{13}
$$

The middle expression on the right is the distance we would infer by assuming that both views picked out one point. It may land in empty air.

**Lean 4** `ranges`. This is a vertical displacement with a fixed footprint. Stepping sideways changes the scene itself.

<a name="p74"></a>

## 74. What a third reading can detect

### At a tie

Let $r_{\min},r_{\max}$ be the least and greatest ranges amongst the winners at $E$. Then

$$
M'_-(E)=-1/r_{\min},\qquad
                  M'_+(E)=-1/r_{\max}. \tag{14}
$$

Indeed the pairs $(r_i,z_i)$ form a compact subset of the plane. From any sequence of nearby winners extract a subsequence of pairs converging to a winner at $E$, by continuity of the inequalities against each competitor. For a rise, (13) starts at the farthest winner at $E$, so any limiting new range is at least $r_{\max}$ and hence equals it. The quotient is squeezed to $-1/r_{\max}$. For a fall use the nearest winner and reverse the roles. This proves (14), including for an infinite scene.

### Three equally spaced eye heights

Put $a=M(E-h)$, $b=M(E)$ and $c=M(E+h)$ with $h>0$. Every line giving $b$ has endpoint values summing to $2b$. They are bounded above by $a$ and $c$, respectively. Hence

$$
2b\le a+c,\qquad
         2b=a+c\ \Longleftrightarrow\ \text{one source wins at all three heights}.
$$

Equality need not mean a unique source. The outer readings intersect at

$$
r_*=\frac{2h}{a-c},\qquad z_*=E+r_*\frac{a+c}{2}.
$$

Any actual source there has height at most $E+r_*b$. Thus a positive gap $(a+c)/2-b$ certifies that the apparent point is missing, and gives a lower bound on its separation above the scene at that range.

If a near source wins at the first two heights and a farther one at the last two, $a-b=h/r_{\min}$ and $b-c=h/r_{\max}$, by (13)–(14) or directly from the lines. Consequently

$$
r_*=\frac{2}{1/r_{\min}+1/r_{\max}} .
$$

A tie has put the apparent point at the harmonic mean of the ranges.

**Lean 4** `derivatives`, `middle`, `gap` and `harmonic`. The one-sided derivatives are a special case of the maximum theorem usually associated with Danskin.

<a name="p75"></a>

## 75. How accurately must we look?

Three readings may rule out a single source in exact arithmetic. Could their measurement errors put it back?

Take any three observed tangents $a,b,c$ at the same eye spacings with $a>c$. Ask how small the largest absolute correction can be if all three corrected readings are to come from a single point at some positive range. The answer is

$$
\eta_*=\frac{|a+c-2b|}{4}. \tag{15}
$$

### Necessity

Suppose each reading is within $\eta$ of its value on the same straight line. The line’s second difference vanishes. The triangle inequality applied to the three errors with coefficients $1,-2,1$ gives $|a-2b+c|\le4\eta$.

### Sufficiency

Draw the line through the outer readings. Its middle value is $(a+c)/2$. Shift the entire line down by the signed quantity

$$
d=(a+c-2b)/4 .
$$

The new readings are $a-d,b+d,c-d$. All errors have magnitude $|d|$. The slope is still $(c-a)/(2h)<0$, so this is the line of a point at range $2h/(a-c)$ and height $E+(b+d)\,2h/(a-c)$. This proves (15).

### Try a pair of ridges

Take ranges 1 and 2 km, elevations 200 and 300 m, and eyes at 90, 100 and 110 m. The winning tangents are $.110,.100,.095$. The lower eye sees the near ridge and the higher eye the far one. The outer readings suggest a point $1{,}333\frac13$ m away. A single-point fit requires tangent errors of at least $.00125$ in the worst reading.

**Lean 4** `single_point` proves the exact tolerance for three equally spaced readings in tangent units. A hypothetical point passing this test need not exist on the ground. A common bearing and vertical alignment of the eyes are assumptions.

<a name="p76"></a>

## 76. The view up the valley

From the mapped southbound youth hostel stop, look towards the high ground on the left of the road to Kirkstone. Two very different distances contribute to one small part of the outline.

![Cross-section from Patterdale. Two peaks at 1.96 and 7.47 km line up with an apparent point 174.5 metres above the intervening ground.](figures/patterdale.png)

One modelled bearing. The black line is the view from 1.70 m above the ground. The open mark is where the other two sight lines intersect. The terrain is drawn every 50 m, with vertical exaggeration. All fits use the underlying grid.

Use British National Grid $(339853,515639)$ m, model ground height $152.389$ m. The grid bearing $174.92001^\circ$ was chosen to give a tie at the middle eye height. Recompute the whole horizon at each eye height.

| Eye above ground | Near angle | Far angle | Winner |
| --- | --- | --- | --- |
| 1.50 m | $3.272447^\circ$ | $3.268137^\circ$ | Near |
| 1.70 m | $3.266608^\circ$ | $3.266608^\circ$ | Both |
| 1.90 m | $3.260769^\circ$ | $3.265079^\circ$ | Far |

Take tangents of the winning angles before using (13). The adjacent pairs recover $1{,}956.18$ and $7{,}469.84$ m. The outer pair gives $3{,}100.43$ m. The model ground there is $156.62$ m after curvature correction. The middle sight line passes at $331.05$ m and the outer lines intersect at $331.16$ m. The apparent point is about **174.5 metres above the ground**.

**Field notebook** Try the Patterdale controls at the central tie, then shift five metres. The figures describe bare terrain along a selected ray. They do not establish what was seen on a particular day or identify the road crest as the source.

<a name="p77"></a>

## 77. Move five metres to the left

The error in the apparent height is large. The signal that tells you it is wrong is extraordinarily small.

At the tie, the endpoint intersection is just $0.117$ m above the middle sight line at 3.100 km. The intervening ground accounts for the rest of the drop. Equation (15) gives a tangent tolerance of $1.887\times10^{-5}$, locally about $3.88$ seconds of arc. Convert a small slope change $\Delta m$ to radians by dividing by $1+m^2$. The exact test uses tangents.

### Keep the bearing fixed

Step 5 m to the left, perpendicular to the ray, and reset eye height above the new ground. The far ridge wins all three readings. Step 5 m right from the original position and the near ridge wins all three. Refinding the tie at each position gives the following model output.

| Position | Range on original bearing | Local tie bearing |
| --- | --- | --- |
| 5 m left | 7.465 km | $175.00297^\circ$ |
| Original | 3.100 km | $174.92001^\circ$ |
| 5 m right | 1.960 km | $174.83107^\circ$ |

Even without stepping sideways, turning $0.001^\circ$ either side of the original tie gives about 3.564 and 2.697 km, respectively. The digits here allow a calculation to be repeated. They greatly exceed what the terrain data could justify as a field observation.

### How we searched

From 1 m to 8.5 km, interpolate the Environment Agency 1 m terrain grid bilinearly. Subtract $r^2/(2R)$ with $R=6{,}371{,}000$ m. In each cell the height along the line is quadratic, so the tangent has the form $Ar+B+C/r$. Test endpoints and interior stationary points, splitting near and far at 3.5 km. From 8.5 to 30 km an OS Terrain 50 check at 20 m steps found no higher sample. This last scan cannot certify a continuous maximum.

**Numerical only** All 383 combinations of position and bearing were compared with the source grids. The model omits trees, buildings, refraction and alignment errors. It supplies no hypotheses for the proofs and no route advice.

<a name="p78"></a>

## 78. What was already known?

### An older route to the general upper estimate

S. A. Gulevich, [*On integrability of the Banach indicatrix of a smooth mapping*](https://doi.org/10.1070/IM1985v025n01ABEH001263), Math. USSR-Izv. **25** (1985), 19–44, proves that the number of preimages of a compactly supported $C^\ell$ map from $\mathbb{R}^n$ to $\mathbb{R}^n$ belongs to $L^p$ for $1\le p<\ell$.

Apply this to smooth compactly supported extensions of $(x,y)\mapsto(x,f(x,y))$ and $(x,y)\mapsto(y,f(x,y))$, made with cutoffs equal to one on $D$. Their multiplicities dominate the counts of level contacts on vertical and horizontal cuts. By [p. 7](#p7) a cut with $m$ selected hits needs at least $m-1$ contacts. Integrating over cuts and floors in a strip of width $\delta$ and using Hölder gives

$$
\delta L_f(\delta)\ \le\ 8\delta+C_{p,f}\delta^{1-1/p}.
$$

Indeed the strip of cut coordinates and heights has area $4\delta$ in each direction. Take $p$ arbitrarily large to obtain (3). We therefore make no priority claim for that estimate. Our direct proof also keeps track of area near the pass in (2).

D. Lučić, E. Pasqualetto and T. Rajala, [*Sharp estimate on the inner distance in planar domains*](https://arxiv.org/abs/1905.07988), give geometric bounds in terms of boundary length. The present comparison varies the floor through a family of closed sets.

### A familiar observation principle

Equation (14) is a one-parameter instance of [Danskin’s theorem](https://www.oyama.e.u-tokyo.ac.jp/notes/DiffSuppFuncEnv05.pdf). For depth from motion and changing apparent contours, see R. Cipolla, [*Active Visual Inference*](https://mi.eng.cam.ac.uk/~cipolla/publications/authoredBook/1995-LNCS-Cipolla-book.pdf) (1995), chapter 2.

### What can be stable under a small change?

D. Cohen-Steiner, H. Edelsbrunner and J. Harer, [*Stability of Persistence Diagrams*](https://doi.org/10.1007/s00454-006-1276-5) (2007), bound the change of persistence diagrams for tame functions. Our hills keep the same pass height. We ask about a path and its length at the critical level itself, without assuming tameness.

I. Steinwart, [*Fully adaptive density-based clustering*](https://arxiv.org/abs/1409.8437) (2015), supplement A.1, uses the support of the measure restricted to a level set. On [p. 46](#p46), the absence of extra local maxima ensures every neighbourhood of a dry point contains a positive area strictly above the level. This explains why a map with zero area of disagreement determines even its boundary.

### The comparisons worth checking

For earlier work on descent and prices see [p. 53](#p53) and [p. 67](#p67). The question now is how fast the walking cost can grow with the same dry routes ([p. 61](#p61)). The prescribed detours, uniform repair, order of choices on [p. 38](#p38) and necessity under the full surveys on [p. 45](#p45) also merit comparison.

**Priority** These are pointers to related results and a separate deduction from Gulevich. A literature search cannot settle priority. The formal arguments do not import these results.

<a name="p79"></a>

## 79. What exactly have we established?

### The checked mathematical statements

The repository separates the statements in `lean/Claim.lean` from their proofs.

| **Result** | **Where to look** |
| --- | --- |
| Shortest trips and area | `shortest`, `rate`, `two_sides`, `below` ([p. 6](#p6), [p. 10](#p10), [p. 69](#p69)) |
| Matching observations | `all_targets`, `any_hill`, `two_hills`, `alternate`, `reversals` ([p. 17](#p17)–[20](#p20)) |
| Rare detours | `whole_bands`, `prescribed`, `same_positions` ([p. 21](#p21)–[25](#p25)) |
| Closures and catalogues | `warning`, `uniform`, `catalogue`, `template`, `continuous_case`, `selected_floors` ([p. 26](#p26)–[37](#p37)) |
| Surveys and slopes | `chosen_curves`, `slow_failure`, `spot_checks`, `actual_gradients` ([p. 38](#p38)–[43](#p43)) |
| When the tests suffice | `dry_limit`, `budget_limit`, `decides`, `still_ambiguous` ([p. 45](#p45)–[46](#p46)) |
| Every dip | `count_drops`, `dip_rate`, `shorten_all`, `both_rates`, `same_walks`, `bill_test`, `all_dry`, `all_heights_test` ([p. 49](#p49)–[66](#p66)) |
| Price per metre | `priced_walk`, `tradeoff`, `price_limit`, `priced_pair` ([p. 67](#p67)–[68](#p68)) |
| Random choices | `random_choices`, `success_bound`, `fair_guess` ([p. 47](#p47)) |
| The moving eye | `ranges`, `derivatives`, `middle`, `gap`, `harmonic`, `single_point` ([p. 73](#p73)–[75](#p75)) |

A clean extraction compiled 158 proof modules with Lean 4.24.0 and the pinned parent projects. The replay counted 861 theorem and lemma statements, including the 47 in the statement file. All 115 deliberately altered claims were rejected. The 1,135 axiom reports used only propositional extensionality, classical choice and soundness of the quotient construction.

### What still needs judgement

The result for the one-sided area bound with $\beta>1$ is checked. The example at $\beta=1$ is a written mathematical argument. The Euclidean deductions, race leg, track prices, 24-gate walk and slope bounds on [p. 44](#p44) are separate calculations. The uniform sampling bounds on [p. 48](#p48) are a written calculation. The Patterdale exercise is numerical. These parts are outside the formal checks.

ChatGPT developed the constructions, analysis, proofs, code and text under Lawrence Rowland’s direction. Separate AI readings of the questions and formal declarations checked which quantities stay fixed, which may vary, and how the distance is measured. Independent human review of the statements and proofs remains open.

**Replay** Clone [the Papers repository](https://github.com/lawrencerowland/papers/tree/main/detours/) with the other studies alongside `detours`. In `detours/lean` run `python3 -B verify.py`. See `verification.md` for the numerical and document builds.

<a name="p80"></a>

## 80. Follow the question back down the hill

How much of the original landscape can you reconstruct from a particular way of observing it?

### 1 Start with a view

[**Which ridge are you looking at?**](https://science.experimentsin.ai/skyline/) starts with Ruskin’s drawings. Turn a model hill in [Can you walk the skyline?](https://science.experimentsin.ai/skyline/essai-01/) Then try the [Patterdale view](https://science.experimentsin.ai/skyline/patterdale/) and read [*What can a skyline tell us about a climb?*](https://science.experimentsin.ai/papers/skyline/) The observer sees the greatest angle on each bearing. Those angles can belong to different ridges.

### 2 Ask how far you must descend

[**How much descent can a skyline hide?**](https://science.experimentsin.ai/skyline/essai-03/) leads to the waterline test. Raise the water in [How high is the pass?](https://science.experimentsin.ai/waterline/essai-01/) and look for the change in connectivity. Then ask [How does a pass leave a trace?](https://science.experimentsin.ai/waterline/essai-03/) The [mountain passes paper](https://science.experimentsin.ai/papers/mountain-passes/) explains why it matters how rapidly the gradient can change.

### 3 Give the surveyor more information

[**Same skyline, same areas. Same walk?**](https://science.experimentsin.ai/skyline/essai-04/) holds the area record fixed as well. Read [*Two summits, one skyline*](https://science.experimentsin.ai/papers/two-summits/). For a side question about which peaks merge, try [Who joins the pair?](https://science.experimentsin.ai/waterline/essai-02/) and the [merge trees paper](https://science.experimentsin.ai/papers/anonymous-merge-trees/).

### 4 Stop the water exactly at the pass

Try [**At 400 metres**](https://science.experimentsin.ai/skyline/essai-05/) and [*Which hill are you on?*](https://science.experimentsin.ai/papers/which-hill/) A connected patch can lack a route. A continuous route can have infinite length. Lowering the water a fraction gives the question explored here.

### 5 Return to the walk

Open [the field notebook](https://science.experimentsin.ai/skyline/essai-06/). Change the water, count every dip, price a climb, compare the two fixed hills, squeeze the contour labels, prescribe rare detours, measure the real gradient, test a survey, choose lines at random and move the observer. Download [`explore.html`](https://github.com/lawrencerowland/papers/blob/main/detours/explore.html) to try all nine experiments offline.

**Terrain credits** © Environment Agency copyright and/or database right 2022. All rights reserved. Contains OS data © Crown copyright and database right 2026. [Open Government Licence v3.0](https://www.nationalarchives.gov.uk/doc/open-government-licence/version/3/). Location © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).
