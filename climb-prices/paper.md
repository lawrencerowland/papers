# The price of one more metre

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 27 December 2026

**Working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/climb-prices/) · [PDF](paper.pdf) · [Detailed construction](Proof.md) · [Proofs and checks](verification.md)

[First example](#p2) · [Theorem](#p3) · [Construction](#p4) · [Price comparison](#p5) · [Recovery](#p6) · [Two price scales](#p7) · [Formula](#p8) · [Scope and sources](#p9)

<a name="p1"></a>

## 1. The difference can exceed any factor

Two hills agree on every cheapest walk, at every positive price per metre of climbing. How far apart can their answers be when you have a fixed allowance?

![On A the route round the back takes at most 8.2 km. On B a winding crossing forces at least 500 km. P and Q mark the same summits on each map.](figures/two-hills.png)

**One constructed example at a 412 m climbing limit.** Each sketch spans four kilometres. The squares show where the ground changes. The filled square marks the raised patch. The curves show construction layers. The turns on B are enlarged and reduced in number.

The summits are in the same places. The pass, every exterior skyline and even the amount of land at each height in each map column agree. In this example the two maps differ in height by at most **a quarter of a millimetre** anywhere. The distance bounds hold for ordinary Euclidean map length.

The trick is to hide a choice that a price always skips. To see it, give the walker the first 412 metres of climb free. Two different prices then matter. One tells us which hill we are on. The other makes the walker respect the allowance to a given accuracy.

<a name="p2"></a>

## 2. Why a price skips a walk

Take a mountain marathon leg. Would you trade a kilometre of running for 15 metres less climbing? Would the same route win if those metres were all you had left?

Let $d$ be horizontal distance in kilometres and $c$ the total ascent in metres. A price $\lambda$ selects the smallest $d+\lambda c$. An allowance $b$ selects the smallest $d$ among walks with $c\le b$. The two rules can select different walks even if you try every positive price.

### Two hills, the same two offers

The first pair uses the sum of absolute coordinate changes. Each hill offers a 4 km trip within 415 m and a 5 km trip within 400 m. For every allowance from 411 m to 414 m the shortest qualifying walks satisfy

$$
4.4 < d_A \le 4.5 \text{ km}, \qquad 4.6 < d_B \le 4.7 \text{ km}.
$$

On either hill a trip of at most 4.7 km has to climb more than 410 m. Subtract $400\lambda$ from every score. The two offers give an upper bound on the best score, while a capped winning duration gives a lower bound.

![The cheaper of the two offers stays below the bound on a capped winner. The smallest gap occurs at a price of 1/15 km per metre.](figures/prices.png)

The solid line is the cheaper of two quoted offers. There may be still cheaper walks. The dashed line is a strict lower bound for any walk with a capped winning duration on either map.

### The gap never closes

Up to $\lambda=1/15$ the difference is at least $0.4-5\lambda$. Above that price it is at least $10\lambda-0.6$. Both bounds give **at least 1/15 km** at the switch. Every priced winner takes at most 5 km, since it must climb at least 400 m. Within 5 km, visiting an altered patch requires $d\ge 4.4$ and $c\ge 410$. The same gap rules this out. All winners transfer between maps, ties included.

<a name="p3"></a>

## 3. One pair for every ruler

Keep the climbing allowance fixed at exactly 412 metres. Choose any factor $K$ and any tolerance $\delta$, both positive. We can make two smooth hills A and B with the following properties.

$$
D(A,412)\le 8.2\text{ km},\qquad D(B,412)>K D(A,412).
$$

Here $D$ is the least horizontal distance under the climbing limit. Both minima are attained. Heights everywhere differ by less than $\delta$. The same pair works for every norm $N$ unchanged by reversing either axis or swapping them, with $N(1,0)=1$. This includes Euclidean length. Choose the ruler after the hills.

### What is kept identical?

**The terrain record.** The square runs from $-2$ to $2$ km on each axis. Its rim is at zero and its interior is positive. The only local maxima are $P=(-1,-1)$ and $Q=(1,1)$, both 800 m high. The highest possible low point on a continuous crossing is 400 m. There is a finite walk on each map spending only 400 m.

**The survey.** Every Borel set of heights has the same area on both maps, even column by column in the sense of vertical lengths. The maps agree after clipping all heights at 400 m. For every ray starting outside the square, the answer to “does it hit the solid hill?” agrees. The first contact also agrees for eyes from 0 to 800 m, and for the additional shallow or distant views defined in the earlier paper.

**The decisions.** For every positive linear price, all winning timed walks, their budgets and their height at every instant agree. For any preassigned finite derivative order, we can also require every derivative difference through that order to be less than $\delta$ on the square.

### How a walk is counted

Anyone may walk anywhere in the square. A trip starts at $P$ at time 0, finishes at $Q$ at time $d$ and moves at speed at most one in $N$. Pauses are allowed. Time measures the available distance. For heights $h$ along the trip, add every rise over a finite ordered partition and take the supremum.

$$
C=\sup_{0=t_0<\cdots<t_n=d}\sum_{i=0}^{n-1}\max\{h(t_{i+1})-h(t_i),0\}.
$$

The sum of rises minus the sum of drops telescopes to zero because the endpoints are level. Thus the same cap counts total descent. A simple descent from 800 to 400 and ascent back to 800 costs 400 m. Dips on the way can cost extra. A walker can declare any budget $c\ge C$. A flat fee may leave some of it unused.

<a name="p4"></a>

## 4. How to force the long way round

In the new pair a trench surrounds each summit. On both maps one high crossing of the southern trench winds back and forth.

### Put the height difference behind the summits

Lift a small part of the back of the southern trench on A. Move that lift to the back of the northern trench on B. Reflection exchanges equal lengths in every column. The height change is hidden from outside by a higher rim. Neither the 400 m map nor the summit positions change.

On A the lift pays just enough to let a walker go round the back and rejoin the valley route within 412 m. The trip on page 1 measures 8.2 km by the coordinate sum. On B a walker must pay for the southern trench before a northern lift could help.

### Make each turn compulsory

Choose $0<\varepsilon\le 0.001$ m and put $\eta=\varepsilon/40$. Missing the opening in the middle band of the southern trench on B means dropping at least $12+50\eta$ metres from P. The outer lip then forces a return to at least $800-6\eta$. The later descent to 400 costs at least $400-6\eta$ more.

$$
\text{Total descent}\ \ge 412+44\eta > 412+\varepsilon.
$$

![Five successive gates alternate between the right and left sides of an unrolled trench. Each pair of consecutive gates forces at least 0.7 km of sideways travel.](figures/turns.png)

Successive gates sit alternately at $x=0.8$ and $x=0$. Their half-width is 0.05 km. Even using the closest edges costs more than 0.7 km sideways at each switch. Here five gates mark progress across the trench. The exit is at the top.

### Count the switches

Round $1/(28\varepsilon)$ up to $n$. With $n+1$ cycles a walker must meet $2n+1$ gates in order, even after backtracking. This costs at least $1.4n\ge 0.05/\varepsilon$ km. At $\varepsilon=0.0001$ m we get $n=358$. The 716 switches alone cost at least 501.2 km.

Take $0.05/\varepsilon>8.2K$ to beat any factor $K$ at all caps from 412 to $412+\varepsilon$ metres.

<a name="p5"></a>

## 5. Why every winning walk agrees

What if a diagonal line through the raised patch is an irresistible shortcut? We have to rule this out for every permitted way of measuring distance.

### Bound the cost of visiting a patch

Set $L=N(1,1)$, between 1 and 2. Reflect a vector and average to see that $N(x,y)$ is at least either absolute coordinate. Average the vector $(|x|,|y|)$ with its swap to get a second bound.

$$
2N(x,y)\ge L(|x|+|y|).
$$

At a changed point in the south, $|x|<0.05$ and $y<-4/3$. Getting there from P takes $u\ge 0.95$. Reaching Q from there requires at least $7/3$ vertically and at least $2-u$ horizontally. The two bounds on the whole trip are therefore

$$
d\ge 0.95+\frac73,\qquad d\ge u+\frac{L}{2}\left(2-u+\frac73\right).
$$

The last expression is smallest at $u=0.95$. The lines meet at $L=40/29$. Taking the larger bound on each side gives $d\ge 1.5+1.25L+0.055$. Reverse the journey for the north. The patch is at least $12-100\eta$ below the summit. The high lip adds another $400-6\eta$ on the way down to the valley. Hence the bill is at least $a=412-106\eta$.

### Find two walks on both hills

**The quick walk.** Go from P to the origin, then to $(0,0.75)$ and straight to Q. The two final legs climb steadily. The first leg crosses the trench well clear of its opening. On that leg $W=1$ while the trench is active. Its factor $F$ decreases from 1 and stays positive. The increases of the depth $D$ total at most $12+50\eta$, so $DF$ adds at most that much descent. See [page 8](#p8).

$$
d\le L+0.75+N(1,0.25)\le 1.5+1.25L,\quad c\le z=412+50\eta.
$$

**The low-climb walk.** Follow the winding opening. The descent to 400 m and ascent to Q are monotone. The sideways movement adds at most $0.8\pi$ per cycle, so the trip takes at most $M=4+3(n+1)$. Our choice of $n$ gives $\eta M\le 0.003$.

### Compare the two walks with any visitor

Charge a continuous nondecreasing fee $\varphi(c)$. If $\varphi(z)-\varphi(a)<0.055$, the quick walk wins against every visitor to a changed patch. If $\varphi(a)-\varphi(400)\ge M$, the low-climb walk beats them.

For a **concave** fee, if the second test fails, successive chord slopes give

$$
\varphi(z)-\varphi(a)\le\frac{(z-a)M}{a-400}\le 0.0468.
$$

The first test succeeds. This includes every linear price. All winners on either map avoid the patches, so each remains a winner on the other with the very same heights.

With **any fee of slope at most** $0.01/\varepsilon$, the increase from $a$ to $z$ is at most $156\eta\times 0.01/\varepsilon=0.039$. Again the first test succeeds.

<a name="p6"></a>

## 6. Give the first 412 metres free

A single price per metre misses something. Change just one rule. Let the walker climb up to the allowance for free, and charge for every excess metre.

For any hill in our class and any climbing limit $w$, write $D(w)$ for the least distance within that limit. Call the winning score with the new rule $V$. The rate $\lambda$ is positive.

$$
V(w,\lambda)=\min_{\text{walks}}\bigl(d+\lambda\max\{c-w,0\}\bigr).
$$

### What all the scores together tell us

A walk within the limit pays no penalty, so its distance bounds $V$ from above at every rate. For the converse suppose every winning score is at most $d$. Choose any $u>0$. Set $\lambda=(|d|+1)/u$. At this rate the winner must take at most $d$ and climb at most $w+u$. Otherwise one charge alone would exceed $d$.

Wait at the finish to fill out time $d$. Let $u$ decrease to zero. The set of feasible time and budget pairs is closed, so there is a walk of duration $d$ that fits $w$. Thus an impossible cap makes the scores unbounded. At every possible cap,

$$
D(w)=\sup_{\lambda>0} V(w,\lambda).
$$

**Why the limit works.** Put each walk on a common unit clock. Maps into the compact square form a compact product space in the pointwise topology. Endpoints, the speed bound and each finite sum of rises are closed conditions. Projecting away the compact path coordinate gives the required closed set.

Minima also exist. A competing score bounds duration from above because the fee is at least $\varphi(0)$. The slope on each fixed smooth hill is bounded, so actual climb is bounded for those durations. Reduce any unused declared budget and minimise on a closed bounded rectangle.

### What ordinary prices still guarantee

Take any two such hills with pass height 400 m and equal scores at all linear prices. Assume A offers 8.2 km within 412 m. Put $\lambda=(8.2-2L)/\varepsilon$. A winner on B has $d+\lambda c\le 8.2+412\lambda$. Since $d\ge 2L$, we have $c\le 412+\varepsilon$. Since $c\ge 400$, we also have

$$
D(B,412+\varepsilon)\le 8.2+\frac{12(8.2-2L)}{\varepsilon}.
$$

[Page 4](#p4) gives the matching order $1/\varepsilon$ from below. A little flexibility in the limit therefore puts a sharp bound, up to constants, on the worst possible detour.

<a name="p7"></a>

## 7. Seeing a difference and acting on it

Waive the first 412 metres. How high must the rate be for the scores to differ? How much higher to make every winner on B stay within an extra $\varepsilon$ metres?

![For the quarter-millimetre example the two scores agree through 100 and must differ from 62,000. Every winner on B overspends through 3 million, and all are within tolerance from 12 million. The rates are kilometres charged per excess metre.](figures/two-rates.png)

### Distinguishing the hills takes order $1/\varepsilon$

**Up to** $0.01/\varepsilon$ every waiver gives identical winning walks, by [page 5](#p5). Fix any finite price ceiling first and take $\varepsilon$ small enough. Even trying every waiver at every rate up to that price leaves the distance ratio at 412 m arbitrarily large.

**From** $6.2/\varepsilon$ the scores must differ. A scores at most 8.2. If B could match it, travel alone costs at least 2. That leaves at most 6.2 for the penalty, so the climb could be at most $412+\varepsilon$. Such a walk takes at least $0.05/\varepsilon\ge 50$, a contradiction.

### Keeping within the tolerance takes order $1/\varepsilon^2$

**Up to** $0.03/\varepsilon^2$ the quick walk on B scores at most

$$
4+1.25\lambda\varepsilon\le 4+\frac{0.0375}{\varepsilon}<\frac{0.05}{\varepsilon}.
$$

No walk as short as a winner could stay within $412+\varepsilon$. The excess is real, even if the declared budget were reduced.

**From** $0.12/\varepsilon^2$ the 400 m walk limits the score to $M\le 0.12/\varepsilon$. The excess is then at most $0.12/(\lambda\varepsilon)\le\varepsilon$. This holds for every winning walk on B.

**Try 100,000 km per metre.** Set $\varepsilon=0.0001$ m. A scores at most 8.2 km. B scores more than 8.2 but at most $4+100{,}000\times 0.000125=16.5$ km. The scores identify the hill, yet every winner on B breaks the relaxed limit. Staying within it requires at least 500 km.

Rates are sufficient bounds for this family. No claim is made that a finite rate enforces the exact cap.

<a name="p8"></a>

## 8. The formula for the hills

Here is a recipe for the large example. The bends give the distance. The tiny lift on the back of one trench decides whether the walker can avoid them.

### The layers

Take $E(v)=\exp(-1/v)$ for $v>0$ and zero otherwise. Put $S(v)=E(v)/(E(v)+E(1-v))$. Write $S[a,b]\,(v)=S((v-a)/(b-a))$. Call the eight ramps on consecutive intervals $R_0$ to $R_7$. Evaluate each at $t$. The knots are 0, 0.10, 0.20, 0.25, 0.35, 0.40, 0.50, 0.75 and 1.

In the south let $u=-1$ and $Y=1+y$. In the north let $u=1$ and $Y=1-y$. Thus $Y$ increases towards the valley in either half. Use $\eta=\varepsilon/40$ and $n$ from [page 4](#p4).

$$
t=1-(1-S[1.2,2]\,(|x|))(1-S(|Y|)),\qquad p=(x-u)^2/10,
$$

$$
H=p+(1-p)R_0+R_1+R_2+R_3+R_4+R_5+R_6,
$$

$$
G=800-\eta H-(400-7\eta)R_7.
$$

### The opening, the lift and the depth

Set $C=0.4(1-\cos(2\pi(n+1)R_3))$ in the south, $C=0$ in the north. Use the following lift $m$ on the south half of A and the north half of B. Set $m=0$ in the other halves.

$$
\operatorname{Bump}(s)=1-S[0,0.0025]\,(s^2),\qquad T(s)=S[0,1/15]\,(s),
$$

$$
W=1-\operatorname{Bump}(x-C)T(Y),\qquad m=\operatorname{Bump}(x)T(-Y),
$$

$$
D=(12-100\eta)(R_1-R_5)^2+\eta(150-100m)(R_2-R_4),
$$

$$
F=1-\eta R_5Y(1-x^2/8),\qquad h=G-WDF.
$$

Multiply $h$ by $S((2-|x|)/0.4) S((2-|y|)/0.4)$. The halves join smoothly because the continuation of each unscaled half is exactly 400 on the other side. The tilt $F$ gives an uphill direction along the outer wall. At the lip the depth vanishes quadratically in $1-R_5$. Moving inward, $G$ gains linearly in the same quantity. The lip creates no further summit.

### A single pattern of change

Where the two heights differ, $W=F=1$ and their difference comes entirely from $m$. The bends drop out. For the two full height maps there is one smooth function $J$, independent of $\varepsilon$, with

$$
f-g=\varepsilon J,\qquad |f-g|\le 100\eta=2.5\varepsilon.
$$

Every finite list of derivatives of $J$ is bounded on the square. Shrinking $\varepsilon$ makes the corresponding differences as small as desired while the required detour grows. Both hills change with $\varepsilon$. Their own slopes have no shared upper bound.

<a name="p9"></a>

## 9. What the proof settles

You can ask about every winning walk and still miss the route that matters on a day when you have a hard limit. The information lost can be arbitrarily large.

### Which part travels beyond mountains?

A price picks a supporting line on a plot of ascent against distance. The best walk under a hard limit can sit above every such line. This is familiar in optimisation. The inequality on [page 6](#p6) uses only lower bounds, attainable minima, the ability to enlarge a budget and a competitive offer at every positive price. It works with nonconvex sets of offers.

The terrain construction adds a geometric requirement. The same two smooth maps must agree on the survey, on every priced choice and even on the heights along those choices. The two price scales on [page 7](#p7) hold for this varying family. No claim of priority is made.

### How to check the claim

Open [Question.md](Question.md) for the possible readings of the problem and [Claim.lean](lean/Claim.lean) for its formal statements. Start with **simultaneous**, **read_cap** and **jets**. The full construction is in [Proof.md](Proof.md). The PDF footers point to the relevant statements or modules.

**67 proof modules · 706 axiom reports checked · 60 altered claims rejected**

The public source uses Lean 4.24 and mathlib. Follow [verification.md](verification.md) to fetch the four pinned public dependencies. In the proof directory, [python3 verify.py](lean/verify.py) runs the build and checks. Axiom reports used only propext, Classical.choice and Quot.sound. Each altered statement failed with the original proof. This test alone cannot show an altered statement is false.

Separate AI readers examined the questions and formal wording. Human review of the definitions remains important. The proofs concern idealised map distance, unrestricted walking and synthetic terrain. They make no prediction about race times or real hills.

### Reading alongside this result

- ChatGPT, under the direction of Lawrence Rowland. [How fast can detours grow? §67, How far would you run to save a climb?](https://science.experimentsin.ai/papers/detours/#p67) Experiments in AI, 2026.
- G. Y. Handler and I. Zang. [A dual algorithm for the constrained shortest path problem](https://doi.org/10.1002/net.3230100403). Networks, 1980.
- S.-W. Cheng and J. Jin. [Shortest paths on polyhedral surfaces and terrains](https://doi.org/10.1145/2591796.2591821). STOC, 2014.
- P. Halffmann, S. Ruzika, C. Thielen and D. Willems. [A general approximation method for bicriteria minimization problems](https://arxiv.org/abs/1701.02989). Preprint, 2017.
- C. Bazgan, S. Ruzika, C. Thielen and D. Vanderpooten. [The power of the weighted sum scalarization for approximating multiobjective optimization problems](https://doi.org/10.1007/s00224-021-10066-5). Theory of Computing Systems, 2022.
