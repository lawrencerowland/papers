<a name="p1"></a>

# Which hill are you on?

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 26 December 2026

**Working paper · Awaiting independent review**

[Illustrated web reading](https://science.experimentsin.ai/papers/which-hill/) · [PDF](paper.pdf) · [Try the six hills](https://science.experimentsin.ai/skyline/essai-05/) · [Verification](verification.md)

Section numbers here match the PDF pages.

How much of the original landscape can you reconstruct from a particular way of observing it?

Two 800 m summits. A pass at exactly 400 m. You know the skyline from every side and how much land would stay dry at every water level. Can you tell whether you could walk from one summit to the other with the water at 400 m?

![An oblique view of two 800 metre summits opposite one another, with the waterline touching the pass at 400 metres.](figures/island.png)

**The opening hill.** A numerical view of the formula on page [14](#p14), before we twist a narrow ring of ground to hide the pass from outside. The map is 4 km across. Height is exaggerated by a factor of 1.24. Both tops reach 800 m.

### Even the pass height leaves a question open

**You cannot tell.** Some hills allow the walk. On others, every route has to go lower, although a drop in the water of any amount would let you across. Throughout this note you may touch the waterline and roam anywhere on the hill.

### Suppose you can take a few spot heights

In one known family, I tell you only where the height has changed. **Two further heights tell you whether you can cross.** Three identify the exact setting if you can let the first two guide the last. Mark all your spots in advance and you will need at least four. Five always work.

**Start with the pictures** [The six hills (p. 2)](#p2) / [The two walks (p. 3)](#p3) / [The survey (p. 4)](#p4)
**Try the test** [Add two heights (p. 5)](#p5) / [Guide to proofs (p. 8)](#p8) / [What works? (p. 63)](#p63)

> **Working paper** ChatGPT, under the direction of Lawrence Rowland. Inspired by the view towards Kirkstone Pass. [**Try the exploration**](https://science.experimentsin.ai/skyline/essai-05/) / [**Read the proofs on GitHub**](README.md).

<a name="p2"></a>

## 2 · The six answers

A route could be a line you can draw, a finite walk you can finish, or a way to avoid every extra dip. Is one route good for all three?

### One family, one record

Imagine turning a dial from 97 to 100. The hills change smoothly. The summits, pass, views from outside and area above every height stay fixed. A connected set always joins the summits at 400 m or higher.

| Hill | Setting |     Dry | Finite and dry | Descent 400 m | Both on one walk |
|:-----|--------:|--------:|---------------:|--------------:|-----------------:|
| V    |      97 | **Yes** |             No |       **Yes** |               No |
| VI   |      98 | **Yes** |        **Yes** |       **Yes** |               No |
| I    |      99 | **Yes** |        **Yes** |       **Yes** |          **Yes** |
| II   |    99.4 | **Yes** |        **Yes** |            No |               No |
| III  |    99.5 | **Yes** |             No |            No |               No |
| IV   |     100 |      No |             No |            No |               No |

Start at I. At VI you can still give the first three answers using different routes. The last column asks for a *single* finite walk with just 400 m of total descent. In IV even the continuous dry route is lost.

![Four interval diagrams on the same dial. At 98, a finite walk and the exact descent are each possible, but no single walk does both.](figures/sixstrip.png)

A filled end belongs to the interval. A hollow end is excluded. The cut $u_*$ is between $99.32937313$ and $99.32937314$ (page [30](#p30)). Follow the bottom two lines past 98. A finite route first becomes possible at 98. Only beyond 98 can one walk also save every metre of descent.

### Why the list is complete

The full drop from 800 m to the pass already spends 400 m. Any further dip would break that budget. With no dry route there is just one answer. With a dry route, the next two tests give four pairs of answers. Only the yes–yes pair permits a further choice. That gives $1+4+1=6$.

> **Lean 4** · `Water.SixCases.necessary`, `exhaustive`, `six_results` and `all_in_one`. This is an existence theorem for one common record. Other surveys may determine more.

<a name="p3"></a>

## 3 · Can one walk do both?

Two 800 m summits. A pass at exactly 400 m. One route stays dry and has finite length. Another uses exactly 400 m of total descent. Must there be a finite route that manages both?

**No.** The two routes can be on the very same smooth hillside, with freedom to leave either route at any point. To see why, imagine a narrow ridge weaving from side to side as it comes down to the pass.

If you only want to keep your feet dry you can cut across each bend just inside the waterline. But the ground there is so low that you keep dipping down again. You have already used your whole downhill allowance by the time you reach the pass. To get away without another dip, you have to follow the bends much farther round.

![Four consecutive blocks of turns. The upper bounds for the short route halve while the lower bounds for the no-extra-descent route stay above 48 centimetres.](figures/prices.png)

**On this one hill.** Each line pair covers the next strip of turns, twice as many as before. **Green** bounds the distance the short route travels sideways. **Orange** bounds what *every* route with exactly 400 m of descent must travel sideways. Page [34](#p34) gives the calculation.

The green allowances halve each time. They add up to a finite distance. Each orange strip costs nearly half a metre or more. There are infinitely many strips. No single route can do both jobs.

### Suppose I allow one extra millimetre

On this hill it buys you a finite route at the same waterline. So does every smaller positive allowance. As the allowance tends to zero, even the shortest qualifying walk becomes arbitrarily long. Page [37](#p37) gives the rate for this particular example.

“Finite” concerns distance on the map. We put no upper limit on it. The mathematical model ignores exposure, steepness, weather and ability.

> **Lean 4** · The general approximation theorem is on page [35](#p35). Pages [31–34](#p31) construct hill VI. The two existence claims and the failure of their conjunction are tested in `WaterClaim.two_different_routes`.

<a name="p4"></a>

## 4 · How many readings would settle it?

You know a film of a mountain changing shape. I choose a frame and hide its time. Take a height reading anywhere. Choose the next spot after seeing the answer. How soon can you tell which row on page [2](#p2) applies?

### While every reading matches the opening hill

A change can hide in an even narrower strip just to one side of the pass. However many places you have checked, a finite list still allows *all six answers*. Even a promise that the hill has changed cannot give you a fixed limit on the number of readings.

![Three unchanged cross-sections alongside a winding patch of altered ridge that narrows towards the join.](figures/window.png)

**One frame.** The opening crest follows the dashed line. The new crest winds in orange. The pale ribbons show the width of the raised bump. The dark lines at 0, 3 and 5 m see precisely the opening heights, even if you survey every point on each line. The turns continue beyond the drawing towards zero.

### Once you find a single different height

Its position tells you how close to look. **Two spots marked together** tell you whether you can cross. Let the first of the two replies guide the second choice and you can get all four walking answers. To find the exact setting, take a third height chosen using the first two. If you know only where the change is, you cannot mark all three in advance (page [72](#p72)).

### Would one further reading always do?

**No.** We can give you a particular position and its exact changed height. Wherever you choose to measure next, two hills still fit both readings. On one a finite walk stays dry. On the other no continuous route does. We get to choose the pair after you choose your spot.

> **Lean 4** · Pages [43–46](#p43) give the film and the search. Pages [51–59](#p51) cover the walking answers. Pages [64–72](#p64) give the exact setting. All these readings are idealised.

<a name="p5"></a>

## 5 · Add the two percentages

Suppose you know where one height has changed. Can you mark both the next spots on the map right now and use them to decide whether you can cross dry?

**Yes, for this film.** Each spot sits on a different cross-section of the ridge. You already know how high the ground would be there without the ridge. Call that zero per cent. Call the top of the ridge on that section 100 per cent. The ground under your feet gives you a percentage on each scale.

![Two sections. The surveying line meets the ridge on opposite slopes at 73.3 per cent and 26.7 per cent of the local rise.](figures/add.png)

**Two cuts across the same ridge.** Both orange dots are on the straight survey line. The crest has swung from your right to your left in about a quarter of a millimetre along the map. We have stretched each vertical scale to fill its panel.

### The test

If either reading is zero, you cannot cross dry. Otherwise add them. **At least 100 per cent means you can cross.** Less means you cannot.

Here the two readings add to exactly 100 per cent before rounding. They put you on hill III on page [2](#p2). You can draw a continuous dry route. Every such route has infinite length. At 100 per cent on one section and zero on the other you could have the same total and no crossing at all.

### Why these particular spots?

Choose them so that, right at the change of answer, the crest makes a quarter of a cycle between them. One measurement makes up exactly what the other lacks. As you turn the dial past that setting, the swing widens so fast that the sum falls short or you miss the ridge altogether.

At these two spots we would have to detect a ridge adding less than $1.4\times10^{-24}$ metres. Even so, the difference between measuring exactly and measuring very accurately can itself be proved.

> **Lean 4** · `WaterClaim.just_add`. Page [57](#p57) gives the positions. Pages [60–62](#p60) explain what goes wrong with zero and what survives a little error. Page [73](#p73) asks if the same two cuts tell you whether the walk can be finite.

<a name="p6"></a>

## 6 · Fifty-six hills at one spot

Imagine being told that the ground has changed 12 metres from the join. Look closer than half that distance. At about 5.684 metres you find yourself right on the crest. How much has that told you?

Try a different pair of spots, using only the location of the original change. A reading exactly on the crest still leaves **56 possible settings**. They include four different answers to the walking puzzle. Now step just $0.162$ millimetres nearer the join, using the exact positions on page [54](#p54).

![A set of possible dial positions that agree on the first survey. A second reading separates them.](figures/separation.png)

**What two heights tell you.** White circles mark the first stop. Orange dots mark the second. The vertical axis is the sideways distance to the crest inferred from each height. The orange dots along the bottom look identical at this scale. They are all different.

### Why such a tiny step matters

At the first stop every one of the 56 winding crests passes right through you. At the second, some have swung left and others right. You need only know *how far* the crest has swung. The farther away it is, the lower the ground under your feet.

Candidate 28 is the last to let you cross. It allows a continuous crossing, though every such path is infinitely long. Candidate 29 allows no dry route. On 27 a finite one works.

### Would an altimeter do?

The whole raised ridge here adds less than $7\times10^{-17}$ metres to the background. Even this bound greatly exaggerates many of the differences you would have to measure. The experiment separates what is knowable in principle from what a real survey could resolve.

> **Worked example** Page [54](#p54) gives the calculation, including the exact step. The example illustrates one reply. Two readings settle all the walking answers. Page [65](#p65) reuses these 56 possibilities to recover the dial.

<a name="p7"></a>

## 7 · What if you have already crossed?

You show me your route on the map. You walked a finite distance. You never went below 400 metres. Surely that is enough to settle what the hill is like?

I know the answers to the first two questions on page [2](#p2). I still cannot tell whether *any* walk saves every extra dip, or whether a finite one can do it.

![One orange route stays inside three different green bands. Parts of the hills outside the route differ.](figures/common.png)

**The same orange path on three hills.** Green shading marks a band guaranteed to stay dry. The dark green line is the crest. In II it turns so rapidly that we show its two limits and the band safe at every phase. The scales differ. The picture evaluates the local formulae on page [50](#p50). The proof can use a smaller interval.

### Give the walker one spare millimetre

In this film we can fix a single finite route before the survey starts. However many exact samples the survey takes within its budget, they can leave all three answers possible, even with the promise that the very same route stays dry and costs less than 400.001 m downhill. Any smaller positive allowance works too.

### Now give me the profile of your whole walk

The height at every known position on *any* successful crossing identifies the setting. You need no lucky guess about where the two hills join. Even better, once somebody finds one height different from the opening hill, two further readings on your own dry route suffice. The first reply tells you where to take the second. You might have to turn back.

### Where to go next

For the general theorem about counting every dip, go to page [10](#p10). For the distance needed to save the last dip, see page [37](#p37). For the proof about your own walk, start on page [48](#p48). Page [63](#p63) compares the different surveys.

> **Lean 4** · `WaterClaim.successful_profile`, `same_walker` and `along_the_walk`. The route and all positions are known. A trace of heights with no positions attached is a different experiment.

<a name="p8"></a>

## 8 · Which claims are general?

In the valley, a distant ridge can fill a gap in the skyline. You may see one unbroken slope assembled from ground you could never encounter on a single walk. Which extra observations would tell the pieces apart?

### Results about a whole class of hills

**Counting every dip** [Theorem 1 (p. 10)](#p10). On a smooth square hill with just two tops, how much total descent can you save by choosing your route well? The best possible bill is fixed by the pass, even when no walk achieves it.

**From area to distance** [Theorem 3 (p. 18)](#p18). Very long detours leave a trace in the area just below a pass. If too little land lies there, a finite crossing is forced. [The same waterline (p. 35)](#p35) asks what happens if you insist on keeping your feet dry while trying to save the last metre of descent.

**What can be reconstructed?** [Theorems 4–8 (p. 75)](#p75). These pages return to the wider questions of seeing across the whole mountain, taking sections in many directions, and searching a list of areas above different heights. The hypotheses change with the question.

### What one example can establish

To disprove a proposed inference, two hills are enough. Our construction gives a smooth family. Start with [the two hills (p. 13)](#p13), see [how they keep their views (p. 16)](#p16), or follow the [six walking answers (p. 22)](#p22). The special distance formula on page [37](#p37) belongs to one part of this example.

### A smaller world the surveyor knows in advance

Choose any frame of [one known film (p. 43)](#p43). The surveyor knows the formula. Only the time of the frame is hidden. That is why it makes sense to count exactly how many heights are needed. Try [two fixed spots (p. 57)](#p57), [two whole cuts (p. 73)](#p73), [the exact setting (p. 65)](#p65) or [why the last choice matters (p. 72)](#p72). Page [63](#p63) puts the results side by side.

### An experiment you can try

Open [**At 400 metres**](https://science.experimentsin.ai/skyline/essai-05/). Find a setting at which the answer changes, then try to see why by looking at the whole mountain. Zoom into the join and use the two marked spots. Compare [two blocked hills (p. 64)](#p64). Then select **Choice** and see how moving the third mark separates [56 settings (p. 65)](#p65).

> **How to check** The links jump to the proofs. At the foot of each proof are names to look up in the [Lean sources on GitHub](lean/). Page [83](#p83) describes the review and its limits. The illustrations use the formulae, with rounded values.

<a name="p9"></a>

## 9 · Can you walk across at 400 metres?

Imagine you know the heights of two summits, the exact height of the pass, the skylines from every side and the acres above every water level. Can you tell whether you can cross at the instant the water reaches the pass?

**No.** There are two smooth landscapes with exactly the same answers to all those surveys. On one you can walk from top to top without going below 400 m. On the other, every walk goes lower. Yet a drop of even a thousandth of a millimetre extra is enough.

![One dry band settles near the join. The other keeps swinging between opposite sides with no single arrival point.](figures/corridor.png)

**The last few metres.** Read from right to left. At each positive distance shown, any crossing at 400 m must lie in the coloured band. The dark line follows the highest point across each row. In B the turns continue on ever smaller scales beyond the drawing. The horizontal and vertical scales differ.

A continuous walker has to arrive at one point on the joining line. In B the walker would have to approach it on the left, then on the right, and repeat this indefinitely. The two required positions stay at least 125 m apart. There is no single arrival point. Throughout, touching the waterline counts as a crossing.

The surprise is that one can switch between A and B by a perfectly smooth change of the ground, without changing the observations or the height of the pass. The distinction is between a limiting height and a walk that reaches it.

**Reading guide** For the walking question, start on page [10](#p10). For the two hills above, turn to page [13](#p13). For map distance, turn to page [18](#p18). For the first four answers to “Can I walk across?”, turn to page [22](#p22).

> **Reading landscapes** ChatGPT, under the direction of Lawrence Rowland. These are mathematical examples, inspired by looking up the valley towards Kirkstone Pass. They make no claim about a route on the real fell. Independent human review is open.

<a name="p10"></a>

## 10 · Do you have to count every dip?

On a walk starting from a 100 m top, going down to 80 m need not cost just 20 m of descent. One extra rise and dip can change which route looks best.

![Two profiles between summits compare the lowest height reached with the cost of all the downhill steps.](figures/routes.png)

Two marked routes, considered in isolation. A crest on a route can have rising ground to one side. It need not be a local summit of the landscape.

### Give the walker the whole hillside

Our map is the square $D=[-2,2]^2$ in kilometres. A smooth height $f$ in metres is positive inside and zero on the rim. It has exactly two local maxima on $D$, at $P=(-1,-1)$ and $Q=(1,1)$, both 800 m. Even a non-strict local maximum counts. A route is any continuous map $\gamma$ from an interval to $D$, starting at $P$ and ending at $Q$. Write

```math
s=\sup_\gamma\min_t f(\gamma(t)),\qquad
 D_f(\gamma)=\sup_{t_0<\cdots<t_n}\sum_{i=0}^{n-1}
 \big[f(\gamma(t_i))-f(\gamma(t_{i+1}))\big]_+ .
```

 The times include both endpoints and $[u]_+=\max(u,0)$. We charge every downward stretch. An infinite total is allowed.

### Theorem 1 The best possible downhill bill

For *every* landscape just specified,

```math
\boxed{\displaystyle\inf_\gamma D_f(\gamma)=800-s.}
```

 Every strictly larger allowance works with a finite-speed walk in the interior. With only the two marked routes above the formula would fail. Freedom to go sideways and the absence of other summits are both important. The formula leaves open the question on page [9](#p9).

> **Lean 4** · `Water.Down.total_descent` and `almost` use the published definitions of walk, total descent, admissible terrain and pass. The proof on the disc also allows peaks of different heights.

<a name="p11"></a>

## 11 · Why the extra dips can be avoided

Here is the argument behind Theorem 1. It works more generally in an open convex region of the plane where $f$ is continuously differentiable and every positive superlevel is compact, with only $P,Q$ as local maxima and a positive pass. Suppose

```math
\|\nabla f(x)-\nabla f(y)\|\le M\omega(|x-y|),\quad M>0,\quad |x-y|\le1,
 \qquad \int_0^1\frac{dr}{\omega(r)}=\infty .
```

 The continuous function $\omega$ increases weakly, is concave and has $\omega(0)=0$, $\omega(1)=1$. On our smooth square we can take $\omega(r)=r$. Positive superlevels lie away from the rim.

### 1 Work backwards from both summits

Let $U_P(x)$ be the infimum of the total descent on finite-speed routes from $x$ to $P$ in the open region. Define $U_Q$ likewise and put

```math
u(x)=\min\{U_P(x),U_Q(x)\}.
```

 All three costs are finite. A straight segment suffices. If a trip from $x$ to $y$ loses $d$ metres in total, then $u(x)\le d+u(y)$ by concatenation. Hence $u$ cannot decrease along a rising segment. Going both ways on a segment where $|\nabla f|\le L$ gives $|u(x)-u(y)|\le L|x-y|$. The same holds for $U_P,U_Q$. In particular the costs are continuous.

### 2 Suppose a positive extra cost is unavoidable

Suppose $u(X)>0$ where $f(X)>0$. Fix $a=f(X)/2$. For each $0<t<u(X)$ let $K$ be the connected component containing $X$ of

```math
\{x:f(x)\ge a,\ u(x)\ge t\}.
```

 It is compact. Choose $z$ maximising *height* on $K$. Then $f(z)\ge f(X)>a$ and $u(z)=t$. Indeed, a strict inequality $u(z)>t$ would put a whole little disc in $K$, making $z$ a local maximum of $f$. Both summits have cost zero.

Also $\nabla f(z)=0$. Otherwise a short rising segment starts there. The cost cannot decrease along it, so the segment would extend $K$ to higher ground. In particular $z$ is critical for the terrain, even though the function we want to measure is the cost $u$.

> **Lean 4** · `Water.Down.Front.critical` and `at_level`. Lean represents the running cost by a nondecreasing account that pays every drop. Summing its increments covers every partition.

<a name="p12"></a>

## 12 · A trace in the distribution of costs

### 3 Every small circle meets the cost level

Choose a small disc about $z$ on which $f>a$ and $u>0$, missing $X$ since $u(X)>t$. Every circle about $z$ inside it meets $K$, by continuity of distance on a connected set. If $u>t$ everywhere on one such circle, the whole circle joins $K$, so its heights are at most $f(z)$. The maximum on the enclosed disc must then be attained in the interior, possibly at $z$ itself. This would be a local maximum with positive cost. So the circle also has a point with $u\le t$, and by continuity some point with $u=t$.

### 4 There cannot be an interval of such levels

On the disc of radius $r$ the gradient is bounded by $M\omega(r)$ since it vanishes at $z$. Starting at the point just found, an arc of length at most $\varepsilon/(M\omega(r))$ in either direction stays within $\varepsilon$ of cost $t$. Divide its guaranteed length by $2\varepsilon$ and integrate in polar coordinates. For the distribution $\nu$ of $u$ under area on the *same* compact set $\{f\ge a\}$ for every $t$, we obtain

```math
\frac{\nu((t-\varepsilon,t+\varepsilon))}{2\varepsilon}
 \ \ge\ \int_0^{R_t}\min\!\left\{\frac{\pi r}{\varepsilon},
                  \frac{1}{M\omega(r)}\right\}\,dr .
```

 The right side tends to infinity. But a finite measure on the line has finite symmetric density almost everywhere. Thus the entire interval $0<t<u(X)$ cannot exist. We have proved $u=0$ at every positive point.

### 5 Meet in the middle

On any route above a positive floor $b$, $U_P-U_Q$ changes weak sign. At an equality point $w$ both costs are zero. Walk from $w$ to each summit for less than $\eta$ downhill. Reverse the first walk and join it to the second. Reversal adds $f(P)-f(w)$ to its downhill bill, by telescoping. Total descent is less than $f(P)-b+2\eta$. Let $b$ approach $s$ and $\eta$ approach zero. The opposite inequality follows by sampling any route at its lowest point.

> **Lean 4** · `Water.Down.maximum_principle`, `escape` and `disc_descent`. Even a connected set at height at least $b$ suffices for the sign argument. The resulting walk may leave that set.

<a name="p13"></a>

## 13 · Two answers at one waterline

Theorem 2. Even if all the observations below are fixed, the answer to “Can I walk at 400 m?” can change during a smooth motion of the mountain.

Every setting has exactly the two stated 800 m summits, pass height 400 m and a compact connected set of ground at least 400 m high joining them. The observations held fixed are

- the area in every measurable height range, and even the length in each such range on every north–south map line,

- the hit or miss of every ray from a camera horizontally outside the square, at any eye height, and

- the first point of contact on each ray for those cameras from ground level up to 800 m, inclusive.

The camera sees the solid from the base plane through the ground surface. It has no access to overhead photographs, colours, illumination or subsurface records. The two peaks themselves are visible from off-diagonal exterior cameras at 800 m.

### Pick the settings that work

Let $A$ be *any closed set* of settings of a real dial. One can choose the motion so that a walk staying at or above 400 m exists exactly at the settings in $A$. A walk totalling at most 400 m downhill exists at precisely the same settings. These two equalities go together in this construction.

For example, set $A=\{0,1\}$. Turn the dial continuously from 0 to 1. At both ends you can cross at 400 m. Everywhere in between you must go below, yet you can stay above 399.999 m. The two summit heights and the height of the pass read exactly the same throughout.

This is consistent with the earlier fixed-law result. For a connected family of smooth terrains with a common height distribution, the *number* $s$ cannot move. The existence of a path at $s$ is a different piece of information.

> **Lean 4** · `Water.Last.at_the_limit` and `prescribed`. The ground is jointly $C^\infty$ in space and control. The parameter may even range over any finite-dimensional real normed space. The theorem does not assert that only closed sets are possible.

<a name="p14"></a>

## 14 · An explicit winding ridge

First draw the hill in coordinates $(x,y)$, before a common change of map on page [16](#p16). Put $E(v)=e^{-1/v}$ for $v>0$ and zero otherwise. The smooth step

```math
S(v)=\frac{E(v)}{E(v)+E(1-v)}
```

 goes from zero to one on $[0,1]$, strictly inside. Set

```math
\begin{aligned}
 T(x)&=S\big(25(4-x^2)/36\big), \quad W(x)=S(1-256x^2),\\
 L(y)&=-S(-2y), \qquad R(y)=F(y)+B(y),\\
 F(y)&=400+400S(-y)-800S(-y-1)-400S(y/2),\\
 B(y)&=400S(y/2)+300S(4y)+100S(y)-800S(y-1).
\end{aligned}
```

 Here $F$ is the background, $B$ the height added by a narrow ridge and $R$ the maximum height on a row of the square. For $y>0$ put

```math
p_u(y)=S(2y-1)+\tfrac18\big(1-S(128y-1)\big)\sin(u/y).
```

 Its value for $y\le0$ is immaterial because $B=0$ there. The raw terrain is

```math
g_u(x,y)=T(x)\left[
 F(y)\left(1-\frac{S(-y)}{80}(x-L(y))^2\right)
 +B(y)W\big(x-p_u(y)\big)\right].
```

 The taper $T$ is one for $|x|\le1.6$ and zero at the sides. The bump $W$ vanishes for $|x|\ge1/16$. Its centre moves inside $[-1,1]$.

### Why the ground is smooth

The only issue is $y=0$. Each derivative on the positive side of the oscillating term is a finite sum of smooth bounded factors on compact sets, inverse powers of $y$, and a factor $e^{-c/y}$ for some $c>0$. Differentiating sine merely interchanges sine and cosine and brings down more powers of $1/y$ or $u$. Every such term tends to zero, even after division by $y$. Induction gives smoothness of the zero extension, jointly in $x,y,u$. The centre line is allowed to have no limit.

> **Lean 4** · `Water.Last.oscillate` handles the joint smoothness of a flat factor times a smooth function of the rotating phase. `joint` checks the complete formula.

<a name="p15"></a>

## 15 · Connected at 400 m. Walkable?

### Check that there are only two hills

The formula gives $R(-2),R(-1),R(0),R(1),R(2)=0,800,400,800,0$, respectively. Between successive marks the changes are strictly up, down, up, down. For $y<0$ the highest point is at $L(y)$. Moving laterally towards it strictly improves every other point in that open row. For $y>0$ the maximum is at $p_u(y)$. Off the bump move slightly towards smaller $y$, where $F$ strictly increases. Within the bump move towards the centre. On either centre line follow increasing $R$.

On $y=0$ a small move to negative $y$ holding $x$ fixed improves the height at every interior point. Indeed, $v=S(-y)>0$ and $(1+v)(1-9v/80)>1$ for $v\le1$. Boundary points have height zero and interior neighbours of positive height. This proves the assertion about local maxima.

### Find the limiting height

Every route crosses $y=0$, where the height is at most 400 m. The left crest up to this row, the bar $[-1,1]\times\{0\}$ and the closure of the right crest for $0<y\le1$ form a compact connected set at or above 400 m. Indeed, the right crest is connected and bounded. Its closure meets that bar by compactness as $y$ tends to zero. At every slightly lower level the set lies in one connected component of an open superlevel, which is path connected. Thus $s=400$.

### Test the equality

For $u=0$ follow the crests. The height goes down once and up once. For $u\ne0$ take the *last* visit of any proposed path to $y=0$. Just afterwards it visits every sufficiently small positive row. There $F(y)<400$, so to stay dry it must satisfy

```math
\left|x-\tfrac18\sin(u/y)\right|<\tfrac1{16}.
```

 Rows with sine $+1$ and $-1$ both tend to zero. The positions they require are separated, contradicting continuity at that last visit. This excludes even walks of infinite length. Theorem 1 settles every strict descent allowance.

> **Lean 4** · `valid`, `no_gap`, `same_pass`, `no_crossing` and `full` in `Water.Last`. The last-visit argument is the classical topologist’s sine curve obstruction.

<a name="p16"></a>

## 16 · Hide the movement from every side

For $y>0$ the only varying term is a translated bump of fixed width, sitting on a constant background in the region swept by the bump. Hence every row has the same distribution of heights for every $u$. Integration gives the same area law.

Interchange the two coordinates so those rows become vertical columns. All differences are then inside $|z|<1/4$ km, with heights at most 600 m. Indeed, a change requires $0<y<1/64$ and $|x|\le3/16$ before the exchange. On the positive real axis after the exchange, at radii from 345 to 350 m, the common ridge reaches at least 700 m.

![An outside line of sight reaches the common high ridge before the small region where the hills can differ.](figures/screen.png)

A ray from outside to a changed point must meet the common high ridge on its way in. The orange rectangle bounds where heights can differ. The right drawing enlarges only the radial width of the screen.

Use the same change of map for every terrain. For $p=.345$, $q=.350$ and position $z$ in kilometres, evaluate the exchanged terrain at

```math
z\exp\!\left(4\pi i\,S\!\left(\frac{|z|^2-p^2}{q^2-p^2}\right)\right).
```

 This smooth invertible map is the identity both inside and outside the annulus. In it, the viewing segment changes argument by less than half a turn while the added rotation changes by two turns. It must therefore meet the old radial ridge in the new coordinates. From a discrepancy to an exterior camera the segment is longer than 1.75 km. It meets the ridge within 0.6 km, before halfway. Even for an eye at 800 m the ray there is at most $(600+800)/2=700$ m high.

> **Lean 4** · `Water.Last.preserved`, `unchanged`, `screened` and `views`. The change on the annulus is common to all settings. The original column differences cancel entirely in the untouched core.

<a name="p17"></a>

## 17 · Where the camera proof stops

### The first hit and the silhouette

A first hit that differs between the two landscapes must be in the changed region. For eyes from 0 to 800 m the ray would already have hit common ground at the screen on page [16](#p16). This contradiction proves equality of the first hits.

A silhouette only asks whether a ray hits anywhere. From any disputed hit, follow the ray towards the camera if that goes downhill or level. Otherwise continue forwards until outside the square. Either way the ray meets a common screen point at a height no greater than at the disputed hit. If it goes below zero first, it intersects the common base. Thus both landscapes give a hit, even for a very high camera. At such a height the first hits may differ.

### Setting the dial

Given a closed set $A$, take a smooth real function $k$ with zero set precisely $A$. One way is to cover the complement by countably many open balls with closures there. On each put a nonnegative smooth bump positive throughout its interior. Scale bump $j$ so the suprema of all derivatives through order $j$, including the function, are at most $2^{-j}$. Their sum is smooth by uniform convergence in each derivative order. Now substitute $u=k(t)$ on page [14](#p14). This proves the closed-set assertion including the empty and full choices.

### What an idealised observer could still learn

These hills have extraordinarily flat ground close to the pass. Even the exact distribution of this ground does not distinguish the two answers. But that observation may work the other way round. If a measured hillside has *too little* land just below the pass, it may rule out the infinite detour altogether.

How much ground must lie just below the pass if you are forced to walk further and further as the water rises?

> **Lean 4** · `Water.Spiral.Shield.mask` and `Shield.near` give the two camera claims. `Water.Last.prescribed` applies the smooth support theorem in Mathlib to the complement of the chosen set.

<a name="p18"></a>

## 18 · The price of a long detour

Return to *any* smooth two-summit square as on page [10](#p10). Let $\mu(E)$ be the area in $\mathrm{km}^2$ with height in $E$. It has total mass 16. On every horizontal and vertical line assume the derivative along that line is Lipschitz with constant $L>0$. A bound on both pure second derivatives in absolute value by $L$ in $\mathrm{m/km}^2$ suffices.

### Theorem 3 The area below the crossing

With $\delta>0$ metres to spare below $s$, a walk staying at least $s-\delta$ high exists with map length at most

```math
\boxed{\displaystyle 8+4\sqrt L\int_{h<s}\frac{d\mu(h)}
                         {\sqrt{\max\{\delta,s-h\}}}\quad\text{km}.}
```

 Count east–west and north–south travel separately, adding their absolute lengths. This bounds ordinary map distance too. The allowance concerns the lowest point of the walk. Extra dips do not use it up.

![A winding route crosses a test line several times. Each return requires a gap where the ground dips below water.](figures/detour.png)

Why area enters a length estimate. A shortest dry route doubles back across a line only when it has to. Every extra crossing requires a gap below the waterline. A bound on how fast the gradient changes makes a deep gap expensive in width.

Even without observations, the displayed bound is at most $8+64\sqrt{L/\delta}$. If a single height distribution, pass and gradient bound are held fixed, the bound grows strictly more slowly than $1/\sqrt\delta$. Ground exactly at the pass height carries no charge.

> **Lean 4** · `Water.Detour.distance`, `worst` and `fixed_law`. The Lean statement gives a walk at unit speed or slower and a bound on its duration. It uses $L=C^2$ with $C>0$.

<a name="p19"></a>

## 19 · Counting the gaps

### 1 Take a shortest walk at an easier level

Choose $s-\delta<t<s$. By Theorem 1 with a total descent allowance of $800-t$ there is a finite-length walk at or above $t$. Write $d_t$ for the least time needed at unit map speed or slower. Equivalently this is the least map length in our sum of coordinates convention. For a rectifiable walk, reparametrise by its accumulated length, skipping constant intervals.

A shortest walk exists. Extend candidate walks by waiting at their endpoints. The maps are equicontinuous with compact range, so a sequence with times approaching the infimum has a uniformly convergent subsequence on a common time interval. The limit retains the speed bound, endpoints and floor.

### 2 Each return requires a gap

Cut the map along $x=b$. If the shortest walk leaves this line and returns, the vertical segment joining the two visits must contain ground below $t$. Otherwise replacing that part by the segment saves the strictly positive horizontal travel.

Partition the time interval. Each step whose endpoints lie strictly on opposite sides of $x=b$ gives a visit. Between any two of these visits the path is off the line at some instant. Thus, ordered by position on the line, $n$ such visits have $n-1$ intervening gaps. From each choose one open interval $(l,r)$ of ground below $t$, bounded at both ends by ground exactly at $t$.

### 3 Charge each gap to land below the water

In a gap of width $w=r-l$, the function $g(y)=f(b,y)$ has a minimum in the interior. There $g'=0$, so $|g'|\le Lw$ throughout. Integrate from a dry endpoint. We get $0<t-g(y)\le Lw^2$ in the gap. Hence

```math
\int_l^r\frac{\sqrt L}{\sqrt{t-g(y)}}\,dy\ \ge\ 1.
```

 Gaps chosen between successive visits are disjoint. One plus the same integral over all the wet ground on this one line bounds the crossing count for *every* partition.

> **Why use a partition?** A path can touch a line infinitely often or follow it for a while. Only strict crossings of a finite list of steps enter the estimate. Integrating in the line position recovers the full length after taking a supremum.

<a name="p20"></a>

## 20 · When an exact crossing is forced

### 4 Integrate along both axes

For a single step the integral in $b$ of its crossing indicator is just the absolute change of its first coordinate. Sum over the partition, apply the line bound, then take the supremum over partitions. Repeat horizontally. The two variations add to the length. Tonelli’s theorem gives

```math
d_t\le 8+2\sqrt L\int_{h<t}\frac{d\mu(h)}{\sqrt{t-h}} .
```

 The two free first visits contribute $4+4$ kilometres. This integral may be infinite at a particular $t$.

### 5 Average the last few levels

We only need to bound $d_{s-\delta}$, which is at most every $d_t$ above. Average the right side over $s-\delta<t<s$. A height $h\ge s$ contributes nothing. For $a=s-h>0$ its average weight is

```math
\frac1\delta\int_{s-\delta}^s
 \frac{\mathbf1_{\{t>h\}}}{\sqrt{t-h}}\,dt
 =\frac{2}{\delta}\Big(\sqrt a-\sqrt{(a-\delta)_+}\Big)
 \ \le\ \frac{2}{\sqrt{\max\{\delta,a\}}}.
```

 The integrand is defined as zero for $t\le h$. For $a\le\delta$ use $\sqrt a\le\sqrt\delta$. For $a>\delta$ rationalise the difference. This proves Theorem 3. Multiplying the bound by $\sqrt\delta$ and applying bounded convergence gives the fixed-distribution improvement.

### When the survey gives a definite yes

If $\int_{h<s}(s-h)^{-1/2}\,d\mu(h)$ is finite, the times stay bounded all the way up to $s$. The same compactness argument now gives a *finite-length crossing at $s$*. For example, this holds if the area in $(s-r,s)$ is at most $Cr^\alpha$ for some $\alpha>1/2$ and small $r$. Summing over bands $2^{-j-1}\le s-h<2^{-j}$ gives a geometric series.

Both hills on page [9](#p9) must fail the integral test, since they have the same height distribution and B admits no crossing at $s$. Infinite integral alone cannot tell them apart.

> **Lean 4** · `Water.Detour.forced`, `limit_iff`, `winding` and `infinite_even_when_attained`. The geometric series example is a written corollary.

<a name="p21"></a>

## 21 · How far does the example make you go?

Set $u=0.05$ in the example on page [9](#p9). Take $0<r\le1/128$ km and allow a dip below 400 m of

```math
\delta_r = 400S(r/2)\ \text{ metres}.
```

 This is exactly how far the background $F(r)$ lies below 400. From row $r$ to row $1/128$, the background is too low except at the starting row. The walk is confined to the moving band there.

### An unavoidable zigzag

Count the rows $y_j=0.05/((j+1/2)\pi)$ with $j=2,3,\ldots$ and $y_j>r$. At successive rows, the sine is alternately $+1$ and $-1$. The first visits in the order of increasing $y$ are ordered in time, even if the walker backtracks. Each change costs at least $1/8$ km sideways. These forced positions are all in the untwisted core, so this remains true on the finished terrain.

Choose $r=0.05/((n+1)\pi)$ for $n\ge2$. There are $n-1$ rows and the lower bound is $(n-2)/8$ km. At $n=82$ it is already ten kilometres, inside a tiny part of the map. The corresponding $\delta_r$ is smaller than $10^{-4500}$ m. This scale is a warning about interpreting the example on real ground.

### A route of the same order

Follow the left crest down to the bar. Go sideways to $x=1/4$ and follow that line to $y=r$. It stays off the bump. Slide across at row $r$ to the crest, then follow it to the second summit. The route needs just $400+\delta_r$ metres of total descent. Undo the coordinate changes to get a walk on the finished terrain.

Up to $y=1/128$ the sideways travel along the crest is bounded by $\int_r^{1/128}(0.05/8)y^{-2}dy$. The rest costs a bounded distance. The annular twist has bounded derivative on the square, so it increases length by at most a fixed factor. Since $\log(400/\delta_r)=2/r+O(1)$, the minimum distance grows like $\log(400/\delta)$, up to constant factors, as $\delta\downarrow0$. For intermediate $\delta$ use the two neighbouring integers $n$ and monotonicity. At $u=0$ it stays bounded.

> **Written calculation** Lean proves divergence for every nonzero control. Here the logarithmic estimate uses the particular formula on page [14](#p14). It is not a universal rate.

<a name="p22"></a>

## 22 · What do you mean by a walk?

Suppose a map shows an unbroken route at 400 m. Can you get across on foot? And can you do it on a downhill budget of exactly 400 m?

First build four of the six mountains sharing the observations on page [13](#p13). Each has the same two 800 m tops and a pass of exactly 400 m. Compare three questions.

1.  Can you trace a continuous route staying at or above 400 m?

2.  Can you do so in finite distance, however far?

3.  Is there a route with total descent at most 400 m?

### Theorem 3A Four answers on one smooth dial

| Hill | Swing (km) | Continuous | Finite distance | Descent $\le400$ m |
|:-----|-----------:|-----------:|----------------:|-------------------:|
| I    |        $0$ |    **Yes** |         **Yes** |            **Yes** |
| II   |  $63/1024$ |    **Yes** |         **Yes** |                 No |
| III  |     $1/16$ |    **Yes** |              No |                 No |
| IV   |      $1/8$ |         No |              No |                 No |

Here II uses a larger swing than II on page [2](#p2), with the same answers. In II a finite walk exists. The ground forces another dip after the first 400 m have already been spent. In III an unbroken line has infinite length. In IV there is still a connected piece of ground joining the summits. There is no continuous route on it.

On *every* one of these hills, any positive extra amount of descent, however small, lets you cross in finite distance if you also allow the waterline to fall by that amount. This follows directly from Theorem 1.

### Which observation changed?

None. Return to the formula on page [14](#p14). Replace the factor $1/8$ in front of the moving sine by

```math
a(u)=\tfrac18 S(u-99),\qquad 99\le u\le100 .
```

 As before $u$ also appears in $\sin(u/y)$. The maximum sideways swing grows from zero to 125 m. The bump shape and its area stay the same on each row. The proof that the screen works is unchanged. Everything turns on how far the moving centre can stray from the middle.

> **Lean 4** · `Water.Thread.four_results`. All four hills belong to the same jointly smooth family. This table gives four settings. It does not assert a universal classification of all possible hills.

<a name="p23"></a>

## 23 · The width of the dry path

Work before the common change of coordinates. Both it and its inverse are smooth on a compact square. They preserve continuity, finiteness of length and the heights in order along every walk.

At distance $0<y\le1/64$ km put $a=a(u)$ and write $p=p_u(y)$ for the new centre on that row. The original bump has radius $1/16$ km. The really dry part is a little narrower. Here are two strips sandwiching it.

```math
\begin{aligned}
 |x-p|\le 1/16-4y &\quad\Longrightarrow\quad f(x,y)\ge400,\\
 f(x,y)\ge400 &\quad\Longrightarrow\quad |x-p|<1/16-y/256 .
 \end{aligned}
```

 On the smaller interval the taper is one and $W(x-p)\ge S(2y)$. Since $B(y)\ge400 S(y)$, this pays for the shortfall $400 S(y/2)$ of the background. On or outside the larger interval, $W(x-p)\le S(y/8)$, too small to pay for that shortfall even using $B(y)\le800$. For both comparisons use

```math
e^{-1/v}\le S(v)\le e^{2-1/v}\qquad (0<v\le1/2).
```

 Indeed the denominator of $S(v)$ lies between $e^{-2}$ and $2/e<1$.

### Continuous, including the last setting that works

If $a\le1/16$, follow the left crest to $(0,0)$. On the other side take

```math
x(y)=\min(1,64y)\,p_u(y) .
```

 It tends to zero. Up to $y=1/64$, the offset is at most $(1-64y)/16$. After that follow the crest. If $a>1/16$, the two extreme positions force the walker into separated bands. Page [15](#p15) rules out a crossing.

### Finite distance with a little room

If $a<1/16$, choose $b=(1/16-a)/8$. Replace $\min(1,64y)$ by $S(y/b-1)$. The path now stays on $x=0$ up to $b$, reaches the crest at $2b$ and remains dry. During the transition the offset is at most $a\le1/16-4y$. This route is smooth and has finite length.

> **Lean 4** · `step_band`, `shoulder`, `can_cross`, `finite_route` and `crossing_iff` in `Water.Thread`. The thresholds $a=1/16$ and $u=99.5$ coincide.

<a name="p24"></a>

## 24 · A continuous route of infinite length

At $u=99.5$ the swing equals the radius of the bump. Its centre reaches $+1/16$ and $-1/16$ km in turn on rows

```math
y_j=\frac{u}{(j+1/2)\pi}\qquad (j=5000,5001,\ldots).
```

 Here $y_j<1/128$ so the sine has its full amplitude. At one extreme $x$ must be greater than $y_j/256$. At the next it must be less than $-y_{j+1}/256$. The required movements go to zero. How much do they add up to?

![The nearest ends of the dry intervals alternate from one side of the centre to the other on eight consecutive cuts.](figures/harmonic.png)

Eight successive cuts of the same mathematical hill. Each green bar shows ground at or above 400 m within the central 80 cm. The ends nearest the centre are calculated from the smooth step, using logarithms to keep the tiny height differences. Each further block of turns takes place in less space.

### Backtracking cannot help

Consider any finite block of these rows. A walk from the joining line to the other summit must first reach them in the order of *increasing* $y$, so we read the indices downwards. The distance between visits to adjacent rows is at least $y_j/256$. Summing even this weaker charge gives a divergent harmonic series as the block grows.

More concretely, the steps from index $2N$ down to $N$ alone cost at least $u/(512\pi)$ km, over 60 m, for every $N\ge5000$. Keep doubling $N$. An infinite journey fits into a shrinking strip. The walk on page [23](#p23) is continuous because the sideways swings of the walker also shrink.

> **Proof and calculation** `Water.Thread.first`, `earlier`, `impossible`, `finite_iff` and `time_iff`. The proof uses the partition definition of finite length. The plotted cuts and the 60 m comparison are illustrative calculations.

<a name="p25"></a>

## 25 · A second dip you cannot avoid

Take hill II, where $a=63/1024$ km. By page [23](#p23) you can cross in finite distance. Suppose 400 m of total descent would suffice. Then the walk stays at least 400 m high. At the last visit to $y=0$ it has already spent 400 m, so the height from then on must never decrease.

### Pin down where the walker has to be

Let $c$ be the lateral position at that visit. The two extremes of the moving band force $|c|\le1/16-a=1/1024$. This follows by taking smaller and smaller positive rows in the necessary condition on page [23](#p23) and using continuity. For a short time after the last visit we certainly have $|x|\le3/1024$.

### Compare two rows very close together

Pick a sufficiently large integer $n$. The walk in that short time reaches row $r$ before row $t$, where

```math
r=\frac{u}{2\pi(n+1)},\qquad t=\frac{u}{2\pi n+\pi/2}.
```

 At $r$ the ridge is central. At $t$ it has swung all the way to one side. Write $q(y)=e^{-1/(4y)}$. At *any* permitted positions the two heights satisfy

```math
f(x_r,r)-400\ \ge\ 100q(r),\qquad
 f(x_t,t)-400\ \le\ 50q(t).
```

 For the first inequality $W\ge1/2$, $B\ge300q(r)$ and $400 S(r/2)\le50q(r)$. For the second, the offset is at least $60/1024$. Thus $W\le S(1/8)\le e^{-6}$ and $B\le800e^2q(t)$. Both estimates use page [23](#p23). But

```math
\frac{q(r)}{q(t)}=\exp\!\left(-\frac{3\pi}{8u}\right)>\tfrac12 .
```

 The second height is strictly lower. That breaks the budget.

### What this means on real ground

The proof distinguishes exact equalities. The ground near the joining line is flatter than any power of distance. These changes are far below survey accuracy, and no claim about a real walking route follows from them.

> **Lean 4** · `Water.Thread.falling_pair`, `unavoidable`, `no_optimum`, `strictly_more`. This argument covers every swing at least $63/1024$ km.

<a name="p26"></a>

## 26 · Which limit gives way first?

The 400 m downhill budget fails long before the dry route becomes infinitely long. In this particular construction the two changes take place at about 22 m and exactly 62.5 m of sideways swing.

![The changes in the walking answers occur at different amplitudes of the winding ridge.](figures/limits.png)

Turn the dial from 99 to 100 on page [22](#p22). The horizontal coordinate shows $1000a(u)$, the amplitude in metres, measured before the axis exchange. Page [30](#p30) gives tight bounds for the first change.

### Theorem 3B The first change

There is a number $u_*$, strictly between 99 and 99.5, such that a walk with exactly 400 m of descent exists precisely for $u\le u_*$. Even at equality, one such walk can be made smooth. Lean proves

```math
\begin{aligned}
   99.32937313&\le u_*<99.32937314,\\
   21.977500&<1000a(u_*)<21.977503 .
 \end{aligned}
```

 The extra digits certify a mathematical threshold in an idealised family. They convey no information about achievable field accuracy.

### Where the number comes from

Immediately after crossing the joining line, the walker must never go downhill again. Two effects compete. Moving forward makes the ridge higher. Each swing takes its crest away from the walker and makes the ground underfoot lower. If the second effect wins even briefly, it can force another dip.

Pages [27–29](#p27) turn that competition into an exact inequality for a *single* turn of the ridge. Page [30](#p30) explains how to check all the positions in the turn without assuming that a fine grid has captured the maximum.

> **Lean 4** · `Water.Echo.sharp_transitions` and `Water.Calibrate.certified`. The first transition includes its endpoint. At the second, continuous crossing still works but finite length fails.

<a name="p27"></a>

## 27 · Read one turn of the ridge

Put $a=a(u)$, $q(y)=E(4y)$ and $R_0(v)=1/(E(v)+E(1-v))$. Then $S(v)=E(v)R_0(v)$. For $0<y\le1/128$ the phase of the swing is $u/y$. On the flat part of the taper the height formula is exactly

```math
f(x,y)-400=q(y)\big[Z(y)W(x-a\sin(u/y))-q(y)P(y)\big],
```

 where

```math
\begin{aligned}
 P(y)&=400q(y)^6 R_0(y/2),\\
 Z(y)&=300R_0(4y)+100q(y)^3 R_0(y)+q(y)P(y).
 \end{aligned}
```

 Indeed $E(y)=q^4$ and $E(y/2)=q^8$. All three functions $q,Z,P$ are smooth through zero and $Z(0)=300e$.

### What a successful walk would imply

After the last visit to $y=0$, take the first time the walker reaches each row $y>0$. Write $X(y)$ for the lateral position. The chosen times increase with $y$. They tend back to that last visit as $y$ decreases to zero, since the walker reaches a positive row in every right neighbourhood of the visit. Thus $X(y)$ tends to one point $c$. Rows with sine zero give $|c|\le1/16$. The function $f(X(y),y)$ has to be nondecreasing.

Look at the rows $y_n(t)=u/(2\pi n+t)$ with fixed phase $t$ and $n$ large. Divide the surplus height by a common positive number for the whole turn. We have

```math
\frac{f(X(y_n(t)),y_n(t))-400}{\exp(-2\pi n/(4u))}
 \ \longrightarrow\ Z(0)\,G_c(t),
 \qquad G_c(t)=e^{-t/(4u)}W(c-a\sin t).
```

 Larger $t$ gives a smaller row coordinate. Comparing any two phases, then taking limits, proves that $G_c$ must be *nonincreasing* on the real line.

Once $G_c$ is positive somewhere, periodicity of the bump factor gives positive values arbitrarily far to the right. Monotonicity then makes it positive everywhere. For $0<a<1/16$ such a point exists by swinging towards $c$.

> **Lean 4** · `Water.Echo.height`, `monotone_exit`, `limiting_read`, `necessary` and `positive_sample`. A first visit on a row can be selected even if the path keeps doubling back.

<a name="p28"></a>

## 28 · Why the middle is best

Assume $0<a<1/16$. Inside the bump write

```math
Q(r)=-W'(r)/W(r),\qquad |r|<1/16 .
```

 It is odd and nondecreasing. The calculation below checks this property for the bump we used. Since $G_c$ is positive, its logarithmic derivative gives

```math
\frac{G_c'(t)}{G_c(t)}
 =-\frac1{4u}+a\cos t\,Q(c-a\sin t).
```

 Reflection from $t$ to $\pi-t$ keeps the sine and reverses the cosine. Hence the second term has absolute value at most $1/(4u)$. Of $c-a\sin t$ and $c+a\sin t$, at least one has absolute value at least $a|\sin t|$. Use the two phases $t,-t$. This proves the necessary condition

```math
\boxed{\displaystyle 4u\,a|\cos t|\,Q(a|\sin t|)\le 1
               \qquad\text{for every real }t.}
```

 At $c=0$ this condition already ensures $G_0'\le0$. It is the test for the centre line. It also holds trivially when $a=0$.

### Check the shape of the bump

Put $v=1-256r^2$ and $H(v)=v^{-2}+(1-v)^{-2}$. On $0<v<1$,

```math
S'=S(1-S)H,\qquad Q(r)=512r(1-S(v))H(v).
```

 The factor $(1-S)H$ decreases with $v$ provided

```math
S(v)H(v)^2+2v^{-3}-2(1-v)^{-3}\ge0 .
```

 This is immediate for $v\le1/2$. Otherwise put $z=(1-v)/v$, use $S(v)\ge1/2$ and multiply by $2(1+z)(1-v)^4$. It suffices that

```math
(1-z)(1-2z)+2z^3+5z^4+z^5\ge0\quad(0\le z\le1).
```

 For $z\le1/2$ each term is nonnegative. Beyond that the first is at least $-1/8$ and the second at least $1/4$. This proves the required monotonicity of $Q$ on the positive half. Use $Q(0)=0$ and oddness for the rest.

> **Lean 4** · `Water.Echo.logSlope_mono`, `derivative_bound`, `centred_test` and `test_profile`.

<a name="p29"></a>

## 29 · Why touching the limit works

Suppose $a<1/16$ and the test on page [28](#p28) holds. On the centre line near zero the main contribution

```math
K(y)=q(y)W(-a\sin(u/y))=G_0(u/y)
```

 is nondecreasing, with $K(y)\ge q(y)W(a)>0$. The remaining terms matter. A leading estimate alone might miss a very small downward step at equality.

### Keep the remainder

From the formula on page [27](#p27), $Z(0)=300e$ and $Z'(0)=1200e$. Indeed, $E$ vanishes to all orders at zero, $E'(1)=e^{-1}$ and $R_0'(0)=e$. Also

```math
(q^2P)'=qJ,\qquad J=2q'P+qP',\qquad J(0)=0 .
```

 For all sufficiently small $y>0$, $Z$ and $Z'$ are positive and $W(a)Z'>J$. It follows that

```math
\frac d{dy} f(0,y)
 = K' Z+K Z'-qJ\ \ge\ q\big(W(a)Z'-J\big)>0 .
```

 Follow the centre line until a small positive row $r$ at which the crest itself crosses the middle. Continue along that crest to the summit. Before the joining line take the left crest. The route has exactly one descent. To make it smooth, pause to all orders at $r$. For $-1\le t\le1$ put

```math
z(t)=r+(1-r)S(t),\quad y(t)=z(t)-(r+1)S(-t),
 \quad x(t)=L(y(t))+p_u(z(t)).
```

 The positive argument of $p_u$ stays at least $r$.

### One threshold on the dial

Every factor in the boxed inequality increases weakly with $u$ for each fixed phase. The test holds for a neighbourhood of 99 by bounding $Q(a|\sin t|)$ by $Q(1/32)$ while $a\le1/32$. It fails by setting II on page [22](#p22). Up to that setting the test defines a closed set, by continuity at each phase. Larger swings fail by page [25](#p25). This gives the single inclusive endpoint $u_*$.

> **Lean 4** · `Water.Echo.trace_up`, `meets_crest`, `JoinAt.chosen`, `feasibility`, `endpoint` and `cost_set`.

<a name="p30"></a>

## 30 · A tangent that checks every phase

Write $b=256a^2$, $x=b\sin^2 t$. For $0<x\le b$ the test on page [28](#p28) is

```math
8u\sqrt{x(b-x)}\le T(x),
 \qquad T(x)=\frac{1+\exp(1/x-1/(1-x))}{x^{-2}+(1-x)^{-2}}.
```

 Indeed $1-S(1-x)=S(x)$. The phase with $x=0$ always passes. Both settings tested below have $b<1/8$.

### One line below the whole curve

On $0<x\le1/8$ write $D=\exp(1/x-1/(1-x))$, $H=x^{-2}+(1-x)^{-2}$. Then $D'=-DH$ and

```math
T''=D(H+H'/H)-(1+D)H''/H^2+2(1+D)(H')^2/H^3 .
```

 Here $D\ge1$, $H'/H\ge-2/x$ and $H''\le6H^2$. Thus $T''\ge D(x^{-2}-2/x-12)>0$. Put $r=0.11574561$. The tangent $p+mx$, with $m=T'(r)$ and $p=T(r)-rm$, lies below $T$.

For $u=99.32937313$ we have $p>187.98926$, $p+bm>12.83914$ and $p(p+bm)\ge16u^2 b^2$. This suffices, since

```math
\begin{aligned}
 b^2\big((p+mx)^2-64u^2x(b-x)\big)
 &=\big((b-x)p-x(p+bm)\big)^2\\
 &\quad+4x(b-x)\big[p(p+bm)-16u^2b^2\big].
 \end{aligned}
```

 For $u=99.32937314$ the single point $r$ fails. Directly $T(r)^2<64u^2r(b-r)$. Thus $u_*$ lies between the two settings.

### Accounting for rounding

Lean divides each exponent by 64, takes the first ten Taylor terms with a proved error bound, then raises the resulting positive bounds to the power 64. The remaining inequalities use rational numbers. The search that suggested $r$ is irrelevant to the proof.

> **Lean 4** · `Water.Calibrate.intercept`, `numeric_test`, `lower_certificate`, `upper_certificate`, `exp_from_small` and `certified`.

<a name="p31"></a>

## 31 · A ridge with gentler turns

Return to the raw hill on page [14](#p14). Write $w=1/16$ km for the bump radius. We keep the old motion on pages [22–30](#p22) for $99\le u\le100$. For $97\le u\le99$ set

```math
\alpha=S(99-u),\qquad \beta=S(98-u),\qquad
  \theta(y)=1/\sqrt y\quad(y>0).
```

 Replace the moving centre by

```math
p_u(y)=S(2y-1)+w\big(1-S(128y-1)\big)
             \alpha(1+\beta\sqrt y)\sin\theta(y).
```

 The bonus $\beta\sqrt y$ is only active for $u<98$. The centres stay in the same inner strip as before. At 99 both motions are still. Add the two families and subtract the still hill to obtain one smooth formula across 99. The flatness argument on page [14](#p14) works again. With $y^2$ multiplying the derivative, the changes of $\sqrt y$, $\sin\theta$ and $\cos\theta$ are polynomials in those three quantities and $y$. Everything on pages [15–17](#p15) about the summits, pass, columns and cameras still holds.

### The finite route on hill VI

Here $\alpha=1$ and $\beta=0$. Take the western crest to the joining line. For $y>0$ take

```math
x(y)=S(2y-1)+4y\big(1-S(128y-1)\big)\sin\theta(y).
```

 Beyond $1/64$ km this is exactly the crest. Up to $1/64$ the offset is at most $w-4y$, inside the safe strip on page [23](#p23). Near zero, reparametrise by $y=t^2$. Then $x=4t^2\sin(1/t)$, whose derivative $8t\sin(1/t)-4\cos(1/t)$ is bounded. It extends to a Lipschitz route of finite length.

### A different route for the same hill

To avoid extra dips we shall swing much farther, but still have $x(y)\to0$. One such route near the joining line is

```math
x(y)=w\,\frac{4\log(1/y)}{1+\log^2(1/y)}\,\sin\theta(y).
```

 Page [32](#p32) proves the ascent. Page [33](#p33) shows why no cleverer route combines the two successes.

> **Lean 4** · `Water.RootRidge.oscillate`, `motion`, `finite_walk`, `Water.RowLaw.records`. Here $y$ is the numerical coordinate in km.

<a name="p32"></a>

## 32 · A way to avoid every extra dip

On the new branch set $t=-\log y$ and $j(t)=4t/(1+t^2)$. The proposed approach on the rising side, for all sufficiently small $y>0$, is

```math
x(y)=
 \begin{cases}
 w(\beta\sqrt y+j(t))\sin\theta(y),&u\le98,\\
 0,&98<u\le99 .
 \end{cases}
```

 Both have limit zero. The first cancels the bonus, then moves a little farther towards the crest. Its offset is $w(j-1)\sin\theta$. In the second, $\beta=0$ and $\alpha<1$, so eventually $\alpha\le1-j$.

### 1 Enough of the bump remains

Write $D(y)=W(x(y)-p_u(y))$. In either case $|x-p_u|\le w(1-j)$ when $t$ is large. The argument of $S$ in the bump is at least $1-(1-j)^2\ge j$. For $t$ large, $0<j\le1/2$ and $1/j=(t+1/t)/4\le t/3$. Thus

```math
D(y)\ge S(j)\ge e^{-1/j}\ge e^{-t/3}=y^{1/3}.
```

 In particular $D(y)/\sqrt y$ tends to infinity.

### 2 The bump cannot lose height fast enough

The derivative of $j$ with respect to $t$ is bounded, $t'=-1/y$ and $\theta'=-1/(2y^{3/2})$. Since $W'$ is bounded there is a constant $C$ with $y^2|D'|\le C\sqrt y$. For small enough $y$ this gives

```math
D/(4y^2)+D'\ge1 .
```

 Indeed $D\ge4(C+1)\sqrt y$. Use the exact formula on page [27](#p27) with the moving bump replaced by $D$. Its derivative along our route is

```math
q\{ Z(D/(4y^2)+D')+D Z'-J\}>0,
```

 since near zero $Z>J$, $Z'>0$ and $q>0$ on the positive side.

### 3 Join the rest of the hillside

At an arbitrarily small row with $\theta=2\pi n$, this path meets the crest. Follow it from there. The total descent from the first summit is exactly 400 m. When $u>98$ the clock from page [29](#p29) makes this crossing smooth.

> **Lean 4** · `Water.RootRidge.ample`, `speed_bound`, `uphill`, `balanced`, `easy` and `Water.Ramble.Join.bill`.

<a name="p33"></a>

## 33 · Why one walk cannot do both

Work on hill VI. Put $r(v)=1/v^2$ and for each sufficiently large integer $n$ take three successive rows, in order of increasing $y$,

```math
L_n=r(2\pi n+3\pi/2),\quad M_n=r(2\pi n+\pi),\quad
 R_n=r(2\pi n+\pi/2).
```

 Their centres are $-w,0,w$. A dry route must pass at a negative $x$ on $L_n$ and a positive $x$ on $R_n$. Take *first visits* to these rows. They are in order. By its first visit to $y=0$ the walker must have paid at least 400 m. Under an exact budget the heights on the three visits cannot decrease.

### Suppose the walker could save a little distance

Suppose the two absolute changes of $x$ on these visits totalled less than

```math
b_n=\frac{1}{1024(n+1)}\quad\text{km}.
```

 The opposite signs force $|x|<b_n$ at all three visits. On the middle row the bump is therefore at least $1/2$. As on page [25](#p25), putting $q(y)=e^{-1/(4y)}$ gives

```math
f_M\ge 400+100 q(M_n).
```

 On the last row the bump argument $1-256(x-w)^2$ is at most $32x\le32 b_n$. Thus $W\le e^{2-32(n+1)}$. The height added by the full ridge is at most $800e^2 q(R_n)$.

### Moving up cannot pay for cutting the corner

The gain in the flat factor is bounded. Direct subtraction gives

```math
\log\frac{q(R_n)}{q(M_n)}
   =\frac{\pi^2 n}{2}+\frac{3\pi^2}{16}\le8(n+1).
```

 Hence $f_R\le400+800e^{4-24(n+1)}q(M_n)\le400+50q(M_n)$. It is lower than $f_M$. That is a contradiction.

Consequently the walker has to spend at least $b_n$ sideways on each of these disjoint pieces. Their sum diverges. This argument permits arbitrary backtracking. A smooth invertible change of coordinates on the compact square preserves finiteness of length.

> **Lean 4** · `Water.RootRidge.counted`, `penalty`, `mid_high`, `east_low`, `one_turn`, `incompatible` and `separate_walks`.

<a name="p34"></a>

## 34 · Half a metre in a shrinking strip

Where do the numbers on page [3](#p3) come from? The vertical scale of the ground is becoming extraordinarily small. There is still a substantial distance to be covered sideways.

### The longer walk on hill VI

In the strip of rows from $R_{2N}$ up to $R_N$, take the first visits used on page [33](#p33). For each turn $n=N,\dots,2N-1$ the two changes cost at least $1/(1024(n+1))$ km. The $N$ charges are each at least $1/(2048N)$ km. So the strip costs at least

```math
\frac{1000}{2048}\text{ m}=48.828125\text{ cm}.
```

 Touching the waterline is allowed. The cost is entirely due to keeping the height nondecreasing after that first touch.

### The shorter walk on the very same hill

On the same strip the finite route has $x=4y\sin\theta$. For $N\ge2$ these rows are all within $1/128$ km of the seam. Differentiate the product. From changing $y$ alone we pay at most $4R_N$. Since sine has total variation four in one turn, the other term costs at most $16NR_N$. Total sideways travel is at most

```math
(4+16N)R_N\le 20NR_N\le \frac{5}{\pi^2 N}\quad\text{km}.
```

 This gives the green bars, rounded upwards to the next millimetre. Forward motion adds just $R_N-R_{2N}$ km. The smaller strips telescope in that direction. All the comparisons are made in the untwisted core. The axis exchange just swaps the two directions.

### Why the fifth answer is different

On hill V, and whenever $u<98$, the bonus forces $x>\beta\sqrt{R_n}/16$ at $R_n$, while $x<0$ at $L_n$. Each turn costs at least $\beta/(32\pi(n+1))$ km even if there is *no* downhill budget. The economical route on page [32](#p32) still exists. Its length has to be infinite.

> **Scope** `Water.RootRidge.no_short` checks the bonus argument. The block sums and the upper bound for the green bars are written calculations. The observation model has unlimited resolution. At $N=2000$ the whole strip is already less than seven micrometres wide on the map in real distance.

<a name="p35"></a>

## 35 · You can keep the water where it is

A finite dry route exists. You want to save every last dip. Must you let the water down even a fraction to get close?

### Theorem 3C Keep the same floor

Take *any* hill of page [10](#p10) with pass height $s$. Fix a water level $a$ and a descent budget $d$. There is a finite walk at or above $a$ spending *strictly less* than $d$ if and only if

```math
\boxed{\text{some finite walk stays at or above }a
 \quad\text{and}\quad d>800-s.}
```

 The useful case is $a=s$. Even on hill VI you can take a finite walk without ever going below 400 m and spend less than $400.001$ m downhill. You can replace that spare millimetre by any positive amount.

### 1 Start with any finite dry crossing

Necessity follows from Theorem 1. Conversely, $a\le s$. If $a<s$, Theorem 1 gives a finite walk spending less than both $d$ and $800-a$. That route cannot dip to $a$. So let $a=s$ and reparametrise the given crossing by distance, at bounded speed.

### 2 Price the two ways home

Along that crossing use the two costs on page [11](#p11), now allowing only finite-speed routes on $\{f\ge a\}$. Both costs are finite and continuous along the crossing. You can always retrace part of it. The cost of a short piece in either direction is at most its length times a bound on the gradient.

Their minimum is zero wherever $f>a$. Indeed the unrestricted minimum is zero by page [12](#p12). Spend less than the clearance $f-a$ and you stay dry. The minimum is also zero at $f=a$. If it ever became positive, take the last zero before that time. From there to here the crossing would be flat at $a$. You could return along it for free.

### 3 Where the costs tie

At the first summit, the cost of getting back there is zero. At the other summit the reverse is true. By continuity there is a point $z$ where the costs tie. Both infima there are zero. Take dry ascents from that point to each summit with total losses together less than $d-(800-a)$. Reverse the first ascent and join it to the second. The first ascent gained $800-f(z)$ net, so reversal adds precisely that much to its descent. This adds at most $800-a$. The new walk can leave the original route, but it stays dry and spends less than $d$.

> **Lean 4** · `Water.FixedFloor.escape_dry`, `fixed_floor` and `almost_exact`. The proof takes infima. It never assumes an optimal path exists.

<a name="p36"></a>

## 36 · Where does the extra distance go?

A million tiny dips might cost almost nothing. To avoid them all you may have to walk for ever. The distinction has an exact test.

### Put a ruler on the map

In pages [36–41](#p36) use the larger coordinate change for each step. Add over a partition of the walk and take the supremum. Thus

```math
\ell(\gamma)=\sup\sum_i\max\{|\Delta X_i|,|\Delta Y_i|\},
 \qquad \ell\le\ell_{\mathrm{Euclidean}}\le\sqrt2\,\ell .
```

 Page [18](#p18) used the sum of the two coordinate changes. All three rulers give the same test of finiteness. Heights are in metres and map distances in kilometres.

### One bound for every allowance

Suppose $s=400$ and some finite route stays dry at 400 m. For each $e>0$ let $L(e)$ be the least length of a dry route with bill at most $400+e$. Then

```math
\boxed{\text{One finite walk spends exactly 400 m}\quad\Longleftrightarrow\quad \sup_{e>0} L(e)<\infty .}
```

 A single distance bound $R$ must work for every $e>0$.

For the harder direction, retime a route of length at most $R$ on $[-1,1]$ so that the distance between any two positions is at most $R|t-t'|/2$. Use accumulated length, identifying times over which it stays constant. Conversely the speed inequality gives the length bound by summing over any partition.

All such position records live in the compact product of copies of the map square, one for each time. The speed inequalities, endpoints and waterline are closed conditions. So is each finite-partition test for the bill. Intersecting them all and projecting out the record gives a closed set of feasible limits on length, descent and water level. This remains true with a jointly continuous terrain parameter. One common bound $R$ therefore works at $e=0$.

### Two ways to force a very long walk

A least length exists whenever a finite route qualifies, by the same closedness. Fix *any* $R$. With sufficiently little spare descent every qualifying route on VI exceeds $R$, even if you lower the water a little too. Alternatively hold the bill at exactly 400 and approach 98 from above. Smooth optimal routes exist throughout that approach, yet the shortest qualifying lengths again tend to infinity.

> **Lean 4** · `Water.FixedFloor.record_iff`, `closed`, `shortest`, `price_of_precision`, `sixth_distance` and `nearby`. A shortest route need not itself be smooth.

<a name="p37"></a>

## 37 · The price of the last millimetre

On hill VI a finite distance buys you all but the last fraction of the saving. How fast must that distance grow?

### Theorem 3D Two ways to make the walk easier

On the dial of page [31](#p31), take $98\le u\le99$. Shrink the sideways swing by the fraction $m=1-\alpha=1-S(99-u)$. Allow $\varepsilon$ extra metres downhill, with $0\le\varepsilon<1$. Keep the water at 400 m. Put

```math
B=\max\!\left\{\sqrt m,\ \big(\log(1/\varepsilon)\big)^{-1/6}\right\},
 \qquad \text{second term zero at }\varepsilon=0 .
```

 Whenever $0<B\le1/512$ a shortest qualifying length $L$ exists and

```math
\boxed{\frac{c}{B}\le L\le\frac{C}{B}}
 \quad \text{with the same positive constants throughout.}
```

 If both choices are zero we are back on hill VI with no finite solution.

![On logarithmic scales the distance grows with the sixth root of the logarithm of the inverse allowance.](figures/scale.png)

**How to read the sixth root.** Both axes are logarithmic. Start at $\log(1/\varepsilon)=512^6$. Multiply that logarithm by 64 to double the green scale. On the dashed line $m=1/1024^2$. Even a tiny reduction in swing eventually caps the scale. This plots $1/B$ relative to its starting value. The constants translating it to length are unspecified.

### Where the power comes from

Near the pass, the first $N^3$ turns take us to a distance of order $N^{-6}$ from the join. The vertical signal there is exponentially small in $N^6$. An entire group of order $N^3$ turns costs order $1/N^2$ sideways per turn, giving order $N$ in all. Pages [38–40](#p38) prove both inequalities.

The sixth root belongs to this example. The conclusions on pages [35–36](#p35) about existence and divergence hold for the whole class. No kilometre forecast for a real walk follows.

> **Lean 4** · `Water.Fare.sharp` and `WaterClaim.sharp_distance`. The logarithm is natural and takes the numerical allowance in metres.

<a name="p38"></a>

## 38 · Why no shortcut wins

Look just before the crest reaches the far side of each turn. A small sideways saving there would cost too much height.

Use the raw coordinates on page [31](#p31). Take $N\ge4$. We will show that every dry route with total descent at most $400+\varepsilon$ costs at least a constant times $N$ in length whenever

```math
m\le b=\frac1{16384N^2},\qquad \varepsilon\le\exp(-100N^6).
```

 Choose any integer $N^3\le n\le2N^3$. Near zero the centre is $w\alpha\sin\theta$, with $w=1/16$ and $\theta=1/\sqrt y$. Take first visits in increasing $y$ to the three rows with phases

```math
2\pi n+\tfrac{3\pi}2,\qquad
    2\pi n+\tfrac{\pi}2+\tfrac1N,\qquad
    2\pi n+\tfrac{\pi}2.
```

 Call these rows $L,M,R$. Their sines are $-1,\cos(1/N),1$. The middle row is now much closer to the last than on page [33](#p33).

### The height difference if you try to save distance

On $L$ dryness forces $x<w m$. On $R$ it forces $x>-w m$. If less than $b$ is spent sideways, then $|x|\le2b$ on the last two visits. The bump argument at either is $\rho=1-(16x-\alpha\sin\theta)^2$. Substitution gives

```math
\rho_M\ge\frac{1}{16N^2},\qquad \rho_R\le\frac{1}{128N^2}.
```

 Indeed $1-\cos(1/N)\ge1/(8N^2)$ buys the gap at $M$, whereas $1-\alpha=m\le b$ at $R$. Thus $S(\rho_M)\ge \exp(-16N^2)$ and $S(\rho_R)\le\exp(2-128N^2)$.

Put $q(y)=\exp(-1/(4y))$ and $T=q(M)\exp(-16N^2)$. Squaring the phases gives

```math
4N^6\le1/(4M)\le81N^6,\qquad q(R)/q(M)\le\exp(9N^2).
```

 Hence $T\ge\varepsilon$. In the height formula the bump multiplier lies between $300q$ and $800\exp(2)q$ here. The base deficit at $M$ is $400S(M/2)\le50T$. Therefore

```math
f_M\ge400+200T,\qquad f_R\le400+50T .
```

 This drop exceeds the entire spare budget. The first visit to $y=0$ already cost 400.

### Add the forced turns

There are at least $N^3/2$ disjoint pieces, each costing $b$ or more. The fixed coordinate change and its inverse have bounded speed factors on the square. Choosing $N=1/(128B)$ now gives the lower bound on page [37](#p37).

> **Lean 4** · `Water.Fare.reserve`, `loses`, `high`, `low`, `Visits.side_cost`, `raw_lower` and `lower`.

<a name="p39"></a>

## 39 · How to save just enough distance

The trick is to follow only a fraction of each swing. Too small a fraction costs height. Too large a fraction costs distance.

### A walk that climbs without a dip

Write $y=v^{-6}$ so the phase is $v^3$. The walker climbs away from the join by *decreasing* $v$. Take a large fixed $H\ge4$ and, for $v\ge H$, try

```math
x=\tfrac1{16}(\alpha-b(v))\sin(v^3),\qquad
 0\le b(v)\le1-H^2/v^2,\qquad b'(v)\ge0 .
```

 In both applications $b\le\alpha$. It is the part of the swing we leave out. The fraction of the bump retained is $D=S(\rho)$ with $\rho=1-b^2\sin^2(v^3)$. We have

```math
\rho\ge H^2/v^2,\qquad \rho\ge\cos^2(v^3),
 \qquad \rho'\le6v^2|\cos(v^3)|.
```

 The first two imply $\rho^2\ge(H/v)^3|\cos(v^3)|$. The explicit step on page [14](#p14) satisfies $0\le z^2 S'(z)\le K S(z)$ for $0<z\le1$. To see this, write $S(z)=e^{-1/z}R_0(z)$ as on page [27](#p27). Then $z^2 S'(z)/S(z)=1+z^2R_0'(z)/R_0(z)$ is bounded up to zero. Choose $H^3\ge12K$. It follows that

```math
D'\le6K v^5 D/H^3\le v^5D/2,\qquad
 D\ge S(1/v^2)\ge\exp(-v^2)\ge q=\exp(-v^6/4).
```

### The gain in height wins

In the exact height formula $f=400+qDZ-q^2P$ on page [27](#p27), put $J=(q^2P)'_y/q$. Near zero $Z,Z'_y>0$ and $J\le q Z$. Indeed $Z(0)=Z'(0)/4=300e$ and $J/q=2(q'_y/q)P+P'_y$ tends to zero by flatness. Increase $H$ if necessary. Thus

```math
\frac1q\frac{df}{dv}
 =Z\big(D'-\tfrac32v^5D\big)-\frac6{v^7}\big(D Z'_y-J\big)
 \le DZ\big(-v^5+6/v^7\big)\le0 .
```

 So the walk goes uphill. It stays dry since $D\ge q$ and $Z\ge P$ there. This estimate works for two quite different choices of $b$.

> **Lean 4** · `Water.Fare.Margin.growth`, `height_eq`, `downwards`, `fair` and `fair_dry`. Derivatives with subscript $y$ hold the row variable as the argument.

<a name="p40"></a>

## 40 · Cut the corners at the right scale

Fix $N\ge H$. Take the first crest down to $(0,0)$, spending 400 m of descent. Pick $V\in[N,2N]$ with $\sin(V^3)=0$. The interval of phases contains a multiple of $2\pi$. We will join the point $(0,V^{-6})$ to the second summit, then fill the tiny gap from $(0,0)$.

### 1 Follow a fraction of the swing

For $v$ decreasing from $V$ to $H$, set

```math
b(v)=\alpha(1-H^2/v^2),\qquad
 x(v)=\frac{\alpha H^2}{16 v^2}\sin(v^3),\qquad y(v)=v^{-6}.
```

 Page [39](#p39) proves this climbs without a dip. The $v^2$ in the phase derivative cancels the $1/v^2$ in the amplitude, so both coordinates have bounded speed independent of $N$. This piece costs at most a constant times $N$. At $H$ we meet the crest. Follow it the rest of the way. That part has uniformly bounded length by smoothness on a compact region away from the join.

### 2 Fill the gap if the swing has shrunk

If $m\ge H^2/N^2$, walk straight along $x=0$ from $y=0$ to $V^{-6}$. Indeed $b=\alpha$ is constant, with $\alpha\le1-H^2/v^2$ for $v\ge V$. Page [39](#p39) applies all the way back to the join by continuity. No spare descent is required.

### 3 Or pay for the gap in descent

If $\varepsilon\ge\exp(-N^6/8)$ take

```math
y=t^2,\qquad x=4\alpha t^2\sin(1/t),\qquad 0<t\le V^{-3}.
```

 This tends to the join, stays dry as on page [31](#p31) and has bounded speed. Its *height above 400* is $\exp(-1/(4t^2))$ times a smooth function of $t,\alpha,\sin(1/t)$. The function and its first derivatives are bounded on the compact box. Differentiating costs at most a constant times $t^{-3}$, absorbed by half the exponential. The total loss is at most $K'V^{-3}\exp(-N^6/8)\le\varepsilon$ for large enough $H$.

Take $N=H/B$. According to which term gives the maximum in $B$, step 2 or step 3 applies. This proves the matching upper bound.

> **Lean 4** · `Water.Fare.bent_leg`, `exact_leg`, `short_tail`, `assemble`, `upper` and `sharp`.

<a name="p41"></a>

## 41 · One reading, if you know where

Suppose you know the hill is one of the settings between 98 and 99. A single height, at a point fixed in advance, identifies the setting.

### Put a marker on the flank

After the coordinate exchange, mark the point

```math
(X,Y)=(h,-3/128),\qquad h=(17\pi/6)^{-2},
```

 about 12.62 m along and 23.44 m to the side of the join. The twist on page [16](#p16) leaves it alone. Here $\sin(1/\sqrt h)=1/2$. With $\lambda=1-S(128h-1)>0$, the reading is

```math
H(u)=F(h)+B(h)\,S\!\left(1-\left(\tfrac38+\tfrac12\lambda\alpha\right)^2\right).
```

 Here $F,B$ are the background and ridge height on page [14](#p14). As the dial advances, $\alpha$ decreases strictly. The marker stays on a rising part of the profile.

![A single spot changes in height as the setting rises from 98 to 99. The whole change is under a millionth of a metre.](figures/marker.png)

**A numerical illustration.** The full change from setting 98 to 99 is about $0.000000163$ metres. The two endpoints have different answers to the question on page [3](#p3).

### A measure of change in metres

As a function of $\alpha$, the absolute slope of $H$ stays bounded away from zero on this closed interval. The whole map has bounded derivative with respect to $\alpha$. So for some fixed $K$ and any two settings in the range,

```math
|H(u)-H(v)|\le\max_{z\in D}|f_u(z)-f_v(z)|\le K|H(u)-H(v)|.
```

 Both quantities for $v=98$ are comparable to $m$. Either can therefore replace $m$ in the order estimate on page [37](#p37), with new constants and a sufficiently small range.

**Now allow any positive error.** Even a map of every point accurate to that error can fit both hill VI and another hill on which one smooth walk achieves the exact bill. You can require its shortest qualifying walk to be longer than any distance chosen in advance.

> **Lean 4** · `Water.Fare.pin_eq`, `one_spot`, `sharp_metres` and `indistinguishable`. Rounded readings are illustrative. The proofs use exact real numbers.

<a name="p42"></a>

## 42 · Can a survey miss the whole change?

The marker on page [41](#p41) works because we know which part of the hill changes. Now let the change retreat towards the pass.

Write $f_u$ for the hills on page [2](#p2) and $f_{99}$ for the still one. In final map coordinates $(X,Y)$, take any $r>0$ and set

```math
u_r(X)=99+(u-99)\,S(2-X/r),\qquad
  g_{r,u}(X,Y)=f_{u_r(X)}(X,Y).
```

 Up to $X=r$ we use the chosen hill. From $2r$ onwards we use the still hill. On the whole left side $X\le0$ the two already agree. So the only possible change is confined to $0<X<2r$. The drawing on page [4](#p4) shows one such change.

### Which records survive?

Each column uses a single setting. Sliding the bump leaves the length of ground in every measurable range of heights on that column unchanged. The slide happens entirely inside the untouched centre of the twist. The same screening argument on pages [16–17](#p16) applies. The row maxima remain the prescribed ones, attained uniquely on each moving row. The two summits, the pass and the compact connected link all persist.

### Why the walking answers survive too

Go back to the raw coordinates $(x,y)$. Write $p(y)$ and $\tilde p(y)$ for the two centres, before and after the switch. They agree for $y\le r$ and for $y\ge1/64$. Hence $\delta(y)=\tilde p(y)-p(y)$ is smooth, even at zero, and $|\delta|\le1/4$. Send

```math
(x,y)\longmapsto\big(x+S(2-2x^2)\delta(y),y\big).
```

 For $|x|\le1/2$ the translation carries the bump exactly. Farther out, where the slide could matter, both bump values are zero. Wherever the point moves we stay on the flat part of the taper. The map stays in the square, fixes both summits and preserves the entire sequence of heights on a walk.

The map is Lipschitz on this compact square, so finite walks stay finite. Interchanging the centres gives a transfer the other way. That proves equality of the four answers, without claiming the same length or requiring the two transfers to be inverses.

> **Lean 4** · `Water.LocalView.keeps`, `exact_height`, `carry` and `identical`. The transfer on the final map includes undoing and reapplying the common change of coordinates.

<a name="p43"></a>

## 43 · Six answers arbitrarily near the start

Fix the film once and for all, before anybody chooses a survey. The hills vary smoothly even as the walking answers change infinitely often.

### Theorem 3E A smooth film

Use a numerical parameter $t$, with $r=t$ in kilometres on the positive side. Set

```math
h_t=
 \begin{cases}
 g_{t,u(t)},&t>0,\quad u(t)=98.5+1.5\sin(1/t),\\
 f_{99},&t\le0 .
 \end{cases}
```

 Every interval $0<t<b$ contains every setting. To get $u$ take $1/t=\arcsin((u-98.5)/1.5)+2\pi n$ for a large integer $n$. Page [42](#p42) now gives all six answers there. Yet $h_t(X,Y)$ is smooth jointly in $t,X,Y$.

### How can the film be smooth?

Treat the sine and the rescaled position as independent variables. Write

```math
\Phi(s,z,X,Y)=f_{99+(98.5+1.5s-99)S(2-z)}(X,Y)-f_{99}(X,Y).
```

 It is smooth. It vanishes for $X\le0$ and for $z\ge2$. All derivatives therefore vanish at $X=0$. On any compact box and for each $n$, repeated application of the mean value bound in $X$ gives $|\Phi|\le C_n X^n$ for $X\ge0$, and the same kind of bound for each derivative.

For $t>0$ insert $s=\sin(1/t)$ and $z=X/t$. A derivative in any variable costs at most two inverse powers of $t$. More precisely, at order $j$ each term has the form

```math
t^{-2j}\Psi\big(\sin(1/t),\cos(1/t),X/t,t,X,Y\big)
```

 with $\Psi$ smooth and still zero for $X<0$ or $z>2$. This follows by the chain rule. Where the term can be nonzero, $0\le X\le2t$ and $0\le z\le2$. The bound with $n=2j+2$ makes it $O(t^2)$ locally uniformly in position. Extension by zero is differentiable at the join with derivative zero. Induction proves all orders.

Thus on the whole square the difference in height and in all spatial derivatives through any chosen finite order can be made uniformly as small as desired.

> **Lean 4** · `Water.Movie.power`, `slope_at_zero`, `derivative`, `every_order`, `in_motion` and `whole_film`. The dial alone has no limit.

<a name="p44"></a>

## 44 · When can the surveyor stop?

Take one unknown frame of the known film. A single reading can now give the height and every spatial derivative everywhere on a whole line $X=\text{constant}$. You can choose the next line after seeing all the previous replies.

### No finite stopping point on the opening hill

Run any deterministic survey for a finite number of steps on $h_0$. Suppose it asks for lines $X=X_1,\ldots,X_n$. All sufficiently early frames agree on all these lines. Indeed, choose $2t$ smaller than the least positive $X_i$, if there is one. At a negative $X_i$ or one beyond $2t$ the functions agree in a neighbourhood. At zero all derivatives agree by continuity from the left.

The reply to the first question is identical. So the second question is identical too. Induction gives the same sequence of replies and the same decision, including a decision to stop. Yet those frames still give all six rows on page [2](#p2). **A rule that is always right cannot stop on the unchanged hill.**

### Even with a promise that the hill changed

The unchanged hill belongs to row I. We also get row I at $u=98.5$, where the hill really has changed. Each other row already requires a change. Pages [45–46](#p45) prove that every $u\ne99$ produces a detectable difference somewhere in the uncut strip.

Thus all six answers survive the same finite run even under this promise. A common finite budget would force a correct rule to stop on each of six different hills with identical replies. This is impossible. The argument also works for ordinary spot readings, since a full line gives every spot on it.

### What the conclusion leaves open

A different number of readings on each hill might suffice. In this film that is exactly what happens. We first locate a change and identify the setting with twenty further spots. Pages [65–72](#p65) reduce twenty to five, or to three with a choice on the way. To get the walking answers alone takes fewer. The initial search can take arbitrarily long.

> **Lean 4** · `Water.LocalView.tested`, `Water.Movie.held`, `survey` and `Water.Compass.no_budget`. The instrument may keep arbitrary state. The line direction is fixed. Page [48](#p48) shows what a single section in another direction can reveal.

<a name="p45"></a>

## 45 · Four spots on each of five lines

Suppose the survey has found one height different from the opening hill, at $(X_0,Y_0)$. Where should the next readings be?

### Theorem 3F A finite follow-up

By page [42](#p42), $0<X_0<2t$. Hence in the strip $0<X<X_0/2$ the frame is exactly the original dial hill $f_{u(t)}$. We show how to read *any* dial setting between 97 and 100 in *any* strip $0<X<d$, however narrow. Use $d=X_0/2$ here.

Write $w=1/16$ km. On a line $0<X\le1/128$ the centre $a$ lies between $-2w$ and $2w$. At our spots the height is $F(X)+B(X)W(Y-a)$ with $B(X)>0$. Measure at

```math
Y=-2w,\quad -w,\quad 0,\quad w .
```

![Two displaced crests have matching heights at the middle mark. Moving sideways distinguishes them.](figures/marks.png)

**Why several spots?** Two shifts can give the same height in the middle. Here the left and right marks 62.5 m away break the tie. The dot at each top edge marks a survey position.

### Why four heights identify the centre

If $a<b$ are two candidates, choose the mark $Y$ just at or before $a$. Then $Y\le a<Y+w$. The bump strictly decreases as its argument moves away from the centre until it reaches zero. So $W(Y-a)>W(Y-b)$. This also distinguishes a candidate at the extreme right, without a fifth spot there.

### Where the five lines go

Choose $L=2\pi n+\pi/2$ so large that $L^2\ge128$ and $L^2>1/d$. Write $K=4L^2$ and $\delta=1/100$. Take $X=1/k$ for

```math
\boxed{k=L^2,\quad K,\quad 9L^2,\quad K-\delta,\quad K+\delta .}
```

 All five lines lie in the strip. The twenty locations are now fixed before we know any of their heights. Page [46](#p46) shows how the five centres give the dial.

> **Lean 4** · `Water.Compass.mark_strict`, `identified`, `get_location`, `points`, `unique_dial` and `twenty`. Pages [68–71](#p68) improve this bound from twenty to five. Three fixed spots suffice if we need the dial only on dry hills (page [59](#p59)).

<a name="p46"></a>

## 46 · Reading the dial from five centres

Write $a_k$ for the sideways position of the crest on the line $X=1/k$. At the four sampling spots on each of these columns the common twist and the cut-off are inactive. The two formulae on pages [22](#p22) and [31](#p31) reduce to

```math
a_k=
 \begin{cases}
 \dfrac{S(99-u)}{16}\left(1+\dfrac{S(98-u)}{\sqrt k}\right)\sin\sqrt k,
      &97\le u<99,\\[5pt]
 \dfrac{S(u-99)}8\sin(ku),&99\le u\le100 .
 \end{cases}
```

### 1 Separate the two kinds of motion

For $u<99$ the first three centres have signs $+,0,-$ because the sines are taken at $L,2L,3L$. On the other branch, if $a_K=0$ then $a_{L^2}=a_{9L^2}$. Indeed, either the amplitude vanishes or $Ku$ is a multiple of $\pi$ and the phases differ by $8L^2u=2Ku$. So the sign pattern identifies the first branch exactly.

On that branch $a_{L^2}$ decreases strictly with $u$. The bonus decreases up to 98, then the main factor decreases to zero. Thus the first centre alone fixes $u$ once the branch is known.

### 2 Read the faster motion

For $u\ge99$ the two nearby lines are the key. If $a_K\ne0$, addition of sines gives

```math
\cos(\delta u)=\frac{a_{K+\delta}+a_{K-\delta}}{2a_K}.
```

 Cosine decreases strictly on $[0.99,1]$. If $a_K=0$ use instead

```math
|a_{K+\delta}|=\tfrac18 S(u-99)\sin(\delta u),
```

 which increases strictly with $u$ on $[99,100]$. This covers the still dial too.

### 3 Find the first discrepancy

Use the twenty spots on page [45](#p45) successively for $d=1,1/2,1/3,\ldots$ km. Compare with the known opening readings. If the hill differs, then $t>0$ and $u(t)\ne99$. Eventually $d<t$. The twenty heights in that group cannot all match, by uniqueness. When a height differs, the three fixed marks on page [59](#p59) or the adaptive pair on page [51](#p51) identify the row on page [2](#p2).

> **Lean 4** · `Water.Compass.separate`, `high_unique`, `decode`, `detects`, `settles` and `once_found`. The inverse in Lean uses mathematical choice on exact real values. No numerical inversion procedure or unique film time is asserted.

<a name="p47"></a>

## 47 · How exact is an exact height?

Here are two frames for which the twenty spots work. The numerical sizes explain why the word “exact” matters.

Take $u=98$ and $99.4$ at the times

```math
t=\big(20\pi+\arcsin((u-98.5)/1.5)\big)^{-1}.
```

 Both exceed $0.015$. The marker on page [41](#p41) is still in the uncut region. Its height differs from the opening reading by about $163.1$ and $37.5$ nanometres respectively. From that one discrepancy we know we can use $d=h/2$, about 6.31 m. Choose $L=9\pi/2$.

### The five lines, in decreasing distance from the join

| $k$        | $X$ in m | Crest in m ($u=98$) | Crest in m ($u=99.4$) |        Full bump in m |
|:-----------|---------:|--------------------:|----------------------:|----------------------:|
| $L^2$      | 5.003515 |             $+62.5$ |            $-37.3084$ |  $1.66\times10^{-19}$ |
| $K-\delta$ | 1.250894 |           $+0.0111$ |            $-11.3968$ |  $1.31\times10^{-84}$ |
| $K$        | 1.250879 |                 $0$ |            $+24.0543$ |  $1.31\times10^{-84}$ |
| $K+\delta$ | 1.250863 |           $-0.0111$ |            $+37.6324$ |  $1.30\times10^{-84}$ |
| $9L^2$     | 0.555946 |             $-62.5$ |             $-0.8380$ | $4.14\times10^{-193}$ |

These rounded numbers show the scale. The two middle columns are inferred from the four heights on each line. The last column is the entire available signal $B(X)$ above the background. Any change between settings at a spot is at most that large.

### Try the two tests

Read the first, third and last lines. The signs $+,0,-$ select the slower motion at 98. The centre 62.5 m there is exactly $w$. This is VI, with two different walks. In the other column the central value is nonzero. The neighbouring sum divided by twice that value is about $0.54534$, giving $\cos(0.994)$ and hence 99.4. This is II. Even an infinitely long route cannot save the last dip.

### Where the survey fails in practice

On the three close lines the entire ridge is less than $2\times10^{-84}$ m high above its background. Ordinary machine arithmetic would round even the crest and the background to the same 400 m. The result concerns information in principle.

> **Scope** Pages [44–46](#p44) count observations for this one film. For two noisy heights see page [62](#p62). Page [76](#p76) concerns a wider class of landscapes. The numerical table is separate from the Lean proofs.

<a name="p48"></a>

## 48 · A single bent track can be enough

The direction of a section matters. Any finite number of entire lines $X=\text{constant}$ can miss all the action. A short trace across those lines can reveal the setting.

### Theorem 3G Start at the join

Write $u(t)=99$ for $t\le0$. Fix a continuous track in the square starting at the origin. It enters $X>0$ arbitrarily soon. It need never go straight or stay on one side. Two frames agree at every visited position on *some* positive initial interval if and only if their dials agree. The interval can depend on both frames.

For equal dials the frames coincide on some half-plane $X<d$, $d>0$, by page [42](#p42). Conversely let $u<v$ be two dials. Take $k$ large enough that $X=1/k$ is inside the uncut part of both frames. At small $|Y|$ the bump is centred at $a_k(u)$ on page [46](#p46). We will find arbitrarily large $k$ at which the two heights differ for *every* $|Y|<\eta$, with one $\eta>0$ independent of $k$.

### Three ways to separate the centres

**Both below 99.** Set $\sqrt k=2\pi n+\pi/6$. The two centres lie strictly between 0 and $w$, in decreasing order. The smaller stays bounded away from zero for these fixed dials. Near $Y=0$ it gives the strictly higher bump, even if the other bump vanishes there.

**One below 99.** Put $L=2\pi n+\pi/2$. In $[L^2,L^2+1]$ choose a zero of $\sin(kv)$. Then $\sin\sqrt k\ge1/2$. One centre is zero and the other at least $S(99-u)/32$.

**Both at least 99.** Take consecutive zeros of $\sin(ku)$, separated by $\pi/u$. At one of them $|\sin(kv)|\ge|\sin(\pi v/u)|/2>0$, by the sine subtraction formula. Again the centred bump wins throughout a fixed neighbourhood.

Continuity keeps $|Y|<\eta$ at the start. Reaching any positive $X$ uses every smaller positive $X$. This proves the claim.

To see why the dial need not identify the hill, take any row with a setting $u\ne99$. Find a changed spot with $X>0$. The same setting occurs at a time $s<X/2$, when the spot is unchanged. These different hills agree near the join.

> **Lean 4** · `Water.Track.different`, `profile` and `different_hills`. For every row, two different changed hills can agree on such a half-plane. The trace identifies the setting, with no promise of identifying the hill.

<a name="p49"></a>

## 49 · You need not aim for the origin

If you know all the places you visited and your exact height at each, a successful dry crossing determines the dial. You do not have to say where you crossed the join.

### Leave the joining line for the last time

Undo the common twist. Use $X$ along the ridge and $Y$ across it. We start at $X=-1$ and finish at $X=1$. There is a last visit to $X=0$. Call the sideways coordinate there $c$. For $k$ large take the first subsequent visit to $X=1/k$ and write $P(k)$ for its sideways coordinate. Then $P(k)\to c$. Indeed, by any later time the walk has already passed all sufficiently small positive $X$.

Assume two different dials $u<v$ give the same dry readings. On these rows the background is strictly below 400 m. Both raised bumps must contribute. Their symmetry and strict decrease with distance from the centre give

```math
a_k(u)\ne a_k(v)\quad\Longrightarrow\quad
 2P(k)=a_k(u)+a_k(v).
```

 Can a walker follow all these midpoints?

### The midpoints take both signs arbitrarily late

For two slow motions take $\sqrt k=2\pi n+\pi/2$ and $2\pi n+3\pi/2$. In both cases the centres differ, with both positive or both negative. For a mixed pair use the same phases, moving $k$ forward by at most one to make the fast centre zero. The slow centre keeps its sign.

For two fast motions take a zero of $\sin(ku)$ with $\sin(kv)\ne0$ as on page [48](#p48). At the adjacent zeros of the first wave the other sines add to

```math
2\sin(kv)\cos(\pi v/u).
```

 The cosine is negative. At least one neighbour has the opposite sign. These rows again have distinct centres.

Thus $c$ cannot be positive or negative. But if $c=0$, the separating rows from page [48](#p48) now lie in reach, with $P(k)$ arbitrarily close to zero. On those rows the two heights must differ. This is the contradiction.

> **Lean 4** · `Water.Track.both_signs`, `mirror`, `no_limit` and `on_foot`. The same known walk is compared on both hills. The proof allows infinite length and backtracking.

<a name="p50"></a>

## 50 · A single route on three kinds of hill

Any fixed finite survey can miss which of the three answers on page [7](#p7) applies. The route is chosen even before the survey.

### Theorem 3H Build the common route

Undo the twist. Follow the stationary crest with $X=z|z|$, $-1\le z\le1$. Replace only its initial stretch on the positive side by

```math
X=z^2,\quad Y=4z^2\sin(1/z),\qquad 0<z<r.
```

 Take $r=1/(n\pi)$ sufficiently small. The pieces join, and their speeds are bounded since $(z^2\sin(1/z))'=2z\sin(1/z)-\cos(1/z)$. Reapply the inverse coordinate change to get the actual walk.

On the opening hill this costs exactly 400 m. To see the only delicate part, write $q=\exp(-1/(4z^2))$, $D=W(4z^2\sin(1/z))$. Near zero the height above 400 is

```math
qD\,Z(z^2)-q^2P(z^2)
```

 with $Z,P$ smooth and $Z(0)>0$, by the flat factors on page [27](#p27). Now $D\to1$ and $D'$ stays bounded. After division by $q$, the leading derivative is $DZ(z^2)/(2z^3)$, positive and dominant. The walk rises all the way out.

### Why it stays dry

Use settings $98.5,98,99.4$ at very early positive times, so $2t<r^2$. For $0<X<2t$ a sideways error at most $w-4X$ suffices by page [23](#p23). On the slow branch both positions have the same sine factor. The crest amplitude lies in $[0,w]$ and the walk’s is $4X\le w/2$. Their difference in magnitude is therefore at most $w-4X$. On the fast branch bound the error by $S(0.4)/8+4X$. This is below $w-4X$ at small $t$. These bounds include the transition back to the stationary hill.

### Why the budget hardly changes

If the speed bound is $K$ and gradients differ by at most $\eta$ on the square, the change in height along the walk is $K\eta$-Lipschitz. Across any partition the extra recorded descent is at most $2K\eta$. Page [43](#p43) makes this arbitrarily small. Run the survey on the opening hill. As on page [44](#p44), choose each of the three times small enough for the same replies. We can do this for any positive extra descent after fixing the route.

> **Lean 4** · `Water.Track.has_start`, `Start.stays`, `stable` and `three_remain`. A positive allowance is essential for the common walk across all three kinds.

<a name="p51"></a>

## 51 · Turn the first reply into a shortlist

We have a discrepancy at $(X_0,Y_0)$ between the unknown frame and the opening hill. This gives us one vital piece of information before we use a single further height.

### Theorem 3I Two readings suffice

By page [42](#p42), $0<X_0<2t$. Write $d=X_0/2$. Throughout $0<X<d$ we have the ordinary dial hill. We may use any sufficiently large $k$ and the sideways centre $a_k(u)$ on page [46](#p46).

With a dry walk in hand, use its first visits after the last exit as on page [49](#p49). Without one, take readings on $Y=0$. In either case the first height, if the raised bump contributes, pins the centre down to at most two possibilities. One is the reflection of the other about the position sampled. The case of a missing bump is on page [53](#p53).

### Choose the row carefully

Take $k$ a sufficiently large multiple of $2\pi$ with

```math
\tfrac14\le\sin\sqrt k\le\tfrac34 .
```

 Such choices exist. Round $(2\pi n+\pi/6)^2$ up to a multiple of $2\pi$. The change in the square root tends to zero. Now $\sin(100k)=\sin(99.5k)=0$ as well.

### Why each centre comes from only finitely many dials

Below 99 the formula decreases strictly with $u$. On $[99,100]$ it is

```math
a_k(u)=\tfrac18 S(u-99)\sin(ku).
```

 Its zeros are finite. Any nonzero value, if repeated infinitely often, would have an accumulation point by compactness. Both endpoints give zero, so that point is in the interior. Here the formula is real analytic. The identity theorem would make it constant throughout the interior, impossible by continuity at either end.

Thus the first reading, if on the bump, leaves finitely many possible dials. We do not assume any upper bound on the size of this list. We must still distinguish *all* of them with a single chosen spot.

> **Lean 4** · `Water.Track.wave_finite`, `useful_row`, `choose_turn` and `lit_finite`. The walk proof needs only the zero at 100 and a nonzero slow sine. The common choice here satisfies both tests.

<a name="p52"></a>

## 52 · Make all the fast waves agree on a start

How can we pick a single row after seeing the shortlist? Arrange for the fast waves to begin a new swing almost together. Then look a little way along it.

### Pick where the crests should go

Let $U$ be the finite list and $c=\lim P(k)$ the known sideways exit position. On the straight line use $P(k)=c=0$. Choose a small angle $\theta>0$ and a still smaller shift $\delta>0$. Aim for limiting centres

```math
b(u)=
 \begin{cases}
 S(99-u)\sin\theta/16,&u<99,\\
 S(u-99)\sin(\delta u)/8,&u\ge99 .
 \end{cases}
```

 For $\delta<\pi/200$ the fast targets increase strictly. By finiteness choose $\delta$ so every fast target lies below every slow one. We can put all targets below $w$, and below $c$ too if $c>0$. All are positive except the target at 99.

### Why we can achieve this

Put $L_n=2\pi n+\theta$. On a common subsequence the finite array

```math
\big(\sin(L_n^2u),\cos(L_n^2u)\big)_{u\in U}
```

 converges by compactness. For indices $n<m$ in that subsequence take

```math
k=L_m^2-L_n^2+\delta.
```

 Let $m$ tend to infinity first, then $n$. For fixed $n$, $\sqrt k-L_m\to0$ by rationalising the difference, so $\sin\sqrt k\to\sin\theta$. As both indices grow, subtraction of the fast phases gives cosine tending to 1 and sine to 0. Adding $\delta u$ gives $\sin(ku)\to\sin(\delta u)$. The bonus term divided by $\sqrt k$ vanishes. Hence $a_k(u)\to b(u)$ in this order of limits.

### Why no two readings will coincide

For distinct candidates the limiting sum is positive, and differs from $2c$. Thus no two centres are reflected about $P(k)$ sufficiently far along. Distinct targets separate the centres too. Two slow targets can coincide, but at each finite row with $\sin\sqrt k>0$ their actual centres are strictly ordered. All tests are finite in number. Choose a sufficiently late $n$ and then a sufficiently late $m$ for all of them together.

> **Lean 4** · `Water.Track.select_phases`, `sync`, `small_phases` and `second_row`. No assumption of independent or irrational frequencies is needed.

<a name="p53"></a>

## 53 · Put the two stops on the map

The same argument works on a winding walk you know to be dry, or on a straight survey line that could go underwater. The information you recover is slightly different.

### On the walk

The first reading gives a finite list by page [51](#p51). Choose the second row by page [52](#p52) and take the height on the walk where it visits that row. Two settings consistent with these readings must have equal second centres or be reflections about the walker, by page [49](#p49). We excluded both possibilities for distinct settings.

This recovers the *exact dial*. Only the two observed positions need be dry. The walk need not be straight, smooth, or finite. You need to know its positions to choose the visits. The second stop could lie earlier on the walk.

### On the straight line through the join

Take $Y=0$ and the first row on page [51](#p51). Suppose the first height equals the bare background $F(1/k)$. Then $|a_k(u)|\ge w$. What settings could do that?

For $u<99$, the amplitude is at most $5/64$ for $\sqrt k\ge4$. Multiplying by at most $3/4$ gives $15/256<w$. For $99\le u<99.5$ the amplitude is strictly below $w$. At $99.5$ the sine is precisely zero by construction. Thus we must have $u>99.5$. **All four walking answers are no.** We can stop.

Otherwise there is a finite shortlist. Use page [52](#p52) with $c=0$. The second centres all lie strictly inside $(-w,w)$, with distinct absolute values. At $Y=0$ the heights therefore distinguish every remaining dial.

### What is being counted?

The location of the initial discrepancy and the known film determine the first spot. The first reply can determine the second spot. The inverse can choose any setting consistent with the two replies. This counts exact heights, with no allowance for rounding, cost of calculation or cost of reaching a point.

> **Lean 4** · `WaterClaim.along_the_walk` and `two_more`. All coordinates of the straight survey lie in the square. A third mark gives all four answers without adaptation on page [59](#p59).

<a name="p54"></a>

## 54 · The step that separates 56 hills

Return to page [6](#p6). Use only the fact that the height has changed at $(0.012,0)$, with coordinates in kilometres. We are free to put both further spots within six metres of the origin.

### 1 A reply that leaves 56 possibilities

Take $k=56\pi$ and sample at $(1/k,0)$. This is about $5.6841051$ m along. Suppose we get precisely the full crest height $F(1/k)+B(1/k)$. Then $a_k(u)=0$ since $W$ reaches one only at zero.

The slow sine is about $0.6423$, excluding the slow branch. On the other branch, $u=99$ would leave the hill unchanged. Thus $\sin(56\pi u)=0$ and

```math
u=99+j/56,\qquad j=1,\ldots,56 .
```

 Every candidate is possible. Choose $1/t=20\pi+\arcsin((u-98.5)/1.5)$. Then $t>0.012$. At the original point the factor $1-S(128X-1)$ is still positive. The sine $\sin(u/0.012)$ is nonzero since its argument is a nonzero rational and $\pi$ is irrational. So this spot really has changed for every candidate. We are discarding its numerical height after detecting the change.

### 2 Take the second height

Replace $k$ by $k'=k+0.005$. The second spot is closer to the join by

```math
10^6\left(\frac1k-\frac1{k'}\right)\ {\mathrm{mm}}
 \simeq 0.16154\ {\mathrm{mm}}.
```

 The new sideways distance in kilometres is

```math
|a_{k'}(u)|=\tfrac18 S(u-99)\sin(0.005u).
```

 It increases strictly from one candidate to the next and stays below $w$, because $\sin(0.5)<0.5$. The height at the second spot therefore decreases strictly. Positions 27, 28 and 29 in the list lie just below, at and just above the critical $99.5$.

### Why the guarantee is stronger

A different first reply can lead to a completely different list. The same tiny step need not separate it. Page [52](#p52) lets the second position depend on the actual reply.

> **Worked calculation** These particular coordinates and rounded figures are an illustration derived from the formulae. The general assertion is checked in Lean. The numerical checks are in `stress.py`.

<a name="p55"></a>

## 55 · Fix the first spot before the challenge

We now give away the exact changed height as well as its address. The surveyor gets to choose any one further column, with all heights along it.

### Theorem 3J Two further readings can be necessary

However close to the start of the film we restrict attention, we can give one spot and one changed height with the following property. For every choice of column there are two frames matching that observation and the entire column. One admits a finite dry walk. The other admits no continuous dry walk.

### 1 Make the dial run round several times

Take $K=3\pi/2+2\pi n$ very large. Use $1\le r\le100$ and write

```math
t_r=(2K-r)^{-1},\qquad U(r)=u(t_r)=98.5+1.5\sin r.
```

 Indeed $\sin(2K-r)=\sin r$. At the proposed first column $X=1/K$ the local setting on page [42](#p42) is

```math
v=99+(U(r)-99)\,S(r/K).
```

 Thus the column has only just begun to change. Choose $K>1000$ with $K S(100/K)<1/2$, possible since $S(0)=S'(0)=0$.

### 2 Arrange one common reading

For now take any $0<\lambda\le1/8$ and use frames with $U(r)\ge99+\lambda$. Then

```math
0<\lambda S(1/K)\le v-99\le S(100/K).
```

 As $\sin(99K)=1$ and $K(v-99)<1/2$, we have $\sin(Kv)>1/2$. The crest shifts right by at least $\rho=S(\lambda S(1/K))/16>0$. Fix

```math
p=(1/K,-w+\rho).
```

 The opening bump covers $p$ strictly. On every one of the chosen frames it has moved just far enough to expose the bare ground. All give precisely $F(1/K)$, below the opening height.

Page [56](#p56) chooses a single $\lambda$ before any subsequent question. The edge of the bump lets the first reading be identical even though the settings differ.

> **Lean 4** · `Water.Track.mask_small`, `window`, `pushed_right` and `one_discrepancy`. This is a worst case for a supplied observation. It imposes no restriction on how the surveyor may use that information.

<a name="p56"></a>

## 56 · Let the surveyor choose

For a vertical column $X=x$, the setting it uses at time $t_r$ is

```math
99+(U(r)-99)D_x(r),\qquad D_x(r)=S(2-x(2K-r)).
```

 Put $a=8\pi+\arcsin(2/3)$, $b=a+4\pi$. On both upward passages $U(a)=U(b)=99.5$. Fix $\lambda=D_{2t_{12}}(a)/8$ in page [55](#p55). This is positive since $a>12$, and at most $1/8$.

### If the column is outside the change

For $x\le0$ or $x\ge2t_{12}$ use $r$ in $[1,12]$. Every such column is unchanged. We can realise $U=99.25$ and $99.75$ in this interval, giving opposite answers.

### If the column lies in the uncut part

For $0<x\le t_a$ use times after $t_a$, where that column uses the full dial. Since $1/x>1000$, zeros of $\sin(U/x)$ are spaced by $\pi x<0.1$. Choose a zero in each of $[99.25,99.35]$ and $[99.75,99.85]$. Both settings occur later, before $r=100$. Their centres agree on that column, so all its heights agree.

### In the transition

For $t_a<x<2t_{12}$ we have $8\lambda\le D_x(a)<D_x(10\pi)\le D_x(b)$. Indeed, the step argument at $a$ lies strictly between 0 and 1 and increases with $r$. Choose $s$ just above $a$, with $U(s)>99.5$, so

```math
\lambda<L=(U(s)-99)D_x(s)<D_x(10\pi)/2 .
```

 This is possible by continuity. At $10\pi$ the product is nonpositive and at $b$ it exceeds $L$. Somewhere between, say at $r$, the product equals $L$. Since $D_x(10\pi)\le D_x(r)\le1$, we get $99+\lambda<U(r)<99.5$.

Thus the column uses exactly the same setting on both frames. They give the same preliminary reading. One has $98\le U<99.5$ and the other $U>99.5$. Page [2](#p2) proves the difference. Any single height you can ask for lies on some such column. One further height can therefore fail.

> **Lean 4** · `Water.Track.find_overlap`, `any_column` and `WaterClaim.one_more_insufficient`. Agreement here is of heights along the chosen column. Transverse derivatives may differ.

<a name="p57"></a>

## 57 · Why two percentages can decide a walk

On page [53](#p53) we chose a second spot after reading the first. For the question of a dry route we can choose the two together.

### Theorem 3K Mark both spots now

Given a change at $(X_0,Y_0)$, write $d=X_0/2$. Choose any positive integer $n$ so large that $k=(n\pi)^2>129$ and $k-\delta>1/d$, where $\delta=\pi/199$. Both spots lie on $Y=0$. Use $X=1/j$ for $j=k,k+\delta$. At each divide the excess over the background by the height of the bump. These numbers are fractions of a full signal.

```math
P_j=\frac{h_t(1/j,0)-F(1/j)}{B(1/j)}.
 \quad \boxed{\text{Dry route}\iff P_k>0,\ P_{k+\delta}>0,\ P_k+P_{k+\delta}\ge1.}
```

 The picture on page [5](#p5) uses $n=5$ after a change at $X_0=0.012$ km. The two spots are about $0.2593$ millimetres apart.

![The circular condition on two distances becomes a straight boundary on the graph of two fractions of local height.](figures/quadrant.png)

The same three settings, first by distance from the crest in units of $w=1/16$ km, then by the fraction of the local ridge height. Green includes the boundary curve except for its hollow ends. The two coordinates refer to different cross-sections.

### A line in one picture, a circle in the other

Both positions are in the uncut strip. By page [46](#p46) put $r_j=16|a_j(u)|$. Then

```math
P_j=S(1-r_j^2)=1-S(r_j^2).
```

 A positive reading means $r_j<1$. With both positive, strict increase of $S$ on $[0,1]$ gives

```math
P_k+P_{k+\delta}\ge1\quad\Longleftrightarrow\quad
 S(1-r_{k+\delta}^2)\ge S(r_k^2)\quad\Longleftrightarrow\quad r_k^2+r_{k+\delta}^2\le 1.
```

 The next page shows exactly where the quarter circle is crossed.

> **Lean 4** · `WaterClaim.fixed_pair` and `just_add`. The second statement removes the need to invert the bump. The lower bound on page [55](#p55) applies even if both spots could be chosen in sequence.

<a name="p58"></a>

## 58 · A quarter turn at the critical setting

At $u_0=99.5$ the two distances are the absolute sine and cosine of one angle. Pythagoras gives the boundary. Why is it crossed only once?

Write $Q=r_k^2+r_{k+\delta}^2$. Below 99 the first shift is zero since $\sin\sqrt k=0$. The second has size less than $(5/4)(1/4)$ in half-widths by page [46](#p46), since

```math
|\sin\sqrt{k+\delta}|\le\sqrt{k+\delta}-\sqrt{k}
 =\frac{\delta}{\sqrt{k+\delta}+\sqrt{k}}<1/4.
```

 So $Q<1$. For $99\le u\le100$ put $g=S(u-99)$ and $e=|u-u_0|$. Now

```math
Q=(2g)^2 R,\qquad R=\sin^2(ku)+\sin^2(ku+\delta u).
```

 As $\delta u_0=\pi/2$, the two squares at $u_0$ add to 1. Replace just $\delta u$ by $\pi/2$. Since $|\sin^2 a-\sin^2 b|\le2|a-b|$,

```math
|R-1|\le 2\delta e\le e/20 .
```

### The growing swing outweighs the error

For $0<x\le y\le1/2$ set $D(x)=1/x-1/(1-x)$. Then $S(x)=1/(1+\exp D(x))$ and $D(x)-D(y)\ge (y-x)/(xy)\ge4(y-x)$. Thus

```math
\frac{S(y)}{S(x)}
  = S(y)+(1-S(y))\exp(D(x)-D(y))\ge1+2(y-x).
```

 Set $y=1/2$. For $u\le u_0$ this gives $2g\le1/(1+2e)\le1-e$, including $u=99$ directly. Reflection $S(1-x)=1-S(x)$ gives $2g\ge1+e$ above $u_0$. Hence

```math
\begin{array}{ll}
 99\le u<u_0:& Q\le (1-e)(1+e/20)<1,\\
 u_0<u\le100:& Q\ge (1+e)(1-e/20)>1 .
 \end{array}
```

### Do the ends spoil equality?

At $u_0$ we have $2g=1$. Neither of the two distances is 1. Otherwise $\sin(199k)=0$, making $199n^2\pi$ an integer. This contradicts irrationality of $\pi$. So both readings are positive. By page [2](#p2) this proves the test. With two positive readings, equality of the total to one singles out $u_0$.

> **Lean 4** · `Water.Track.mark_grid`, `step_below`, `quarter_error`, `sum_low`, `sum_edge`, `sum_high` and `visible_on`.

<a name="p59"></a>

## 59 · Three marks give the other answers

Make a third mark at $X=1/(k-\delta)$, still on $Y=0$. Put all three on the map before measuring.

### Theorem 3L Recover the setting on every dry hill

If the first two say there is no crossing, the four answers are already known. Otherwise $97\le u\le99.5$ and all three readings are positive. This follows as on page [58](#p58), with $-\delta$ for the third shift. So we know all three distances $r_0,r_+,r_-$, where $0$ denotes the middle frequency $k$.

### Tell which sort of ridge it is

For $u<99$, $r_0=0$ and $r_->r_+>0$. Indeed

```math
\sqrt{k}-\sqrt{k-\delta}>\sqrt{k+\delta}-\sqrt{k}>0.
```

 Both angles are small, so the first has the larger sine. The amplitude on page [46](#p46) is also at least as large at $k-\delta$. And $r_+$ strictly decreases with $u$, first through the bonus factor then through the main gain.

For $u\ge99$ the two outside distances are equal whenever $r_0=0$. Thus there is no confusion between the branches.

### Distinguish two fast settings

At a fast setting write $g_u=S(u-99)$, $T_u=\sin^2(\delta u)$ and $c=r_0^2/2$. Using the sine addition formula twice gives

```math
\frac{r_+^2+r_-^2-2r_0^2}{8}=(g_u^2-c)\,T_u .
```

 Suppose $99\le u<v\le99.5$ give the same $r_0$. Then $|g_u^2-c|\le g_u^2$ and, by page [58](#p58), $g_v^2-g_u^2>g_u^2(v-u)$, including $u=99$ directly. We have $T_v>1/2$ and $|T_v-T_u|\le(v-u)/20$. The change in the right side is strictly positive. The first term below exceeds $g_u^2(v-u)/2$ and the second has magnitude at most $g_u^2(v-u)/20$, so

```math
(g_v^2-g_u^2)T_v+(g_u^2-c)(T_v-T_u)>0.
```

 So the same triple cannot occur twice on the dry side.

> **Lean 4** · `Water.Track.triple_unique`, `recover_three` and `WaterClaim.fixed_three`. The lookup selects a compatible setting by mathematical choice. Page [73](#p73) shows how the first two cuts alone can fail.

<a name="p60"></a>

## 60 · The same total on opposite hills

If zero plus a hundred counts, we get the wrong answer. Could we use the *first* changed height to clear up the ambiguity?

### Theorem 3M One fixed preliminary height

No, even when you know it exactly. Choose

```math
j=43\pi,\qquad p=(1/j,-1/32),\qquad z=F(1/j).
```

 This spot is about 7.40 m from the join along $X$, then 31.25 m to one side. At the opening setting it is strictly inside the raised ridge. At $u_0=99.5$, $\sin(ju_0)=1$, so the crest moves to $Y=1/16$. The marked ground falls to $z$, the bare background.

The same reading holds from $u_0$ to $u_0+1/512$. The sine changes by at most $43\pi/512<1/2$ and $S(u-99)\ge1/2$. Hence the centre stays at least $1/32$ to the right. For each setting in this interval use the actual frame

```math
t(u)=\big(2\pi+\arcsin((u-98.5)/1.5)\big)^{-1}.
```

 All the spots here lie inside its uncut strip.

### Now choose the two sites

Take any grid on page [57](#p57) with $k>2048$. At $u_0$ both fractions are positive and add to one. Choose the very next multiple of $\pi$ above $ku_0$, say $N\pi$, and set $v=N\pi/k$. Then

```math
0<v-u_0\le\pi/k<1/512.
```

 At $v$ the first reading is exactly one since $\sin(kv)=0$. By page [58](#p58) the two squared distances add to more than one. The first is zero. So the second lies outside the ridge and gives no signal.

**The total is the same.** The preliminary spot and height are the same too. Yet the second hill has no dry path. The blocked hill may depend on the grid. We must retain the information that both readings were positive.

### An example with the very same marks

Take $k=(23\pi)^2$. At 99.5 we read about $20.26\%$ and $79.74\%$. At $v\simeq99.50042113$ we read exactly $100\%$ and $0\%$. The first case gives a continuous path of infinite length. The second gives no path at all.

> **Lean 4** · `Water.Track.missed_close` and `WaterClaim.same_total`. The number 2048 is a convenient sufficient bound. The simpler obstruction for the bare dial appears in `bare_and_full`.

<a name="p61"></a>

## 61 · How good would a whole map have to be?

Keep the preliminary reading on page [60](#p60) exact. Give me the height of every point on the square with any positive error allowance, however small. Can I decide whether you can get across?

### Theorem 3N (i) One map with two interpretations

**No.** Use the exact map at $u_0=99.5$ as the report. At the first spot the crest had moved by strictly more than necessary to expose the background. By continuity that spot stays bare on both sides of $u_0$.

The frame time $t(u)$ on page [60](#p60) varies continuously. Page [43](#p43) gives joint continuity of every spatial derivative. By compactness, these derivatives vary continuously in time *uniformly over the square*. For any finite order and any positive tolerance, take $u$ close enough on either side of $u_0$ for all derivatives through that order, and heights too, to agree with the report to within the tolerance.

Consider what this means for the walker. The central map itself permits only an infinite dry journey. Just below $u_0$ you have a finite dry route. Just above it you cannot get across at all. The first height still agrees exactly. These are three genuine smooth maps, one serving as a possible report for either of the others.

### What information would help?

Suppose you have a promise. If there is a crossing, you are at least $m$ dial units below the borderline, with $0<m\le1/2$. On the blocked side you could be as close to the borderline as you like. For example, take $m=0.1$. Settings up to 99.4 and all settings strictly above 99.5 remain possible.

**Then two heights have a positive error allowance.** Each can be wrong in either direction. The two positions and the opening hill are still known exactly. The assumption is a gap in the setting. The best pass stays at 400 m throughout.

Page [62](#p62) gives a formula. At the two positions on page [5](#p5), $m=0.1$ gives a sufficient allowance of about $5.0\times10^{-44}$ metres per height. This is a guarantee of mathematical stability, with no suggestion that we can build such an instrument.

> **Lean 4** · `WaterClaim.full_map_with_error`. The order is chosen before the two nearby hills. A report can include any chosen finite number of orders, each measured in its own derivative norm.

<a name="p62"></a>

## 62 · A positive allowance for two readings

### Theorem 3N (ii) The rule with a known gap

Take the two positions on page [57](#p57). Given $m$ as on page [61](#p61), put

```math
b=\frac m4,\qquad c=bS(b),\qquad
 \varepsilon=\frac c8\min\{B(1/k),B(1/(k+\delta))\}.
```

 Use the reported heights to compute the fractions on page [57](#p57). If each height is in error by at most $\varepsilon$, declare a dry route precisely when their sum is at least $1+c/2$. Both $c$ and $\varepsilon$ are positive.

![The guaranteed accuracy for the two-height test changes by many powers of ten as the excluded interval narrows.](figures/error.png)

For $k=25\pi^2$, a small change in the known gap can change the guarantee by many powers of ten. The plot shows one sufficient error bound. The largest possible tolerance could be greater.

### Why the gap works

In the dry case page [58](#p58) gives $Q\le1-m/2$. Indeed for the fast wave $e\ge m$ and $(1-e)(1+e/20)\le1-e/2$. For the slow wave $Q\le(5/16)^2$.

For $0\le x\le y\le1$ with $y-x\ge2b$, we have $S(y)-S(x)\ge bS(b)$. When $x+b\le1/2$, the growth estimate on page [58](#p58) gives

```math
S(x)\le S(x+b)/(1+2b)\le (1-b)S(x+b).
```

 This also holds at zero. Thus $S(y)-S(x)\ge bS(x+b)\ge bS(b)$. If $x+b>1/2$, reflect the interval to start at $1-y$. Its first $b$ units now lie below $1/2$ and reflection preserves the increment. Apply this bound with $x=r_k^2$, $y=1-r_{k+\delta}^2$. The true fractions add to at least $1+c$.

In the blocked case $Q>1$, so by monotonicity $S(1-r_{k+\delta}^2)\le S(r_k^2)$ even when a spot misses the bump. The true sum is at most one. The reported sum differs by at most $2(c/8)=c/4$. Hence the stated cutoff separates the two cases.

> **Lean 4** · `Water.Track.full_increment`, `room_left`, `reliable` and `WaterClaim.marked_with_error`. The same two sites work for every permitted $m$.

<a name="p63"></a>

## 63 · What did the surveyor learn?

For the known film, I point out a spot where the height differs from the opening hill. I give you its position alone. How many *further* heights do you need?

| Question                 | Choose as you go | Mark all at once |
|:-------------------------|-----------------:|-----------------:|
| Can you cross dry?       |            **2** |            **2** |
| All four walking answers |            **2** |           2 or 3 |
| Which setting is it?     |            **3** |           4 or 5 |

Numbers in green are exact worst-case counts. All readings are exact. If I also give you the changed height itself, the last entry becomes 3 to 5. Every other bound still holds.

### Why can one more height fail?

![Two settings on opposite sides of the dry crossing threshold give exactly the same reading on one column.](figures/overlap.png)

**Page [56](#p56).** Here $K=321.5\pi$. Dials near 99.49090 and 99.50944 give the same local setting of about 99.25473 on the column 0.75219 m along. Every height there agrees. Only the first permits a crossing.

### What changes the count?

**No sign of change yet.** Each changed hill can be detected eventually. There is no fixed budget. Even whole columns can miss all six cases (page [44](#p44)).

**You know a dry walk.** Two stops on it suffice to read the dial (page [53](#p53)). We have no matching lower bound with that extra knowledge.

**Some error.** Even a whole map may fail. Exclude a short interval of dry settings ending at 99.5 and two spots tolerate positive error (page [62](#p62)).

> **Where next** Pages [64–72](#p64) explain the last row. Page [73](#p73) explains why even two whole cuts can leave the length in doubt. Page [75](#p75) returns to a wider class of landscapes.

<a name="p64"></a>

## 64 · What if you cannot cross anyway?

Two heights can tell you there is no dry route. Can you still tell which setting you are looking at? Try these two blocked hills.

Take settings $99.92$ and $99.96$, at the times on page [60](#p60). For each of the three cuts below use $X=1/(n\pi)$ km. The mark is on the middle line, $Y=0$. The height on the opening hill there is the full crest height.

![Two marked spots miss the raised ridge. On the final column the profiles of the two hills coincide.](figures/blind_column.png)

The black dot is the reading at the same place on both hills. On the first two cuts the whole raised ridge has moved past that spot. On the last cut every point of the green curve lies under the orange dashes.

### Which readings agree?

For $n=43$ we are down to the bare background on both hills. This is our supplied change. For $n=44$ the same thing happens. The two crests are about 124.75 m and 85.57 m to one side. Each is more than 62.5 m from the mark.

At $n=50$ the two phases are $4996\pi$ and $4998\pi$. Both sines vanish. Even the entire column of heights agrees.

### Find a place that separates them

Move 50 m sideways on the second cut, to the blue marks. One reading stays on the background. The other picks up about $83.3\%$ of the ridge. That is a height difference of less than a trillionth of a metre.

> **Try it** Open [**At 400 metres**](https://science.experimentsin.ai/skyline/essai-05/) and move the spot across the two curves. This pair illustrates one choice of sites. In the general lower bound the pair of settings can depend on the survey.

<a name="p65"></a>

## 65 · The third height can settle it

Tell me where one height differs from the opening hill. I can mark two spots straight away. Tell me the heights at those two and I can mark a third. After that I know the exact setting.

### Theorem 3O Three heights suffice and can be necessary

This holds for every changed frame, even when you cannot cross. With only two further heights it can fail, even if you can choose the second after seeing the first. Pages [66–67](#p66) prove necessity.

### How to choose the first two

Choose $k$ as on page [51](#p51). Use $X=1/k$ in the uncut strip. Put one mark a half-width either side of the middle line, at $Y=\pm w$ with $w=1/16$ km. Write $a$ for the signed position of the crest in half-widths. We have $-2\le a\le2$.

**At least one raised reading.** A height above the bare background determines your distance from the crest. There are at most two possible signed positions of the crest.

**Both readings bare.** The open intervals $(-2,0)$ and $(0,2)$ are precisely where one or the other reading is raised. The only remaining possibilities are $-2,0,2$.

Each possible centre gives just a finite list of settings by page [51](#p51). With that list, choose a third spot on the middle line by page [52](#p52). Its height separates every remaining possibility. This proves sufficiency. The choice need not be computationally efficient.

### The 56 settings again

Take the example on page [6](#p6). On $k=56\pi$ two bare readings at $\pm w$ force the centre to be zero. At $\pm2$ the gain would have to be one, requiring $u=100$, where the sine vanishes. So we have precisely the same list of 56, ignoring the original changed value. The third height on page [54](#p54), about $0.162$ mm nearer the join, distinguishes them all.

**Try a longer step in the offline experiment.** Use $k+\pi/199$ instead, about $0.510$ mm nearer the join. The sideways distance in half-widths is $2S(j/56)\sin(\pi u/199)$. It reaches one at $j=28$. For $j\ge29$, $S(j/56)>0.53$ and the sine exceeds $0.999$. So **29 settings give the same bare reading**, including 28 which lets you cross and 29 which blocks you. Below 28 the distances increase strictly and stay below one.

### What exactly have we identified?

Think of the setting as a label on a frame of film. The same label can recur in different frames. It tells us how the ridge winds close to the join, and with it the answers to all four walking questions. It need not tell us how far along the ridge the change extends. Page [48](#p48) explains why one may know the setting and still be unsure of the hill.

> **Lean 4** · `Water.Track.twin_finite`, `twin_row` and `WaterClaim.three_steps`. Only the third position uses the new heights. The two step sizes above are worked examples checked separately in `stress.py`.

<a name="p66"></a>

## 66 · Keeping a whole set of possibilities

Fix one position and one changed height. Let the surveyor take another height anywhere. After that reply, offer *all* the heights on any one column $X=\text{constant}$ of their choice. We can still leave the setting uncertain.

### 1 Where to hide the answer

Restrict the dial to $I=[99.9,100]$. All four walking answers are no. For $k=1/X$ large, the crest on an uncut column is, in half-widths,

```math
A(k,u)=2g(u)\sin(ku),\qquad g(u)=S(u-99)>0.99 .
```

 The bound follows by inserting $0.9$ in the smooth step. The following fractions of a period can be set aside independently at three different frequencies.

![Orange intervals forbid some positions of the final mark, leaving part of a period available.](figures/arcs.png)

Count the exclusions in orange. Their sum is less than one period in proportional terms. We will allow for partial periods at each end.

### 2 How much of the dial is left?

**Supplied height.** Use $Y=0$. Exclude phases within $0.18\pi$ of a multiple of $\pi$. Elsewhere $|\sin|>0.51$, so $|A|>1$ and the height is bare. On the opening hill it is the full crest. The excluded fraction is $0.36$.

**First reply.** Write $y=Y/w$. If $|y|\le1/2$, exclude phases within $0.3\pi$ of a multiple of $\pi$. Elsewhere $|\sin|>0.79$. If $y>1/2$, retain the arc from $1.1\pi$ to $1.9\pi$, where $\sin<-0.29$. If $y<-1/2$, use the opposite arc. In each case $|y-A|\ge1$, so the reply is constant. At most $0.60$ is set aside. Far from the ridge even the common twist cannot introduce a difference.

**Last column.** Exclude phases within $0.01\pi$ of the zeros of cosine. This costs $0.02$ and leaves $|\cos|>0.02$.

> **Lean 4** · `Water.Track.Survey.excluded_bound`, `baseline_arc`, `small_arc`, `last_arc`, `bare_at_any` and `actual_change`. The arcs belong to different periodic functions of the same dial.

<a name="p67"></a>

## 67 · A column that has to repeat

### 3 The column cannot be one-to-one

With frequencies $k\ge 10^6$, removing a fraction $f$ of each period from $I$ costs at most $0.1f+0.00002$ in dial length. Count the complete periods and allow two extra lengths of at most $2\pi/k$. Even if the three exclusions never overlap, the remaining set $E$ has length at least

```math
0.1(1-0.36-0.60-0.02)-3(0.00002)>0.001.
```

 On the last column, differentiate in the dial

```math
A_u(k,u)=2g'(u)\sin(ku)+2kg(u)\cos(ku).
```

 Choose $M\ge10^6$ so large that $2\max_I|g'|\le M/100$. On $E$, $|A_u|\ge10^4$ whenever $k\ge M$. If $A$ were one-to-one there, the change of variables formula on the measurable set $E$ would give

```math
4\ \ge\ |A(k,E)|=\int_E |A_u(k,u)|\,du\ \ge\ 10.
```

 So two distinct settings give the same signed centre and hence the very same column. This use of length needs no independence between the phases.

### 4 Making the times fit the observations

Before the survey, choose four disjoint time intervals below $1/M$. In each, every setting in $I$ occurs. Each later interval starts after twice the end of the preceding one. This is possible because $1/t$ passes through infinitely many turns. Put the supplied spot at $Y=0$ with $0<X_0$ below all four intervals.

For any first position keep a pair of intervals on which the column is either uncut throughout ($0<X<t$) or unchanged throughout ($X\le0$ or $X\ge2t$). Use the earlier pair if $X$ reaches the start of the third interval, the later pair otherwise. Give the constant first reply from page [66](#p66), or the reference height on an unchanged column.

Now the last column has been chosen. The same split leaves one interval. Every active frequency exceeds $M$. An unchanged observation needs no exclusions. For an unchanged last column we may use any auxiliary frequency above $M$. Realise the two distinct settings in this one interval.

> **Lean 4** · `Water.Track.Survey.short_image`, `time_bands`, `together`, `WaterClaim.two_can_miss` and `final_section`. This proves necessity in Theorem 3O.

<a name="p68"></a>

## 68 · What if all the marks must go now?

The third position above depends on the heights you bring back. Suppose we have to send the map out once, with every place already marked.

### Theorem 3P Six fixed heights recover the dial

Given the position of a change, six further spots suffice on every frame showing that change. This brings the bound on page [45](#p45) down from twenty to six. The argument serves twice. Page [71](#p71) will show how to save one more mark.

Choose $k=(n\pi)^2$ far enough into the uncut strip. Use three nearby frequencies $j=k-h,k,k+h$, and $X=1/j$ km. On each line mark $Y=\pm bw$ with a slightly different $b$.

![Six survey marks sit in pairs on three nearby cuts, with the differences in offsets magnified.](figures/stagger.png)

Diagram of the six marks. Both the spacing between lines and the differences between offsets have been enlarged. Real offsets are all close to one half-width.

### How can two marks per line work?

In units of $w$, let $a(j,u)$ denote the signed crest position. Arrange $|a|<1+b$ on each line. Then at least one mark is on the raised ridge. If two settings agree at both marks, either their centres agree or the centres are reflections about a mark. In the second case

```math
|a(j,u)+a(j,v)|=2b .
```

 But each crest moves at most $200h$ between the middle line and a side line. The same central sum would have to lie within $400h$ of $2b$. The three candidate intervals are disjoint because their centres differ by at least $2000h$.

**So at least two lines give the very same signed centre.** Page [69](#p69) explains why even the remaining ambiguity disappears.

> **Lean 4** · `Water.Track.fork`, `StripGrid.step`, `ambig_bound` and `ordered_cases`. The six positions use only the location of the supplied discrepancy.

<a name="p69"></a>

## 69 · Why the third line works

Write $A(j,u)=2g(u)\sin(ju)$ and $D(j,u)=2g(u)\cos(ju)$ on $99\le u\le100$. Choose $0<h<10^{-5}$ small enough that throughout this interval

```math
2-|A(k,u)|>10^4h,\qquad
 \big||A(k,u)|-1\big|+|D(k,u)|>10^4h .
```

 The left sides are continuous and strictly positive. A zero would require a sine extremum at $100$ or at $99.5$ respectively. Either contradicts the irrationality of $\pi$ since $k=n^2\pi^2$. Changing frequency by at most $h$ changes $A,D$ by at most $200h$. For $u<99$ the central shift is zero and the others have magnitude at most $2h$ by the sine difference bound in the slow formula. Thus the marks on page [68](#p68) work even at the endpoints.

### Suppose one reflection remains

Let $u<v$. The two matching lines give central shifts differing by at most $400h$. The reflected line gives an absolute central sum within $6400h$ of 2. Thus the absolute central shift at $u$ is within $3400h$ of 1. Both settings must be fast.

Take the two matching frequencies $i,i+r$, where $0<r\le2h$. Put $x=A(i,u)=A(i,v)$. Then $|D(i,v)|>|D(i,u)|$ by strict growth of $g$. At the second frequency the two expressions

```math
x\cos(ru)+D(i,u)\sin(ru),\qquad
 x\cos(rv)+D(i,v)\sin(rv)
```

 are equal. By the reverse triangle inequality and the half-angle formulae,

```math
|D(i,u)|\le |x|\frac{\cos(ru)-\cos(rv)}{\sin(rv)-\sin(ru)}
 =|x|\tan\frac{r(u+v)}2\le400r.
```

 Hence $|D(k,u)|\le1000h$, contradicting the second strict bound.

### If all three centres agree

The slow case and separation of the two branches follow as on page [59](#p59), with $h$ in place of $\delta$. For two fast settings the side sum is $2A(k,u)\cos(hu)$. A nonzero central value recovers $u$. At zero the side magnitude is $2g(u)\sin(hu)$, strictly increasing. This proves Theorem 3P.

### How close are those marks?

For $k=(5\pi)^2$, put $u=7853.5\pi/k\simeq99.99386765$. Here $|\sin(ku)|=1$. The first inequality alone requires $h<2(1-g(u))/10^4<9\times10^{-75}$. Adjacent lines are then less than $2\times10^{-76}$ metres apart. This construction shows what exact data can do. We have no reason to think this spacing is necessary.

> **Lean 4** · `Water.Track.choose_strip`, `fast_pair`, `one_missing`, `all_three_agree`, `sites_identify` and `WaterClaim.six_spots`.

<a name="p70"></a>

## 70 · Two signed positions can be enough

We can save one of the six marks. The key is to know which side of the middle line the crest lies on. Here we prove the part of the argument for the fastest waves, including every blocked hill.

Keep $k$ from page [68](#p68). On $I=[99,100]$ write $A_u=2g(u)\sin(ku)$ and $D_u=2g(u)\cos(ku)$ as on page [69](#p69). Make $h$ smaller if necessary so that

```math
k(v-u)\ge1 \quad\Longrightarrow\quad
 (2g(v))^2-(2g(u))^2>(400h)^2\qquad(u,v\in I).
```

 This is possible. The left condition describes a compact set on which the difference on the right is strictly positive. We need no lower bound on the slope of $g$ at the endpoints.

### Suppose the crests agree twice

Take $u<v$ in $I$ with the same signed position on both $k$ and $k+h$. Write $x=A_u=A_v$. By the circle identity $A_u^2+D_u^2=4g(u)^2$ and strict increase of $g$, we have $|D_u|<|D_v|$. Put $\Delta=\sin(hv)-\sin(hu)>0$. Use the addition formula on page [69](#p69) and the larger cosine coordinate to obtain

```math
|D_v|\Delta
 \le |D_v\sin(hv)-D_u\sin(hu)|
 = |x|\,|\cos(hu)-\cos(hv)|\le |x|\,200h\Delta .
```

 In particular $x\ne0$ and $|D_v|\le400h$. The difference of squared radii is $D_v^2-D_u^2$, so our choice of $h$ forces $0<k(v-u)<1$.

### Two ways of measuring the same turn

First subtract $D_u\Delta$ inside the difference above. Since $\Delta\le h(v-u)$ and $\sin(hv)\ge h$,

```math
|D_v-D_u|\sin(hv)\le400h|x|\Delta,\qquad
 |D_v-D_u|\le400h|x|(v-u).
```

 But expanding the sine of a difference gives

```math
x\sin(k(v-u))=(D_u-D_v)\sin(ku)\sin(kv).
```

 Hence $|D_v-D_u|\ge |x|\,k(v-u)/2$, using $\sin z\ge z/2$ for $0\le z\le1$. This is impossible since $400h<k/2$.

**Knowing the two signed crest positions determines the setting on $I$.** A single spot height can leave a reflection ambiguity. We deal with that next.

> **Lean 4** · `Water.Track.choose_fine`, `right_angle`, `difference_bound`, `angular_bound` and `signed_pair`. The positions here are signed offsets, before converting them to spot heights.

<a name="p71"></a>

## 71 · Two pairs and one in the middle

I tell you where the hill has changed. You mark five places on your map before taking a single further measurement. With just those five heights you can recover the exact dial setting.

### Theorem 3Q Five fixed heights always suffice

Use the closer spacing chosen on page [70](#p70). Keep both marks on $k$ and both on $k+h$. On $k-h$ remove the pair and make a single mark at $Y=0$.

![Two offset pairs of marks and one central mark suffice to identify a setting.](figures/five.png)

The pairs are at $Y=\pm bw$, with $b$ as shown and $w=62.5$ m. The new mark is in orange. As on page [68](#p68), the small differences in spacing are greatly magnified.

### When neither pair leaves an ambiguity

Suppose $u<v$ fit all five readings. With matching signed centres on both paired lines, page [70](#p70) rules out $99\le u$. If $u<99$ the shift on $k-h$ has magnitude at most $2h$. Thus the middle mark there is on the raised ridge and gives the absolute shift. Now we have all three magnitudes. The slow case and the comparison between branches on page [59](#p59) apply with $h$ in place of $\delta$.

### When one pair leaves an ambiguity

Only one pair can do so, by page [68](#p68). Write $a_1,a_2$ for the two possible signed centres on the line $k-h$, in half-widths. The exactly matching pair gives $|a_1-a_2|\le800h$, since each centre moves by at most $400h$ from that line. The reflected pair has absolute sum $2-4000h$ or $2-6000h$. Hence

```math
0<2-6800h\le|a_1+a_2|\le 2-3200h .
```

 It follows that $2|a_1|\le|a_1+a_2|+|a_1-a_2|<2$. The middle mark is therefore on the raised ridge. Its common height implies $|a_1|=|a_2|$. As $a_1+a_2\ne0$, they must agree with sign.

We again have two exact matches and a reflection, which page [69](#p69) ruled out. This proves the five-mark guarantee.

> **Lean 4** · `Water.Track.fifth_reflection`, `fifth_match`, `five_identify` and `WaterClaim.five_spots`. The five marks use only the position where a change was found.

<a name="p72"></a>

## 72 · That last choice really matters

Suppose I point to the spot where the height has changed and tell you nothing about its new height. Three further readings work if the first two guide the last. Could any three fixed spots do as well?

![The surveyor can reserve the third choice until after the first two replies. Three sites committed in advance can fail.](figures/third_choice.png)

### Theorem 3R No fixed trio can guarantee the answer

There is one location of a change such that, for *any* three sites marked together, two blocked settings fit all three replies. Both show a change at that location. Their heights there need not be equal.

### 1 Make two of the new readings constant

Repeat the construction on pages [66–67](#p66) on $I=[99.9,100]$. This time start with eight time intervals. Halve the list for each of the three chosen sites. In the remaining interval each site is either unchanged or fully active and every setting in $I$ occurs. The supplied spot on $Y=0$ is fully active throughout.

For each site there is a set of exceptional settings outside which its reading is constant. By page [66](#p66) each set has length at most $0.06002$. Call the sets $A,B,C$. By counting how often each point occurs,

```math
|A\cup B|+|B\cup C|+|A\cup C|
 \le |I|+|A|+|B|+|C|\le 0.28006 .
```

 So some two together cost at most $0.094$ in excluded length. Keep those two replies constant. *We can choose which two because we already know the third site.*

### 2 Force the last reading to repeat

At the supplied spot a change only requires a nonzero shift. Exclude phases within $0.01\pi$ of a sine zero there. At the remaining site exclude the same margin around cosine zeros as before. Each costs at most $0.00202$. This leaves length at least

```math
0.1-0.094-2(0.00202)>0.001 .
```

 The change of variables on page [67](#p67) forces two settings to agree on the last column. All three replies agree. In particular, **the fixed minimum is four or five**. If I also tell you the new height at the supplied spot, our bounds are three to five.

> **Lean 4** · `Water.Track.Survey.pair_size`, `sign_of_change`, `wide_repeat`, `three_at_once` and `WaterClaim.three_can_miss`. The upper bounds are on pages [65](#p65) and [71](#p71).

<a name="p73"></a>

## 73 · Can you finish the walk?

The two marks on page [57](#p57) settle whether a continuous dry path exists. Replace each single reading with every height on a line right across the hill. Surely you can now tell whether a walk can be finite?

### Theorem 3S Even both complete cuts can agree

**No.** I can point to one changed spot on the middle line, as close to the join as you like. Whichever pair you then take by the rule on page [57](#p57), two frames can fit every height along both cuts. Both admit a continuous dry path. Only one admits a finite dry walk. The pair of frames may depend on your choice. I tell you where the change is, keeping its new height to myself.

![Two crest lines meet at cuts A and B, only 229 nanometres apart, and separate by 1.11 millimetres between them.](figures/two_cuts.png)

**One worked pair.** Follow each crest from A to B. The two agree exactly at both ends. At the blue line they are about 1.11 mm apart. The two axes have very different scales. A millimetre is a million nanometres.

### How to make the example

The changed spot is at $X_0=1/(61\pi)$ km, about $5.218$ m along. Take $k=(29\pi)^2$, $\delta=\pi/199$. The two cuts are at $1/k$ and $1/(k+\delta)$ km, both about 12 cm along. Choose the two dial settings by the rule on page [74](#p74) with

```math
v=261803\pi/k\simeq99.08975402,\qquad u\simeq97.57378771.
```

 Both crests are centred at A. Both lie about $5.436$ mm to the left at B. The whole cross-section is fixed once we know its centre. At $1/(k+\delta/2)$ hill V lies $2.718$ mm left of centre and hill I lies $3.831$ mm left. Try moving the cut in [the exploration](https://science.experimentsin.ai/skyline/essai-05/#bothCuts) under **Test**.

### What would settle the question?

One more mark at $1/(k-\delta)$ on the middle line suffices by page [59](#p59) when the three marks lie in the specified strip. **We still do not know whether some other two fixed spots always settle all four walking questions.**

> **Scope** The proof on page [74](#p74) concerns all eligible pairs for a suitable change position. The plotted pair is one explicit example checked separately in `stress.py`.

<a name="p74"></a>

## 74 · Making the two profiles agree

At cut A put both crests on the centre line. At B we still have enough freedom to make one meet the other.

### 1 Meet at the first cut

Use $k=(n\pi)^2$, $j=k+\delta$, $\delta=\pi/199$. Take $97<u<98$ and $99<v<99.2$. The slow sine at A vanishes. For the fast sine choose $kv=\sqrt k+2m\pi$ for some integer $m$. Then both vanish and the cosines agree. The slow hill is V on page [2](#p2), the fast one I.

### 2 Work out the available range at B

Put $\theta=\sqrt j-\sqrt k$, $b=\sin\theta$, and $G(v)=2S(v-99)\sin(\delta v)$. By the addition formula the signed centres in half-widths are

```math
(-1)^n\left(1+\frac{S(98-u)}{\sqrt j}\right)b
 \quad\text{and}\quad (-1)^nG(v).
```

 So we need $b<G(v)<b+b/\sqrt j$. For page [73](#p73) the three numbers in order are approximately $0.0000866401$, $0.0000869763$ and $0.0000875910$. Solve $S(98-u)=\sqrt j(G(v)/b-1)$.

### 3 Hit this range on every sufficiently fine grid

For $k>129$, $\theta=\delta/(\sqrt j+\sqrt k)$ lies in $(0,1)$. Thus $0<b\le1/\sqrt k$ and $b/\sqrt j\ge\delta/(4j)>1/(1000k)$, using $\sin\theta\ge\theta/2$.

Both $G$ and $G'$ vanish at 99. Take $99<r<99.2$ so that $|G'|\le10^{-6}$ on $[99,r]$. We have $G(r)>0$. For large $k$ there is $x$ in the interval with $G(x)=b+1/(10000k)$. Hence $x-99>100/k$. Round $x$ down to the last $v$ allowed by step 1. It is at most $2\pi/k$ away, so $v>99$ and $|G(v)-G(x)|<8/(10^6 k)$. This puts $G(v)$ strictly inside our range. As $u$ moves from 97 to 98, the continuous function $S(98-u)$ runs from one to zero. This gives the required $u$ strictly between the endpoints.

**Why the whole cut agrees.** On each cut, both hills insert the same signed wave into the same bump formula on page [14](#p14). Even in the common ring the formulae agree, since a change in the hill can only affect the core (page [16](#p16)).

### 4 Make one starting spot work throughout

Set $K=M\pi$ for a large positive integer $M$. At $(1/K,0)$ both frames differ from the reference. Indeed $\sin\sqrt K\ne0$ by irrationality of $\pi$, and $Kv=M(n+2m)/n^2$ is a nonzero rational, so $\sin(Kv)\ne0$. Take $M$ so large that every permitted $k>2K$ meets step 3. For either dial $q$ choose $1/t=2\pi+\arcsin((2q-197)/3)$. Then $t>1/K$ and all three columns are uncut. The opening ridge runs through the supplied spot. Both shifts move it away, so the height there is lower in each frame.

> **Lean 4** · `Water.Track.pick_angle`, `angle_control`, `pick_both`, `locked_phases`, `matching_cut`, `both_changed` and `WaterClaim.crossing_pair_misses_length`.

<a name="p75"></a>

## 75 · What if even the pass is unknown?

How much of the original landscape can you reconstruct from a particular way of observing it?

Go back to the square. Tell the observer the two summit positions and heights, all the areas above each level, and the exterior views on page [13](#p13). Suppose nobody tells them the height of the pass.

### Two possibilities, and only two

There is a survey for which the pass could be **360 m** or **710 m**. In each case one can supply a terrain where the best crossing is reached. The total descents can therefore be 440 m and 90 m. No landscape in the class with those same readings can have its best pass at 500 m. In fact the area readings alone exclude every intermediate answer in this example.

### Theorem 4 Prescribing the answers

Let $N(S,r)$ count how many intervals of length $r$ suffice to cover a set $S$ of heights, taking the smallest such number. Say that $S$ has upper box dimension zero if for every positive integer $k$

```math
\sup_{0<r\le1} r\,N(S,r)^k<\infty .
```

 For any one area distribution, the possible pass heights satisfy this condition. Conversely take *any* nonempty compact $S\subset(0,800)$ satisfying it. One can design an area distribution whose set of possible passes is exactly $S$. One terrain for each answer can be chosen so all share the north–south measurements and all the exterior observations too. There are even uncountable examples.

### Why this fits the 400 m story

The construction starts with the thin sets of possible heights in *Two summits, one skyline*. A common rearrangement outside the changing patches screens them on every side. It preserves the column cancellations and the exclusion of every height outside $S$. The choice of terrain for each answer need not be continuous. In a connected family with that fixed distribution the pass cannot travel across a gap.

> **Lean 4** · `Water.Wrap.all_directions_inverse`, `example_360_710` and `uncountably_many`. The survey is chosen after $S$. This is a new example. The published three-choice survey retains its third answer, 720 m.

<a name="p76"></a>

## 76 · What extra survey would be enough?

Imagine drawing parallel lines across a map. On each line separately a surveyor reports how much of it lies above *each* height. We know where the line runs. We do not know where on it the high stretches occur.

### Theorem 5 Every finite list can be defeated

Name any finite list of directions, then any pair $0<a<b<800$. Two smooth landscapes exist with those two pass heights, identical observations as on page [13](#p13) and identical reports on every line in every chosen direction. Both passes are attained. The pair and the common data may depend on your choices.

![A pattern of green and orange patches. Partners along each surveyed direction exchange equal amounts.](figures/switch.png)

A switching pattern before a common rotation. Angles run anticlockwise from the horizontal. Each line through a green point also goes through its orange partner. Replace the green patches by orange ones and vice versa. Along each surveyed line the gains and losses cancel.

For arbitrary directions build a finite pattern inductively. Make a translated copy along the next direction, reversing all colours. Earlier pairings survive in each copy and translation pairs the new direction. Use displacements avoiding coincidences, then shrink the pattern. A generic orientation in the local construction keeps auxiliary sites off both axes through the selected site.

To turn the pattern into a mountain, each small patch has the same background in its own coordinates and receives one of two smooth caps. Only the selected patch is on the crossing between the summits. The other patches have room to climb away sideways. A common increasing change of height puts the two crossing values at $a,b$, preserving all histogram equalities. Common high ground screens the changes.

> **Proof outline** The full construction and checks on extra local maxima are in `Water.Trade`, culminating in `finite_survey`. The picture shows the special polygon arrangement used for the rate on page [78](#p78).

<a name="p77"></a>

## 77 · Infinitely many directions suffice

Use lines $x+py=b$, with $b$ arbitrary. They cover all directions except the horizontal one. Even the total height along each line suffices for exact reconstruction from infinitely many distinct $p$. There is no requirement that they fill the compass. This is a classical projection argument associated with Rényi.

### From lines to moments

Write $H=f-g$. Integrate in $dy$ along the line. Physical line length contributes a constant factor $\sqrt{1+p^2}$, which can be divided out. Multiply each zero difference of totals by $b^n$ and integrate in $b$. By changing variables we obtain

```math
0=\int_D (x+py)^nH(x,y)\,dx\,dy
  =\sum_{j=0}^n \binom{n}{j}p^j\int_D x^{n-j}y^jH(x,y)\,dx\,dy .
```

 This polynomial vanishes identically once there are more than $n$ directions. With infinitely many, all moments vanish. Approximate $H$ uniformly by polynomials. Then $\int_D H^2=0$ and continuity gives $H=0$ everywhere on $D$.

### Theorem 6 The error for a finite number

In the smooth square class fix a common Lipschitz bound $L$ on the derivative, using the maximum coordinate norm and its dual. For $m\ge1$ distinct parameters and equal totals at all offsets,

```math
|s_f-s_g|\le\|f-g\|_\infty\le 2097152\,\pi L/m^2 .
```

 There is a fixed $L$ for which the largest possible ambiguity over all choices of $m$ directions and both landscapes is at least $c/m^2$ for some fixed $c>0$. Even the stronger surveys of Theorem 5 allow this. Equally spaced grids with odd $m$ suffice for examples. The lower bound need not hold for each particular list.

So the order is sharp in this sense. Doubling the number of directions quarters the scale $1/m^2$. The constants are conservative, and exact readings matter. A cluster of nearly parallel directions may be badly affected by tiny errors.

> **Lean 4** · `Water.Scan.recovery`, `finite_recovery`, `Water.Precision.sharp_rate` and `odd_grids`. The Lean proof uses localising polynomials also for exact recovery.

<a name="p78"></a>

## 78 · Why does the error scale as $1/m^2$?

Suppose $\max_D H>0$. A maximiser $(a,b)$ lies in the interior since $H$ vanishes on the rim. There the derivative vanishes. The derivative bound gives

```math
H(a,b) \le H(x,y)+2L\big((x-a)^2+(y-b)^2\big).
```

 We want to average this near $(a,b)$ using a nonnegative polynomial of degree below $m$. Its integral against $H$ will vanish by page [77](#p77).

### Build a narrow polynomial

Start with $w_0(x)=1-(x-a)^2/16$, put $w_{j+1}=2w_j^2-1$ and let

```math
K_a(x)=\bigg(\prod_{j=0}^{k-1}w_j(x)\bigg)^4,\qquad r=4/2^k.
```

 The degree of $K_a(x)K_b(y)$ is at most $16(2^k-1)$. Choose the largest $k\ge0$ with this quantity below $m$, so $rm\le128$.

On $[-2,2]$, $K_a\ge1/4$ for $|x-a|\le r/2$, and

```math
(x-a)^2 K_a(x)\le\frac{4r^4}{r^2+(x-a)^2}.
```

 These estimates follow by the double-angle recurrence. The first gives mass at least $r/8$ even at the edge. The second integrates to at most $4\pi r^3$. The normalised second moment is therefore at most $32\pi r^2$. Averaging the initial inequality with the product kernel gives $128\pi Lr^2$. Interchange $f,g$ to bound both signs. Uniform height error bounds the change of every route minimum and hence its supremum.

### Why the lower examples have the same order

In the alternating $2m$-gon on page [76](#p76) the patches can have radius proportional to $1/m$. A cap of radius $r$ can be raised by a constant times $r^2$ with uniformly bounded second derivatives. The construction controls the joins and the whole mountain uniformly too. Use the next odd grid and drop one direction if necessary.

> **Proof outline** `Water.Kernel`, `Concentration`, `Uniform` and `Polygon` are source modules. The size of the patch, including its separation from the two axes, is part of the lower-bound proof.

<a name="p79"></a>

## 79 · Why an integral of the slope appears

Return to the original unit disc model for *Planar mountain passes*. Area here is divided by $\pi$ so the whole disc counts as one. Use two distinct interior points above their pass $s$, with no rim point at $s$. Assume continuity on the disc, $C^1$ inside and the gradient control on page [11](#p11). Define

```math
B_f(s,\varepsilon)=\frac{\Pr(|f-s|<\varepsilon)}{2\varepsilon},
 \qquad J(q)=\int_q^1\frac{dr}{\omega(r)},\qquad
 M\int_0^{r_\varepsilon}\omega(v)\,dv=\varepsilon .
```

### From one circle to many

The circle lemma gives a critical point at the pass where both sides of the crossing touch every sufficiently small circle. At radius $r$ the gradient is at most $M\omega(r)$. Each crossing of the contour on that circle therefore supplies a length about $2\varepsilon/(M\omega(r))$ in the measured band. Integrating these lengths in $r$ explains the reciprocal. Below the scale $r_\varepsilon$ the whole small disc is in the band, by integrating the gradient outwards.

### Theorem 7 How much is unavoidable?

With a divergent Osgood integral, the largest universal leading coefficient, allowing an additive constant depending on the terrain and the declared budget, is

```math
\boxed{\displaystyle B_f(s,\varepsilon)\ \ge\
          \frac{4}{\pi M}\,J(r_\varepsilon)-O(1).}
```

 For $\omega(r)=r$, $r_\varepsilon=\sqrt{2\varepsilon/M}$. The unavoidable growth is therefore at least $\frac{2}{\pi M}\log(1/\varepsilon)-O(1)$.

This is the precise sense of sharpness. There are matching examples, and other hills can have much more land in the band. A logarithmic density at an ordinary saddle is compatible with the finite half moment on page [20](#p20). The winding ridge is much flatter.

> **Lean 4** · `Water.best_coefficient`. The earlier order estimate for a particular matching example and the best universal lower coefficient are different claims. Page [80](#p80) gives the argument for the factor four.

<a name="p80"></a>

## 80 · Four crossings, or one long arc

### Lower bound

Around the critical point supplied by the circle argument, every small circle meets both the part above $s$ reached from the first summit and the closure of the remaining high ground. If all crossings at $s$ are transverse along the circle, those two sides give disjoint arcs above $s$ separated on both sides by lower ground. There must be at least four level points.

Write $d=\varepsilon/(M r\omega(r))$. If the four angular intervals of radius $d$ are disjoint, they supply $8d$ in angle. If two centres are too close, Rolle’s theorem gives a stationary point within $2d$ of one. A tangency already gives such a point. When $d\le 1/256$ and $\omega(r/32)\le\omega(r)/8$, the angular derivative changes by at most $M r\omega(r)/4$ over $6d$. An interval of radius $4d$ about the nearby level point then works.

In the other modulus case one ordinary interval suffices for the weaker target $4/(32M\omega(r/32))$ in arc length divided by $2\varepsilon$. The same target follows in the first case by concavity. Integrating from $256r_\varepsilon$ to a fixed small radius $R$ and changing variables to $r/32$ gives page [79](#p79). The two discarded end pieces cost at most $\log(256/R)$ in the integral, since $\omega(r)\ge r$.

### Matching upper bound

Write $w(t)=\operatorname{sgn}(t)\omega(\min(1,|t|))$. Use $Y(t)=\int_0^t w(4v)/4\,dv$ and $X(0)=0$, $X'(t)=w(4b(t))/4$, where $b(t)=2\max(-1/8,\min(1/8,t))-t$. The terrain $X(x)-Y(y)$ has $M=1$ and the pass is at zero. Near zero $X=Y$.

In each of the eight sectors put $t=\min(|x|,|y|)$. Where $t>r_\varepsilon/4$, the band in the other coordinate for $|x|,|y|\le1/8$ has width at most $4\varepsilon/\omega(4t)$. The eight integrals give at most $8\varepsilon J(r_\varepsilon)$. The inner core and outer slopes add $O(\varepsilon)$. Divide by $2\pi\varepsilon$.

> **Proof outline** `Water.four_level_points`, `fourfold`, `slice_estimate` and `additive_band` give the lower bound. `Water.Model.upper` gives the explicit additive allowance $200/\pi$ for the model.

<a name="p81"></a>

## 81 · When could a pass move unnoticed?

The waterline observation has a small error. How far can the pass travel during a continuous alteration of the ground before the readings have to change?

Use the disc assumptions on page [79](#p79). Keep the two marked points fixed, require $M\ge1$, and fix $0<R\le1$. Every critical point at the pass height must stay at least $R$ from the rim and the two marked points. A single report $A(t)\in[0,1]$ has to fit the whole family at every real waterline $t$,

```math
\big|\Pr(f\ge t)-A(t)\big|\le\delta .
```

 The family need only be connected in the uniform norm. Two unrelated hills fitting the same report would ask a different question.

### Theorem 8 The cost of passing through every height

For all sufficiently small $\delta>0$, the gap between any two pass heights in such a family is less than

```math
\frac{\pi M}{J(\delta)}.
```

 Here $\delta$ is a fractional error. For a Lipschitz gradient this decays as $1/\log(1/\delta)$. If the *same* report is held fixed as accuracy improves, the gap is $o(1/J(\delta))$, even allowing jumps in the report.

### How the budget gets used

Changing all heights by at most $\eta$ changes the pass by at most $\eta$. So the family has to realise every intermediate pass height. Pack bands of equal width $2\delta$ across this interval. At each centre some terrain has its pass there. Theorem 7, with common room, forces a large area fraction in that band. The report must fall by at least that fraction less $2\delta$ between its ends. These falls telescope and together cannot exceed one. This is why one common report constrains an entire sweep.

> **Lean 4** · `Water.uniform_rate` and `fixed_report`. The constants are upper guarantees. The matching examples in `construction.tex` and `fixed.tex` are written arguments.

<a name="p82"></a>

## 82 · Six readings, then look again

If the pass is an ordinary saddle with controlled curvature, a more local question becomes possible. Suppose we have confined it to $[z,z+h]$. Which waterlines should we try next?

### Look just outside the interval

Let $F(x)$ be the fraction below height $x$ and write $\Delta_h F(x)=F(x+h)-2F(x)+F(x-h)$. This compares the land in two adjacent height bands. A constant background density cancels. Read $F$ at the six heights

```math
z-3h,\quad z-2h,\quad z-h,\qquad z+2h,\quad z+3h,\quad z+4h .
```

 The two triples give the contrast to the left and right of the interval. Moving the saddle towards one triple strengthens its signal and weakens the other.

### What is assumed for the upper guarantee

Put $\psi(v)=-v\log|v|$ with $\psi(0)=0$. Suppose each candidate has a coefficient $a\ge a_0>0$ and for $0<h\le H$, $|x-s|\le 5h$ satisfies

```math
\big|\Delta_h F(x)-a\Delta_h\psi(x-s)\big|\le K h\,\sigma(\sqrt h).
```

 With exact answers, all remaining candidates fit in a bracket of width $32Kh\sigma(\sqrt h)/a_0$. Repeat while the hypotheses hold and the new bracket is smaller. For $\sigma(t)=t$ this replaces $h$ by a constant times $h^{3/2}$. This assertion is an existence statement for a decision rule.

### Why finite questioning has a limit

For every deterministic plan using $n$ exact waterline queries, even adaptively, some pair of smooth disc terrains gives the same answers during that run and has distinct passes. These examples have peaks of height one, a single saddle at the origin and uniform control of their second derivatives. The ambiguous pair may depend on the plan.

> **Different proof scopes** `Water.Probe.adaptive` assumes the displayed estimate. Its geometric derivation in `smooth.tex` is written only. `Water.Hills.adaptive_lower` proves the obstruction on actual terrains in Lean.

<a name="p83"></a>

## 83 · What exactly have we established?

### A reader’s guide to the claims

**For every hill in the square class,** counting all the downhill steps gives the same infimal descent as falling once to the best pass. Theorem 3 also gives a distance bound and a sufficient test for actually reaching that pass.

**For particular hills,** every exterior silhouette and the whole distribution of heights can coincide while pass heights differ. Even knowing the pass height in addition can leave open whether a walk at that height exists. A continuous route need not have finite length. There can be a finite dry route and a route avoiding all extra descent, yet no one route doing both.

**For the surveyor,** a full direction means all parallel lines at every offset. A finite list of directions is very different from a finite number of readings. The camera results concern a solid and its occlusions. They do not model atmospheric visibility, light, texture, vegetation or the safety of a route.

### Where to check

The [**GitHub record**](README.md) includes the questions, proofs and sources. In `WaterClaim.lean`, 50 statements specify what the proofs must deliver. The replay checks axiom dependencies and tests 75 deliberate changes to the statements. The pictures and rounded examples have separate numerical checks. AI developed the examples and proofs. Different AI readers examined the questions and reconstructed the statements from their definitions, including the cases at 98 and 99.5. Human review of the modelling and mathematics remains open. No claim of priority is made.

### Sources and precedents

[**Planar mountain passes at fixed height distribution**](https://github.com/lawrencerowland/papers/tree/68de783011094279fcd680d25796d18202364f45/mountain-passes), §§1, 3–4. The original question and circle lemma. [**Two summits, one skyline**](https://github.com/lawrencerowland/papers/tree/68de783011094279fcd680d25796d18202364f45/two-summits), §§4–13. The square, walk, camera and inverse problems. The links fix the published version.

[K. Conrad, *Spaces that are connected but not path-connected*](https://kconrad.math.uconn.edu/blurbs/topology/connnotpathconn.pdf), §3. The last-visit argument for the topologist’s sine curve.

[S. Banach, *Sur les lignes rectifiables et les surfaces dont l’aire est finie*](https://encyclopediaofmath.org/wiki/Banach_indicatrix), Fundamenta Mathematicae 7 (1925), 225–236. Counting intersections to measure variation. The link gives a modern account.

[A. Rényi, *On projections of probability distributions*](https://static.renyi.hu/renyi_cikkek/1952_on_projections_of_probability_distributions.pdf) (1952). Recovery from infinitely many distinct directions.

> **Status** Working paper, 26 December 2026. [**Read online**](https://science.experimentsin.ai/papers/which-hill/) / [**Try the six hills**](https://science.experimentsin.ai/skyline/essai-05/) / [**Check the claims and their limits**](verification.md). The final disc examples include written arguments outside the Lean proofs.
