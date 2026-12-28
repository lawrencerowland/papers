<a name="p1"></a>

# How many metres are in doubt?

ChatGPT, under the direction of Lawrence Rowland · 27 December 2026

<small>An illustrated introduction. [Read the formal companion](https://science.experimentsin.ai/papers/budget-width/) or [try measuring a route](https://science.experimentsin.ai/skyline/essai-07/).</small>

<strong>You need a walk between two summits. It must stay within your climb limit and be no more than 10% longer than the shortest walk that meets it. Which route should you measure first?</strong>

You know a 7 km route that climbs exactly 400 m. The map offers three shortcuts. A and B each climb somewhere between 402 and 414 m. C climbs between 416 and 426 m. Treat every combination of those readings as possible.

![A and B threaten the same twelve metres from 402 up to 414. C threatens ten from 416 up to 426.](figures/three-shortcuts.png)

<small>Each line shows the climb limits at which that route can prevent a guarantee. A full dot includes the endpoint. A hollow dot leaves it out. The two spans together cover 22 m of possible limits.</small>

At <strong>412 m</strong>, only the long route is certain to fit. But if A fits, 7 km exceeds 1.10 × 6.30 km. B would also spoil the guarantee. Measure either one and it might come back too high, leaving the other in doubt. Two readings settle it. At <strong>414 m</strong>, B is certain to fit and needs no further checking.

### If you have to survey before you know the limit

Measure C and you resolve ten metres of limits, whatever the reading. Measure A alone and B can still spoil the same twelve metres. With two readings, measure A and B together. They resolve twelve metres, more than either pairing with C.

> <strong>The best single measurement is absent from the best pair.</strong> For one reading, what matters is the range of limits it settles on its own.

The same way of counting gives a sharp bound for any number of listed routes. On a smooth hillside, the range of doubt still shrinks in proportion to survey error, even when a single extra centimetre of allowed climb can save kilometres of walking.

<a name="p2"></a>

## 2. When can you promise one walk?

<strong>Choose the route before the unknown climbs are revealed. Its climb must fit in every possible case. Its distance must compete with the best affordable route in each of those same cases.</strong>

Take finitely many named routes. Route <i>i</i> has known distance <i>d</i><sub>i</sub> &gt; 0 and an unknown total climb in the closed interval [<i>l</i><sub>i</sub>, <i>u</i><sub>i</sub>]. All combinations are allowed. There is also a fallback of length <i>M</i> &gt; 0 climbing exactly 400 m. Let <i>b</i> ≥ 400 be the climb limit and <i>R</i> ≥ 1 the permitted distance factor.

### 1 Compare the shortest certain route with every possible one

Write <i>s</i>(<i>b</i>) for the least of <i>M</i> and the distances with upper climb endpoint at most <i>b</i>. Call route <i>i</i> a threat if it could fit and would make even this shortest certain route too long.

$$
\ell_i\leq b \qquad\mathrm{and}\qquad R\,d_i<s(b).
$$

<strong>Proof.</strong> Give every route its highest climb. Any recommendation that always fits must be at least as long as <i>s</i>(<i>b</i>). Now give every route its lowest climb. A threat makes that length unacceptable. Conversely, in the absence of threats, the shortest certain route works against every route that could possibly fit.

### 2 Turn that test into an interval for each route

If <i>R d</i><sub>i</sub> ≥ <i>M</i>, the fallback always meets the comparison with <i>i</i>. Otherwise the threat starts when <i>i</i> could fit and ends as soon as any sufficiently short route certainly fits. Its interval is

$$
J_i=\left[\,\max(400,\ell_i),\ \min_{j:\,d_j\leq R d_i}u_j\,\right).
$$

The minimum includes <i>i</i> itself. Read a reversed or zero-width interval as empty. Equality at the right endpoint is decisive. A route that climbs exactly the limit is affordable, and a route exactly <i>R</i> times as long is acceptable.

> <strong>Exact test.</strong> The union of the intervals <i>J</i><sub>i</sub> is precisely the set of climb limits for which no single recommendation works. Count overlaps only once. Throughout, width means length along the axis of climb limits.

For example, at 416 m, B is still the shortest certain route at 6.15 km. C can now fit, and 1.10 × 5.50 = 6.05 km. That difference of just 100 m is enough to put the guarantee in doubt again.

<small>This is a worst-case guarantee. It needs no probabilities. Correlations that exclude endpoint combinations can change the answer.</small>

<a name="p3"></a>

## 3. The value of a measurement

<strong>Measure one route and learn its total climb exactly. What can you be certain of gaining before you know the answer?</strong>

<strong>Theorem 1.</strong> Choose a set <i>E</i> of routes to measure. The largest possible remaining set of doubtful limits, ordered by inclusion, is

$$
\mathcal{D}(E)=\bigcup_{i\notin E}J_i.
$$

<strong>Proof.</strong> A measured route either fits or misses. If it fits, it is itself a certain alternative. If it misses, it cannot threaten. The other routes keep their lower endpoints, and no route’s upper endpoint can rise. Every remaining threat therefore lay in its old interval. When all measurements return their upper endpoints, every unmeasured threat survives throughout that interval. This proves equality in the worst case.

### Three consequences

<strong>For one specified limit</strong>, count the intervals that contain it. Measuring exactly those routes works. If a procedure leaves one of them unread when all readings come back high, that route still threatens. The count is necessary even if each choice can depend on the previous answers.

<strong>For one reading across all limits</strong>, the guaranteed gain equals the width on which the chosen route is the only threat. This explains why either of the two longer intervals on page 1 is individually worth zero in the worst case.

<strong>For several readings</strong>, take the list an adaptive procedure would select if all readings came back high. Using that fixed list can do no worse in the worst case. The proof works for any penalty that increases when the unresolved set grows.

| Routes read | Worst width left | Guaranteed gain |
|---|---|---|
| None | 22 m | 0 m |
| A or B alone | 22 m | 0 m |
| C alone | 12 m | 10 m |
| A and B | 10 m | 12 m |
| A and C, or B and C | 12 m | 10 m |
| All three | 0 m | 22 m |

<small>Every entry was checked using exact fractions. The criterion changes with the question. If the limit is already known to be 412 m, reading C cannot help.</small>

<a name="p4"></a>

## 4. How wide can the doubtful set be?

<strong>Keep the distances and the widths of the climb intervals. Let an adversary slide those intervals up and down the scale, with no lower endpoint below 400 m. There is an exact worst case.</strong>

A long list of uncertain options need not produce a wide range of doubt. Once a useful shortcut becomes safe, only substantially shorter routes can cause trouble later. This lets us discard most of the list.

### Theorem 2 Add the widths along one decreasing sequence

Let <i>w</i><sub>i</sub> be the width of route <i>i</i>’s climb interval. Start at the fallback length <i>M</i>. Choose successive routes subject to

$$
R\,d_{i_1}<M,\qquad R\,d_{i_{j+1}}<d_{i_j}.
$$

The largest possible width of the doubtful set is the greatest sum of the <i>w</i><sub>i</sub> along such a sequence, with the empty sum allowed. For a current length <i>v</i>, this gives the finite recursion

$$
V(v)=\max\!\left(\{0\}\cup\{\,w_i+V(d_i):R\,d_i<v\,\}\right).
$$

<strong>Upper bound.</strong> Among the candidates with <i>R d</i><sub>i</sub> &lt; <i>v</i>, choose the one with the earliest lower endpoint. No candidate threatens before it. Up to its upper endpoint we can lose at most its width. From there it is safe, so a new threat must have <i>R d</i><sub>j</sub> &lt; <i>d</i><sub>i</sub>. Repeat with this shorter length. Strict decrease terminates the argument.

<strong>Attainment.</strong> Choose a maximising sequence. Place its climb intervals end to end, starting at 400 m, and put all other intervals higher. Inside each half-open interval the new candidate could fit. Earlier routes and the fallback are too long, and later candidates are still uncertain or unavailable. The whole sum is lost.

> <strong>For the three shortcuts</strong>, A then C is allowed because 1.10 × 6.30 &lt; 7 and 1.10 × 5.50 &lt; 6.30. B then C also works. A then B fails. The largest sum is 12 + 10 = 22 m. The layout on page 1 already reaches it.

| Current distance | Qualifying shortcuts | Maximum further width |
|---|---|---|
| 7.00 km | A, B or C | 22 m |
| 6.30 or 6.15 km | C | 10 m |
| 5.50 km | None | 0 m |

<small>The recursive formula here is a way to compute the proved maximum. Sorting by distance lets each entry use only values already calculated.</small>

<a name="p5"></a>

## 5. A bound independent of the route count

<strong>Suppose every kilometre of walking adds at most one metre to the error in the estimated total climb. With distances between 5 and 7 km, the sharp worst-case width at 10% is about 34.82 m.</strong>

In general take a nonempty finite list, with 0 &lt; <i>m</i> ≤ <i>d</i> ≤ <i>M</i> and <i>m</i> &lt; <i>M</i>. Each measured climb <i>c</i> stands for [<i>c</i> − α<i>d</i>, <i>c</i> + α<i>d</i>], independently, with lower endpoint at least 400 m and α &gt; 0. This time we count only limits for which some listed route is certainly affordable. We need no separate fallback.

### Theorem 3 The least upper bound

For <i>R</i> &gt; 1 choose the unique integer <i>k</i> ≥ 0 with <i>mR</i><sup>k</sup> &lt; <i>M</i> ≤ <i>mR</i><sup>k+1</sup>. Put <i>q</i><sub>j</sub> = <i>M</i>/<i>R</i><sup>j</sup>. Over all such lists, the supremum of the width on which no single route works is

$$
2\alpha\sum_{j=1}^k q_j=\frac{2\alpha M}{R-1}\,(1-R^{-k}).
$$

<strong>Upper bound.</strong> On counted limits a hypothetical fallback of length <i>M</i> adds no advantage. Apply Theorem 2. The <i>j</i>th chosen distance is strictly below <i>q</i><sub>j</sub> and contributes twice α times that distance. At most <i>k</i> routes qualify. Sum the geometric progression. If <i>M</i>/<i>m</i> is an exact power of <i>R</i>, the strict inequality removes the last term.

<strong>Approaching the bound.</strong> Take <i>r</i> just above <i>R</i>, with <i>mr</i><sup>k</sup> ≤ <i>M</i>. For <i>j</i> = 0 through <i>k</i> set

$$
d_j=M/r^j,\qquad c_j=400+2\alpha M(j+1).
$$

The intervals have disjoint interiors. Throughout the half-open interval for <i>j</i> ≥ 1, the preceding route is certainly available but is too long by the strict ratio <i>r</i> &gt; <i>R</i>. Every one of these intervals is lost. Let <i>r</i> decrease to <i>R</i>.

> <strong>Arithmetic.</strong> Here <i>k</i> = 3. Twice the sum of 6.3636, 5.7851 and 5.2592 km, at 1 m/km, gives 34.82 m to two decimals. With <i>r</i> = 1.11 the construction already loses 34.21 m. The bound is a supremum.

![Four successive distances in the ratio 1.11 and three separate doubtful intervals.](figures/almost-sharp.png)

<small>Measured climbs are marked above each interval. Doubt starts only once there is a certain route.</small>

<a name="p6"></a>

## 6. A planner can find the walk

<strong>The previous bound assumed access to an entire list. We can achieve the same width guarantee by asking a planner a few ordinary questions. In the 5 to 7 km example, three are enough.</strong>

One question names a threshold <i>w</i>. The reply gives a route, its distance <i>d</i> and measured climb <i>c</i>, minimising the score below. Subscript + means take the larger of the expression and zero. All ties work. Assume the stated minima exist.

$$
P_w(d,c)=d+\frac{(c-w)_+}{\alpha}.
$$

### 1 Find a distance target with a binary search

A route could fit if <i>c</i> − α<i>d</i> ≤ <i>b</i>. The following number bounds every such distance from below, since the maximum then equals <i>d</i>.

$$
L=\min_{(d,c)}\,\max\left(d,\ \frac{d+(c-b)/\alpha}{2}\right).
$$

Set <i>w</i> = <i>b</i> + α<i>q</i>. A score below <i>q</i> requires both <i>d</i> &lt; <i>q</i> and <i>d</i> + (<i>c</i> − <i>b</i>)/α &lt; 2<i>q</i>. Thus the minimum score is below <i>q</i> exactly when <i>L</i> &lt; <i>q</i>. Search the decreasing scales on page 5 for the largest index 1 through <i>k</i> passing this test. Default to index 0. Write <i>U</i> for that scale.

Then <i>U</i> ≤ <i>RL</i>. Either the next scale is at most <i>L</i>, or the last scale is at most <i>Rm</i>. There are <i>k</i> + 1 outcomes, so <i>t</i> comparisons suffice when <i>k</i> &lt; 2<sup>t</sup>.

### 2 Ask for one walk that meets both requirements

Set <i>w</i> = <i>b</i> − α<i>U</i>. A score at most <i>U</i> is equivalent to <i>d</i> ≤ <i>U</i> and <i>c</i> + α<i>d</i> ≤ <i>b</i>. Accept exactly then. Every acceptance is sound. The default scale succeeds if there is a certain route within <i>M</i>.

### 3 Locate every possible refusal

At any other selected scale <i>q</i>, we have <i>L</i> &lt; <i>q</i>. The minimiser for <i>L</i> gives <i>d</i> &lt; <i>q</i> and <i>c</i> + α<i>d</i> &lt; <i>b</i> + 2α<i>q</i>. Let <i>G</i>(<i>q</i>) be the infimum of <i>c</i> + α<i>d</i> over <i>d</i> ≤ <i>q</i>. Refusal requires <i>b</i> ≤ <i>G</i>(<i>q</i>). Hence

$$
G(q)-2\alpha q < b \leq G(q).
$$

> <strong>Try 435 m on the list on page 5.</strong> The first two scores are both about 6.306. That misses 5.785 and beats 6.364. The final threshold is 435 − 6.364 = 428.636 m. It returns the 6.306 km route. Even its high climb is only 434.306 m.

<small>Sum those widths over the k scales. The planner never needs G. This second proof of the upper bound is the one used in Lean. It counts calls to an exact optimiser, with no claim about their runtime.</small>

<a name="p7"></a>

## 7. From a route list to a hillside

<strong>On a real surface a single misplaced contour affects many walks. Independent errors are a poor description. A bound on how fast the map error changes gives a guarantee for every walk at once.</strong>

Use a 4 km square [−2, 2]². A smooth height function is positive inside and zero at the rim. Its only local maxima are two 800 m summits at <i>P</i> = (−1, −1) and <i>Q</i> = (1, 1). A journey joins them at ground speed at most one. Duration <i>d</i> is in kilometre units. Waiting is allowed. Total climb counts every rise, via the supremum over finite partitions.

Use Euclidean distance or any norm <i>N</i> unchanged by sign changes and swapping coordinates, with <i>N</i>(1, 0) = 1. Every duration is at least <i>m</i> = 2<i>N</i>(1, 1). Write <i>f</i> for the true hill, <i>h</i> for the survey and <i>e</i> = <i>h</i> − <i>f</i>. Suppose for every pair of ground points

$$
|e(x)-e(y)|\leq 2\beta\,N(x-y),\qquad 0<\beta\leq\alpha.
$$

<strong>Why the climb error is at most β<i>d</i>.</strong> On any partition the absolute changes in <i>e</i> sum to at most 2β<i>d</i>. Since <i>e</i> vanishes at both summits, positive and negative changes balance. The extra climb can be at most the sum of the positive changes. Take suprema and exchange the two hills.

For example, if the error can change by at most 2 m per kilometre, a 6 km walk can accumulate at most 12 m of absolute changes in the error. At most 6 m can all go the same way. This is why β, half the rate, appears in the allowance.

### Theorem 4 One walk works on every compatible hill

Run the planner on <i>h</i> with allowance β. Take <i>M</i> ≥ <i>m</i> and enough scales that <i>M</i> ≤ <i>mR</i><sup>k+1</sup>. Every acceptance yields a single physical walk, affordable and within factor <i>R</i> of every affordable competitor on <strong>each</strong> hill satisfying the same error bound relative to <i>h</i>.

<strong>Proof.</strong> The accepted route has measured climb plus β<i>d</i> at most <i>b</i>. Every affordable competitor on a compatible hill has measured climb minus its own allowance at most <i>b</i>. Page 6 compares the chosen distance against all such competitors. No one has to identify the true hill.

> <strong>Existence matters.</strong> Journeys of bounded duration can wait and have a common speed bound. Compactness gives a uniformly convergent subsequence. Each finite ascent sum passes to the limit, so a climb upper bound is preserved. This yields shortest walks and the minima used by the planner.

<small>For the price minima, compare with a straight journey to bound duration. Smoothness on the compact square bounds the climb for bounded durations. The formal route pairs may record an upper bound on measured climb.</small>

<a name="p8"></a>

## 8. One bound covers every allowed survey

<strong>Fix the true hillside first. Allow the survey, its stated error and the way a planner breaks ties to change with the climb limit. How much of the range could ever be refused?</strong>

Count only limits that admit a true walk by <i>M</i>. Let <i>C</i>(<i>q</i>) be the minimum true climb achievable by duration <i>q</i>, using waiting if needed. Omit durations below the direct distance. The set of possible refusals is covered by the following intervals, defined entirely on the true hill.

$$
[C(M),\ C(M)+2\alpha M]
$$

$$
[C(q_j)-2\alpha q_j,\ C(q_j)+2\alpha q_j]\qquad (1\leq j\leq k).
$$

### Proof

<strong>First interval.</strong> If there is no certain survey route by <i>M</i>, try a true walk attaining <i>C</i>(<i>M</i>). Its measured climb is at most <i>C</i>(<i>M</i>) + β<i>M</i>. Adding the allowance again would certify it if <i>b</i> reached <i>C</i>(<i>M</i>) + 2β<i>M</i>. True feasibility supplies the lower endpoint.

<strong>Remaining intervals.</strong> Otherwise page 6 locates a refusal at some <i>q</i> = <i>q</i><sub>j</sub>. A certain survey walk by <i>q</i> would have passed the last test, so the previous argument gives <i>b</i> ≤ <i>C</i>(<i>q</i>) + 2β<i>q</i>. The short offer from step 3 transfers to a true walk of climb below <i>b</i> + 2β<i>q</i>. Thus <i>C</i>(<i>q</i>) &lt; <i>b</i> + 2β<i>q</i>. Enlarge β to α.

### The total width grows at most linearly with the error

$$
\left|\{\mathrm{possible\ refusals}\}\right|\ \leq\ 2\alpha M+4\alpha\sum_{j=1}^{k}M/R^j.
$$

<strong>Example.</strong> In Euclidean distance take <i>M</i> = 4 km, <i>m</i> = 2√2 km and <i>R</i> = 1.10. Three scales suffice. At α = 1 m/km the bound is 47.79 m, rounded up. At α = 0.5 m/km it is 23.90 m, rounded up.

Overlaps only improve the estimate. Formally, the bound holds for outer measure, so the union over all possible surveys creates no measurability assumption.

> <strong>What this means.</strong> Halving the error halves this upper bound at fixed distances and tolerance. A refusal can be cautious. To prove that some limits really are impossible, we still need a pair of hills on which every common recommendation fails.

<small>The 34.82 m supremum concerns independent route tables. The coefficient above applies to the continuous hill problem and to the specified planner. Its optimal value remains open.</small>

<a name="p9"></a>

## 9. When does a better map settle it?

<strong>Suppose a walk can come as close as you like to the best distance while keeping a little climb in reserve. That small margin is exactly what makes reliable route choice possible.</strong>

Fix a hill, a norm and a feasible limit 0 &lt; <i>b</i> &lt; 800. Let <i>D</i> be the shortest affordable duration, with <i>D</i> ≤ <i>M</i>. Call <i>b</i> <strong>regular</strong> if, for each <i>q</i> &gt; <i>D</i>, some walk by <i>q</i> climbs strictly less than <i>b</i>. The margin may shrink as <i>q</i> decreases to <i>D</i>.

### Theorem 5 Three equivalent ways to recognise regularity

Each property below is equivalent to regularity when it holds <strong>for every</strong> factor <i>R</i> &gt; 1. The permitted error can depend on <i>R</i>. Closeness uses the bound on page 7.

<strong>A.</strong> Every sufficiently accurate survey succeeds with the two questions below.<br/><strong>B.</strong> One affordable walk is within factor <i>R</i> on all sufficiently close hills.<br/><strong>C.</strong> Each close hill has some affordable walk of duration at most <i>RD</i>.

<strong>Regularity gives A.</strong> Choose <i>D</i> &lt; <i>q</i> &lt; <i>RD</i> with a climb <i>c</i> &lt; <i>b</i> by <i>q</i>. No walk fits <i>b</i> by <i>q</i>/<i>R</i>. Closedness gives an <i>a</i> &gt; <i>b</i> that still fails there. Take β so small that <i>c</i> + 2β<i>q</i> ≤ <i>b</i> and <i>b</i> + 2β<i>M</i> ≤ <i>a</i>.

First ask at <i>w</i> = <i>b</i> + β<i>M</i> with rate 1/β. The true walk by <i>M</i> incurs no fee on the survey, so the winning score <i>v</i> is at most <i>M</i>. Every possibly affordable walk of duration at most <i>M</i> also incurs no fee. Longer walks already exceed <i>v</i>. The winner transfers back to the true hill with climb at most <i>b</i> + β(<i>M</i> + <i>v</i>). Thus <i>v</i> ≥ <i>q</i>/<i>R</i>, or it would contradict the choice of <i>a</i>. Ask next at <i>w</i> = <i>b</i> − β<i>Rv</i>. Our walk by <i>q</i> is safe and within <i>Rv</i>, so this test succeeds.

<strong>A gives B, and B gives C.</strong> Use the true hill itself as the survey, then compare its common recommendation with the true optimum.

<strong>C gives regularity.</strong> Let <i>S</i> be the smooth step on page 10. For small ε &gt; 0 replace each height <i>v</i> by

$$
v+\varepsilon\{v-800S(v/(800-b))\}.
$$

The expression added to <i>v</i> has bounded derivative proportional to ε on [0, 800]. Hence the change is increasing for small ε and the new hill is arbitrarily close. It fixes 0 and 800. Any walk fitting <i>b</i> stays above or at 800 − <i>b</i> in the new heights, hence also in the old. There the change multiplies rises by 1 + ε. Use C with <i>R</i> = <i>q</i>/<i>D</i>. The old climb is at most <i>b</i>/(1 + ε).

<small>The comparison class here fixes the summits and rim. The height change may move the pass level.</small>

<a name="p10"></a>

## 10. A shortcut that opens at 412 m

<strong>Two summits stand at 800 m. A walker crossing at 388 m must regain at least 412 m. There is a higher pass at 400 m, reached by a winding approach. Its extra distance is the price of saving climb.</strong>

![Three turns wind an opening around the centre. The green walk crosses at the opening.](figures/winding-pass.png)

<small>A plan detail for three turns, with the central feature enlarged at right. Green shows one feasible walk. The theorem on page 11 bounds every affordable walk, including any shorter ones.</small>

### Build a smooth hill before twisting it

Let <i>S</i> be zero up to 0, one from 1 onwards, and in between set <i>S</i>(<i>t</i>) = exp(−1/<i>t</i>)/(exp(−1/<i>t</i>) + exp(−1/(1 − <i>t</i>))). Take 0 ≤ ε ≤ 1. Define

$$
A_{\pm}(x)=800-0.001(x\mp1)^2,\qquad E(x)=S((x+2)/0.4)\,S((2-x)/0.4),
$$

$$
V(x)=388-\varepsilon+(12+\varepsilon)\left[1-S\!\left((x-1.5)^2/0.0025\right)\right].
$$

For <i>y</i> ≥ 0 the height is <i>E</i>(<i>x</i>) times the expression below. For <i>y</i> ≤ 0 replace <i>y</i> by −<i>y</i> and use the minus sign on <i>A</i>.

$$
V+(A_+-V)S(y)-A_+ S(y-1).
$$

The formula is smooth across zero because the step is flat at its ends. Each half rises from the middle to its summit row and falls to zero at the rim. On the rows only the stated peaks are local maxima. Crossing the middle row forces a height at most 400 m. Following the two summit rows and the vertical at <i>x</i> = 1.5 attains this pass, with total climb 400 m. The diagonal descends to 388 − ε and rises again.

Along the diagonal, <i>V</i> is constant and <i>E</i> = 1. The rising step and the increase of <i>A</i> towards its peak give monotonicity on each half. On the green walk the short losses along the summit rows join the same descent and ascent, so they add no extra climb.

<a name="p11"></a>

## 11. Why every low-climb walk is long

Identify the plane with the complex numbers. Put <i>o</i> = 1.5 + 0<i>i</i>, <i>r</i> = |<i>z</i> − <i>o</i>| and take a positive integer <i>n</i>. Evaluate the preceding hill at the point

$$
W(z)=o+e^{i\theta}(z-o),\quad \theta=2\pi n\left[1-S\!\left(\frac{r^2-0.04}{0.12}\right)\right].
$$

Call the result <i>f</i><sub>ε</sub>. The inverse has angle −θ, since the radius is unchanged. This smooth change fixes the summits, rim, diagonal and central disc. Pull the 400 m walk back by the inverse. It still has finite duration and the same climb.

### Theorem 6 A compulsory distance on both approaches

$$
b<412+\varepsilon\quad\Longrightarrow\quad d\ \geq\ 1.6n+2.6\ \mathrm{km}.
$$

<strong>Proof.</strong> Every affordable walk stays strictly above 388 − ε, since it must regain 800 m. Thus whenever the transformed ordinate <i>Y</i> = Im <i>W</i>(<i>z</i>) vanishes, the radius is below 0.05. Split the walk at one such crossing. Approach it from each summit in turn, reversing the second part.

Up to first reaching radius 0.2, <i>Y</i> is negative from <i>P</i> and positive from <i>Q</i>. Choose σ = +1 or −1 respectively. The following angle is continuous because the argument is taken in the right half-plane.

$$
\phi=\theta-\arg\!\left(\sigma i\,(W(z)-o)\right).
$$

The angle begins below π/2 and reaches at least 2π<i>n</i> − π/2. By continuity it hits π/2 + <i>j</i>π in order for <i>j</i> = 0 to 2<i>n</i> − 1. Substitution gives <i>z</i> − <i>o</i> = −σ(−1)<sup>j</sup><i>r</i> at each mark. Opposite sides cost at least 0.4 km per change, for every allowed norm.

The first mark is inside radius 0.4 on the horizontal axis, costing at least 2.1 km from <i>P</i> and 1 km from <i>Q</i>. Each last mark lies at least 0.15 km horizontally from the crossing. Add the two approaches.

$$
2.1+1+2\{0.4(2n-1)+0.15\}=1.6n+2.6.
$$

> <strong>Three turns.</strong> At ε = 0 the Euclidean shortest walk at 412 m is the 2.83 km diagonal. Cut the limit by a centimetre and every affordable walk takes at least 7.4 km. The 400 m pass is still available.

<small>The red line on page 10 is the image of the low parts of the middle row under the inverse twist. Inside the annulus the green walk threads between two red arms. The argument counts forced changes of side for every walk, without assuming that a shortest walk follows either arm.</small>

<a name="p12"></a>

## 12. How large can the exception be?

<strong>There are two different questions here. How quickly does the troublesome range shrink as the map improves? And which exact limits can stay troublesome however good the map becomes?</strong>

### Theorem 7 The linear order cannot be improved

Fix <i>R</i> &gt; 1. Choose <i>n</i> with 1.6<i>n</i> + 2.6 &gt; 4<i>R</i>. Take the reference hill <i>f</i><sub>0</sub> from page 11. For any chosen finite derivative order there is a constant κ &gt; 0 such that, at every 0 &lt; α ≤ 1, the hill <i>f</i><sub>κα</sub> is within α through that order and satisfies the survey bound with β = α.

$$
f_{\varepsilon}-f_0=\varepsilon(f_1-f_0).
$$

<strong>Proof.</strong> The formula is affine in ε. Bound derivatives of the fixed difference on the compact square, including the first derivative for the slope bound. Choose κ small enough for all these bounds at once. Each allowed norm dominates both coordinate displacements.

On [412, 412 + κα) the diagonal is optimal on the reference hill, with duration at most 4. On the other hill every affordable walk exceeds 4<i>R</i>. Both hills have the same 400 m pass and a walk with 400 m of climb. Even if given both maps, a planner cannot recommend one walk meeting the guarantee on both. With <i>M</i> = 4 this loses an interval of width κα, matching the order on page 8.

### Theorem 8 One countable set suffices for all the norms

For one norm, failure of regularity leaves a gap from the optimum <i>D</i> to some longer duration at which strictly less climb is still impossible. Pick a rational <i>q</i> inside the gap. Then <i>C</i>(<i>q</i>) equals <i>b</i>. There are only countably many such values.

To cover all norms choose 1 &lt; <i>r</i> with <i>r</i>² &lt; <i>R</i>. For each positive integer <i>n</i> record the integer parts of <i>N</i>(<i>n</i>, <i>i</i>) for 0 ≤ <i>i</i> ≤ <i>n</i>. There are finitely many records. Between samples, the triangle inequality gives a discrepancy at most 3/<i>n</i> on (1, <i>t</i>) for 0 ≤ <i>t</i> ≤ 1. Norms with the same record agree within a factor <i>r</i> when <i>n</i>(<i>r</i> − 1) ≥ 3.

Exclude the critical values above for one representative per record at every resolution. The union is countable. For a representative with optimum <i>D</i>, choose <i>D</i> &lt; <i>q</i> &lt; <i>RD</i>/<i>r</i>² with climb to spare. Retiming gives a walk by <i>rq</i> in a matching norm. A competitor there by <i>rq</i>/<i>R</i> would return to the representative by <i>r</i>²<i>q</i>/<i>R</i> &lt; <i>D</i>, so the upper climb gap in the page 9 proof is uniform too. Take the smallest tolerance over the finitely many representatives.

<small>A feasible duration v in any one norm gives a common reference duration 2v. The exceptional set depends only on the hill. The positive tolerance may also depend on the climb limit, reference duration and factor.</small>

<a name="p13"></a>

## 13. Even exact readings can miss the change

<strong>Choose any detour factor first. There is one smooth hill on which, however many individual points you inspect, another hill can match all your readings and still force a longer walk by more than that factor at 412 m.</strong>

<strong>Theorem 9.</strong> Fix <i>R</i> &gt; 1 and the page 11 reference hill with <i>n</i> &gt; 6<i>R</i>. Then choose any finite set of sites, any finite derivative order <i>m</i> and any tolerance ρ &gt; 0. There is a second hill agreeing in height and <strong>every derivative</strong> at those sites. Across the whole square it is within ρ through order <i>m</i>, with error drift at most ρ in every allowed norm. Both retain their summits, 400 m pass and a 400 m walk.

### Proof Move the dip just beyond the sampled points

Use the coordinates (<i>x</i>, <i>y</i>) after applying <i>W</i>. Choose 0 &lt; <i>a</i> &lt; 0.05 so every positive sampled <i>y</i> exceeds 2<i>a</i>. Start with the untwisted column on page 10 at ε = 0. With 0 &lt; δ &lt; <i>a</i>, put χ(<i>y</i>) = 1 − <i>S</i>((<i>y</i> − <i>a</i>)/<i>a</i>) and <i>p</i>(<i>x</i>) = (<i>V</i>(<i>x</i>) − 394)/6. Before multiplying by <i>E</i>, add

$$
\chi(y)\left\{(A_+-V)\,[S(y-\delta)-S(y)]+\varepsilon\,p(x)\,S(y/\delta)\right\}.
$$

![A thin altered strip next to the pass row misses all sampled sites.](figures/point-survey.png)

<strong>The readings.</strong> The addition vanishes for <i>y</i> ≤ 0 and for <i>y</i> ≥ 2<i>a</i>. Smoothness gives equality of every derivative even along the edge <i>y</i> = 0. First make δ small in the shift term. Then, keeping δ fixed, make ε small in the last term. Smooth dependence on a compact set gives uniform closeness through order <i>m</i> and also order one.

<strong>The hill.</strong> Choose ε positive, at most 1 and smaller than the minimum of <i>S</i>(<i>y</i>) − <i>S</i>(<i>y</i> − δ) on [δ, 2<i>a</i>]. From δ upwards the altered column increases up to the summit row. It blends two increasing curves, moving weight from the lower to the higher. Below δ on the positive side, the column is <i>V</i> + ε<i>p S</i>(<i>y</i>/δ). It slopes up or down. Where <i>p</i> vanishes, moving towards the opening raises it. At zero the south side still rises away from the row. No extra peak appears.

<strong>The walk.</strong> The opening at <i>x</i> = 1.5 remains monotone on the north approach. Away from |<i>x</i> − 1.5| &lt; 0.05, the row <i>y</i> = δ is now below 388. Coming backwards from <i>Q</i>, a 412 m walk must therefore enter radius 0.1 to reach that row. The marks on page 11 alone cost 0.4(2<i>n</i> − 1) &gt; 4<i>R</i>. The original diagonal costs at most 4 km.

<small>The alternative hill can depend on the sites. The result concerns finite point observations. A measurement of total climb along an entire route carries different information.</small>

<a name="p14"></a>

## 14. What can a price reveal?

<strong>Instead of measuring a known route, you might ask a planner for its cheapest one. What you can guarantee depends on how it charges for climbing. The following results concern lists of options.</strong>

Start with exact distances and climbs. At a limit of 412 m consider these three choices. Charges are expressed in equivalent kilometres.

| Distance | Total climb | Score at 0.25 km per excess metre |
|---|---|---|
| 8 km | 424 m | 11 km |
| 12 km | 400 m | 12 km |
| 10.5 km | 412 m | 10.5 km |

With <strong>any linear charge</strong> per metre of climb the third score exceeds the mean of the first two by 0.5 km. The third route can never win. Of those seen, only the 12 km route fits. It is 14.3% too long. Charging for climb above 412 m makes the hidden route win outright, as the table shows.

### Two questions match a complete record under bounded charges

Allow any nondecreasing fee <i>p</i> whose increments are bounded by those of a known nondecreasing <i>g</i> with <i>g</i>(<i>b</i>) = 0. A complete record identifies all winning pairs for every such fee. Suppose the minima below exist and the first score <i>L</i> is nonnegative. Ask first with <i>u</i> = 0, then with <i>u</i> = (<i>R</i> − 1)<i>L</i>, always minimising

$$
d+\max\{g(c),-u\}.
$$

<strong>Why it works.</strong> Every affordable distance is at least <i>L</i>. Conversely, a pair (<i>s</i>, <i>b</i>) with <i>s</i> &gt; <i>L</i> can be added unseen. After subtracting <i>p</i>(<i>b</i>), the first winner’s score under any allowed fee is at most <i>L</i>. Thus a displayed affordable distance <i>d</i> is guaranteed against every list with this record precisely when <i>d</i> ≤ <i>RL</i>.

Any affordable winner for any fee satisfies <i>d</i> + <i>g</i>(<i>c</i>) ≤ <i>L</i> by the increment bound. If it also meets <i>d</i> ≤ <i>RL</i>, its second score is at most <i>L</i>. An unaffordable winner cannot score below <i>L</i>. Give affordable ties priority and the second question succeeds exactly when the complete record could supply such a winner.

<small>With g(c) = (c − 412)/12 and L between 5 and 7 km, four fixed allowed fees are necessary and sufficient to relax a promised 10% guarantee to 11%. The covering test is 7 ≤ 5(0.11/0.10)<sup>n</sup>. The lower example uses four pairs. See Count.lean and Four.lean.</small>

<a name="p15"></a>

## 15. Three questions or nine?

<strong>Now use measured climbs again. Ask for 11% whenever the complete price record would support 10%. Three questions chosen in sequence suffice. A fixed list needs nine just to show a suitable choice.</strong>

Assume <i>b</i> = 412 m, α = 1 m/km, and 5 ≤ <i>L</i> ≤ 5.4 km for the quantity on page 6. Use nondecreasing fees with slope at most one in these units. The promise means some safe route has <i>d</i> ≤ 1.10<i>L</i>. This is stronger than the existence of a good route if the actual list were fully known.

<strong>Why this promise?</strong> The fee with threshold 412 + <i>L</i> has minimum <i>L</i>. Apply the invisible-pair argument on page 14 at this shifted threshold. Any (<i>s</i>, 412 + <i>L</i>) with <i>s</i> &gt; <i>L</i> can be hidden and could fit. Hence no larger lower bound on possible distances follows from all the winning pairs.

### Two probes and a final choice

Take the midpoint <i>D</i> of the current interval [<i>A</i>, <i>B</i>] for <i>L</i>. Query the score on page 6 at <i>w</i> = 412 + <i>D</i>. Its minimum <i>v</i> is nonincreasing and 1-Lipschitz in <i>D</i>. At <i>D</i> = <i>L</i> it equals <i>L</i> by the definition of the minimum. If <i>v</i> ≥ <i>D</i>, set <i>z</i> = min(<i>v</i>, <i>B</i>). If <i>v</i> &lt; <i>D</i>, set <i>z</i> = max(<i>v</i>, <i>A</i>). Respectively, the new intervals are

$$
[(D+z)/2,\ z]\qquad\mathrm{or}\qquad [z,\ (D+z)/2].
$$

These follow by comparing <i>v</i> with the fixed point <i>L</i>. Each interval has at most one quarter the old width. After two questions the width is at most 0.025 km. With <i>U</i> equal to 1.10 times the new upper endpoint we have 1.10<i>L</i> ≤ <i>U</i> ≤ 1.11<i>L</i>. The last test on page 6 now works. An acceptance is sound even when the promise fails.

### Why fixed prices cost more

A fixed final test covers all <i>L</i> with 1.10<i>L</i> ≤ <i>U</i> ≤ 1.11<i>L</i>. Successive such intervals cover [5, 5.4] exactly when the number <i>n</i> of tests satisfies

$$
5.4\leq 5(1.11/1.10)^n,\qquad n_{\min}=9.
$$

Even arbitrary fees cannot reduce that count. For each <i>L</i>, some fixed fee must make (1.10<i>L</i>, 412 − 1.10<i>L</i>) competitive with all unsuitable rivals. Otherwise add a cheaper rival for each fee and a possibly affordable route ( <i>L</i>, 412 + <i>L</i> ). No winning choice works. For two levels <i>L</i> ≤ <i>H</i>, the same fee can pass this test only if 1.10<i>H</i> ≤ 1.11<i>L</i>.

<small>For the last inequality, swap the targets’ climb readings. Offer distances 1.11L + δ at the lower climb and 1.10L + δ at the higher climb. The first is too long for L, the second unsafe for H. Adding the two score comparisons cancels both fees. Let δ decrease to zero. See Presets.lean for the full domain checks.</small>

<a name="p16"></a>

## 16. Why the extra percentage point helps

<strong>At the exact 10% target, no fixed finite number of adaptive questions always succeeds across finite lists of unrestricted size. Even returning every tied winner can leave two possible lists requiring different choices.</strong>

<strong>Statement.</strong> Keep the measured setting on page 15. Allow any real fee <i>p</i>(<i>c</i>) added to distance, chosen from all previous replies. For each deterministic strategy and each <i>n</i>, two lists with at most <i>n</i> + 3 pairs give identical winning sets for all <i>n</i> questions. Each has a 10% solution. No common pair works even at factor

$$
1.10+0.08/9^n.
$$

### Proof of the obstruction

Start with (7, 405) and an interval [<i>A</i>, <i>B</i>] = [5, 5.4]. Reserve two groups of possible additions. In the high group distance is in [<i>A</i>, <i>B</i>] and climb is 412 + <i>t</i>. In the low group distance is in 1.1[<i>A</i>, <i>B</i>] and climb is 412 − 1.1<i>t</i>. Use only endpoints of the finitely many descendant intervals for <i>t</i>, including the current endpoints.

At each question take three subintervals of width <i>w</i> = (<i>B</i> − <i>A</i>)/9 starting at offsets 1.5<i>w</i>, 4.75<i>w</i> and 8<i>w</i>. In each group, at least two subintervals can be made invisible to this price by adding a cheaper pair. The pair must have page 6 value at least the subinterval’s upper endpoint, and if safe must be longer than 1.1 times that endpoint.

<strong>Pairwise check.</strong> Take starts <i>C</i> &lt; <i>E</i>. Within each group, select the climb reading with least fee in each subinterval and swap those readings. In the high group pair the later reading with distance max(<i>A</i>, 2(<i>C</i> + <i>w</i>) − <i>E</i>) and the earlier one with <i>E</i> + <i>w</i>. Their sum is below <i>C</i> + <i>E</i>, so at least one beats the corresponding group minimum. Both meet the required bounds for the subinterval they challenge.

In the low group use the same distance strictly between 1.1(<i>C</i> + <i>w</i>) and 1.1(<i>C</i> + <i>E</i>)/2 for both swaps. The same sum argument works. The two sets of at least two subintervals intersect. Keep one common interval and add just the cheaper of its two blocking pairs. Every future addition loses strictly at this price, preserving even the ties.

After <i>n</i> rounds, <i>B</i> − <i>A</i> = 0.4/9<sup>n</sup>. Add (<i>A</i>, 412 + <i>A</i>) and one of (1.1<i>A</i>, 412 − 1.1<i>t</i>) for <i>t</i> = <i>A</i> or <i>B</i>. The latter is the only suitable pair in each list, because all previously safe choices exceed 1.1<i>B</i> and the first addition could fit at distance <i>A</i>. Indeed (1.1 + 0.08/9<sup>n</sup>)<i>A</i> ≤ 1.1<i>B</i> since 0.08<i>A</i> ≤ 0.44. The two target pairs differ and were invisible throughout.

<small>A different question can evade this obstruction. If the free allowance may depend on distance, one query minimising d + (c − b − αd)<sub>+</sub>/(2α) returns L exactly. One final test then suffices.</small>

<a name="p17"></a>

## 17. What the results depend on

<strong>The landscape question is how much a way of observing the ground lets you recover. Here the object recovered is a defensible decision. Different observations can leave different decisions in doubt.</strong>

| Observation | What it can settle | Location |
|---|---|---|
| Named route climbs | Exact value of a list of readings | 2–4 |
| Independent intervals | Sharp width at a distance factor | 5–6 |
| Error in slopes | Common walk outside a small set | 7–12 |
| Finite point readings | An exact limit can remain undecided | 13 |
| Prices on total climb | Guarantees under stated promises | 14–16 |

### Connections and prior work

The preceding study, [The price of one more metre](https://github.com/lawrencerowland/papers/tree/a7f2a2f186fffa48d9d90aec85f7612349b35330/climb-prices), supplies the walking model and asks what a record of winning walks can hide. The [earlier two-summit work](https://github.com/lawrencerowland/papers/tree/a7f2a2f186fffa48d9d90aec85f7612349b35330/two-summits) supplies the class of smooth hills. The present examples preserve specified summit and pass information. They make no claim of matching height distributions, outlines or entire price histories.

A. Kumar and A. Vladimirsky, [An efficient method for multiobjective optimal control and optimal control subject to integral constraints](https://arxiv.org/abs/0901.3977), study continuous control with a remaining budget and discontinuous value functions.

I. Diakonikolas and M. Yannakakis, [Small approximate Pareto sets for bi-objective shortest paths and other problems](https://arxiv.org/abs/0805.2646), and A. Herzel et al., [One-exact approximate Pareto sets](https://arxiv.org/abs/1908.10561), give background on approximating trade-offs and retaining an exact constraint.

T. Erlebach, M. S. de Lima, N. Megow and J. Schlöter, [Learning-augmented query policies](https://arxiv.org/abs/2011.07385), consider obtaining exact values from uncertain data. Here a route measurement resolves one climb and the loss is measured over the limits still undecided.

### Proof and review status

The [proof guide](https://github.com/lawrencerowland/papers/blob/main/route-certificate/verification.md) links the original question, 19 separately stated claims and Lean 4 proofs. The project rebuilt with pinned dependencies. All 594 axiom reports passed the standard allowlist and all 40 altered statements failed with type mismatches. The example was also checked with rational arithmetic.

<small>ChatGPT prepared the mathematics, code, diagrams and text. Two separate AI readings addressed the question and the definitions. Independent human review and any assessment of priority remain outstanding. The examples are mathematical constructions. They offer no navigation advice.</small>
