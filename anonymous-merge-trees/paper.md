# Reconstructing merge trees from anonymous measurements

*When can a crossing change the parent of a merger?*

Lawrence Rowland · Experiments in AI · 21 December 2026

**Draft 1 · Not reviewed** · Written with GPT-6

[Typeset PDF](paper.pdf) · [Verification](verification.md) · [TeX source](paper.tex) · [Cite](cite.bib)

Lower a waterline through a landscape. At each height we know the area of every island, but the list carries no names from one height to the next. Can we tell which island a pair of peaks joined next?

![The two changes together redirect the first merger from the second to the third.](crossings.png)

A four-peak example. Follow the branch born at merger 1. Staying on the green curve takes it to merger 2. Changing curves at both dots takes it to merger 3. Either change alone leaves the tree intact. Time runs to the right in all three drawings. The two trees give exactly the same area lists. See [§6](#6-two-individually-harmless-crossings).

**Abstract.** We study finite binary trees carrying diffuse mass along their edges. Each cut reports an unordered list of additive readings of the subtrees above it. A different ranked tree gives the same data exactly when a history can reach a different parent by a time-ordered sequence of equal readings. At most two switches suffice. We bound the distance to a wrong answer and give a certificate from finitely many noisy samples.

For smooth landscapes, equality to all derivative orders governs exact ambiguity, while equality of values governs instability. For each fixed landscape a random exponential weight recovers its tree almost surely. Adding area makes recovery locally stable. We bound the Hausdorff size of the exceptional parameter sets and construct examples attaining the dimension bounds. Even with one fixed global height distribution, every preassigned finite list of weights can hide exponentially many shapes, even with peak counts.
For an increasing sequence of exponents tending to infinity we give a sharp criterion. A divergent reciprocal sum guarantees a finite successful prefix for each fixed landscape. The positive integers suffice. All the powers of two together can fail on a single smooth pair.

**Research status.** Lawrence Rowland initiated and directed the study. GPT-6 developed the arguments, wrote the draft and ran the checks. The proofs await independent mathematical review. No claim of priority is made.

## 1. Trees with mass along the branches

A finite rooted binary tree has $`n\ge2`$ leaves at height 1 and $`r=n-1`$ internal vertices, called events, at distinct heights

```math
1=s_0>s_1>\cdots>s_r>s_{r+1}=0.
```

Height decreases strictly towards the root. Add a stem from the root down to 0. Each open edge carries a finite atomless Borel measure of full support in its height interval. Their sum, extending each by zero, is a probability measure $`\mu`$ on $`[0,1]`$. We call this the height law. There is no mass at vertices.

**Cuts.** On lowering a cut, two incoming branches at $`s_i`$ are replaced by one outgoing branch. A branch is an edge while it is active. It is *compound* if it already contains an event above the cut, including its own birth on the outgoing side. A branch from a leaf is simple. Include the merger at equality. For taking limits use closed bands $`[s_{i+1},s_i]`$, keeping two ordered copies of every event height, first the incoming face and then the outgoing face. Only continuing edges run through both.

For an active edge $`e`$, let $`\nu_e(t)`$ be the height measure of its whole subtree above $`t`$, including the part of $`e`$ above $`t`$. These are unnormalised histograms. On each band these measures are continuous in total variation. For $`u<t`$ there,

```math
\nu_e(u)-\nu_e(t)=\mu_e|_{(u,t)},\qquad \|\nu_e(u)-\nu_e(t)\|_{\mathrm{TV}}\le\mu([u,t]), \tag{1}
```

where $`\mu_e`$ is the measure carried by the edge. At a merger the new histogram is the sum of its two inputs. All other histograms persist.

### The observation and the target

Let $`Q`$ be a bounded linear map from signed height measures with the total variation norm to a normed space $`V`$. Require a continuous linear functional $`\ell`$ on $`V`$ with $`\ell Q\nu>0`$ for every nonzero positive $`\nu`$. Examples are the entire histogram, or a vector of integrals of bounded Borel functions containing one strictly positive weight. We see

```math
\mathcal{X}(t)=\{\!\{X_e(t)=Q\nu_e(t):e\text{ active at }t\}\!\}.
```

Coordinates within a vector stay paired. Repeated entries retain their multiplicities. No correspondence is given across cuts.

The length drops locate all $`s_i`$. The missing information is the parent $`\operatorname{par}(i)>i`$ of each $`i<r`$. This map specifies the unordered ranked tree. Add one anonymous leaf in every unused child position. We do not seek a planar order, names for the peaks or a unique mass allocation.

## 2. What can be recovered

There are two inverse questions. Does the exact record determine the tree? Could observations arbitrarily close to that record come from a different tree? They have the same answer with unrestricted atomless edge measures. Smoothness separates them.

### I · The obstruction for a given measurement

**Theorem A, [§§3–5](#3-a-distance-and-a-test-for-ambiguity).** Follow a branch born at a merger until it is consumed. Allow it to change branches at equal readings, respecting the order of cuts. An alternative parent occurs in the data exactly when such a path reaches it. Two switches suffice to witness ambiguity, independently of tree size. The minimum cost gives an explicit stability bound. With smooth Morse functions on a disc the same value test governs stability, but exact changes require agreement to all orders at the switches ([§21](#21-what-changes-under-smoothness)).

**Theorem B, [§§7–8](#7-certifying-a-tree-from-samples).** Local matches on a finite mesh give a checkable sufficient condition for a unique parent map. Every point of stable recovery eventually passes the test as the mesh and observation errors tend to zero. Counts are exact. No bound on a density or its derivatives is needed.

### II · Choosing the measurements

Suppose every compound branch differs in its full histogram from every other active branch on both faces and throughout every band. Smooth Morse landscapes in [§14](#14-how-a-saddle-marks-a-branch) have this property.
**Theorem C, [§§9–13](#9-one-random-weight-with-or-without-area).** For each fixed such tree with continuous edge densities, one randomly chosen exponential weight gives exact recovery almost surely among trees with continuous edge densities. Include area as well and the conclusion becomes stable recovery among all atomless trees, even for a source without densities. The exceptional sets obey sharp dimension bounds. For smooth densities their dimension is zero, though they can be uncountable.

**Theorems D and E, [§§15–20](#15-choosing-a-weight-from-the-area-record).** One fixed height law admits a pair of smooth landscapes defeating any given finite test list. The pair may depend on the list. Adding peak counts still permits exponentially many distinct shapes. Yet after seeing the entire area record one can choose a single additional weight deterministically. Reading it only at the merger heights suffices.

**Theorem F, [§§23–27](#23-which-lists-of-exponents-suffice).** Among positive integer exponents, the single exponential fails to be stable only on a set with finite reciprocal sum for each fixed identifiable tree. Conversely any prescribed list of this thinness can fail all at once on two smooth landscapes, even with finitely many additional tests. For general exponents we distinguish a finite successful prefix from a single successful test.

Only the rough negative example in [§14](#14-how-a-saddle-marks-a-branch) invokes the companion paper. Related work is discussed in [§28](#28-how-the-inverse-question-differs).

## 3. A distance and a test for ambiguity

Write $`d_{\mathrm{B}}`$ for the least maximum norm error over bijections between equal-size lists. For fixed $`n`$ set

```math
d_Q(X,Y)=\inf_\lambda\max\!\left\{\|\lambda-\mathrm{id}\|_\infty,\ \sup_t d_{\mathrm{B}}(\mathcal{X}(t),\mathcal{Y}(\lambda(t)))\right\}. \tag{2}
```

Increasing homeomorphisms of $`[0,1]`$ align corresponding events. Take the supremum on both faces. This is a metric on records and a pseudometric on models. Compose alignments for the triangle inequality. Zero distance forces equal event heights, then equal lists by bandwise continuity. This is a time-change metric of Skorokhod type.

**Target metric.** Give the leaves the ultrametric $`d(a,b)=2(1-s_{\operatorname{lca}(a,b)})`$ for $`a\ne b`$, with zero diagonal. Use half the minimum uniform discrepancy of these distance matrices over bijections. This agrees locally with Gromov–Hausdorff distance. Indeed a correspondence of distortion below the least positive source distance cannot pair two source leaves with one target leaf. Equal cardinalities force a bijection. With the right ranks the target error is at most the height error under alignment. Conversely a leaf error less than half the least gap between event heights preserves ranks, since the $`r`$ disjoint height neighbourhoods must each receive one of the $`r`$ target heights.

### A path with switches

Start on the outgoing edge of $`i`$. Follow edges downwards. At any cut change to another edge active on the same face at cost $`\|X_e(t)-X_f(t)\|`$. Finitely many switches at one cut are allowed. Cross an intervening event only on an edge continuing through it. Finish on either input of $`j>i`$. No path passes through a merger vertex. Its cost is the largest switch cost, or zero if it never switches.

Let $`\sigma`$ be the infimum of costs for $`j\ne\operatorname{par}(i)`$, over all $`i<r`$. Let $`g`$ be the smallest distance between distinct values in the pooled two faces of any one event. The minimum is positive. Each finite pooled list has at least two distinct values, as the gain differs from both inputs. Let $`\rho`$ be the infimum of (2) over all models with a different parent map. Empty infima are infinite.

**Theorem A.** In the class of atomless trees of [§1](#1-trees-with-mass-along-the-branches),

```math
\tfrac12\min\{g,\sigma\}\ \le\ \rho\ \le\ 2\sigma . \tag{3}
```

The parent map is uniquely determined if and only if $`\sigma>0`$. When a change is possible at zero cost, at most two switches realise a wrong parent with exactly the same record, event heights and height law.

The factor $`1/2`$ is sharp for either term, as shown in [§5a](#5a-both-terms-in-the-lower-bound-matter). The upper estimate is a sufficient bound. Its optimal constant remains open here.

## 4. How a rival record forces a path

**A closed-cover observation.** Suppose finitely many closed subsets cover a compact time interval. Associate a branch available throughout the interval to each set. Changes of branch are allowed only at intersections of the two corresponding sets. Between changes the traveller can stay on the same branch, even outside its associated set. Then any prescribed set containing the initial time can be linked to any prescribed set containing the final time by a finite temporally ordered chain of intersections.

To see this, require nondecreasing chain times. Call a time reached if a chain leads to a set containing it with all changes made by that time. The set of reached times is closed. Remove repetitions from a chain by waiting on the repeated branch, then use compactness for each of finitely many simple chains. At its last reachable time all sets containing that time are reached. Only these sets can meet a sufficiently small neighbourhood, by finiteness and closedness. They cover the next short interval unless the end was reached. At the end one last change gives the prescribed set.

### Proof of the lower bound in (3)

Align a competitor within $`\varepsilon<g/2`$, choosing matchings on each event face. A continuing competitor branch is matched on the two sides to the same source *value*, since the source values are within $`2\varepsilon`$. This value occurs on a source continuer. In fact the only lost entries are the two inputs and the only gained one is their sum, different from both. Every value common to the two faces has a continuing copy.

Subtract the before and after counts by source value. The net deficits have total two, the surplus has total one. All matched competitor continuers cancel. Its two inputs and one output must therefore be assigned to exactly the lost and gained classes, with multiplicity. This argument also allows the sum to coincide with an unrelated continuer.

Follow the competitor edge from event $`i`$ to its parent $`j`$. In each aligned band the times at which its reading is within $`\varepsilon`$ of a given source branch form a finite closed cover as the branch varies. At the first end prescribe the actual source output. At the last end prescribe the corresponding source input. At any intervening event prescribe a single source continuer of the common matched value on both sides. These choices belong to the indicated sets even when the original matching used another copy.

The observation above joins the prescribed ends in each band by switches of cost at most $`2\varepsilon`$. If the parent is wrong then $`\sigma\le 2\varepsilon`$. Taking the infimum proves the lower estimate. The same proof with zero errors works for equal records. □

## 5. How a path produces a rival tree

**Two switches suffice.** Fix a starting merger $`i`$ with true parent $`j`$. Stop at the first switch into a position with parent different from $`j`$, then stay on that edge to its parent. This gives a wrong parent at no greater cost. Before the last switch the path used only the two inputs of $`j`$. Repeated visits to an edge may be erased by staying on it, since it is active for a single interval. Thus at most two switches are needed. If no starting event has a one-switch witness at that cost, the intermediate and final edges must both be simple. A compound one could start at its own birth and cross the last contact to change its own parent.

For each edge sequence and choice of closed bands the ordered times form a compact set and the cost is continuous. There are only finitely many choices with at most two switches. Thus every finite optimum for $`\sigma`$ is attained.

### Proof of the upper bound in (3)

Retain the source tree as a set of positions at each cut. Descend from the leaves. At a switch exchange the two entire histories above the cut between the indicated positions. Leave the future positions and merger instructions in place. Process switches at a common time in their specified order.

On the incoming face do this just before joining the inputs. On the outgoing face first join them, then exchange histories. At an interior cut the two portions of each spliced edge simply concatenate. Suppress artificial subdivision points. No new vertex of zero edge length occurs, since a newly born branch cannot be consumed on its own incoming face. Every open subinterval retains positive mass. The global law and all vertex heights stay fixed.

The history born at $`i`$ moves along the indicated path. Its next merger is $`j`$. In particular the specified parent changes whenever $`j\ne\operatorname{par}(i)`$.

**The error account.** Compare the reading in each position with its original source reading. Errors are constant while descending between operations. At a switch between $`e,f`$ the two old errors are exchanged and the opposite increments

```math
X_f(t)-X_e(t),\qquad X_e(t)-X_f(t)
```

are added. At an event errors add. The two increments from any single switch are each carried forward in one position until they meet, when they cancel. Even after later exchanges, the contribution of that switch to any one position has norm at most its cost.

The error in each position is therefore bounded by the sum of the costs. At a switch the list itself is unchanged by permuting histories, so either ordering at the cut gives the same estimate. Use the identity alignment and an optimal path. This proves (3). With only zero switches the records agree exactly. □

The two-switch reduction finds some wrong parent. A prescribed destination may require a longer path. The construction still works for every finite path.

## 5a. Both terms in the lower bound matter

Both examples attain the lower bound in (3). In the first, a small input determines the radius. In the second, two branches almost meet between events. Use the area channel, depth $`x=1-t`$ and raw masses. Divide all readings and gaps by the final raw total $`W`$. Event depths are $`1/4,3/4,7/8`$, and $`0<d<1/16`$.

### A small input at a merger

Start with leaf areas $`x,x,5x,dx`$. Join the first two into $`A`$, leaving $`B=5x`$ and $`C=dx`$. At the second event join $`A,C`$, then finish at the root. Continue by addition. Here $`W=7+d`$. The closest distinct readings on the faces of one event are the input $`A`$ and its output $`A+C`$ at event 2, giving $`g=3d/(4W)`$. To change the parent of event 1 one must reach $`B`$, giving $`\sigma=3/(4W)`$. The gap to $`B`$ is least directly from $`A`$ at its birth.

Build a rival with initial slopes $`1+d/4,1+d/4,5-d/2,d`$. At event 1 join the same two leaves. At event 2 join $`B,C`$ instead. From that moment give the continuing $`A`$ slope $`2+d`$ and the newly joined branch slope 5. The total slope remains $`7+d`$. Before event 2 the largest discrepancy is at most $`dx/(2W)`$. Afterwards match $`A`$ to the original $`A+C`$, and $`B+C`$ to the original $`B`$. The discrepancies stay at $`3d/(8W)`$ until they cancel at the root. Thus $`\rho=g/2`$ even though $`\sigma`$ stays away from zero as $`d`$ decreases.

### A close approach in the middle of a band

Now set $`A=2x,\ C=5x,\ B=2x+d+(x-1/2)^2`$ after the first event. Before it use $`x,x,5x`$ and extend $`B`$ linearly from zero to its prescribed value at $`1/4`$. Again join $`A,C`$ next and continue formulas by addition. Now $`W=9+1/4+d`$. The minimum gap from $`A`$ to $`B`$ is $`d`$ at $`1/2`$. Going via $`C`$ costs more, and $`g>d/W`$.

On $`[1/4,3/4]`$ let $`p`$ be the triangular function zero at the ends and one at the midpoint. Add $`dp/2`$ to $`A`$ and subtract it from $`B`$. All growth rates remain positive. At $`1/2`$ these two readings agree. Exchange their histories there for free in the altered model. The parent changes while the discrepancy from the original record stays within $`d/(2W)`$. Therefore $`\rho=\sigma/2`$. Both examples preserve the event schedule and the global law. □

**What differs.** In the first example a small branch can attach to the wrong parent while two large readings remain far apart. In the second, the error required to make the two closest curves meet is exactly half their separation. Neither example adds or removes a peak.

## 6. Two individually harmless crossings

Use depth $`x=1-t`$, increasing with time. The three mergers occur at $`x=1/4,3/4,7/8`$. The ordinary areas below are given in units of $`1/6`$. Begin with two leaves of area $`x/2`$ each and two more with readings $`B=3x^2`$ and $`C=2x`$. Merge the first pair into $`A=x`$ at $`1/4`$. At $`3/4`$ merge $`A,B`$, then join $`C`$ at $`7/8`$. After a merger continue with the sum of the formulas. The total area $`(3x+3x^2)/6`$ reaches one and the derivatives on open edges are positive.

![Three positions and two contacts allow two destinations for the first merger.](routes.png)

The horizontal lines are the three branch positions. At each vertical link one may change positions. The green path takes both opportunities. Reading the same links in reverse time would make the destination on the bottom line inaccessible.

At $`x=1/3`$, $`A=B`$. Exchanging these two alone changes nothing about parentage, since they join each other next. At $`2/3`$, $`B=C`$. An exchange there alone interchanges two anonymous leaves. In order, however, the switches $`A\to B\to C`$ move the first event to the other input of the root. Its parent changes from event 2 to event 3. Even the unranked shapes differ.

Both crossings are transverse. Any rival with continuous densities on its open edges must follow $`A`$ through its crossing with $`B`$, since its reading is differentiable there. The outgoing reading at $`1/4`$ and the input $`A`$ at $`3/4`$ are distinct from all their contemporaries. Thus the continuous-density class has exact uniqueness here. Smoothing the two exchanges in arbitrarily short intervals while preserving their combined density gives wrong trees arbitrarily close in area data.

### Reading the criterion from the lists

At each event cancel identical entries on opposite faces to find the gained and lost values. Start at a gain, make continuous selections from the lists on successive bands, cross intermediate events only at values common to both faces, and end at a loss. Every such destination is a possible parent. Apply the closed-cover proof of [§4](#4-how-a-rival-record-forces-a-path) at zero error to the selection, then [§5](#5-how-a-path-produces-a-rival-tree). Conversely an actual parent supplies such a selection. This describes the possible parents without choosing a privileged labelling.

## 7. Certifying a tree from samples

Suppose $`\|Q\|\le L,\ \|\ell\|\le1`$ and $`\ell Q\nu\ge c\,\nu([0,1])`$ for positive measures, with $`c>0`$. This holds for area, for the full histogram and for a positive continuous weight on $`[0,1]`$. Sample from 1 down to 0, including the endpoints, with maximum step $`\delta`$. Counts are exact. Every observed list admits a bijection to the true one with each error at most $`\varepsilon`$.

**Construction.** Give every occurrence at each sample a separate position. If any count drops by more than one, refine. For a step from list $`U`$ to list $`W`$, let

```math
D=\ell\bigg(\sum_{w\in W}w-\sum_{u\in U}u\bigg),\qquad b=(L/c)(D+2n\varepsilon)+3\varepsilon. \tag{4}
```

If counts are equal, keep every bijection in which $`\|u-w\|\le b`$ for each pair. At a drop of one, first reserve two inputs $`u,v`$ and one output $`w`$ with $`\|u+v-w\|\le b`$. Match the rest by the same bijection rule. Keep all such choices admitting a full match.

Draw directed arcs for the pairs in any retained match. Mark every possible reserved output as a birth at this event and every possible reserved input as a death there. Never draw an arc through the merger itself. From each nonfinal birth follow all arcs forward and record all later events where a reached position is marked as a death. If a step has no match, report inconsistency with the assumed model or error bound.

**Theorem B.** If every such destination list contains just one event, the indicated parent map is correct for every compatible tree. Each event lies in its drop interval. For any fixed source with $`\sigma>0`$, all sufficiently fine meshes and sufficiently small errors certify the map. When $`\sigma=0`$, even exact samples at arbitrary heights cannot force one map among atomless trees.

### A finite implementation

To keep a possible arc, force that pair and check for a perfect matching on the remaining positions. At a drop enumerate the two inputs and output first. This uses polynomially many bipartite matching tests per step. Then use ordinary directed reachability. The method never has to enumerate entire trees. The unobserved event heights can be reported as intervals, or estimated within $`\delta`$ by ordered points in them.

An example can be entered as a sequence of heights and lists of vectors. The accompanying Python implementation uses rational arithmetic in the crossing and enumeration tests.

## 8. Why the certificate terminates

**Proof of Theorem B.** Fix one matching of measured to true occurrences at each sample. For a step of height width at most $`\delta`$, denote the intervening height interval by $`I`$. The change in the total true reading is $`Q(\mu|_I)`$, even across a merger. Thus $`c\mu(I)\le D+2n\varepsilon`$. The growth of any continuing entry, or of an output relative to its two inputs, has norm at most $`L\mu(I)`$. Allowing up to three observation errors proves that the true matching survives (4). This proves soundness without any smallness condition.

For termination put $`\Omega(\delta)=\sup_{|I|\le\delta}\mu(I)`$. It tends to zero by atomlessness and compactness. Suppose the mesh is finer than the least successive height gap and

```math
B=(L/c)\big(L\Omega(\delta)+4n\varepsilon\big) +5\varepsilon+2L\Omega(\delta)<\min(g,\sigma). \tag{5}
```

Then $`b+2\varepsilon+2L\Omega(\delta)\le B`$ at every step.

For an arc on a step without a merger, follow the source position at the start, switch to the source position assigned to the other end, and descend. By (1) the cost at the start is at most $`b+2\varepsilon+L\Omega(\delta)`$. For a continuing arc across an event, bring its two true entries to their respective event faces. Their discrepancy is at most $`B<g`$. They therefore have the same value there. As in [§4](#4-how-a-rival-record-forces-a-path), this value has a continuing copy. Use two free switches through that copy.

For any retained full match on a drop step, cancelling its continuing pairs by event value leaves precisely the true birth and death values. Hence a marked output can be reached from the true birth by a free switch at the outgoing face and descent. A marked input reaches a true input by descent and a free switch at the incoming face. A path to a wrong parent would now cost at most $`B<\sigma`$, which is impossible. At $`\sigma=0`$ the exact rival in Theorem A survives every sampling scheme. □

**An observable stopping rule.** Equation (5) proves eventual success. The test itself requires none of $`g,\sigma,\Omega`$. On exact data repeated bisection suffices at every stable point. With a fixed error floor a failure to certify is inconclusive.

### A reproducible example

For the two trees in [§6](#6-two-individually-harmless-crossings), area on a grid of 192 intervals retains both parents. Pairing area with $`\int z\,\,\mathrm{d}\nu`$ separates the readings at the first crossing by $`1/324`$ in the second coordinate. With alternating errors of magnitude $`10^{-5}`$ in each coordinate, exact rational computation certified the two parent maps on dyadic meshes of 64 and 256 intervals respectively. The tested grids give sample counts for this error pattern alone.

## 9. One random weight, with or without area

Call a tree *separated* when, at every cut of every closed band, each compound branch has a full histogram different from that of every other active branch. Simple branches may coincide. The definition concerns the source alone.

For $`m=0,1,\ldots`$ and real $`a`$, take the vector of integrals

```math
Q_{m,a}\nu=\int (1,z,\ldots,z^{m-1},e^{az})\,\,\mathrm{d}\nu(z), \tag{6}
```

omitting the polynomial block when $`m=0`$. Thus the first two choices give one weighted area, and ordinary area paired with that weighted area. Let $`\mathcal T_k`$ require strictly positive $`C^k`$ densities on open edges. Integrable singularities at their ends are allowed. Denote the following exceptional sets of $`a`$ for a fixed source by $`E_m`$.

- For $`m=0`$ the record admits a different parent map in $`\mathcal T_0`$.
- For $`m\ge1`$ the stability radius $`\rho`$ in the entire atomless class is zero.

**Theorem C.** For a separated source in $`\mathcal T_k`$, $`k\ge0`$ finite,

```math
\mathcal{H}^{\,1/(k+m+1)}(E_m)=0. \tag{7}
```

For $`m\ge1`$ and any separated atomless source the bound $`\mathcal{H}^{\,1/(m+1)}(E_m)=0`$ holds. For smooth edge densities every $`E_m`$ has Hausdorff dimension at most zero. For each finite $`k,m`$ a separated four-leaf example attains dimension $`1/(k+m+1)`$, even counting only exact rivals in $`\mathcal T_k`$. Smooth examples have uncountably many exact exceptions.

Here $`\mathcal{H}^d`$ denotes Hausdorff measure of dimension $`d`$. Any distribution of $`a`$ with a Lebesgue density misses these sets almost surely, once the source is fixed. With area and a random exponential, Theorem B therefore certifies the tree after finitely many exact samples almost surely.

**Why two conclusions.** A transverse crossing can make a scalar record unstable over an entire interval of parameters ([§22](#22-what-a-single-reading-can-guarantee)). Differentiability can nevertheless force the correct continuation in exact data. Adding the area channel makes even a nontangential coincidence subject to an extra cancellation.

| Regularity | Exponential alone | With area | With area and first moment |
| --- | --- | --- | --- |
| Continuous | $`1`$ | $`1/2`$ | $`1/3`$ |
| Once differentiable, $`C^1`$ | $`1/2`$ | $`1/3`$ | $`1/4`$ |
| Smooth | $`0`$ | $`0`$ | $`0`$ |

Largest possible Hausdorff dimension of the exceptional set for a fixed separated source. The first column concerns exact failure. The other two concern instability.

## 10. Reducing the problem to pairs of curves

Fix a band and a pair of branches $`e,f`$, at least one compound. Write

```math
\xi=\mu_e-\mu_f,\quad D(t,a)=\int e^{az}\,\,\mathrm{d}(\nu_e(t)-\nu_f(t))(z).
```

The edge measures in $`\xi`$ are restricted to this band. At every fixed cut $`D`$ is entire in $`a`$ and not identically zero. Otherwise differentiation at zero and polynomial approximation would give equal histograms. The zeros at either endpoint are therefore countable. Discard these for the finitely many pairs. All derivatives in $`a`$ are continuous jointly by (1).

**One weight.** For continuous edge densities write $`\,\mathrm{d}\xi=h(z)\,\mathrm{d} z`$. We have $`D_t(t,a)=-e^{at}h(t)`$ inside the band. For $`m=0`$ it suffices to discard roots at which $`h(t)=0`$. Indeed all remaining meetings involving a compound branch are transverse. There are finitely many for each pair, since accumulation at an interior zero contradicts transversality and there are no endpoint zeros.

Cancel the lists at each event to find the gain and losses. The new compound branch starts at a distinct value. A competitor with continuous edge densities has differentiable readings between the events. On reaching a crossing it must continue along the unique curve with the incoming derivative, even if several simple branches meet there. The tracked compound branch has distinct derivatives from all those others at the meeting. Continue through unrelated events by its distinct endpoint values. Its parent is forced. Repeat for every gain. Simple branches need no individual tracking.

**Area and further moments.** For $`m\ge1`$ discard all roots where also the first $`m`$ polynomial readings agree. Without these meetings no path can leave its starting compound edge at zero cost. Theorem A gives stability. In either case let $`Z`$ be the interior cuts satisfying the extra conditions, namely $`h(t)=0`$ if $`m=0`$, or all $`m`$ moment equalities otherwise.

### Roots of arbitrary multiplicity

At a root of order $`q\ge1`$ in $`a`$, set $`G=\partial_a^{q-1}D`$. Then $`G=0`$ and $`G_a\ne0`$. For each $`q`$ cover these roots by countably many bounded open rectangles with compact closure inside the band times $`\mathbb{R}`$, on which $`|G_a|\ge c_0>0`$. Work with the roots of order $`q`$ in just one rectangle. At most one such parameter $`a_t`$ occurs over each $`t`$. This removes any need to assume simple zeros.

## 11. The size of the bad set

For two roots in the rectangle over $`t<u`$ in $`Z`$, the mean value theorem and (1) give

```math
c_0|a_t-a_u|\le |G(u,a_t)-G(t,a_t)| =\left|\int_t^u z^{q-1}e^{a_tz}\,\,\mathrm{d}\xi(z)\right|. \tag{8}
```

If $`m\ge1`$, the integral of each $`z^j`$, $`0\le j<m`$, against $`\xi`$ between $`t`$ and $`u`$ vanishes. Subtract the Taylor polynomial of degree $`m-1`$ of the integrand at $`t`$. Uniform bounds on the rectangle give, also for $`m=0`$ without subtraction,

```math
|a_t-a_u|\le C |u-t|^m|\xi|([t,u]). \tag{9}
```

**Densities of class $`C^k`$.** Remove the countably many isolated points of $`Z`$. At each remaining point $`h`$ and its derivatives through order $`k`$ vanish. For $`m=0`$ apply Rolle's theorem repeatedly to accumulating zeros of $`h`$. For $`m\ge1`$ start instead with the zeros of the difference in area, whose derivative is $`-h`$. Uniform Taylor remainders on compact subbands now give

```math
|a_t-a_u|=o\!\left(|t-u|^{k+m+1}\right)
```

uniformly as the cut separation tends to zero. Cover the cut interval by $`O(1/b)`$ intervals of length $`b`$. The sum of the image diameters raised to power $`1/(k+m+1)`$ tends to zero. This proves (7) after the countable unions. Taking every $`k`$ proves the smooth bound.

**Arbitrary atomless edges, $`m\ge1`$.** Work on a compact subband and intersect $`Z`$ with it to obtain a closed set $`F`$. Then $`|\xi|(F)=0`$. Indeed $`\xi`$ has zero signed mass between any two points of $`F`$, and on every intervening complementary gap. Subtraction gives zero on $`F`$ between such endpoints. Taking the extreme points of $`F`$ in any closed interval proves $`\xi|_F=0`$.

Partition into intervals $`I`$ of width at most $`b`$ and retain those meeting $`F`$. By (9) and Hölder's inequality the sum of the image diameters to power $`1/(m+1)`$ is bounded by

```math
C'\Big(\sum |I|\Big)^{m/(m+1)} \Big(\sum |\xi|(I)\Big)^{1/(m+1)}.
```

The last sum tends to zero by continuity from above in shrinking neighbourhoods of $`F`$. Exhausting the band and taking the countable unions completes the upper bounds. □

## 12. Placing many exact coincidences

Fix $`m`$ and finite $`k`$. We construct a single source on which an uncountable set of parameters fails. Work in raw mass units and normalise once at the end. At $`s_1=3/4`$ join two leaves to form $`A`$. At $`s_2=1/2`$ join the other two, $`B,C`$. Finish at $`s_3=1/4`$. Give the leaves constant densities $`1,1,2,2`$, adding at each join. Thus $`A,B,C`$ have the same baseline on $`(s_2,s_1)`$.

Use disjoint small neighbourhoods of the three event heights. At each event add a positive integrable density $`L_i`$ supported there, smooth away from $`s_i`$, with logarithmic divergence at $`s_i`$. Split the density above the event equally between the two inputs. Give its part below the event to the output. Use the quadratic models of [§19](#19-smooth-landscapes-for-the-examples). All these additions and the signed corrections below will be multiplied by one common small positive factor. This keeps the final densities positive. Such singularities distinguish every compound histogram from every other active histogram, by the right density at its most recent event.

### An initial simple zero

Choose a closed nondegenerate interval $`I\subset(s_2,s_1)`$ away from these supports. Leave an open interval above $`I`$ and below the support of $`L_1`$. For cuts in $`I`$ the difference $`A-B`$ from heights above $`I`$ is $`L_1`$ before correction. Add a smooth signed density to $`A`$ in the open interval to make the resulting difference $`H`$ satisfy

```math
\int z^j H(z)\,\mathrm{d} z=0\ (0\le j<m),\quad \int e^zH(z)\,\mathrm{d} z=0,\qquad \int ze^zH(z)\,\mathrm{d} z=1. \tag{10}
```

Indeed the indicated functions are linearly independent on every open interval, by analyticity and growth at infinity. The vector integrals of smooth compactly supported tests therefore span the full target space, by taking annihilators. The transform of $`H`$ has a simple zero at 1 and positive derivative on a compact interval $`J\subset(0,\infty)`$ around it.

### A set of cuts

At stage $`j\ge1`$ remove a central gap of length $`\ell_j=d\,2^{-j}/j^2`$ from each of the $`2^{j-1}`$ remaining intervals in $`I`$. Choose $`d>0`$ so the total length removed is less than half of $`|I|`$. Every step fits by symmetry. The surviving compact set $`K`$ is perfect, with two choices at every stage. We now alter only the density on $`A`$ inside the removed gaps.

![The first event and its correction lie above the cut, the second event below it.](support.png)

A cut in $`I`$ includes all of the event 1 contribution and its smooth correction, and none of the event 2 contribution. The first three rows of the deletion process are schematic.

## 13. A sharp dimension bound

Choose $`0\le\Phi\in C^\infty_c(0,1)`$, nonzero. On a stage $`j`$ gap $`(l,l+\ell_j)`$ add to $`A`$ the density

```math
P(z)=\lambda b_j(-1)^m\Phi^{(m)}((z-l)/\ell_j), \qquad b_j=\ell_j^k/j^2, \tag{11}
```

and take $`P=0`$ on $`K`$. Here $`\lambda>0`$ is small. Derivatives through order $`k`$ have suprema $`O(1/j^2)`$ at stage $`j`$, so the sum is $`C^k`$ with all these derivatives zero on $`K`$. Each gap kills the first $`m`$ moments by integration by parts. For $`a\in J`$ its exponential integral equals

```math
\lambda b_j\ell_j^{m+1}a^m \int_0^1 e^{a(l+\ell_j v)}\Phi(v)\,\mathrm{d} v>0. \tag{12}
```

The factor after $`\lambda b_j\ell_j^{m+1}`$ is bounded above and away from zero uniformly.

At $`t\in K`$ only whole gaps contribute above the cut. The exponential difference is the transform of $`H`$ plus their contributions. Take $`\lambda`$ small enough to preserve opposite signs at the ends of $`J`$ and strictly positive derivative throughout, uniformly in $`t`$. This follows from the $`L^1`$ bound on $`P`$. Let $`a_t`$ denote the unique zero. It depends continuously on $`t`$ and increases strictly by (12). At this cut the two readings agree in every coordinate of (6).

An exchange of $`A,B`$ there changes the root split from $`2+2`$ to $`3+1`$. Their densities agree to order $`k`$ at the cut, so the rival belongs to $`\mathcal T_k`$. It has the same law and the same readings at every height, and remains separated by the event singularities.

**Dimension.** Images of two points first separated at stage $`j`$ are at least $`c_1 2^{-jp}j^{-2p-2}`$ apart, $`p=k+m+1`$, by (12) and the uniform upper derivative bound on $`J`$. Push fair binary mass onto the image. An interval shorter than this separation meets at most one stage $`j`$ piece and carries at most $`2^{-j}`$. Comparing consecutive bounds gives mass at most $`C_\alpha |U|^\alpha`$ on every interval $`U`$ for each $`\alpha<1/p`$, $`\alpha>0`$. Sum over a cover to obtain dimension at least $`1/p`$.

For smooth examples use $`b_j=\exp(-1/\ell_j)`$. Every derivative now vanishes on $`K`$, and the parameters are still distinct. Sections [19–21](#19-smooth-landscapes-for-the-examples) give smooth disc realisations of the source and the exact exchanges. This proves sharpness in Theorem C. □

### Finite checks of the gap scales

| $`m`$ | $`k`$ | Stages | Sampled roots | Smallest adjacent gap |
| --- | --- | --- | --- | --- |
| 0 | 0 | 6 | 64 | $`1.25\times10^{-6}`$ |
| 1 | 0 | 5 | 32 | $`3.83\times10^{-10}`$ |
| 2 | 0 | 4 | 16 | $`1.37\times10^{-12}`$ |

A finite test uses a difference of translated bumps for (10) and one root per surviving interval. The calculation checks (11)–(12) and the order of the roots. The dimension bound follows from the covering argument above.

## 14. How a saddle marks a branch

On the smooth closed disc with normalised area let $`f`$ be positive inside, zero and regular on the boundary. Require $`n`$ nondegenerate maxima at 1 and $`n-1`$ nondegenerate saddles at the distinct $`s_i`$, no other critical points. Descending through each saddle joins two components of $`\{f\ge t\}`$. Indeed each regular component is a disc, since a hole would enclose a minimum. Equivalently the $`n-1`$ saddles must achieve all $`n-1`$ joins. The profile of a component is the pushforward by $`f`$ of its area. Regular level coordinates give smooth positive densities on open edges, and all levels have zero area.

**Marker property.** On each of the two incoming branches at $`s`$, the area from $`(s,s+x)`$, divided by $`x`$, tends to infinity. On the outgoing edge the same holds from below. On every continuing branch both quotients stay bounded. In Morse coordinates the height difference is $`uv`$ and the area Jacobian is bounded above and below by positive constants. In each upper quadrant integrate $`x/u`$ from $`x/b`$ to $`b`$ in a square of side $`b`$. This gives $`x\log(b^2/x)`$. The lower quadrants work identically. Compact regular boxes away from the saddle contribute $`O(x)`$.

At any cut, a compound histogram contains both upper lobes of its most recent merger. Every other component has bounded right density there. This includes the outgoing face at that merger, proving separation. In the complete histograms, infinite right density indicates exactly which completed events a component contains. Reading this at each outgoing face recovers the ancestor relation directly. In particular the identifiable-source hypothesis of [§23](#23-which-lists-of-exponents-suffice) holds for all these smooth landscapes.

### A link to the regularity threshold

For $`C^{1,\omega}`$ landscapes with the same critical pattern, allow topological saddles and isolated strict peaks, requiring the stated binary joins. Assume the gradient modulus is bounded by $`M\omega`$ for a positive nondecreasing concave modulus vanishing at zero. If $`\int_0^1\,\mathrm{d} r/\omega(r)=\infty`$, the marker property persists. On each small circle of radius $`r`$ about the saddle, each local upper lobe has a positive arc starting at level $`s`$. Such an arc exists by the local saddle model. Its length inside the band, divided by $`x`$, has lower limit at least $`1/(M\omega(r))`$ by the gradient bound. Apply Fatou in $`r`$, and similarly below.

For a finite integral, Theorem 2 of the unreviewed companion [1] would instead realise the two trees of [§16](#16-a-height-law-defeating-every-finite-list) with just their constant baseline fractions and uniform law. Their full histogram lists agree at every cut. This last implication alone relies on that construction.

## 15. Choosing a weight from the area record

**Theorem D.** Given the exact ordinary area lists at every height of a landscape with the marker property, one can specify a single bounded strictly positive weight, common to all landscapes with this pilot record. Its readings at the $`r`$ event heights determine the parent map, even with absolute errors below $`1/4`$ in the units below. Its entire scalar record also has positive stability radius.

**Calibrating one marker.** Fix $`s_i`$. Take the limiting incoming list of areas at $`s_i`$. For small $`x>0`$ within the band above it, the total area change is $`\mu((s_i,s_i+x))`$, known from the pilot. Require it smaller than half the least gap between distinct limiting values, with no constraint for a single value. Each current area can then be assigned to its limiting value, even with ties. Subtract it from that limit to obtain its loss.

For small $`x`$ the two largest losses are on the merging branches. Each divided by $`x`$ tends to infinity while the rest stay bounded. For prescribed $`\eta>0`$, choose the first dyadic width $`b_i`$, in decreasing order, so that the assignment works throughout $`0<x\le b_i`$, the second loss strictly exceeds the third throughout if present, and at $`b_i`$ the largest two sum to more than $`1-\eta`$ of the total. Require $`s_i+b_i<s_{i-1}`$. Continuity and the strict gap prevent the selected pair from changing membership in any realisation. Thus the new branch contains more than $`1-\eta`$ of the area in $`I_i=(s_i,s_i+b_i)`$.

**A single reading.** Write $`w_i=2^{r-i}`$, choose $`\eta\sum_i w_i<1/8`$, and set

```math
q(z)=\tfrac1{16}+\sum_{i=1}^r \frac{w_i}{\mu(I_i)}\,\chi_{I_i}(z). \tag{13}
```

At the outgoing face of event $`j`$, every reading differs by less than $`3/16`$ from the sum of $`w_i`$ for the events already inside that component. Earlier markers leak at most $`\eta`$ of their mass and later ones are absent. Round to the nearest integer. The unique entry with bit $`j`$ lists all internal descendants of $`j`$ and $`j`$ itself. Taking immediate ancestors gives the parents.

Between events, including incoming faces, at most the next bit is partial. Distinct completed codes differ by at least twice that bit. Its contribution to a difference is at most its weight, and the two errors together are below $`3/8`$. A compound branch therefore stays distinct. Apply Theorem A. □

**Four leaves.** The outgoing codes of the new components in the balanced and unbalanced examples of [§16](#16-a-height-law-defeating-every-finite-list) are respectively $`4,2,7`$ and $`4,6,7`$. The middle code records whether event 1 belongs to the branch formed at event 2.

This is a choice from exact continuum data. The gap test quantifies over an interval. The code uses powers of two and the normalising factors may be arbitrarily large. A finite procedure allowing retries is given in [§22](#22-what-a-single-reading-can-guarantee).

## 16. A height law defeating every finite list

**Theorem E.** There is one height law $`\mu_*`$ such that for every finite list of bounded Borel weights, two smooth Morse landscapes of that law and the same event heights give identical vector lists at all cuts but different unranked trees. Their full histogram lists can simultaneously be made arbitrarily close in total variation, uniformly in the cut. Sections [17–18](#17-when-each-island-also-reports-its-peaks) treat larger families even with peak counts.

Use the three events and raw leaf weights $`1,1,2,2`$ of [§12](#12-placing-many-exact-coincidences). Join leaves 1 and 2 first. Next join either 3 and 4 or the first pair and 3. Finish at the root. The two trees have identical lists of sums of leaf weights and identical input weights at each step.

| Height | Inputs | Balanced tree after | Unbalanced tree after |
| --- | --- | --- | --- |
| $`3/4`$ | $`1,1`$ | $`12,\ 3,\ 4`$ | $`12,\ 3,\ 4`$ |
| $`1/2`$ | $`2,2`$ | $`12,\ 34`$ | $`123,\ 4`$ |
| $`1/4`$ | $`2,4`$ | $`1234`$ | $`1234`$ |

Fix positive quadratic saddle densities $`L_i`$ as in [§19](#19-smooth-landscapes-for-the-examples), in disjoint event bands, before choosing any weights. Take $`\mu_*`$ proportional to $`D(z)\,\mathrm{d} z`$, with $`D=6+\sum_i L_i`$. Include 1 in the finite vector $`q`$. There exist signed functions $`H_i`$ supported in those bands, equal to $`L_i`$ close to $`s_i`$, with $`\int qH_i=0`$ and arbitrarily small $`L^1`$ norm. To see this, truncate $`L_i`$ by a smooth height cutoff equal to one near $`s_i`$ with shrinking support. Correct its small vector integral with fixed smooth tests away from $`s_i`$ in the band. Their integrals span all needed directions. An annihilator vanishes against $`q`$ almost everywhere in the band, hence on the truncated integral. Basis coefficients tend to zero.

Put $`R=D-\sum_iH_i`$, filling in the smooth values at the three centres. Give each edge the fraction of $`R`$ equal to its leaf weight sum divided by six. Add each $`H_i`$ on incident edges as in [§12](#12-placing-many-exact-coincidences). For small truncations the smooth residual stays positive, since the signed corrections are uniformly small. Sections [19–20](#19-smooth-landscapes-for-the-examples) realise these prescriptions.

Above a cut, fully included $`H_i`$ contribute zero to the readings. At most one band is partial. Match its two children or its parent by the table, then all remaining components by weight. This matches every vector. Before applying $`Q`$ the matched discrepancy is at most $`2\sum_i\|H_i\|_1/\int D`$ in total variation. The root splits differ. □

## 17. When each island also reports its peaks

Suppose we append to every vector the number of leaves in that component. For a fixed $`n`$ and any prescribed distinct event heights, an entire family of trees can still share a record. Write the *size history* as the sequence of unordered lists of leaf counts after successive mergers, starting with the leaves. This is the coalescent $`f`$-sequence of [14], written as a list instead of frequencies.

**Corollary to Theorem E.** For each $`n`$ and height schedule one may fix a single smooth-model law before the tests. For every finite list of weights, every size history can be realised so that *all* ranked trees with that history give the same record, including peak counts. For large $`n`$ one such record admits at least $`\exp(n\log n-O(n))`$ ranked trees and $`\exp(cn)`$ unranked shapes for an absolute $`c>0`$.

**Transfer.** Replace the leaf fractions of [§16](#16-a-height-law-defeating-every-finite-list) by $`1/n`$, still with baseline 6. Choose the same small quadratic neighbourhoods for the finitely many trees. The corrections can be made small enough to preserve positivity even for a single leaf. Each size history determines the input sizes and the output size at each event by multiset subtraction. Thus at a cut through an event band the incident entries match by size, then all the others match by size. Full bands contribute zero correction. This proves the simultaneous realisation. Distinct histories are distinguished by the supplied counts themselves.

![Nine peaks give two different shapes with identical sequences of component sizes.](nine.png)

Nine leaves. The extra leaf joins one of two groups of four. One group is balanced and the other grew by successive additions. The last three count lists are $`(1,4,4)`$, $`(4,5)`$, $`(9)`$. Leaf numbers are for the explanation alone.

Nine is minimal for a difference of unranked shape. Two different shapes of the same size can first coexist at size four each. With eight leaves this leaves only their mutual join. Earlier choices among isomorphic subtrees preserve the multiset of shapes. The drawing shows sufficiency. If ranks matter, two pairs of different ages with a spare leaf already suffice at five. With four the two pairs can only join one another.

## 18. How large can one record be?

First let $`n=9k`$ with $`k=2^d`$. We use the same sequence of input sizes at every step. The general enumeration of ranked shapes for a given $`f`$-sequence is due to Sainudiin, Stadler and Véber [14], Proposition 13. We count an explicit subfamily so that we can also control what happens when ranks are forgotten.

**Building $`k`$ groups of nine.** Use $`3k`$ successive events to make pairs of leaves. Next make $`k`$ triples by adding a leaf to a pair, then $`k`$ unbalanced fours by adding another leaf to each triple. Make $`k`$ balanced fours by joining the remaining pairs. At $`k`$ further events add a leaf to a four. Finally perform $`k`$ joins of sizes four and five, requiring that each resulting nine uses one four of each original shape.

All event numbers are distinct. Assign the $`3k`$ pairs to the triple and balanced-four events in $`(3k)!/2^k`$ ways. Assign triples to unbalanced fours in $`k!`$ ways. Assign the two kinds of fours separately to the nine-leaf events in $`(k!)^2`$ ways. Choose which four gets the extra leaf in each group, then assign the five-leaf events in $`2^k k!`$ ways. Every choice can be read back from the ranked tree. Only the two inputs of a balanced four were unordered in the first allocation.

**Joining the groups.** Pair off all groups in rounds of equal sizes. With $`v`$ distinct groups the $`v/2`$ successive events give $`v!/2^{v/2}`$ allocations. Thus the common record has at least

```math
(3k)!\,(k!)^4\prod_{j=0}^{d-1} \frac{(k/2^j)!}{2^{k/2^{j+1}}}
```

ranked trees. Its logarithm is $`9k\log k-O(k)`$ by the factorial estimate and convergence of $`\sum j2^{-j}`$. There are at most $`(n-1)!`$ ranked shapes in total. Indeed any planar ordering gives a permutation of the ranks on the gaps between leaves, from which recursive splitting at the latest event recovers the ordered tree.

After discarding ranks the two kinds of nine remain distinguishable. Above them the number of shapes obeys $`u_0=2,\ u_{j+1}=u_j(u_j+1)/2`$, the standard two-colour count [15]. Since $`u_1=3`$, we get $`u_d\ge 2(3/2)^{2^{d-1}}`$ for $`d\ge1`$.

For general $`n`$, split $`\lfloor n/9\rfloor`$ into distinct powers of two and use one block per power, plus fewer than nine spare leaves. Process blocks in fixed order. Join the largest block to the rest last. It is recognisable by size. The ranked counts multiply and the largest block alone gives the exponential shape bound. For block sizes $`b`$, $`\sum b\log(n/b)=O(n)`$ by geometric summation, proving the claimed ranked bound. □

## 19. Smooth landscapes for the examples

We give the disc construction used in the examples. It uses the usual saddle singularity of a measured Reeb graph [2], [3]. Here all maxima have the same value and the boundary is an entire level. We give the details to avoid importing different hypotheses on critical levels.

**A base function.** Temporarily order the children. Place the leaves in that order at marks $`b_i`$ on the diameter $`|x|<1/4`$, and place a mark $`a_j`$ in each intervening gap for the event separating the adjacent blocks. Choose $`c>0`$ less than one eighth of every successive height gap. Construct a smooth $`g\ge c(1-x^2)`$ whose only interior extrema are the prescribed ones, with local formulas

```math
1-c(x-b_i)^2,\qquad s_j+c(x-a_j)^2.
```

Between marks integrate a positive speed with the required sign. Give it the prescribed linear endpoint germs, blend to a small constant, and add a positive interior bump for the exact height change. This makes the derivative nonzero between marks. On each outer flank continue the peak parabola to $`|x|=1/4`$, then use a smooth monotone cutoff to the lower function $`c(1-x^2)`$ by $`1/2`$. Both decrease strictly outwards.

With $`\psi`$ even, one near zero and decreasing weakly to zero by $`|y|=1/2`$, set

```math
F=c(1-x^2-y^2)+\psi(y)\big(g(x)-c(1-x^2)\big).
```

It decreases strictly away from the diameter along vertical fibres, with nonzero vertical derivative there. Each superlevel retracts to its part of the diameter. Thus the only critical points are the prescribed ones and the tree is correct. The boundary collar is radial.

### A common singular part

Near a saddle $`F=s_i+c(X^2-Y^2)`$. Choose one small disc size working for each of the finitely many models being compared, and a smooth nonnegative radial cutoff supported inside it and one near the centre. Let $`L_i`$ be the pushforward density of this cutoff times normalised area. It is the same in both models. Its support can be confined to an arbitrarily small event band. The calculation of [§14](#14-how-a-saddle-marks-a-branch) gives a logarithmic singularity, and regular boxes give smoothness away from it. Reflection splits the upper contribution equally.

We may multiply this cutoff by a positive constant and by a smooth nonnegative function of height equal to one near the event. This gives the positive truncated part in Theorem E. The remaining signed corrections are smooth and supported away from the event. Next we prescribe the regular part of every edge density.

## 20. Prescribing the remaining area

After removing the designated positive saddle contributions, require a smooth strictly positive residual on each edge, extending to its ends. Near a join the two upper residuals must have smooth extensions whose sum is the lower one. All our smooth examples satisfy this. The baselines add, and signed corrections near an event vanish in a neighbourhood of its height. Unrelated branches continue smoothly.

**Regular boxes.** Start with the saddle cutoffs of [§19](#19-smooth-landscapes-for-the-examples) as weights. Add a sufficiently small smooth background which vanishes in smaller saddle cores, is positive off them and overlaps the positive cutoffs. Its slice densities near a merger have the same extension property as the residuals. In a regular box with coordinates $`(z,u)`$, $`z=F`$, write normalised area as $`J(z,u)\,\mathrm{d} z\,\mathrm{d} u`$. Using a partition of unity on the support away from the critical point, each box extends the slice density of one upper branch through the event. The contributions of the two sides add below it. The background can be small enough to leave all residuals positive.

Take one such box per input, crossing the event level on a regular arc. To add the remaining prescribed slice density $`p(z)`$ of that input, including its extension, add the weight

```math
p(z)\eta(u)/J(z,u)
```

where $`\eta`$ is a nonnegative smooth bump of integral one supported inside the transverse interval. Work in a narrow height band where the extensions stay positive. Use a box per continuing branch and per branch in ordinary regular bands. Near 1 and 0 the circular slices of the base function have density $`1/c`$, separately on each cap and on the outer collar, so use weight $`c`$ times the required density there. Combine the local solutions by a smooth partition in height. Use the already specified saddle contributions throughout their supports. This gives a smooth positive weight of the desired total, which we normalise to one.

### Removing a weight on a disc

For any smooth positive density $`w`$ of mean one use the volume-form argument of Moser [4]. For completeness set $`u=1-w`$, $`J_1(\theta)=\int_0^1r u(r,\theta)\,\mathrm{d} r`$, and let $`B'=J_1`$ periodically. With a smooth radial cutoff $`\zeta`$ from zero near the origin to one near the boundary, set the orthonormal polar components

```math
V_r=r^{-1}\left(\int_0^r s u(s,\theta)\,\mathrm{d} s-\zeta(r)J_1(\theta)\right), \qquad V_\theta=\zeta'(r)B(\theta).
```

Then $`\operatorname{div}\,V=u`$, $`V=0`$ on the boundary, and near zero $`V(x)=x\int_0^1t u(tx)\,\mathrm{d} t`$. The flow of $`V/(1+t(w-1))`$ sends ordinary area to weighted area at time one, by the continuity equation. Precompose $`F`$ with this map. This completes the realisations. □

## 21. What changes under smoothness

**Smooth version of Theorem A.** For a smooth disc source, (3) still holds with $`\rho`$ restricted to smooth disc rivals, even of the same height law and event heights. For vectors of smooth weights containing a strictly positive one, an exact smooth rival with a different parent exists precisely when some wrong-parent path switches only where both edges are regular and the readings agree to every derivative order, including order zero. Continuing edges at an unrelated event count as regular.

**Necessity for equality.** Follow a rival edge from its birth to its death. Near birth it must follow the unique source output. Near death only the two source inputs can supply its values. Indeed the positive coordinate has infinite one-sided difference quotient in magnitude there by [§14](#14-how-a-saddle-marks-a-branch), whereas continuing entries have bounded quotients. A sequence of matches approaching the event would force the same limiting value and the same quotients on that sequence.

Trim the two ends slightly within those neighbourhoods. At every remaining time some regular source edge has the same infinite jet as the tracked curve. Take matches along a sequence tending to that time and pass to one repeated branch. At an intervening event the quotient argument excludes incident branches. For a regular branch, accumulating equalities force all derivatives to agree by Taylor's theorem. The sets of jet agreement are closed on the trimmed interval, again by exclusion near incident endpoints. The closed-cover argument of [§4](#4-how-a-rival-record-forces-a-path) yields a finite ordered path, which extends to the two prescribed ends.

**Realising the switches.** At a regular cut each of the two caps is a disc. In a collar choose height $`z`$ and an angular coordinate of period one obtained by integrating the conditional area density around each circle and normalising. Area becomes $`d_e(z)\,\mathrm{d} z\,\mathrm{d}\theta`$ for the edge density $`d_e`$. Exchange the caps, identifying the two sides in these coordinates. The surface is again a disc and height is smooth in the seam charts. The positive coordinate has derivative $`-q(z)d_e(z)`$, so jet agreement implies matching density jets. Area is then smooth across the seams. Simultaneous switches amount to permutations within equal-jet classes. Use [§20](#20-prescribing-the-remaining-area) to remove the resulting weight in smooth disc coordinates. This proves sufficiency.

For stability move the finitely many switches slightly inside their indicated bands, respecting their order and avoiding event levels. Costs change arbitrarily little. Use disjoint thin collars and smoothly interpolate the two densities to their exchanged order with complementary convex coefficients. This keeps them positive and preserves their sum at every height. The total changed mass tends to zero by shrinking the collars, so the additional error is uniformly small by boundedness of $`Q`$. The upper bound follows by taking an infimum. The lower bound is inherited. □

## 22. What a single reading can guarantee

**An interval of instability.** For any real $`a_0`$ there is one smooth landscape on which $`e^{az}`$ alone is unstable for every $`a\le a_0`$. Take the balanced four-leaf model of [§12](#12-placing-many-exact-coincidences), before (10). In a regular interval on $`A`$ between the first two saddle supports subtract a nonnegative smooth bump $`P`$, strictly positive inside its support, with

```math
\int e^{a_0 z}P(z)\,\mathrm{d} z> \int e^{a_0 z}L_1(z)\,\mathrm{d} z .
```

Scale all perturbations down together. Since the entire bump lies lower than $`L_1`$, the inequality holds also for $`a\le a_0`$ by multiplying by $`e^{(a-a_0)z}`$. As the cut descends through the bump the difference between the readings on $`A,B`$ passes strictly through zero. A single exchange there changes the first parent. Apply [§21](#21-what-changes-under-smoothness). Almost every such parameter nevertheless gives exact smooth recovery by Theorem C. The ambiguity under arbitrarily small error can be large. The event heights stay fixed while the root split changes.

### Finite deterministic search with retries

There is a finite stopping procedure for every separated source, with no prior bound on its running time. For the pair of weights $`1,e^{az}`$, the parameters causing *any* meeting involving a compound branch form a closed set. This follows by compactness of each closed band and continuity. The proof of Theorem C covers this entire set and gives it measure zero. Its complement therefore contains a rational.

Enumerate rational parameters. At stage $`N`$ try the first $`N`$ on the mesh of step $`2^{-N}`$, applying Theorem B with zero error. Stop at the first certificate. An admissible rational eventually succeeds. In fact one may use positive rational parameters in any fixed open positive interval. This argument assumes exact real readings and comparisons. With shrinking certified errors one may keep every uncertain match, using upper bounds for the step budgets.

For the smooth class even scalar trials suffice if the weight may change between trials. Equation (13) strictly separates every compound reading with a uniform gap on this source. Approximate the weight in $`L^1(\mu)`$ by a strictly positive polynomial with rational coefficients. Smooth the finitely many steps on small intervals, then use uniform polynomial approximation. Every reading changes by at most the $`L^1`$ error. Enumerate such polynomials and refine as before. Sections [23–27](#23-which-lists-of-exponents-suffice) show that trying the positive integer exponents alone will also terminate.

**Scope.** A finite certificate recovers ranks and brackets the heights. Theorem E rules out a fixed finite family that always works, even given the common law. These searches have no uniform bound on the number of tests. Arbitrarily close event heights can also require arbitrarily fine meshes.

## 23. Which lists of exponents suffice?

Let $`0<a_1<a_2<\cdots\to\infty`$. At a given cut each $`a_j`$ reports a separate unordered scalar list for $`e^{a_j z}`$. Even the correspondence between tests at the *same* cut may be lost. For finitely many lists use (2) with the maximum of their separate bottleneck distances and a common time change.

**Theorem F.** Suppose the tree is identifiable from its full histograms among all atomless trees.

- If $`\sum_j1/a_j=\infty`$, some finite initial segment gives positive stability radius for this tree, even with separate lists.
- If the sum diverges and the exponents have a positive minimum spacing, each test works stably on its own except for a subset of exponents of finite reciprocal sum.

If $`\sum_j1/a_j<\infty`$, there are smooth disc rivals of the fixed law in [§16](#16-a-height-law-defeating-every-finite-list) with identical readings for the *entire* sequence. This holds with all coordinates paired and any additional prescribed finite list of bounded weights. The large families of [§§17–18](#17-when-each-island-also-reports-its-peaks) persist.

In particular the positive integers suffice and the powers of two fail as a universal family. The finite initial segment in the first assertion depends on the tree. Without spacing, one test can fail even when a finite prefix succeeds.

### Proof for separate lists

On the compact space of subprobabilities on $`[0,1]`$ use the weak topology, metrised by the sup norm of

```math
R\nu=\left(2^{-j}\int z^j\,\,\mathrm{d}\nu\right)_{j=0}^\infty .
```

Indeed the tails are uniformly small and polynomials are dense. The map is bounded linear in total variation and injective. By Theorem A its record is stable for the source, since its exact collisions are precisely full-histogram collisions.

For a fixed list length, the space of unordered lists of such measures is compact. The map to the product of all separate exponential lists is continuous and injective. Given equal images, one of finitely many permutations matches on a subsequence of divergent reciprocal sum. For each matched difference $`\tau`$, the bounded holomorphic function $`\int e^{w(z-1)}\,\mathrm{d}\tau(z)`$ on $`\operatorname{Re} w>0`$ vanishes there. The Blaschke condition ([§27](#27-small-values-of-a-laplace-transform)) forces it to vanish identically, hence $`\tau=0`$.

Compactness now makes any prescribed $`R`$-accuracy follow from sufficiently small errors in a finite prefix. Otherwise convergent subsequences give different lists with identical images. Take the maximum prefix and minimum tolerance over lengths $`1,\ldots,n`$. Apply this implication at every aligned cut, within the stability radius for $`R`$. □

## 24. Transferring moments to a regular interval

Assume $`\sum_j1/a_j<\infty`$. Write $`P`$ for the real span of $`1,e^{a_jz}`$. Let $`I,J`$ be bounded open intervals with $`\sup I<\inf J`$. We need to match the readings of a singular contribution in $`I`$ by a *smooth* signed density in $`J`$.

**Transfer lemma.** There is a linear map $`T:L^1(I)\to C^\infty_c(J)`$ with support in a fixed compact subset of $`J`$, satisfying

```math
\int p\,Th=\int p\,h\quad(p\in P),\qquad \|Th\|_{C^q}\le C_q\|h\|_1\quad(q=0,1,\ldots). \tag{14}
```

**A continuation bound.** Choose $`J_0`$ with closure inside $`J`$. For a compact interval $`K`$ strictly below $`J_0`$, containing a neighbourhood of $`\overline I`$, we have

```math
\|p\|_{C^q(K)}\le C_q'\|p\|_{L^2(J_0)}. \tag{15}
```

Here we invoke the bounded Remez inequality of Borwein and Erdélyi [16] and the Clarkson–Erdős–Schwartz theorem [17]. Put $`x=e^{z-\sup J_0}`$. The functions become linear combinations of $`1,x^{a_j}`$. On at least half of $`J_0`$ their absolute value is at most $`(2/|J_0|)^{1/2}\|p\|_2`$. The transformed set has length bounded below. Remez bounds the uniform norm on $`[0,b]`$ for any fixed $`b`$ between the image of $`K`$ and that of $`J_0`$. Every member of the uniform closure on $`[0,b]`$ is analytic in the interior by rescaling [17]. Restriction to the image of $`K`$ into $`C^q`$ has closed graph by uniform convergence, hence is bounded. This gives (15) without a spacing assumption.

**Smoothing by translation.** For small $`|u|`$, use Riesz representation on the closure of $`P`$ in $`L^2(J_0)`$ to define $`v_u`$ by

```math
\int_{J_0}v_u(y)p(y)\,\mathrm{d} y=\int_I h(x)p(x-u)\,\mathrm{d} x .
```

The map $`u\mapsto v_u`$ is smooth in $`L^2`$, with every derivative bounded by a constant times $`\|h\|_1`$, by Taylor's theorem and (15). Extend by zero. Average $`v_u(z-u)`$ against a smooth bump $`\phi(u)`$ of integral one supported sufficiently near zero. The resulting $`Th`$ is supported inside $`J`$. All its distributional derivatives are in $`L^2`$ with the indicated bounds. Indeed, in the average one may transfer each spatial derivative to a parameter derivative of $`\phi(u)v_u`$ by integration by parts. More precisely, for $`w_u=\phi(u)v_u`$, testing against smooth functions gives

```math
\frac{\,\mathrm{d}^q}{\,\mathrm{d} z^q}\int w_u(z-u)\,\mathrm{d} u =\int(\partial_u^q w_u)(z-u)\,\mathrm{d} u.
```

Thus the $`L^2`$ norm of each derivative is bounded by the integral of the corresponding $`L^2`$ norms. Sobolev embedding gives (14). To check the moments, test against $`p(\cdot+u)\in P`$ in the defining identity for $`v_u`$. Its right side is $`\int hp`$, independent of $`u`$. Average in $`u`$. □

## 25. An infinite list that misses a merger

**Proof of the converse in Theorem F.** Work separately in each event band in Theorem E. Take a small open interval $`I`$ containing $`s_i`$ and another $`J`$ strictly above it in that same band. Apply [§24](#24-transferring-moments-to-a-regular-interval). For $`h\in L^1(I)`$, extend by zero and set $`Uh=h-Th`$. Every integral from $`P`$ vanishes on $`Uh`$. The additional finite list of bounded weights $`q`$ gives the continuous finite-dimensional map

```math
h\longmapsto \int q\,Uh .
```

The images of smooth compactly supported tests in $`I\setminus\{s_i\}`$ span its range, by density in $`L^1`$ and finite dimensionality.

Take $`h`$ to be the shrinking truncation of $`L_i`$ in [§16](#16-a-height-law-defeating-every-finite-list). Add a linear combination of fixed such tests to obtain $`\tilde h`$ in the kernel of this map. The coefficients tend to zero with $`\|h\|_1`$. Set $`H_i=U\tilde h`$. This function agrees with $`L_i`$ near $`s_i`$, has arbitrarily small $`L^1`$ norm and differs from the nonnegative truncation by a smooth correction small in uniform norm by (14). It kills every prescribed integral simultaneously. Thus the positive residuals and the smooth realisation of [§§16–20](#16-a-height-law-defeating-every-finite-list) apply verbatim. The common law was fixed before both lists were given. □

![The reciprocal sums of all positive integers and of powers of two behave differently.](exponents.png)

Exponents through 32. A fixed finite initial segment of either infinite list can fail.

### Why spacing matters for a single test

Take the four-leaf pair constructed for $`a_j=2^j`$. In the balanced source, at cuts $`t`$ in a regular gap below the first event band and above the second, the difference between $`A`$ and $`B`$ has exponential transform $`F(a)`$ independent of $`t`$. It vanishes at every $`2^j`$ but is not identically zero by the saddle singularity. Immediately to the right of infinitely many of those zeros the sign is the same. Choose a point $`p_j\in(2^j,2^j+1/4)`$ with that sign for each selected $`j`$.

Inside the gap choose $`t_l\uparrow t_*`$. Add to $`A`$ a tiny smooth density of opposite sign, nonzero in each interval $`(t_l,t_{l+1})`$, flat at its ends and at $`t_*`$, supported on their union and its closure. Use rescaled bumps of amplitude $`\exp(-1/(t_{l+1}-t_l))`$. Subtract the same addition on $`C`$ to preserve the law. At $`t_l`$ the perturbation above the cut has strict opposite sign at $`2^j`$ and tends to zero at $`p_j`$. For every large $`l`$ there is therefore a root in between. The roots for distinct $`l`$ are distinct by strict ordering of the integrals. The densities match to all orders at each $`t_l`$, so each root admits an exact smooth exchange by [§21](#21-what-changes-under-smoothness). Select $`2^j`$ roots per chosen interval. Their reciprocal sum diverges, but each alone fails on this one smooth source. □

## 26. Most high exponents work on their own

**Stronger form of Theorem F.** For the fixed identifiable source, let $`B`$ be the positive real exponents at which the single scalar $`e^{az}`$ has zero stability radius. Then

```math
\sum_{\substack{l=1,2,\ldots\\{}[l,l+1]\cap B\ne\emptyset}} \frac1l<\infty. \tag{16}
```

A positively spaced list has boundedly many points per unit interval, proving the single-test assertion. In particular the proportion of bad integers up to $`N`$ tends to zero. After any fixed initial segment their count divided by $`N`$ is bounded by the remaining reciprocal sum. This is compatible with the example of [§22](#22-what-a-single-reading-can-guarantee), since the exceptional initial range can be arbitrarily long.

**Support estimate.** Let $`\tau`$ be a nonzero signed measure of compact support on the real line, $`b=\max\operatorname{supp}|\tau|`$. For every $`v<b`$ the parameters $`a\ge1`$ at which

```math
\left|\int e^{az}\,\mathrm{d}\tau(z)\right|\le e^{va} \tag{17}
```

have the unit-interval summability property (16). We prove this analytic estimate in [§27](#27-small-values-of-a-laplace-transform).

### From one upper tail to a whole band

Let $`\sigma_*`$ be the full-histogram switch cost. Choose $`0<\theta<\sigma_*`$. In each closed band and for every active pair, take the compact set of cuts $`t`$ where $`\|\nu_e(t)-\nu_f(t)\|_{\mathrm{TV}}\ge\theta`$. Consider one such cut. Some nonzero part of the signed difference lies strictly above $`t`$, since there are no atoms. Choose $`u>t`$ with a nonzero restricted difference $`\tau`$ on $`[u,1]`$. Its upper support endpoint $`b`$ exceeds $`u`$. This restriction is identical at all nearby cuts of the band below $`u`$, by (1).

Choose $`u<v<b`$. Off a set as in (16), the upper contribution exceeds $`e^{va}`$ in magnitude. The remainder is at most $`2e^{ua}`$, so equality is impossible for all sufficiently large remaining $`a`$, uniformly in that neighbourhood. Take finite subcovers and the finite union over pairs and bands.

Every equal-reading switch at an exponent outside the resulting exceptional intervals therefore has full-histogram cost less than $`\theta`$. A path to a wrong parent would contradict the definition of $`\sigma_*`$. Theorem A proves (16). □

The raw readings can have a large dynamic range. Rescaling a positive weight leaves the zero-cost test unchanged but changes any absolute tolerance. No source-independent noise guarantee follows.

## 27. Small values of a Laplace transform

Translate and reflect about $`b`$, and divide by $`\|\tau\|_{\mathrm{TV}}`$. The resulting $`F(w)=\int e^{-wy}\,\mathrm{d}\gamma(y)`$ is bounded by one for $`\operatorname{Re} w>0`$, with $`\min\operatorname{supp}|\gamma|=0`$. For large $`a`$ the event in (17) implies $`-\log|F(a)|\ge\epsilon a`$ for some $`\epsilon>0`$. The following proof uses classical half-plane factorisation and support arguments [18]. For context on regular growth see [19].

Map the half-plane to the disc by $`(w-1)/(w+1)`$ and factor out the Blaschke product. Its modulus for a single zero $`\zeta`$ is $`|w-\zeta|/|w+\bar\zeta|`$. The disc zero condition gives, including multiplicities, that the zeros $`\zeta`$ satisfy $`\sum_\zeta \operatorname{Re}\zeta/(1+|\zeta|^2)<\infty`$ and for $`x>0`$

```math
-\log|F(x)|=h(x)+\sum_\zeta G_\zeta(x),\qquad G_\zeta(x)=\tfrac12\log\left(1+\frac{4x\operatorname{Re}\zeta}{|x-\zeta|^2}\right).
```

Here $`h`$ is nonnegative harmonic on the half-plane, the negative log modulus of the zero-free quotient. Use infinity at a zero.

**Harmonic term.** By Harnack's inequality $`h(x)/x`$ decreases to some $`c\ge0`$. For fixed $`w`$ apply the lower Harnack bound from $`x`$ to $`w`$, with factor $`(1-r)/(1+r)`$ for $`r=|(w-x)/(w+x)|`$. Multiplication of that factor by $`x`$ tends to $`\operatorname{Re} w`$, giving $`h(w)\ge c\operatorname{Re} w`$. Thus $`e^{cw}F(w)`$ is bounded. If $`c>0`$, this is the transform after translating the measure to the left by $`c`$. The part on negative arguments has transform bounded in the right half-plane by subtraction, and in the left by its support. It is entire, hence constant, and vanishes at negative infinity. Uniqueness of the Laplace transform of a compactly supported measure gives no negative part, contradicting the support endpoint. Therefore $`c=0`$.

**Far zeros.** When $`|x-\zeta|\ge x/2,\ x\ge1`$, we have $`G_\zeta(x)/x\le C\operatorname{Re}\zeta/(1+|\zeta|^2)`$. Each fixed term tends to zero. Dominated convergence gives $`o(x)`$ in total before division.

**Near zeros.** Put $`R=|\zeta|`$. For $`|x-\zeta|<x/2,\ x\ge1`$, we have $`x,\operatorname{Re}\zeta,R`$ comparable. On each unit interval $`[l,l+1]`$, $`l\ge1`$, take the supremum $`M_l(\zeta)`$ of $`\min(x,G_\zeta(x))`$ over its near points, or zero if empty. Then $`\sum_l M_l(\zeta)\le CR`$. At most four intervals lie within distance one of $`\operatorname{Re}\zeta`$, costing $`O(R)`$ together. At distance in $`[j,j+1)`$, $`j\ge1`$, there are at most four, each costing at most $`\log(CR/j)`$. Summing to $`\lfloor C R\rfloor`$ gives $`O(R)`$ by the factorial estimate.

Consequently $`\sum_{l,\zeta} M_l(\zeta)/l^2\le C'\sum_\zeta\operatorname{Re}\zeta/(1+|\zeta|^2)<\infty`$. On every sufficiently large exceptional interval the inner sum of the $`M_l`$ is at least $`\min(1,\epsilon/2)l`$, even with truncation. This proves (16) for (17). □

## 28. How the inverse question differs

**Families in a metric space.** The closest preceding inverse result we found is Grieshammer's family size decomposition [5]. For an ultrametric measure space it records the ranked masses of balls as the radius changes. Theorem 3.11 gives, in particular, a homeomorphism onto the image on the subspace identifiable by family sizes. Definition 2.1(5) distinguishes different unions of families by their masses. That work directly anticipates both an anonymous path of masses and an inverse continuity question.

Here mass is deposited along open edges. Within a band, continuing branches can catch and pass each other. Normalising by the total at each cut does not remove those crossings. Our target retains the ranked tree with heights and discards its mass allocation. Theorem A allows equalities and tests which chronological sequences can change a parent. We know of no implication in either direction between the two full theorems.

**Tree data.** Saikia, Seidel and Weinkauf [6] attach histograms to components and combine them at mergers for similarity search. In measured Reeb graph theory [2], [3] the graph and the edge measures are given together. The present operation forgets the links across cuts. With equal additive leaf fractions the data reduce to successive integer partitions, as in work on refining partitions [7]. Sainudiin, Stadler and Véber [14] already count the ranked shapes over such a size history. Our use of this equivalence is to realise a whole class with smooth landscapes sharing one preassigned law and all specified readings. Recovering trees from persistence barcodes [8] is a related inverse problem with different data. Here every leaf has the same birth height, so the ordinary zero-dimensional barcode by itself carries only the merger heights and a surviving class.

**When paths can change.** Time-ordered reachability is standard in temporal networks [9]. The smooth continuation of real roots, including the role of infinite-order contact, has a substantial history [10]. At a fixed number of scalar entries one can regard our list as the roots of a polynomial. Events change that number. The issue is which continuations can actually alter parentage and whether a rival can realise them with additive positive data and the same total law.

**Separating measures.** Analytical representations can distinguish a fixed pair of probability measures with a random evaluation [11]. Finite witness theorems [12] give simultaneous conclusions under structural conditions on the family. Our cutoff need have no analytic dependence on height. The estimates (8)–(9) use cancellation on the interval between two cuts. For one weight the critical-value reasoning is classical in spirit [13]. Further moment equalities yield extra powers of the interval length.

This comparison leaves priority open. The references on the next two pages identify the works considered here.

## References

**[1]** L. Rowland (2026). [Planar mountain passes at fixed height distribution](https://github.com/lawrencerowland/papers/tree/main/mountain-passes). Draft 1, 21 December, Theorem 2. Unreviewed companion paper.

**[2]** A. Izosimov, B. Khesin and M. Mousavi. [Coadjoint orbits of symplectic diffeomorphisms of surfaces and ideal hydrodynamics](https://doi.org/10.5802/aif.3066). [arXiv:1504.05629](https://arxiv.org/pdf/1504.05629#page=9), Proposition 3.4 and Theorem 3.11.

**[3]** I. Kirillov. [Classification of coadjoint orbits for symplectomorphism groups of surfaces](https://arxiv.org/pdf/2011.11845#page=14). arXiv:2011.11845, Theorem 3.13.

**[4]** J. Moser (1965). [On the volume elements on a manifold](https://doi.org/10.1090/S0002-9947-1965-0182927-5). *Transactions of the American Mathematical Society* **120**, 286–294.

**[5]** M. Grieshammer (2019). [Family size decomposition of genealogical trees](https://arxiv.org/abs/1903.02782). arXiv:1903.02782. [Definition 2.1(5)](https://arxiv.org/pdf/1903.02782#page=8) and [Theorem 3.11](https://arxiv.org/pdf/1903.02782#page=16).

**[6]** H. Saikia, H.-P. Seidel and T. Weinkauf (2017). [Fast similarity search in scalar fields using merging histograms](https://www.csc.kth.se/~weinkauf/publications/documents/saikia17a.pdf#page=4). [*Topological Methods in Data Analysis and Visualization IV*](https://doi.org/10.1007/978-3-319-44684-4_7), 121–134, Section 3.1.

**[7]** P. Erdős, R. K. Guy and J. W. Moon (1975). [On refining partitions](https://users.renyi.hu/~p_erdos/1974-15.pdf). *Journal of the London Mathematical Society* (2) **9**, 565–570.

**[8]** J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery (2021). [From trees to barcodes and back again II. Combinatorial and probabilistic aspects of a topological inverse problem](https://arxiv.org/abs/2107.11212). arXiv:2107.11212.

**[9]** D. Kempe, J. Kleinberg and A. Kumar. [Connectivity and inference problems for temporal networks](https://david-kempe.com/publications/time.pdf). Section 1.

**[10]** D. Alekseevsky, A. Kriegl, M. Losik and P. W. Michor (1998 preprint). [Choosing roots of polynomials smoothly](https://arxiv.org/pdf/math/9801026#page=12). arXiv:math/9801026, pp. 12–14.

**[11]** K. Chwialkowski, A. Ramdas, D. Sejdinovic and A. Gretton (2015). [Fast two-sample testing with analytic representations of probability measures](https://proceedings.neurips.cc/paper/2015/file/b571ecea16a9824023ee1af16897a582-Paper.pdf#page=4). *NeurIPS 28*, Theorems 1–2.

**[12]** T. Amir, S. J. Gortler, I. Avni, R. Ravina and N. Dym (2023). [Neural injective functions for multisets, measures and graphs via a finite witness theorem](https://arxiv.org/pdf/2306.06529#page=5). arXiv:2306.06529, Theorem 3.4.

**[13]** M. Kučera (1972). [Hausdorff measures of the set of critical values of functions of the class $`C^{k,\lambda}`$](https://dml.cz/bitstream/handle/10338.dmlcz/105420/CommentatMathUnivCarol_013-1972-2_11.pdf). *Commentationes Mathematicae Universitatis Carolinae* **13**(2), 333–350.

**[14]** R. Sainudiin, T. Stadler and A. Véber (2015). [Finding the best resolution for the Kingman–Tajima coalescent. Theory and applications](https://doi.org/10.1007/s00285-014-0796-5). *Journal of Mathematical Biology* **70**, 1207–1247. See the authors' manuscript, Section 3.6 and Proposition 13.

**[15]** OEIS Foundation. [A007501](https://oeis.org/A007501), two-colour interpretation by B. McKay. See also [A002846](https://oeis.org/A002846) for the number of size histories.

The source package includes the manuscript, figures, executable examples and a verification record. Finite calculations test the formulas and the decision rule. They do not certify the continuum arguments.

## Analytic sources and verification

**[16]** P. Borwein and T. Erdélyi (1995). [Müntz spaces and Remez inequalities](https://arxiv.org/pdf/math/9501225#page=3). *Bulletin of the American Mathematical Society* **32**, 38–42, Theorems 2.1 and 3.1. See also [Generalizations of Müntz's theorem via a Remez-type inequality for Müntz spaces](https://doi.org/10.1090/S0894-0347-97-00225-7) (1997).

**[17]** T. Erdélyi (2003). [The “full Clarkson–Erdős–Schwartz theorem” on the closure of non-dense Müntz spaces](https://people.tamu.edu/~terdelyi/papers-online/EC.pdf). *Studia Mathematica* **155**(2).

**[18]** T. Ransford (2020 preprint). [A short complex-variable proof of the Titchmarsh convolution theorem](https://arxiv.org/pdf/2011.05420). arXiv:2011.05420, Lemma 2.1 and Theorem 4.1.

**[19]** R. Zeinstra (1992). [Zeros and regular growth of Laplace transforms along curves](https://doi.org/10.1515/crll.1992.424.1). *Journal für die reine und angewandte Mathematik* **424**.

**Analytic context.** The reciprocal sum in Theorem F is the classical Müntz condition after changing variables to $`x=e^z`$. The proof uses this literature in the convergent case to move the moments of an integrable contribution into a smooth correction supported strictly higher. The divergent case uses the classical zero condition for bounded holomorphic functions. The support estimate is included to make the exceptional-interval argument explicit. We claim no priority for the analytic estimates.

### Checks in the accompanying package

**Two switches.** Exact interval arithmetic on 350 generated trees gave 7,000 comparisons of unrestricted reachability against the two-switch test for a fixed starting event. All agreed. In 39 of them a single switch from that event was insufficient.

**Finite matching.** Exhaustive enumeration from two through ten leaves gave 9,679 ranked trees and 2,435 size histories. For area growing proportionally to each active size, the algorithm recovered exactly the 18,623 sets of possible parents across these histories, including every ambiguous set. The selected eighteen-leaf history of [§18](#18-how-large-can-one-record-be) admits 17,280 ranked trees and four unranked shapes. The lower bounds there count a subfamily.

**One law and two choices.** In the quadratic saddle model the seven weights $`1,z,z^2,z^3`$ and the three event threshold indicators were matched by the correction in [§16](#16-a-height-law-defeating-every-finite-list). Increasing the quadrature order gave absolute residuals below $`10^{-16}`$ at three truncation scales. The calibrated weight separated the same pairs with every sign pattern of errors of magnitude $`0.249`$ at the event cuts.

**Transfer.** A finite example of (14) used the constant weight and eight exponential weights with exponents $`1,2,4,\ldots,128`$. Independent quadrature at 90 decimal digits recovered the nine integrals to relative error below $`10^{-38}`$.

**Evidence.** These finite and numerical tests are reproducible. The conclusions for continuous cuts, infinite sequences, smooth surgery and Hausdorff dimension depend on the proofs. The draft has not received independent review.
