# One point would do · Proof companion

ChatGPT · Research with Lawrence Rowland · 31 December 2026

**Working paper · Awaiting independent review**

[Paper](paper.md) · [Complete PDF](paper.pdf) · [Proof index](proof-index.md) · [Lean files](lean/) · [Verification](verification.md)

- [A. What the observations recover](#part-a)
- [B. What advice can achieve](#part-b)
- [C. Minimal plans](#part-c)
- [D. How to build the instrument](#part-d)
- [E. Exactly which compact plans survive](#part-e)
- [F. The first dial and the price table](#part-f)
- [G. One visit per orbit](#part-g)
- [H. Entry, finite teams and countable changes](#part-h)
- [I. A single possible deletion along each orbit](#part-i)
- [J. What one raw bit adds](#part-j)
- [K. What finite inspections can certify](#part-k)
- [L. A finite calculation and a sharp bound](#part-l)

These arguments use positive time. We sometimes use an iterate of order zero as an intermediate step. Names in monospaced type lead to the formal statements. [Part K3](#k3) proves [Theorem 3a](paper.md#moving). Parts A2, B1, C2 and K1–K2 supply its preliminaries.

<a name="part-a"></a>

## A. What the observations recover

<a name="a1"></a>

**A1. Small sets of dates.** Call a set piecewise syndetic if some $h$ works on arbitrarily long intervals, in the sense that every $[j,j+h]$ starting in the interval meets the set. A set fails this test exactly when it has gaps of each specified length with bounded waits for their beginnings. To see the qualification about arbitrarily late intervals, delete any prescribed finite initial segment from a longer interval.

<a name="proof-4"></a>

[Glasscock and Le, Theorem G and Theorem 6.12](https://arxiv.org/pdf/2602.11426#page=8) imply that changing a set of dates on a set which fails this test preserves membership in $\mathcal C$. We use the same fact after keeping an arbitrary selection of dates. Our verification derives it by deleting the exceptional dates from a set witnessing positive copies, then taking a uniformly recurrent subset retaining zero. See [`remove_sparse`](lean/src/DiaryLimits.lean#L9) and [`insensitive`](lean/src/DiaryLimits.lean#L21). Finite unions of such exceptions are still exceptions by partition regularity of piecewise syndeticity.

<a name="a2"></a>

**A2. The boundary.** The map $T$ is feebly open by [Kolyada, Snoha and Trofimchuk](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/168/2/88704/noninvertible-minimal-maps). Here is a short argument. For nonempty open $W$, the compact image of its complement cannot cover $X$. Otherwise one could construct arbitrarily long finite histories staying outside $W$, contrary to a finite subcover of $X$ by the inverse images of $W$. Minimality gives surjectivity, so the complement of that compact image is a nonempty open subset of $T[W]$. In particular inverse images of dense open sets are dense.

Take $F$ closed with empty interior. For each $h$, the first $h+1$ inverse images of $X\setminus F$, starting at time zero, have dense open intersection. Visits to this intersection have bounded gaps. Thus visits to $F$ are never piecewise syndetic. Compare the rotation case in [Bienvenu, Griesmer, Le and Lê, Lemma 4.3](https://home.olemiss.edu/~leth/papers/Intersective%20sets%20for%20sparse%20sets.pdf#page=19).

<a name="proof-7"></a>

For open $U,V$, if $U\subseteq\overline V$, visits to $U$ outside $V$ lie on the frontier of $V$. Otherwise they include all visits to a nonempty open patch. This proves the stronger one-sided dichotomy in [`scarce_iff`](lean/src/ScarceBoundary.lean#L56) and [`thick_difference`](lean/src/ScarceBoundary.lean#L44), and the forward implication of [`selected_iff`](lean/src/SelectedTests.lean#L62). For the converse choose a start $x$ in the patch and keep just visits to a basic neighbourhood of $x$ inside it. The smaller question passes for $U$ and is empty for $V$. One dense sample suffices. In fact $x\in\overline U$ exactly when the test for $U$ passes after restricting to returns to each basic neighbourhood of $x$. Use the single mark $x$ in the closure of the intersection and §4 of the paper. See [`observes_closure`](lean/src/SelectedTests.lean#L38).

<a name="a3"></a>

**A3. Exchanging starts.** Suppose $\{y\}$ carries $x$ and $K$ carries $x$. For a neighbourhood $V$ of $K$, choose open $W$ containing $K$ with $\overline W\subseteq V$. Let $b$ bound the waiting time for a simultaneous return of $x,K$ into $W$. Take a neighbourhood of $y$ small enough that for each $0\le i\le b$ its $i$th image either lies in $V$ or misses $\overline W$. First wait for $x,y$ together in that neighbourhood, then wait at most $b$ more steps for $x,K$ in $W$. The same date puts $y$ in $V$. So $K$ carries $y$. Apply this first to $K=\{x\}$ to reverse the roles. This proves [`identical_plans`](lean/src/ExchangeStart.lean#L55).

<a name="proof-9"></a>

For an open question $U$ and a given length, first let $y$ move to a position whose next run of that length avoids the frontier of $U$. Such a run exists by A2. On a neighbourhood of $y$ the answers throughout this later run are fixed. Joint visits of $x,y$ to the neighbourhood have bounded gaps. Their answers therefore disagree only on a set which is not piecewise syndetic. A1 proves equality for every choice of dates. Conversely, keeping just the dates of $y$'s visits to each of its own neighbourhoods forces the single-mark condition as in the paper. See [`rare_mismatch`](lean/src/Agreement.lean#L64) and [`same_questions`](lean/src/CompareStarts.lean#L25).

<a name="a4"></a>

**A4. How many observers?** If a patch fails the dates test for all observers, it fails every restricted test by upward closure. If every nonempty open patch passes for some observer, A2's separating patch gives a witness. Passing on all patches in this sense is equivalent to containing a compact plan somewhere in each. In the difficult direction shrink the patch first, with closure still inside it, then use [`closure_required`](lean/src/ApproachingMarks.lean#L52). This argument allows a different observer and a different plan at each scale. It gives no right to take a limit of the plans and assert that a single mark works.

<a name="proof-11"></a>

For the instrument of the paper, let $C_k$ be the phase-zero sets of period $d_k=5p_k$ constructed below and put $Z=\bigcap_k C_k$. Every orbit meets $Z$ at most once. For each $n,k$, the clopen set $\sigma^{-n}C_k$ must pass for some observer. A passing diary contains a multiple of $d_k$ by the positive-copy criterion. Membership of this clopen set is unchanged after that many steps. Thus the observer already belongs to it. If the observers form a compact set, taking the nested intersection forces some observer to hit $Z$ at time $n$. Different $n$ require different observers. See [`all_phases`](lean/src/ManyObservers.lean#L16), [`all_delays`](lean/src/ManyObservers.lean#L32) and [`infinitely_many`](lean/src/ManyObservers.lean#L42).

<a name="a5"></a>

**A5. An infinite machine needing one observer.** Start with the two one-letter blocks and distinguish $P_0=0$. At stage $k$ concatenate all current blocks into a word $R_k$. For each current block $w$, include both $wR_k$ and $w\,b\,R_k$ in the next collection, with a single intervening bit $b$. Its value can be fixed separately for each $w$. Distinguish $P_{k+1}=P_kR_k$. Let $x$ be the limit of these increasing prefixes.

Each level $k+1$ block contains $P_k$. At all later levels the blocks are concatenations of level $k+1$ blocks with at most one intervening bit. Their lengths at that fixed level are bounded. Thus $x$ is uniformly recurrent and its one-sided orbit closure is minimal.

Fix a desired shift $d$ and precision $l$. Start with $P_{d+l}$ and choose the longer continuation $d$ times. At the resulting level $n$ our word begins with $P_{d+l}$ and has length $|P_n|+d$. Now choose the shorter continuation forever. Every prefix of the resulting infinite word occurs in $x$, since every finite stage occurs in the next distinguished word. Delete its first $d$ bits. The result agrees with $\sigma^d x$ for $l$ bits and agrees with $x$ from time $|P_n|$ onwards. Hence the points eventually equal to $x$ are dense. Each is a successful single mark for $x$ by minimality. The shift cannot be finite, since then it would be a permutation, forcing this dense set to consist of $x$ alone, although both letters occur.

<a name="proof-15"></a>

See [`common_uniform`](lean/src/CommonTape.lean#L9), [`same_splice`](lean/src/CommonTape.lean#L42), [`join_at`](lean/src/JoinedTails.lean#L35), [`dense_tails`](lean/src/JoinedTails.lean#L55) and [`single_observer`](lean/src/OneObserver.lean#L55). Dense stable sets also arise from quite different hypotheses in [Huang, Li and Ye, Lemma 3.1](https://arxiv.org/pdf/1211.6836#page=7), which concerns supports of conditional measures over the Pinsker factor. No assertion of priority for dense stable sets is intended.

<a name="part-b"></a>

## B. What advice can achieve

<a name="b1"></a>

**B1. The upper bounds on complexity.** A list in a compact metric space names the closure of its range. The map to nonempty compact sets is Borel. Hitting an open set is a countable disjunction over list entries. Containment in an open set means that all entries lie in some closed inner approximation, obtained by requiring distance at least $1/j$ from its complement. Treat the whole space separately. This margin matters at the boundary.

Use finite unions of basic open sets for neighbourhoods of compact sets. For each such union containing $K$, carrying asks for a bound, then for each starting day a date within that bound sending $K$ and the start into the union. All the tests are Borel, also for a jointly continuous family of machines. For entry require in addition some iterate sending $K$ into the union and the open target. Finite tuples with repetition give the finite tests. Projection gives analyticity. With the switch in §6 one must test $f[K\cap P_0]\subseteq D$. Failure is witnessed by a point of the compact intersection at distance at least $1/j$ from $D$. For each $j$ projecting out this point in the compact space gives a closed condition on compact sets with their Hausdorff topology. Thus the test on names is Borel too.

For dates, one can project a set of positive dates contained in the diary which, on adjoining zero, contains copies of every finite part of itself with bounded waits. Precisely, for $A$ so enlarged, $\{t>0\mid t+E\subseteq A\}$ is syndetic for every finite $E\subseteq A$. We call this the positive-copy criterion. The condition is Borel on indicator sequences. Even if membership on each positive date is only analytic, countable intersections and projection still give an analytic test.

Here is why the criterion works. For necessity, return the witnessing point to the intersection of the inverse images of its home neighbourhood at the finitely many specified dates. For sufficiency we turn the ones of $A$ into a uniformly recurrent binary word, retaining the initial one and adding no ones. We give the details because a copy of the ones need not copy the zeros.

Copies of any initial segment’s ones can be required to start at multiples of a given $d>0$. For every residue that occurs as the start of such a copy, including zero, fix one representative. Copy a prefix of $A$ long enough to include the chosen copies in full. Translation by each resulting delay $t$ sends the finite set of residues into itself, so it permutes it. One translated representative has residue zero. Adding the chosen representative to $t$ keeps waits bounded.

Start with the indicator of $A$. Choose a first block length of one. At each length $m$, divide the word into consecutive blocks of length $m$ from zero. Wherever the original set $A$ permits a copy of all its initial ones through position $m-1$, replace the block by the current first block. Other blocks stay as they are. Choose the next length to be a sufficiently large multiple of $m$ so that every aligned block of this new length contains a full replacement, using the preceding bounded waits. Subsequent replacements preserve that property, since they always copy complete blocks of the new length. Each initial block stabilises. In the limit each prefix recurs with bounded waits and the first bit is still one. The orbit closure of this word is minimal, and the initial-one cylinder witnesses the required return set. See [Prescribed.lean](lean/src/Prescribed.lean) and [Theorem 3.6 of Glasscock and Le](https://arxiv.org/pdf/2408.12785v3#page=19).

<a name="proof-20"></a>

See [`all_recorded`](lean/src/ChangingMaps.lean#L28), [`kept_borel`](lean/src/CompactNames.lean#L16), [`open_marks`](lean/src/AnalyticMarks.lean#L29), [`closed_marks`](lean/src/AnalyticMarks.lean#L10), [`analytic_dates`](lean/src/AnalyticDates.lean#L10), [`parts_borel`](lean/src/PartialAnalytic.lean#L11), [`entry_analytic`](lean/src/EntryAnalytic.lean#L24) and [`compact_analytic`](lean/src/CompactAnalytic.lean#L30). The code uses $n+1$ slots when indexing the finite prices by $n$ from zero.

<a name="b2"></a>

**B2. A single relation.** Write $P=G^{\mathbb N^{<\mathbb N}}$. A script has one row per finite string of integers. The first bit at each node says whether to test an open set, specified by the remaining bits against a countable basis of $P$, or to answer yes exactly when every child answers no. For a script $c$ and input $x$, let $D$ take a proposed set of yes-nodes to the set obtained by applying those instructions once.

We allow arbitrary scripts, including infinite descent. A score consists of two sets $A,B$ with $A=D(B)$ and $B=D(A)$. Since $D$ reverses inclusion, $D^2$ has a fixed point by the complete lattice fixed point theorem. Take that point and its image under $D$. Checking a score is Borel. Every Borel question about $x$ has a script with the correct first root answer in **every** score. This holds for open sets and is preserved by complement of countable union, using the second scores of the children. The two scores can always be exchanged. This proves the assertion by generation of the Borel sets.

Given $p\in P$, use its subtrees at children $n$ as the scripts for the successive digits of a colour. In every script use the **whole** $p$ as input. Permit exactly the colours obtained from some simultaneous scores. This is a total analytic relation by the preceding paragraph. The root row is unused as code. For any Borel map $b:P\to G$ fix scripts for its digits, install them at the children and put an arbitrary $t\in G$ in the root row. This gives a continuous injection $t\mapsto r(t)$ with just one permitted colour at $r(t)$, namely $b(r(t))$. There is no assumption that the prescribed colour is continuous in $t$.

<a name="b3"></a>

**B3. The advisers.** Use Theorem 1 on constant lists for this relation, once and for all. At a singleton section the one permitted colour is compulsory in every successful plan. Enumerate the pairs of advisers and dense sample colours. Let $b(p)$ be the first omitted sample colour in that enumeration, or the prescribed $h(p)$ if there is no omission. Its digits are Borel under the weak hypothesis in §3. On the copy from B2 the first alternative contradicts correctness. Hence every adviser includes the dense sample and, by closedness, all colours. The argument for prediction in §3 just supplies a particular $h$. See [`always_scored`](lean/src/TwoScores.lean#L42), [`all_scripts`](lean/src/ScoringBorel.lean#L40), [`forest_analytic`](lean/src/Forest.lean#L24), [`forest_total`](lean/src/Forest.lean#L49), [`distinctive_family`](lean/src/DifferentStarts.lean#L47), [`force_copy`](lean/src/FreeRoot.lean#L23), [`report_copy`](lean/src/FreeRoot.lean#L41) and [`lose_every_bet`](lean/src/Forecasts.lean#L34).

<a name="b4"></a>

**B4. How exceptional can the difficulty be?** The coding and the obstruction to Borel choice have classical precedents. Compare [Marker, §§5 and 7, especially Proposition 5.26 and Lemma 7.4](https://homepages.math.uic.edu/~marker/math512/dst.pdf#page=48). Here the same relation drives a specific minimal binary machine, with a free row, arbitrary compulsory colour and simultaneous closed reports.

There is also a useful qualification from the [Jankov–von Neumann theorem, Miller, Theorem 2.2.19](https://glimmeffros.github.io/seminars/descriptive.pdf#page=61). The relation between inputs and actual single working marks is Borel with full domain. It has a selector measurable for the sigma algebra generated by analytic sets. It has the Baire property in the measurable-map sense and is measurable for every completed Borel probability law.

Fix any countably many input laws. Take a positive weighted mixture. For each basic open set of marks replace its inverse image under the selector by a Borel set modulo a null set, and separately by an open set modulo a meagre set. Removing Borel covers of the exceptional sets gives a conull Borel set and a comeagre Borel set. The selector is Borel on their union. Report its single colour there and the full chart elsewhere. This is an everywhere-correct Borel adviser. The full-chart cases can therefore all be confined to a single meagre set null for every specified law. By B3 this very set still contains a copy of Cantor space projecting onto the whole root row. This last paragraph uses the classical selection theorem externally. The Lean proof of B3 requires no selection theorem.

<a name="part-c"></a>

## C. Minimal plans

<a name="c1"></a>

**C1. Two ways to reduce a plan.** In a descending chain of compact plans the intersection carries. For every open neighbourhood of the intersection some member already lies inside it by compactness, so use this member's bound. The intersection is nonempty by compactness as well. Apply the minimal form of Zorn's lemma. This proves [`pare`](lean/src/Irredundant.lean#L37).

In the carrying test one may insist that the return times be multiples of any fixed $d>0$. For the neighbourhood in question, adjoin zero to the positive joint dates. Every finite part has syndetic copies by pulling back the neighbourhood at those positive dates and intersecting. Take one representative of each residue class present. Any shift copying these representatives permutes the classes present modulo $d$, since translation is injective. Some representative therefore lands at a multiple of $d$, with bounded additional delay.

<a name="proof-31"></a>

Consequently if a closed set contains $x$ and is invariant forwards under $T^d$, intersecting a plan with it preserves carrying. Add the open complement of this closed set to a proposed neighbourhood, then insist on multiples of $d$. Thus each irredundant plan lies in every closure of the orbit of $x$ under a positive power, with time zero included. See [`Chorus.multiples`](lean/src/AllCarried.lean#L34) and [`prune`](lean/src/Irredundant.lean#L55).

<a name="c2"></a>

**C2. A useful idempotent.** Let $E$ be the compact pointwise closure of the nonnegative powers of $T$. Write composition as multiplication. Right translation is continuous. To see closure under composition first approximate the inner function when the outer one is a power, then approximate the outer one. Two points are proximal iff some member merges them, by compactness.

If $K$ carries, every $p\in E$ admits $q\in E$ such that $e=qp$ sends $\{x\}\cup K$ into $K$ and $e^2=e$. For each open neighbourhood $V$ of $K$ there is a bound $b$ such that some delay at most $b$ after any power lands the start and marks in $V$. With $\overline V$ in place of $V$ the finite union of these conditions is closed in $E$, hence holds at $p$. Intersect over neighbourhoods, using compactness of $Ep$. The maps in $Ep$ giving exact landing form a nonempty compact subsemigroup. Use the idempotent lemma. Briefly, in a minimal compact subsemigroup $S$, $Ss=S$ for $s\in S$, and $\{t\in S\mid ts=s\}$ is then a nonempty compact subsemigroup, hence equals $S$.

<a name="proof-34"></a>

For finite $K$ even exact landing after each $p$ without idempotence suffices. With an open neighbourhood as target, approximate $q$ by a power on those finitely many images. That delay works on a neighbourhood of $p$. Compactness gives finitely many delays. For positive times start one day later if necessary. See [`landing_idem`](lean/src/IdempotentLanding.lean#L14) and [`finite_landing`](lean/src/FiniteLanding.lean#L25).

<a name="c3"></a>

**C3. The pair test.** If $y$ is proximal to $x$, begin with a $p$ merging them. Then $z=ex=ey\in K$ and $ez=z$. Thus **every** plan contains a mark proximal to $y$. In particular if the marks are pairwise distal each such $y$ already in the plan is required.

<a name="proof-36"></a>

If a map in $E$ sends $K$ into a finite $J\subseteq K$, then $J$ carries. After any initial move land the original plan exactly and follow by this map. Use finite landing on $J$. For a finite plan with two proximal marks, take $p$ merging them and $e$ as above. At least one is unfixed by $e$, hence absent from its image. Delete it. For pairwise distal finite $K$, every such $e$ fixes all of $K$ by injectivity and idempotence. Its value at $x$ is a mark proximal to $x$. Any subset retaining all such marks therefore still admits exact landing. This proves [`essential_by_pairs`](lean/src/IdempotentLanding.lean#L34), [`delete_either`](lean/src/DeleteOne.lean#L27), [`distal_subplans`](lean/src/DeleteOne.lean#L38) and [`finite_pair_test`](lean/src/PairCriterion.lean#L41).

<a name="proof-37"></a>

Even an infinite irredundant plan contains an infinite pairwise distal subset. Choose $p$ in a minimal compact left ideal of $E$. For $e=qp$ as above and any $r\in E$ there is $s$ with $sre=e$, by minimality. Thus the range of $e$ is pairwise distal. Its image of $K$ must be infinite by the finite reduction. See [`distal_projection`](lean/src/SmallImages.lean#L62) and [`many_distal`](lean/src/DistalPart.lean#L24).

<a name="c4"></a>

**C4. Exactly one collision.** By E choose the plan for the compact palette $\{0\}\cup\{e_i\mid i\ge0\}$ where $e_i$ is the string with its only one at $i$. Call its limit mark $a$. The clock of D ensures that neither this plan nor the start hits $a$ at positive time. Define an extra bit locally constant off $a$, taking both values arbitrarily near $a$ on the other marks. For instance choose marks with strictly increasing first differences from $a$, colouring the corresponding first-difference cylinders alternately.

Close the graph of the whole extra orbit record on orbits avoiding $a$, and move by the original map and shift. Projection is onto since the avoiding start has dense orbit. Each avoiding point has a unique lift by continuity along its orbit. These lifts are dense by construction. Any orbit closure projects onto the old machine and contains all unique lifts, hence the extension is minimal.

<a name="proof-40"></a>

The full inverse image of the plan carries the lifted start. Indeed a neighbourhood of the inverse image contains the inverse image of a neighbourhood, by projecting the compact complement. A compact subplan must project onto the original plan by irredundancy downstairs. It therefore contains both limit lifts by closedness. They agree after one step. Proximity downstairs lifts, since after taking a common limit of a pair over the same point their extra records can differ on at most one date, and shifting past it merges them. All other distinct pairs of marks project to distal pairs. Pull back the clopen lamp. See [`splitting_bit`](lean/src/SplittingTape.lean#L41), [`lift_minimal`](lean/src/EssentialTwins.lean#L11), [`lift_meet`](lean/src/ProximityLift.lean#L44) and [`countable_twins`](lean/src/CountableTwins.lean#L9). The failure of the other half of the pair test is in K.

<a name="part-d"></a>

## D. How to build the instrument

<a name="d1"></a>

**D1. Labels.** Here $G=(\mathbb Z/2)^{\mathbb N}$. Write $[g]_n$ for the first $n$ bits. Use labels $u=(a,B,s,z)$ with flag $a$, bank $B$ of bits indexed by triples of naturals, binary selector $s$ and anchor $z\in G$. A dark start has label $(0,A,0,0)$. The stock label is $(1,0,0,0)$. A selector is certified at $i$ if $i$ is its first one, there are infinitely many subsequent ones, and $B(i,j,l)=1$ for each pair of subsequent ones $j<l$.

<a name="proof-43"></a>

Index a countable family of colour sets by $i$. Include all nonempty clopens, the sets of the first $n+1$ unit vectors and one reserved index with empty set. Use the enumeration in [`challenge`](lean/src/Hue.lean#L82) so there are no other empty sets. Fix a dense sample of colours also including all unit vectors. At level $k$ read a quadruple $(i,j,l,b)$ from $k$ by repeated Cantor unpairing, with one free final coordinate. Each tuple recurs arbitrarily late and its indices are at most $k$. Write $v$ for sample $b$. Make these instructions.

- A probe adds $v$ if $B(i,j,l)=1$, otherwise zero.

- A request adds $z-v$ if the flag is lit, the first one is $i$ and $v$ belongs to its indexed colour set. For the reserved first one at its scheduled levels use $z-v'$ instead, with $v'$ the finite list reading in E. In all remaining cases add zero.

- The check at rank $r$ is zero for dark labels. For lit ones, check that there is a one in $[r,k)$ and that the finite clique condition below $k$ holds. Write zero for success, one for failure. A certified selector eventually passes simultaneously at all ranks up to each given bound.

<a name="d2"></a>

**D2. Blocks.** A frame has flag, mask bit and colour. A frame is clear if its flag is one and its mask zero. Start with $p_0=1$ and the frame $(a,0,z)$. A level $k+1$ block concatenates level $k$ blocks, numbered from zero through $l_k$. For $t>0$ the rank $\rho(t)$ is the largest $r$ with $p_r\mid t$. To add a mask $f$ to a level $k$ child use $f_k$ at its beginning and $f_{\rho(t)}$ at positive local offsets $t$. A colour translation acts throughout the child.

1. Child zero is the unaltered block for $u$.

2. Children one, two and three are stock. Leave one unchanged, add the check mask to two and the request translation to three.

3. From four onwards list all choices of flag, bank restricted to indices below $k$, selector and anchor prefixes of length $k$, mask of length $k+1$ and colour shift of length $k$. Fill unused bits by zeros. One complete list suffices. The proof allows further complete copies of this list.

4. Child $l_k$ after the list is stock with the probe translation.

Put $p_{k+1}=(l_k+1)p_k$. This recursion uses only ranks already determined. Child zero gives increasing prefixes, defining an infinite frame sequence $w_u$. The first $p_k$ frames at precision $k$ (flag, mask and $k$ colour digits) depend only on the finite label in the list by induction. In particular the sequence depends continuously on $u$.

<a name="proof-53"></a>

Every aligned interval $[p_k t,p_k(t+1))$ of $w_u$ is a level $k$ block with a mask and colour shift. Descend from a containing initial block. For positive offsets through a child ranks are unchanged. At child zero's start the outer mask index replaces the inner start index, which can be absorbed in the child's mask. Thus each aligned level $k+1$ interval contains a listed child which at precision $k$ copies any prescribed $w_v$ for $p_k$ positions, with any desired colour translation. Cancel the inherited mask and adjust the translation. The start has exact rank $k$ and is never child one. See [`alike`](lean/src/LensView.lean#L25), [`grid`](lean/src/LensAligned.lean#L47), [`copy_hue`](lean/src/CopyHue.lean#L11) and [`repeats_hue`](lean/src/CopyHue.lean#L30).

<a name="d3"></a>

**D3. Binary encoding.** For frame $t$ write five bits $cc0b0$ where $c$ is the clear test. The data bit $b$ is zero except at

$$
t=p_{k+1}j+p_k,
$$

where it reads colour digit $k$ of frame $p_{k+1}j$. These slots have exact rank $k$, so never clash. Occurrences of 11 are exactly clear frame starts. After shifting by $5t$ with $p_n\mid t$, the first $n$ screen digits read the first $n$ colour digits of frame $t$. All positive local slots within a length-$p_n$ aligned block come from within it by the same formula. At offset zero an inherited data bit could interfere. The listed copies in D2 avoid this slot, so give genuine copies of arbitrarily long binary prefixes with bounded waits.

<a name="proof-57"></a>

Take $M$ to be the one-sided shift closure of the stock tape. The preceding copies give minimality and membership of every translated labelled tape. Use $x_A$ for the encoded dark label. For $u=(1,B,s,z)$ write $g_u(y)$ for its tape after translating colours by $y-z$ **before** encoding. This is a continuous section over the entire chart. Every nonempty open set of colours is realised in the lamp and hence visited with bounded waits. At a positive frame index $t$ choose the unique level with $p_k\le t<p_{k+1}$. The child is positive, so the dark label can affect only colour, via the final probe child. This proves equality of all panel lamp records. See [`recorded_digit`](lean/src/DelayedDigit.lean#L21), [`tape_minimal`](lean/src/TapeShift.lean#L42), [`own_screen`](lean/src/TapeLight.lean#L50), [`on_board`](lean/src/TapeDiary.lean#L27) and [`all_lit`](lean/src/TapeDiary.lean#L48).

<a name="d4"></a>

**D4. Recovering the clock from the lamp alone.** Write $d_k=5p_k$. Let $C_k$ be the orbit closure under the $d_k$th power of the all-ones-bank dark start. All the $x_A$ and sections lie in $C_k$ by the aligned copies. In any minimal system the orbit closure under the $d$th power of a point is minimal for that power. Indeed the union of the first $d$ translates of a minimal component is the whole space. Thus the translates of this closure are equal or disjoint and form a finite clopen partition. Apply this also after taking the lamp diary factor **including time zero**. The least positive delay preserving that factor's phase-zero component divides $d$.

At level zero the delay is five, since light is possible and occurs only at frame starts on $C_0$. Inductively the new delay is $d_k r$ with $r\mid l_k+1$. In $C_{k+1}$ the lamp answer at child $l_k$ determines the answers at all positive children except two. Indeed it reads the common inherited mask bit at rank $k$. All those other flags and local masks are independent of the parent label. This finite implication persists on taking limits.

If $r$ is a proper divisor, choose a positive multiple $j$ of $r$, different from two, with $j+3\le l_k$. Take $j=r$ unless $r=2$, when four works since $l_k\ge8$. Choose a dark label and a lit one with no outer masks. Their initial lamp readings differ but agree at positive children other than two. In the factor, shift two points in the same zero component by $d_kj$ to give these two records, possible by surjectivity on the phase. Their preimages agree at child $l_k$ by comparison at $l_k-j$, hence at $j$. This contradicts the initial difference.

<a name="proof-61"></a>

Thus the lamp factor has full period $d_k$ in its partition. Eventual agreement of lamp answers forces equal phase at every level. In particular $F\subseteq Z=\bigcap_k C_k$. No orbit meets $Z$ twice since a positive difference cannot be divisible by every $d_k$. At any start in $Z$ irredundant plans lie in $Z$ by C1. See [`phase_delay`](lean/src/ObservedPhase.lean#L56), [`cannot_shift`](lean/src/ChildDelays.lean#L40), [`exact_clock`](lean/src/ExactClock.lean#L33), [`lamp_tail`](lean/src/ExactClock.lean#L53) and [`strip_aligned`](lean/src/ExactClock.lean#L67).

<a name="part-e"></a>

## E. Exactly which compact plans survive

Fix the start $x_A$. For a lit label $u=(1,B,s,z)$ call $h\in G$ a displacement if at every finite precision there are arbitrarily long simultaneous runs on which $w_u$ equals the dark frame sequence with colour translated by $h$. The flag and mask must agree as well. Put $D_u=\{y\mid z-y\text{ is a displacement}\}$. We prove that the irredundant plans in the lamp are exactly $g_u[D_u]$ for certified $u$.

<a name="e1"></a>

**E1. These plans work.** The displacement condition is closed since each precision tests only a prefix of $h$. The neutral child gives zero displacement, so $z\in D_u$. The request child puts all cluster points of $z-\mathrm{request}(u,k)$ as $k\to\infty$ in $D_u$. Hence at each precision all late requested colours agree to that precision with some member. If $B\ne A$, schedule a differing address against each sample colour arbitrarily late. The probe children give every displacement, hence $D_u=G$.

Take any closed palette $D$ containing $z$ and capturing the late requests in this sense, with $D=G$ required if the banks differ. Fix $k$. At a sufficiently late position $t$ of exact rank $k$, the whole interval of length $p_k$ lies in one positive child at the level $l$ where $p_l\le t<p_{l+1}$. All ranks in this interval are at most $k$, so the checks pass. The two labels give identical frames there except possibly for a single common colour shift. It is either zero, the request, or a difference of probes. Thus the dark block is, to precision $k$, the lit block translated by $y-z$ for some $y\in D$.

<a name="proof-66"></a>

By D2 choose syndetically many such $t$ where the lit sequence copies its own initial block at precision $k$, avoiding the data slot at its start. Every translated mark then copies itself and the dark start copies one of them to the first $k$ binary places. This gives more than carrying. For each $k$, dates of **exact** clock rank $k$ suffice syndetically at that precision. The waiting bound can depend on $k$. See [`eventually_twin`](lean/src/LensCouple.lean#L66), [`precise_palette`](lean/src/EveryRank.lean#L31) and [`plan_exact`](lean/src/AllMinimal.lean#L27).

<a name="proof-67"></a>

A displacement gives proximity of the corresponding mark to the start. Inside each sufficiently long witnessing run start the binary comparison at an aligned position avoiding a data slot, for example a listed child. In a single section different displayed colours give distal points, since the same differing digit is recorded periodically at all its slots. Thus C gives irredundancy for $D_u$. See [`proximal_shift`](lean/src/PairOnPanel.lean#L15), [`sections_far`](lean/src/PairOnPanel.lean#L33) and [`compact_pair_test`](lean/src/PairOnPanel.lean#L48).

<a name="e2"></a>

**E2. Forcing certification.** Let $K$ be *any* carrying plan inside the lamp. Let $W$ consist of zero and the positive frame dates $t$ at which $x_A$ and all of $K$ are lit after $5t$ steps. It has syndetic copies of every finite part at shifts divisible by each prescribed modulus, by C1 applied to intersections of pullbacks. In particular there are positive entries of arbitrarily high rank, and the rank of each positive entry recurs syndetically among entries by copying at shifts divisible by the next period.

Allow a representation of a point in $K$ by a label $u$ and a pair $c=(f,b)$, adding mask $f_{\rho(t)}$ at positive frame offsets, zero extra mask initially, and colour shift $b$ everywhere, then encoding. Write $(u,c)\in K^*$ for this relation. It is closed by continuity. We need no assumption that all points have representations.

<a name="proof-70"></a>

The flag of any represented label is lit. Fix an arbitrarily large rank occurring syndetically in $W$. For all sufficiently large levels find entries of that same rank in both the neutral and the check child. At the first, agreement with the lit dark record forces the extra mask at this rank to vanish. At the second it therefore forces a passed check. Thus the selector has ones arbitrarily far out and every finite consistency test passes. This is certification. In particular stock cannot work. Already one such pair of entries rules out every mask on stock. An aligned shift at a high data slot starts with stock under some mask, so cannot place the dark start in a sufficiently small neighbourhood of $K$ requiring light at those two future offsets. See [`occupied`](lean/src/KeepGoing.lean#L25), [`selected_tag`](lean/src/MaskedWords.lean#L41) and [`free_gate`](lean/src/OccupiedSlot.lean#L48).

<a name="e3"></a>

**E3. Removing the unknown masks.** Suppose a family of pairs $(u,h)$ has the displacement runs **simultaneously**. There is one $(v,d)\in K^*$ such that for all these pairs and every $(u,c)\in K^*$,

$$
(v,d+c+(0,h))\in K^* .
$$

<a name="proof-72"></a>

Indeed at precision $n$ choose a sufficiently long common run. By C1 inside it we have a joint return at a multiple of $5p_n$ matching prefixes in $K$ to length $n$. Impose also the fixed neighbourhood in E2 and extra divisibility if needed, so the starting slot is free. D2 writes the shifted dark block as a label with mask and translation $d$. At its beginning light forces flag one and mask zero, allowing the standard representation. At each positive offset below $p_n$ the old rank agrees with the local rank. Thus every represented point has the indicated additional mask and translation, with the initial mask again zero by the joint return. D3 transfers this calculation to binary prefixes. Take a cluster point of the labels and pairs as $n$ grows. Every fixed implication holds all along this sequence to increasing precision, so the one limit works for all of them. See [`transfer_all`](lean/src/DoubleTransfer.lean#L16).

<a name="proof-73"></a>

Apply this first with all labels and zero displacement, using the neutral child. Obtain $(v,d)$ as above. Fix any displacement $h$ of $v$ and use the assertion again with the single pair $(v,h)$, giving $(w,e)$. The first transfer gives $(v,d+e)$. The second now gives $(w,e+(d+e)+(0,h))$. Transfer once more by the first rule. Over binary digits $d+e+d+e=0$, so $(v,(0,h))\in K^*$. The same certified $v$ works for all $h$. Thus $K$ contains $g_v[D_v]$. See [`fixed_section`](lean/src/DoubleTransfer.lean#L49), [`required_inside`](lean/src/ForcedColours.lean#L50) and [`all_minimal`](lean/src/AllMinimal.lean#L47).

<a name="e4"></a>

**E4. Programming the input.** To the given analytic relation add, at each input, one fixed list dense in all of $G$. This cannot change either table of Theorem 1a. Under the given continuous injection $j:P\to\mathbb N^{\mathbb N}$ represent the relation by a closed set of pairs $(j(p),y)$ with $y$ a Baire witness. Pack into $y(n)$ the square of the first $n+1$ digits of the first $n+1$ list entries together with the $n$th witness digit and the $n$th input-code digit. This is possible by taking a closed projection representation of the analytic image and imposing the closed consistency conditions on the squares. Include the input digits so one witness cannot belong to different codes.

At the reserved index put a graph on natural numbers coding finite strings, repeating each string arbitrarily late. Join an earlier choice to a later one when the latter string properly extends the former and its cylinder together with the corresponding input prefix meets the closed set. This depends continuously on the input. All other graphs are empty. Infinite cliques give exactly cofinal sequences along witnesses by closedness. Conversely choose increasing indices for successive prefixes of a witness. Equality of the graphs preserves every such branch. There is always a branch by the dense list, so the bank determines the input. Probing as in D and J distinguishes the actual tapes.

The reserved request at level $k$ reads the last selected node below $k$. For a string of length $n+1$ it takes the last digit's square, uses row $j\bmod(n+1)$ with $j$ the level's scheduled row, and pads with zeros. Use default zeros where data are absent and reduce malformed square codes modulo the number of tables. Along a certified branch the lengths tend to infinity. At any precision late requests therefore use prefixes of actual entries of the named list $H$. Each fixed row is read to arbitrary precision arbitrarily late by the schedule. By E1 and irredundancy this gives exactly

$$
D_u=[H]\cup\{z\}.
$$

Indeed this palette carries by E1, and all its members are forced displacements. To exclude a further member observe that each point of $g_u[D_u]$ is proximal to the start, and hence must have a proximal mate in the smaller carrying section by C3. Distality within the section forces equality.

<a name="proof-77"></a>

Other banks give only the full palette. A common full section is obtained from the all-ones bank with selector certified at an index for the entire colour set, since the requests force a dense sample. In particular the lamp diary passes for all panel starts. With $z=H_0$, any closed enlargement of $[H]$ in this section still carries by E1. This proves both tables, including arbitrary restrictions on colours. See [`exclusive`](lean/src/FaithfulInputs.lean#L15), [`same_branch`](lean/src/BankReadback.lean#L33), [`bank_injective`](lean/src/BankReadback.lean#L22), [`exact_branch`](lean/src/OneExtra.lean#L25), [`universal_minimal`](lean/src/OneExtra.lean#L55) and [`universal_images`](lean/src/UniversalImages.lean#L22).

<a name="part-f"></a>

## F. The first dial and the price table

<a name="f1"></a>

**F1. The compact set supplied by the dates.** Denote the intersection of the power orbit closures in C1 by $P(x)$. Suppose $R(x,U)\in\mathcal C$. Take a set $S$ containing zero, with positive part in the diary, for which the shifts copying each finite subset back into $S$ are syndetic. One can use the returns of the witnessing point to its own neighbourhood, including time zero. Conversely such an $S$ suffices by the positive-copy criterion ([`central_seed`](lean/src/DateBands.lean#L32), [`seed_central`](lean/src/DateBands.lean#L39)).

For $l\ge0,d>0$ use the positive shifts $t$ divisible by $d$ with $t+(S\cap[0,l])\subseteq S$. They are syndetic. Indeed the set of copying shifts including zero itself has the finite-copy property, by copying the finite union of the translated patterns. Apply the residue argument of C1 to that set. Close the set of $T^t x$ for these shifts. Increasing $l$ and taking multiples of $d$ gives a downward directed family of nonempty compact sets. Its intersection $K$ lies in $P(x)\cap\overline U$.

<a name="proof-81"></a>

Each such $t$ sends $K$ into the corresponding closed set, since adding $t$ to a copying shift for $l+t,d$ gives one for $l,d$. Also $T^t x$ belongs to that set. Some member of the family lies in any given neighbourhood of $K$. Thus $K$ carries, with syndetic joint arrivals in the neighbourhood **and** in $\overline U$. This proves the necessary closure condition. If compact entry fails, some neighbourhood forces at least one moved mark onto the frontier on all those dates. See [`closed_arrivals`](lean/src/ClosedArrivals.lean#L24) and [`edge_witness`](lean/src/ClosedArrivals.lean#L41).

For the instrument, all members of $P(x)$ have the phase of $x$ at every clock level, also after any common shift. A frontier contained in $Z$ can therefore be touched by this whole supply of marks on at most one date altogether. We have proved for **every** start and every open $U$ with such frontier

$$
R(x,U)\in\mathcal C\quad\Longleftrightarrow\quad H(x,U).
$$

<a name="proof-84"></a>

Here and below $H$ denotes existence of a carrying plan that enters. The reverse implication is §4. See [`cut_entry`](lean/src/FirstDoor.lean#L31) and [`first_door`](lean/src/FirstDoor.lean#L35).

<a name="f2"></a>

**F2. Reduction with entry.** In an inclusion-minimal plan subject to entry, minimality includes both requirements. Such a reduction exists by C1, since in a decreasing chain a member inside the proposed neighbourhood of the intersection supplies the required iterate for the intersection. If the whole plan can enter arbitrarily near itself with all its images also in a closed set $B$, intersect it with $B$. For a neighbourhood $V$ of the intersection use $V\cup B^c$ in the old test. The resulting iterate sends the whole plan into $V$ and into the open target. Pulling back $V$ as in §4 proves carrying for the intersection, including nonemptiness by taking $V=\varnothing$ if necessary. Hence a minimal entering plan lies in $B$. In particular it lies in the closure of the target.

<a name="proof-86"></a>

For an open target, whole-team visits through it near the plan belong to $\mathcal C$ by §4 and so occur on multiples of any given period. This gives the pruning argument of C1 with entry retained. Thus every minimal entering plan lies in $P(x)$. If two open sets differ only in $Z$, a minimal entering plan for either still enters the other, since only one date can be lost among syndetically many. Reducing in both directions shows equality of the actual minimal entering plans. See [`pare_entry`](lean/src/MinimalEntry.lean#L14), [`entry_forces`](lean/src/MinimalEntry.lean#L34), [`prune_entry`](lean/src/NarrowApproach.lean#L37) and [`same_at_cut`](lean/src/FirstDoor.lean#L41).

<a name="f3"></a>

**F3. The target.** Use $D=\{g\mid g_0=0\}$ and $E=\{g\mid g_1=0\}$. The third palette $M_z$ consists of $D\cap E$ together with the colours in $D\cup E$ whose digit 2 is zero and whose digits $3,5,\ldots$ read $z$. Write $[M_z]_n$ for all colours sharing the first $n$ digits with some member.

Take $r(0)=0$ and $r(n+1)>r(n),5p_{n+1}+4$. Make the layers $L\cap(C_{r(n)}\setminus C_{r(n+1)})$ approach every point of $L\cap Z$ along **every** infinite selection of indices. At stage $n$ hit each of the first $n$ basic opens meeting $L\cap Z$ by a positive iterate of the aligned origin inside that open and $L\cap C_{r(n)}$. Take the next level so large that all these iterates are outside its phase zero.

<a name="proof-89"></a>

Always admit lit colours in $D\cap E$. On successive layers use, in three classes each occurring infinitely often, the rules

$$
D,\quad E,\quad (D\cup E)\cap[M_z]_n .
$$

All layer tests are clopen, jointly with the parameter since only finitely many of its bits matter. The resulting $U_z$ is open. On the cut $Z$ its trace is lit $D\cap E$, its closure trace lit $D\cup E$, and its interior-of-closure trace lit $D\cap E$. The two recurring fixed rules force both bounds by approaching along their respective layers. Elsewhere the layers decide locally. This proves regularity and the common frontier. Different parameters separate on a sufficiently late third layer by taking a mixed colour with the required code on the cut and using a prefix neighbourhood. For the panel, positive iterates miss the frontier, so the diary map is continuous. For starts in $F$, C1 and D4 place all irredundant plans on the cut. Intersecting either target or closure with any further restriction therefore gives the same minimal plans for all settings. See [`wide_clock`](lean/src/WindowLevels.lean#L26), [`dial_open`](lean/src/MovingDial.lean#L76), [`fixed_boundary`](lean/src/FixedBoundary.lean#L25), [`every_restriction`](lean/src/FixedBoundary.lean#L57) and [`regular_separates`](lean/src/DistinctDials.lean#L23).

<a name="f4"></a>

**F4. One rule for everyone.** At an aligned start reduce an entering plan for any open subtarget of $U_z$ as in F2. All marks now lie on the lit cut. A simultaneous visit close enough to this cut occurs on one layer for the entire plan, or on the cut itself, by the common phase. If either of the first two rules can be used arbitrarily close to the plan, F2 forces that rule on the whole plan. Otherwise exclude both by shrinking the neighbourhood. Requiring the images to lie in $C_{r(m)}$ forces the third rule at depth at least $m$. Apply F2 to its closed prefix condition for every $m$. This forces $M_z$. Take an ordinary irredundant subplan, still within the one rule.

<a name="proof-91"></a>

For a panel start the converse holds for $U_z$. Use E1 at exact rank $r(n)$ on arbitrarily late layers of the chosen type. The copies stay in any prescribed neighbourhood, and for the third rule they preserve even the first $n$ screen digits by the bound on $r(n)$. Thus an irredundant plan satisfying one rule enters. This costs no extra marks. Together with F1 this identifies the diary and all finite entry columns. See [`one_rule`](lean/src/OneSideEntry.lean#L11), [`side_subplan`](lean/src/OneSideEntry.lean#L34), [`enters_dial`](lean/src/LayerEntries.lean#L22), [`thin_dial`](lean/src/OneSideEntry.lean#L48) and [`three_prices`](lean/src/PriceByLayer.lean#L39).

<a name="f5"></a>

**F5. Programming.** Use E4 with the following analytic menu. For prices $n$ use the first $n$ entries, repeated cyclically. The source indexes this price by $n-1$.

- Always offer a spare list beginning 11, excluded by all three rules.

- On $I$ offer an infinite list beginning 00, and on $I_n$ its price-$n$ version.

- On $J$ offer a mixed list beginning 10 at entry zero and 01 thereafter, and on $J_n$ its price-$n$ version. In these first three rows the tail of entry $i$ is the unit vector $e_i$, so the first mixed entry fails the digit-2 test.

- On $Q(p,z)$ offer an infinite mixed list with digit 2 zero, odd digits from 3 reading $z$, and even digits from 4 reading $e_i$. On $E_n(p,z)$ offer the corresponding price-$n$ list for $n\ge2$.

<a name="proof-97"></a>

All entries within a list are distinct before cycling. For each offered list choose its anchor among its values. Conversely every successful plan must contain an offered list of colours or the full chart by E. Extra anchors cannot make a forbidden list fit. A one-point mixed list already enters via a fixed side. A longer mixed list needs the matching code to enter. Reading the four rows gives exactly the advertised inclusions and no others. For Theorem 4 alone omit the short coded lists. Fix a setting for Theorem 3. For clopen tables simply use the lit 00 cylinder on the display. See [`clopen_profile`](lean/src/ClopenContrast.lean#L23), [`universal_dial`](lean/src/UniversalDial.lean#L55) and [`full_dial`](lean/src/AllDialCosts.lean#L60).

<a name="f6"></a>

**F6. Upper bounds.** Name a compact set by a dense sequence. Containment of the entire closure in a jointly open condition is Borel. Cover the parameter paired with the compact set by finitely many basic opens whose closures are inside the condition. It suffices that every sequence term paired with that parameter be in the finite union of those closures. For a closed condition test every term directly. Use finite unions of basis opens as neighbourhoods, quantify over integer waiting bounds and times for carrying, and over times for entry. Project out the name, or a tuple for a finite budget. For the diary project out a word in the analytic family $\mathcal C$ all of whose positive ones give visits. These arguments give the required analytic upper bounds. See [`kept_borel`](lean/src/CompactNames.lean#L16), [`all_recorded`](lean/src/ChangingMaps.lean#L28), [`compact_analytic`](lean/src/CompactAnalytic.lean#L30), [`entry_analytic`](lean/src/EntryAnalytic.lean#L24), [`analytic_dates`](lean/src/AnalyticDates.lean#L10) and [`obligatory`](lean/src/ProfileLaw.lean#L10).

<a name="f7"></a>

**F7. Every regular open subtarget on the panel.** Let $x=x_A$ and $U\subseteq L$ with $U=\operatorname{int}\overline U$. Suppose the diary passes. Take the witness $(Y,S,y,W)$ and the positive pair orbit closure $R$ of H4. Then $K=R_y\subseteq\overline U$ carries $x$. We extract an ordinary irredundant plan inside $K$ that enters. The argument uses two features of the binary encoding.

First we select a point of $K$ together with its whole section of required colours. For each $n$ take the set of dates consisting of all nonmultiples of five and those $5t$ on which all labels agree on frames $t,\ldots,t+n-1$. Every finite intersection contains arbitrarily long intervals by the neutral child in D2. The inverse translates of all these sets have the finite intersection property. An ultrafilter containing them generates a left ideal lying in all the original sets’ ultrafilter closures. Take a minimal left ideal in it. In this ideal choose an idempotent $p$ fixing $y$. Thus $a=px\in K$, $pa=a$, and for each open neighbourhood of $K$, on a set of dates in $p$ the whole of $K$ moves into it by upper semicontinuity of the sections. On a set in $p$ it moves into $\overline U$ as well, since $S^t y\in W$ there.

Repeat the neutral step of E3 on these dates, requiring also that $x,a$ move near $a$. Divisibility holds by idempotence, and the free initial slot by E2. This gives one representation $(v,d)$ of $a$ whose transfer acts on both $K^*$ and $\{a\}^*$. Applying it to itself gives $(v,0)$ representing $a$. Now the two transfers of E3 give $J=g_v[D_v]\subseteq K$ with $a=g_v(z)$ for the anchor $z$ of $v$. The same dates that return $a$ to a prescribed prefix, subject to sufficient divisibility and a free initial slot, return **all** the colours to their respective prefixes. Each data bit at a positive slot changes by the same digit of the translation at the two occurrences. Hence $J$ returns uniformly along $p$.

Second, write $b$ for any other colour copy in that section. For **any** set of dates $D$ and $t\ge5$ we have

$$
T^t a\in\overline{\{T^n a\mid n\in D\}}\quad\Longleftrightarrow\quad
T^t b\in\overline{\{T^n b\mid n\in D\}}.
$$

For a given prefix length choose $p_k$ larger than $t$ plus that length. Using the clopen phase at level $k$ as well as the prefix, take an approximating date $n=t+5r$ with $p_k\mid r$. Every frame read at $t$ has index strictly between zero and $p_k$. Its slot status and, for a data slot, its rank are preserved by adding $r$. Equality of the two prefixes therefore survives changing the colour. Exchange the two colours for the converse. The lower bound on $t$ avoids any assertion about an inherited slot at the initial frame.

<a name="proof-103"></a>

Take $D$ to be all dates sending $J$ into $\overline U$. It belongs to $p$. On a set of dates $t\ge5$ in $p$, $T^t a$ is in the **interior** of the closed set on the left, by A2 and K1 applied to its boundary. If $T^t b\notin U$, regularity and minimality approximate it by $T^s b$ with $s\ge5$ outside $\overline U$. Transfer this approximation to $a$. Some such $T^s a$ is in the indicated interior. Transfer back at $s$ with the original $D$, giving $T^s b\in\overline U$, a contradiction. One $t$ thus works for every $b\in J$. Intersect these dates with the uniform returns of $J$ to obtain entry. See [`calm_ideal`](lean/src/NeutralIdeal.lean#L13), [`calm_anchor`](lean/src/CalmAnchor.lean#L10), [`uniform_return`](lean/src/LocalTranslates.lean#L50), [`translate_closure`](lean/src/PositiveColour.lean#L26), [`translated_inside`](lean/src/PositiveColour.lean#L66), [`regular_visits`](lean/src/PanelInterior.lean#L22) and [`panel_regular`](lean/src/PanelInterior.lean#L70).

<a name="part-g"></a>

## G. One visit per orbit

<a name="g1"></a>

**G1. The patch.** By the Cantor space surjection theorem choose a continuous surjection $a:G\to X\times G$. For transfer without the extra labels one can use its first coordinate alone. Split the display by a pairing of naturals into rows. Use the first two for an identity and an argument of $a$, fill the third with ones and the remaining rows with zeros. Read the first component of $a$ on row two, with the same formula even on displays without the prescribed padding. This gives $f$ on all of $M$.

<a name="proof-106"></a>

Fix a bit string $b$. In the identity row prescribe at coordinates $\langle 2n,0\rangle$ the bits $b_n$. In $L\cap Z$ take all points with these prescriptions and the padding. This is the closed patch $P_0$. Every display is available on the lit cut by D, so $f[P_0]=X$. Each orbit hits $P_0$ at most once by D4. The positive orbit of a panel start avoids $Z$ and is dense. Thus $L\setminus P_0$ is dense in $L$, and the complement of the union of the inverse iterates of the patch is a dense $G_\delta$. These inverse iterates are pairwise disjoint and have equal measure for each invariant law. For any further probability law and fixed time only countably many choices of $b$ have inverse image of positive measure, again by disjointness. Take the union of these countable exclusions over laws and times, including point masses as necessary. See [`patch_onto`](lean/src/AllAnswers.lean#L10), [`exception_small`](lean/src/ExceptionalPatch.lean#L18) and [`private_row`](lean/src/ExceptionalPatch.lean#L33).

<a name="proof-107"></a>

By A1 even arbitrarily restricted diary tests agree with those for $L$. For literal records, a survey of starts sees exactly the membership tests for values read in the patch at the observed times. This gives the cardinal bound in §6. To see a difference later than $n$ from a given open patch, choose a point revealing the difference. Lift it back $n+1+m$ steps where $m$ bounds the wait to hit the given open patch. Start at that hit. See [`survey_exact`](lean/src/Survey.lean#L21), [`sampling_needed`](lean/src/Survey.lean#L48), [`answer_lower`](lean/src/AllAnswers.lean#L33), [`answer_day`](lean/src/AllAnswers.lean#L21) and [`accidental_dense`](lean/src/AllAnswers.lean#L41).

<a name="g2"></a>

**G2. Transfer of all placement questions.** At input $p$ use an identity row coding the graph of a sequence with even entries 0 or 1 giving the prescribed bits by the test for zero, and odd entries $j(p)$ as in E4. Take every dense name of a compact plan carrying $v(p)$ in the source machine. Offer all termwise lifts of this list in row two by the surjection to $X$, with the specified identity and padding. The relation is analytic by the argument of F6 applied to $(p,y)\mapsto T_p y$. There is always a source plan, namely $X$.

<a name="proof-109"></a>

A source plan within arbitrary $D$ supplies such a list. Its lifted closure still reads within the source plan by continuity and compactness. For a finite plan repeat one preimage per distinct value. The section of E supplies a carrying plan of the required price passing even the test on every lit day. Conversely reduce an image plan in $U_D$ to an irredundant plan. It lies on the cut. Its colours contain the closure of an offered list, even in the full-chart case. Every mark giving one of those colours lies in $P_0$. Hence the entire corresponding source plan lies in $D$, and its cardinality is no greater than that of the given plan. This last step uses the closed lift and compact image. Testing only the sequence would be unsound for arbitrary $D$. The same argument works for any intermediate test. See [`lifts`](lean/src/AllReadings.lean#L17), [`back_to_source`](lean/src/AllReadings.lean#L11), [`all_bounds`](lean/src/AllReadings.lean#L40) and [`joint_answers`](lean/src/OneDayTransfer.lean#L12).

<a name="g3"></a>

**G3. Tables without a source.** Now use both components of $a$. For each unrestricted yes on a name $y$ offer the list $(y_i,e_i)$ with pairwise distinct unit-vector labels. For a price-$n$ yes on an $n$-tuple repeated cyclically, offer the first $n$ labelled pairs repeated cyclically. Lift as in G2, repeating identical preimages on the cycles. Even if some values coincide the labels force $n$ distinct colours. The infinite lists force infinite plans. The finite-subset condition and monotonicity therefore give exactly the required prices. All offers are analytic, and the row for the whole space supplies at least one list.

<a name="proof-111"></a>

Necessity of the analytic bound needs a small precaution here. For names of $K$ and compact $D$, the test $f[K\cap P_0]\subseteq D$ is Borel. For each positive rational tolerance require that, within some positive rational distance of the patch, every listed mark read within that tolerance of a listed value of $D$. Compactness gives the uniform distance by contradiction and a convergent subsequence. Conversely pass to the limit as the tolerance decreases. Project as in F6. A finite plan tests at most as many values as it has marks. If it tests none, take any one permitted value. This proves the remaining condition for nonempty $D$. See [`count_marks`](lean/src/CostBound.lean#L17), [`endless_marks`](lean/src/CostBound.lean#L27), [`parts_borel`](lean/src/PartialAnalytic.lean#L11), [`momentary`](lean/src/OneDayTable.lean#L16) and [`exact_survey`](lean/src/ExactSurvey.lean#L13).

<a name="part-h"></a>

## H. Entry, finite teams and countable changes

<a name="h1"></a>

**H1. Resolving a family of open targets.** Close the graph of all forward zero-one records including date zero over $X$, with one track for each open target. The dynamics apply $T$ and shift every track. Take a minimal closed subsystem. Projection is onto by minimality downstairs. A clopen initial bit $W$ representing $U$ satisfies

$$
\pi^{-1}U\subseteq W\subseteq\pi^{-1}\overline U .
$$

Two lifts of the same point are proximal. Indeed for any finite block on finitely many tracks we can shift so that the base point encounters none of the corresponding frontiers, by A2. The lifts then agree throughout the block. In the compact product this gives a common limit on the diagonal.

<a name="proof-114"></a>

In any minimal extension representatives are ordered by inclusion of the closures downstairs. A nonempty clopen difference in the wrong direction would be visited syndetically upstairs while the orbit downstairs visited a frontier, contradicting A2. Conversely distinct closures give different clopens by surjectivity. Thus a simultaneous compact **metrizable** resolution exists exactly for families with only countably many different closures. A compact metric space has only countably many clopens, and one track per distinct closure suffices. For related regular-open constructions in group actions compare [Glasner, Tsankov, Weiss and Zucker, pp. 18–19](https://arxiv.org/pdf/1901.03406#page=18). See [`single_display`](lean/src/SimultaneousCodes.lean#L43), [`same_clopen`](lean/src/SeparatingFamily.lean#L53) and [`metric_display`](lean/src/MetricDisplay.lean#L42).

<a name="h2"></a>

**H2. What projects.** For any such proximal factor proximity is equivalent upstairs and downstairs. A common limit downstairs gives two limits in one fibre upstairs by compactness. Merge them by a further limit. Carrying projects by taking inverse images of neighbourhoods. An irredundant plan with finite image must be finite, since C3 would otherwise give infinitely many pairwise distal points. By the finite pair test it projects injectively to an irredundant plan. An ordinary plan downstairs also lifts over any lift of the start by taking its entire inverse image, as in C4. See [`finite_down`](lean/src/FiniteFactor.lean#L38) and [`finite_models`](lean/src/FiniteFactor.lean#L47).

Let $K$ carry and enter below. For open $V\supseteq K$ let $A(V)$ be the syndetic dates taking $x,K$ together into $V\cap U$. For any lift $x'$ intersect over $V$ the closures of the positions reached from $x'$ at dates in $A(V)$. This nonempty compact intersection is inside $W$ over $K$. It carries $x'$. Indeed for $t\in A(V)$ take $P=(T^t)^{-1}(V\cap U)$, a neighbourhood of $K$. Then $t+A(P)\subseteq A(V)$. Hence $t$ sends the intersection to the closed set for $V$, as in F1. Reduce upstairs. For $K$ finite, H2's first paragraph applies, and if $K$ was irredundant we get its whole image back.

<a name="proof-117"></a>

Conversely a plan in $W$ with finite image gives entry below. Joint visits inside $W$ projecting near the image are syndetic. The dates on which **any** projected mark hits the frontier form a finite union of the exceptional sets of A2. Choose a visit outside the union. The same argument shows that if $\overline U\subseteq\overline V$, a finite carrying plan entering $U$ enters $V$. Thus a finite plan minimal subject to entry is already irredundant for carrying, by lifting, reducing and projecting. Unlimited success upstairs is equivalent to the downstairs diary test by the clopen theorem and A1–A2. See [`above_visits`](lean/src/LandingTrace.lean#L58), [`actual_resolution`](lean/src/ExactEntries.lean#L22), [`thin_entry`](lean/src/EntryRules.lean#L13), [`entry_order`](lean/src/EntryRules.lean#L23), [`resolution_price`](lean/src/BoundaryCost.lean#L33) and [`resolution_answer`](lean/src/BoundaryCost.lean#L39).

<a name="h3"></a>

**H3. A lemma on pairs.** Let $(X,T),(Y,S)$ be minimal. Write $R$ for the closure of the **positive** orbit of $(x,y)$, and $R_b=\{a\mid (a,b)\in R\}$. It is important that $(x,y)$ itself may be missing. Suppose a closed relation $D$ excludes $(x,y)$ but contains every $(x,b)\in R$ fixed by a common minimal idempotent, in the notation of K1. Then $R$ is nowhere dense.

Otherwise a positive iterate $n$ of the pair lies in the interior of $R$. Choose a minimal idempotent $p$ fixing $x$. Its fixed points in $Y$ are dense since they contain the orbit of $py$. Choose such a $b$ near $y$ so that $(x,b)\notin D$ and its $n$th iterate still lies in $R$. All later iterates are in $R$, so taking the $p$ limit gives $(x,b)\in R$, a contradiction. Here $p$ contains the positive multiples of $n$, by idempotence modulo $n$.

<a name="proof-120"></a>

Every section of any closed forward-invariant nowhere dense relation between the two machines is nowhere dense, **at every point**. Suppose $\{a\}\times O\subseteq R$ for a nonempty open $O$. All starting positions reach $O$ within a common bound $m$. By A2 there is a dense open set of $(u,v)$ with $(u,S^i v)\notin R$ for $0\le i\le m$, since $\mathrm{id}\times S$ is feebly open. Choose such a pair with $u=T^n a$. Lift $v=S^n w$ and take $S^i w\in O$ within the bound. Forward invariance is contradicted. Exchange coordinates for the other sections. Thus by Baire a dense set of $b$ has $R_b$ missing any given countable list. For open $O$ the condition $R_b\subseteq O$ is open by projecting a compact complement. See [`thin_pair_trace`](lean/src/SparsePair.lean#L37), [`thin_sections`](lean/src/ThinSections.lean#L38), [`open_above`](lean/src/AvoidListed.lean#L15) and [`avoid_list`](lean/src/AvoidListed.lean#L29).

<a name="h4"></a>

**H4. Countable frontier.** Suppose the diary passes. If $x\in\overline U$, use $\{x\}$. Otherwise use its witness $Y,S,y$ with open neighbourhood $W$. We have $R_b\subseteq\overline U$ for $b\in W$. The set $K=R_y$ is nonempty and carries. For each neighbourhood of $K$, all sections over a neighbourhood of $y$ lie inside it. Returns of $y$ there give the joint visits by forward invariance and the definition of $R$.

<a name="proof-122"></a>

Here $(x,y)\notin R$, so H3 applies with $D=R$. For a given open $V\supseteq K$, shrink $W$ so all sections there also lie in $V$. Choose $b$ in it with $R_b$ avoiding the countable frontier. Now $R_b\subseteq V\cap U$, an open condition on $b$. Some $S^t y$ meets this condition and $T^t K\subseteq R_{S^t y}$. This proves [`listed_boundary`](lean/src/AvoidListed.lean#L71). No regularity beyond openness is needed.

<a name="h5"></a>

**H5. Countable changes to a possibly uncountable frontier.** Let $K$ be minimal subject to entering $U$. By F2, $K\subseteq\overline U$. If $x\in K$, minimality forces $K=\{x\}$. Otherwise take $Y$ to be the orbit closure of the shape $y=K$ in the compact Hausdorff metric space of nonempty compact subsets, with $S(B)=T[B]$.

The shape returns syndetically in Hausdorff distance, simultaneously with $x,K$ entering $U$ near $K$. Indeed for any finite list of open balls meeting $K$, every sufficiently close upper return through $U$ has to meet each ball. Otherwise F2 applied to its closed complement would put $K$ outside the ball. Use a finite cover by small balls and the syndetic joint visits from §4. Thus $Y$ is minimal.

For comparison, the minimal shape system is a quasifactor in the usual terminology for group actions. [E. Glasner, Proposition 3.4](https://www.math.tau.ac.il/~glasner/papers/tqf.pdf#page=7) characterises joining quasifactors there via minimality of the incidence relation. Here the map may be noninvertible. We assume neither minimality of the incidence relation nor recurrence of the pair $(x,K)$.

We claim $K\subseteq R_y$. Put $J=K\cap R_y$. For open $V\supseteq J$ choose open $P\supseteq K$ with $\overline P\cap R_y\subseteq V$. The same inclusion holds for $R_b$ near $y$. Use joint visits into $P\cap U$ with the shape that near $y$. Then $T^t x$ and $T^t J$ are in $R_{S^t y}$ and hence in $V\cap U$. This gives nonemptiness (otherwise take $V=\varnothing$), carrying and entry for $J$. Thus $J=K$.

Use the closed incidence relation $D=\{(a,B)\mid a\in B\}$. For a pair $(x,b)\in R$ fixed by a common minimal idempotent $p$, write it as $q(x,y)$ by compactness of the ultrafilter space. Some $z\in K$ satisfies $(p+q)z=(p+q)x$. Indeed C2 gives a further limit merging the two images, taking $z=ex$ there. If this further limit is $u$, choose $v$ with $v+(u+p)=p$ by minimality of the left ideal of $p$, and apply $v$. The identity case is immediate. Taking the $(p+q)$ limit of $(z,K)$ and its iterates now gives $(x,b)\in D$.

H3 applies since $x\notin K$. Thus $K\subseteq R_y$ is nowhere dense. Also for each $a$ the shapes containing $a$ form a nowhere dense set. Indeed every open patch in $Y$ contains an actual $S^n y$ with $(a,S^n y)\notin R$ by H3 and minimality. Then $a\notin T^n K$ by forward invariance.

<a name="proof-129"></a>

If $U\setminus V$ is countable and $V$ open, take any neighbourhood of $K$ and a shape inside it and inside $U$. These upper conditions are open. By Baire choose such a shape missing $U\setminus V$. It is inside $V$, again an open condition, so an actual iterate works. The singleton case needs just $\overline U\subseteq\overline V$. This inclusion is automatic in an infinite minimal space by Baire, since an isolated point would be periodic and the space finite. Reduce in both directions using F2 for the statement about actual minimal plans. Taking $U=X$ also proves empty interior for ordinary irredundant plans. Surjectivity makes $K=X$ itself lose entry on deletion of even one point. See [`entry_shape`](lean/src/ShapeRecurrence.lean#L30), [`joint_section`](lean/src/TeamReturns.lean#L17), [`hit_mark_at_limit`](lean/src/MinimalContacts.lean#L25), [`copy_sections`](lean/src/MovingMarks.lean#L12), [`same_minimal`](lean/src/NoSmallChange.lean#L57), [`same_compact`](lean/src/NoSmallChange.lean#L63), [`irredundant_hollow`](lean/src/SparePeople.lean#L46) and [`spare_loss`](lean/src/SparePeople.lean#L17).

<a name="part-i"></a>

## I. A single possible deletion along each orbit

<a name="i1"></a>

**I1. A closed set $F_b$ that no orbit meets twice.** Let $a_i(y)$ be the waiting time to $C_i$, counting now. It is continuous since the phases are clopen. Let $\phi_i(y)$ read digit $i$ of the display at the next visit to $C_{i+1}$ including now. On $Z$ this is the ordinary display. At time $t>0$ on a panel start it is zero for $i\ge t$, since restart then reaches the neutral child. At time $t$ on the section of E with anchor $h$, the whole new reading is $g+\delta_t$ for initial colour $g$, with $\delta_t$ independent of $g$. For $t>0$ and $i\ge t$ it reads $g_i-h_i$. Indeed the restart times are independent of $g$ and the digit slots at the restart record the common colour translation. See [`phase_translate`](lean/src/EveryReading.lean#L16), [`board_tail`](lean/src/AfterReset.lean#L35) and [`section_tail`](lean/src/AfterReset.lean#L40).

For a bit string $b$ and integers $t,j\ge0$ put $i=4\langle t,j\rangle+5$. Define $F_b$ by all the equalities

$$
\phi_i(y)=\phi_{i+2}(\sigma^t y)=
\begin{cases}
b_j & t=0,\\
\mathbf 1_{\{a_t(y)=j\}} & t>0 .
\end{cases}
$$

This set is closed. Suppose $y$ and $\sigma^t y$ both belong, with $t>0$. Take $j=a_t(y)$. At least one of the two readings remains unchanged when the base moves from $y$ to $\sigma^t y$. A change of the first would require a visit to $C_{i+1}$ in $[0,t)$, and a change of the second a visit to $C_{i+3}\subseteq C_{i+1}$ in $[t,2t)$. The period $d_{i+1}$ exceeds $2t$. Thus $a_t(\sigma^t y)=j$, requiring two visits to $C_t$ exactly $t<d_t$ apart, impossible.

<a name="proof-135"></a>

Every positive panel iterate at date $t$ avoids $F_b$, by taking the same index with $j$ the actual wait there. At a fixed date in a lit section we may impose membership of $F_b$ by prescribing only the odd coordinates from 5 onwards. The waits are common and each equation prescribes a separate digit by translation. Finally the sets $F_b$ are disjoint as $b$ varies by the tests at $t=0$. Hence all the smallness and avoidance arguments of G1 apply to $N_b=\bigcup_{t\ge0}\sigma^{-t}F_b$. See [`watch_stable`](lean/src/TwinWatch.lean#L30), [`one_appointment`](lean/src/UniqueAppointment.lean#L44), [`board_skips`](lean/src/UniqueAppointment.lean#L64), [`reserve_appointment`](lean/src/ReserveDigits.lean#L26), [`unobserved`](lean/src/AvoidObservers.lean#L30) and [`one_lifetime`](lean/src/OneLifetime.lean#L50).

<a name="i2"></a>

**I2. The second rule.** Put $l(y,k)=2\langle k,\operatorname{index}([y]_k)\rangle+4$ for any enumeration of the length-$k$ words. Different codes $y$ use eventually disjoint addresses. A colour is locked to $y$ when it has ones at all these addresses. The setting $w$ requests $y=0w$. Reserve the all-ones code, never requested.

<a name="proof-137"></a>

In $U_z$ flag just the points in $F_b$ lit with initial display 00 and with $\phi_2=\phi_3=1$. Keep all unflagged points. A flagged point $v$ is retained precisely when

$$
\exists n\ \exists k\ge n\quad v\notin C_n\ \land\ \phi_{l(0w,k)}(v)=0 .
$$

This gives the jointly open $V^b_{z,w}$. The removal is closed since it is a closed condition within the common clopen lit 00 region. The dense orbit missing $F_b$ preserves the closure. The new frontier adds just the removal, independent of $z$. On $Z$ no flagged point can be retained, so placement evidence on $Z$ is independent of both settings for fixed $b$. The inside lists of F5 survive since on their closures digits 2 and 3 cannot both be one. All restricted diary tests and the actual entry condition of each finite carrying plan are unchanged at every start by A and H2. Positive panel records are identical before and after the deletion. See [`comparable`](lean/src/SecondComplete.lean#L76).

<a name="i3"></a>

**I3. Which teams can enter?** Start with F5 using $I$ or some $E_n$ as the diary column. Add the following lists. For each prescribed $Q(p,z)$ offer a list with code $y$ the reserved code. For each $H(p,z,w)$ offer one with code $y=0w$. Its first two entries begin 10 and 01, both with digit 2 zero, odd digits from 3 giving $z$ and even digits from 4 all one. The remaining entries are dense in the closed set of all 00 colours locked to $y$. Obtain them from the fixed dense sample by overwriting the specified digits. These lists depend continuously on their parameters. They add no finite successes and cannot help inside. The only single rule they fit is the third one at $z$. By F1–F5 the resulting diary is exactly as prescribed.

For a matching code take the section of the offered closed palette with anchor among its members. It enters $U_z$ by F4. Every positive image passes the added test, since the anchor and every colour agree on the locked digits. Hence the phase readings there are eventually zero and each positive image leaves some $C_n$. Positive simultaneous approaches exist by §4. This proves the new yes answers. The original unavoidable ones follow from inside success or finite entry.

Conversely take **any** entering plan. By F4 it contains an ordinary irredundant subplan in one rule. Its section contains an offered list with its closure. A base list forces an unavoidable answer. Otherwise the first setting must be $z$, and the code $y$ must match. For suppose it differs. Choose $m\ge2$ past divergence and take a whole-plan entry on a multiple of $d_m$ by F2. On the smaller section the phase readings are $g+\delta$ and the first two digits coincide with the current display. The three beginnings 00, 10, 01 must all avoid 11 after translation. Hence the first two translation digits are zero.

<a name="proof-141"></a>

Within the 00 part choose a colour making the moved point belong to $F_b$ using only the odd digits from 5. Independently make the translated digits 2 and 3 one, and all translated digits at $l(0w,k)$ for $k\ge m$ one. This is possible since those even addresses are free of the old locks. The point is flagged and lies in $C_m$. It fails the added rule. This contradicts entry of the original team, even if the smaller section itself was never assumed to enter. The injection encoding the lists is independent of $b$. See [`branch_face`](lean/src/BranchLists.lean#L31), [`blocked_high`](lean/src/WrongBranch.lean#L56), [`forced_branch`](lean/src/WrongBranch.lean#L84), [`matched_enters`](lean/src/MatchingBranch.lean#L27), [`before_survey`](lean/src/SecondProgramme.lean#L51) and [`exactly_second`](lean/src/SecondComplete.lean#L59).

<a name="five-rows"></a>

**The five rows of §1.** Use [`two_controls`](lean/src/SecondComplete.lean#L84) with five discrete inputs. For the placement columns take $I=\{1\}$, $J=\{1,2,3,4\}$, $J_1=\varnothing$ and $J_n=J$ for $n\ge2$. Set $I_n=E_n=\varnothing$ throughout. Put 1 and 2 in both the diary and the compact entry column at all settings. Include 3 in the diary column iff $z_0=1$ and in compact entry iff also $w_0=1$. Include neither 4 nor 5 in either column. These are clopen parameter conditions satisfying every inclusion. Read the table at $z_0=1,w_0=0$. In fact by changing just these two bits at **start 3** we can obtain all three middle rows while keeping every restricted placement answer and every finite entry answer. At this start the two middle cases with a passing diary can even share the positive diary itself, by fixing $z$. This is a specialisation of the classification.

<a name="i4"></a>

**I4. Exactly one missing.** In a separate experiment take the start with all bank entries false. Every irredundant plan in $L$ is a full section by E, since no selector is certified by that bank. Strengthen $F_b$ by prescribing the remaining digits too. Explicitly for each index $i$ unpair $\lfloor\max(i-5,0)/4\rfloor$ as $(t,j)$. Use the value on the right in I1, reading digit $i$ after delay $t$ if $i\equiv3\pmod4$, and now otherwise. This is a closed subset of $F_b$. Delete it from $L$.

<a name="proof-144"></a>

At each date the readings with these delays are a translation of the initial colour and the required word is constant across the section. Exactly one initial colour therefore meets the deletion condition. If the whole section is lit, exactly one member is lost. Otherwise there is already a failure of light. Every carrying plan in $L$ contains such a section and the new closure is $L$. The diary passes by the unchanged panel records. I1 ensures that different lost dates require different people. See [`loss_watch`](lean/src/OneMissing.lean#L35), [`view_translates`](lean/src/OneMissing.lean#L48), [`one_per_team`](lean/src/OnePerTeam.lean#L32) and [`one_match`](lean/src/OneMatch.lean#L10).

<a name="holes"></a>

**The holes forced by one team.** This is a deduction from H5 and I4, without a separate Lean statement. Fix one irredundant $K\subseteq L$. Let $D$ consist of the unique missing position in $T^t K$ for each $t\ge0$ with $T^t K\subseteq L$. Write $C=\overline D$. Since $L$ is clopen, $C$ lies in the original closed set of deletions. Among closed subsets of those deletions that prevent this team ever entering together, $C$ is the least. Each must include the sole available obstruction at each such date, and $D$ itself blocks them all.

Suppose $a$ is isolated in $C$. Then $a\in D$, and the shapes contained in $L\setminus(C\setminus\{a\})$ form a nonempty open patch in the orbit closure of $K$. It contains the shape on a date witnessing $a$. Every actual iterate in this patch must contain $a$, so by closed incidence every shape in it contains $a$. This contradicts H5 applied to the original lamp, since $K$ is irredundant there and the start is dark. Thus $C$ is compact, nonempty by day zero, and has no isolated points. Baire rules out countability. In particular $L\setminus D$ cannot be open.

<a name="i5"></a>

**I5. Before the survey.** Take the price-two specification of §7, with all diaries passing and all finite entry columns empty. In I3 let compact entry mean that the even digits of $w$, read as a word, name a member of $\mathcal C$. This word test is analytic-complete ([`Blue.central_complete`](lean/src/Complete.lean#L113) in the earlier archive). Fix $z$ and one resulting panel start $x$. Neither depends on the survey, the tag $b$ or the analytic set to be tested. For analytic $D\subseteq P$, reduce the analytic image $j[D]$ continuously to that word test. Use the resulting bits on the even coordinates of $f(p)$, and the graph of $j(p)$ on the odd coordinates. This gives a continuous injection with

$$
H(x,V^b_{z,f(p)})\quad\Longleftrightarrow\quad p\in D
$$

for all $b,p$. See [`master_dial`](lean/src/RoomOnDial.lean#L49), [`fixed_experiment`](lean/src/FixedExperiment.lean#L17) and [`rewire`](lean/src/FixedExperiment.lean#L35).

<a name="proof-148"></a>

Let a seed $s$ have any probability law. Run the survey against the constant reference family $p\mapsto U_z$. Require the countable list of resulting starts $q_i(s)$ to be measurable. A report gives membership for **all** $p$ and all integer times from zero onwards at that start. Require that agreement with every reference report at those starts forces the same output with that seed ([`usesReports`](lean/src/AllSettingsSurvey.lean#L11)). This includes sequential adaptive querying by induction on the queries, padding a stopped run if necessary. The checked hypothesis is the stated implication on reports.

<a name="proof-149"></a>

Apply I1 to the countably many pushforward laws of the $q_i$. Choose $b$ so that almost surely every $q_i(s)$ avoids $N_b$. On this **one** event all the reports agree with the reference simultaneously for every choice of $f$. No intersection of uncountably many probability-one events occurs. By the preceding paragraph every analytic answer set can still be realised. For $P$ nonempty use $D=P$ and $D=\varnothing$. For a measurable binary decision the two success probabilities sum to one because the outputs agree almost surely. Thus one is at most one half. See [`survey_null`](lean/src/ObservedPaths.lean#L23), [`survey_price`](lean/src/SurveyPrice.lean#L32), [`all_settings_survey`](lean/src/AllSettingsSurvey.lean#L15) and [`whole_family`](lean/src/AllSettingsSurvey.lean#L33). The proof assumes access through the specified reports. Disclosing $f$ or the hidden rule separately changes that assumption.

<a name="part-j"></a>

## J. What one raw bit adds

<a name="j1"></a>

**J1. Which entry is consulted?** Write $a_k=l_kp_k$ for the beginning of the final probe child. A difference between dark frame sequences requires a probe in $[a_k,p_{k+1})$ and a different bank bit at its address. Any data slot recording it belongs to the same interval. Indeed its source is a positive multiple of $p_{i+1}$ below $p_{k+1}$, so $i<k$ and adding $p_i$ stays short of the next boundary. A differing display digit $j$ reads such a slot at day $t+5p_j+3$, forcing $j\le k$ and $5\mid t$. Thus differences of the raw bit or any of the display digits on day $t$ require

$$
5(a_k-p_k)\le t<5p_{k+1}.
$$

These windows are disjoint since $a_k\ge2p_k$. The whole report that day is constant or reads one bit of the bank.

<a name="proof-152"></a>

For any address choose arbitrarily late levels addressing it with sample digit zero equal to one. At the frames $a_k+i$ for $i<p_k$ divisible by $p_1$, display digit zero is the stock value plus the desired bit. It is recorded at raw position $5(a_k+i)+8$. This gives arbitrarily long runs of readings at spacing $5p_1$. Hence different banks have piecewise syndetic disagreement. In any minimal binary shift two starts carry each other singly exactly when the times of disagreement fail piecewise syndeticity, since closeness means agreement on a long block. Apply A3. See [`depends`](lean/src/TapeDays.lean#L46), [`full_day`](lean/src/AddressTest.lean#L26), [`probe_runs`](lean/src/RawPositions.lean#L39), [`disagreement`](lean/src/ObservationTest.lean#L25) and [`panel_selected`](lean/src/OnePrivateMark.lean#L45).

<a name="proof-153"></a>

Take the all-yes bank and certify the index for the singleton palette $\{e_0\}$, anchored there. Its mark works alone. If it worked for a different bank the probe displacement argument would force every colour into the singleton. Thus missing any address hides a possible single change reversing this answer. See [`exact_mark`](lean/src/OnePrivateMark.lean#L35) and [`one_mark_test`](lean/src/AddressTest.lean#L96).

<a name="j2"></a>

**J2. The sharp error condition.** Assign successive blocks of report indices to addresses so that each recurs infinitely often. Take endpoints $b_0=0$, $b_{i+1}=(i+1)(b_i+1)$. Choose each next raw reading late enough to satisfy the gap prescription and read the assigned bit. At each block end $b$ vote yes if fewer than half the first $b$ reports differ from the scheduled all-yes report. If the block began at $a$, all but the first $a$ reports in that prefix should agree with the all-yes reference for a yes, or disagree for a no. An error allowance $(1/2-\epsilon)b$ makes the vote correct once $a/b<\epsilon$. For each address use eventual yes along its block ends. This is Borel. No modulus of convergence or known margin is used.

<a name="proof-155"></a>

For the lower bound, alternate the two reports specified in §8. The first two coincide. Thus among the first $n\ge2$ reports each candidate incurs at most $\lceil(n-2)/2\rceil$ errors, and at $n=1$ none. The formal predicate in [`no_margin`](lean/src/NoMargin.lean#L60) asks for the strict inequality eventually. The displayed count explains why this example also works at every nonempty prefix.

<a name="proof-156"></a>

Finally finite edits of any true record are admissible and dense in the space of reports. For either truth value, the union of the open sets on which some continuous guess beyond stage $n$ gives this value is therefore dense. Intersect over $n$ and both values. Any sequence of continuous guesses converging correctly on the promise must oscillate on a dense $G_\delta$ of the ambient space. See [`arbitrarily_sparse`](lean/src/EventualRecovery.lean#L36), [`recover_readings`](lean/src/RecoveredBank.lean#L51) and [`one_bit_oscillates`](lean/src/LimitsOfVotes.lean#L53).

<a name="part-k"></a>

## K. What finite inspections can certify

<a name="k1"></a>

**K1. Conventions.** Throughout this part $\beta$ is the ultrafilter semigroup on the **positive** integers. In $p+q$ take the $q$ limit inside the $p$ limit, so $(p+q)x=p(qx)$. Addition is continuous in its first variable. Minimal left ideals are compact, minimal right ideals need not be. Each intersection of one of each contains an idempotent. For $p$ in a minimal left ideal $L$ we have $\beta+p=L$. Every idempotent of $L$ is a right identity on $L$. Switch left and right for the corresponding statements about a minimal right ideal. A minimal point has a fixing idempotent in each $L$ since $Lx$ is the minimal orbit closure and the fibre over the point is a compact subsemigroup.

A set of dates is syndetic iff some member of each $L$ contains it. Indeed bounded waits give a finite cover by inverse translates. If waits are unbounded the complement contains translates of every finite set, so its closure contains an entire left ideal by compactness. Every member of a $p\in L$ is piecewise syndetic. Otherwise for each $k$ the dates avoiding it for the next $k$ moves are syndetic. Compactness in $L$ gives $q\in L$ avoiding it after every positive shift, contrary to $p\in\beta+q$. In particular these ultrafilters ignore the exceptional dates of A2.

We use three tests on a set $D$ of dates.

- **Strong.** In every minimal left ideal some idempotent contains $D$.

- **Right.** In some minimal right ideal every idempotent contains $D$.

- **Returns.** $D\in\mathcal C$, called dynamically central syndetic in [Glasscock and Le, Theorem 3.6](https://arxiv.org/pdf/2408.12785v3#page=19). This is very strong centrality in [Bergelson, Hindman and Strauss, Theorem 2.9 and Definition 2.10](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=7). We reserve $\mathcal C$ here for this family. Ordinary centrality requires membership in just one minimal idempotent.

<a name="proof-164"></a>

Returns implies Right. Take a minimal idempotent fixing the point witnessing returns. Every idempotent of its right ideal fixes that point. Right implies Strong by intersection. See [`often_ideals`](lean/src/SyndeticDates.lean#L26), [`ideal_large`](lean/src/AvoidFrontiers.lean#L14), [`closure_equiv`](lean/src/ClosureInAnySize.lean#L36), [`algebraic_equiv`](lean/src/AlgebraicReturns.lean#L36), [`returns_hyper`](lean/src/OneRightIdeal.lean#L11) and [`every_left_of_right`](lean/src/OpenStrong.lean#L14). The identifier [`central`](lean/src/Visits.lean#L19) in the files denotes Returns.

<a name="k2"></a>

**K2. The same proximity question three times.** For a set $Y$ of marks, assign each $y\in Y$ a radius $\epsilon_y>0$, with no regularity assumption. Require for **every** such assignment a finite $F\subseteq Y$ such that, with bounded waits, some $y\in F$ has $d(T^t x,T^t y)<\epsilon_y$. Equivalently for every pointwise limit $f$ of powers, including the powers, there is $y\in Y$ with $fx,fy$ proximal. Indeed, if so, open conditions on $f$ saying that a specified further delay and a specified $y$ work cover the compact enveloping semigroup. Take a finite subcover. If a limit fails, use half the positive lower bound for each pair under all further delays. The putative finite list and bounded delays give a finite union of closed conditions with weak inequalities covering all powers, hence this limit too.

<a name="proof-166"></a>

Equivalently, for every $L$ there is $y\in Y$ with $px=py$ **throughout** $L$. Apply the limit test to one $p\in L$, merge the two images by a further limit and use left multiplication. Conversely choose a minimal left ideal inside the left ideal of continuations of $f$. See [`assigned_test`](lean/src/SharedTolerance.lean#L32), [`escorts_left`](lean/src/EveryView.lean#L26) and [`escorts_by_left`](lean/src/EveryView.lean#L35).

Take a minimal machine and open $U$. For $p\in L$ and arbitrary $q$,

$$
R(x,U)\in p+q\quad\Longleftrightarrow\quad R(qx,U)\in p .
$$

At an outer time $t$, the inner limit of the positions is $T^t(qx)$. Its side of the boundary determines the inner answer except on dates ignored by $p$. Hence $px=py$ implies that $p$ answers the open question alike for $x,y$, by writing $p=r+p$ with $r\in L$. Visits to the closure also agree with visits to the open set in $p$.

For **Strong**, ask the proximity question on $Y=\overline U$. An accepting idempotent $e\in L$ supplies $y=ex$. Conversely for the chosen $y$ the singleton in the closure gives Returns for its own visits by §4, hence an accepting idempotent of $L$ which must also accept $x$.

For **Right**, ask it on some $Y\subseteq\overline U$ for which each finite list returns with bounded waits near its **own respective** positions and inside $U$ simultaneously. There is no closedness requirement. From an accepting right ideal $R$ use $Y_R=\{ex\mid e\in E(R)\}$. Each idempotent $p\in R\cap L$ fixes these marks and sees them inside by $p+e=e$. The mark $px$ gives the proximity witness on $L$. Conversely compactness gives $s\in L$ fixing all of $Y$ and accepting their inside visits. Choose an idempotent $p\in L$ with $p+s=s$ by taking the compact stabiliser in $L$. The displayed formula shows that $p$ too fixes and accepts these marks. The same applies to every idempotent $q$ of $p+\beta$, since $q+p=p$. Use the proximity witness on the left ideal of $q$ to transfer acceptance to $x$. For clopen targets these joint returns are precisely the usual almost periodic set condition.

<a name="k3"></a>

**K3. Returns and the moving group.** Let $K$ be closed. Suppose first that, for each neighbourhood of $K$, the dates sending $K$ into it are syndetic. We call these upper returns. With this assumption even the moving proximity test of §4 implies carrying. Choose a smaller neighbourhood with a margin and a bound on waits for an upper return to it. By uniform continuity for those finitely many delays a sufficiently close encounter suffices. Conversely a carrying plan gives the full proximity test of K2. By the idempotent argument in C we may continue any limit $f$ to an idempotent $e$ sending the marks and start into $K$. Use the mark $ex$, since $e(ex)=ex$. The full test implies the moving test by taking constant radii.

To see why a passing diary supplies a team in the closure of the target, let $(Y,S,y,W)$ witness its homecomings. For each open neighbourhood $O$ of $y$ close up the set of $T^n x$ with $n>0$ and $S^n y\in O$. Intersect these closed sets to form $K$. Compactness gives a nonempty set, lying in $\overline U$ by taking $O=W$. For each neighbourhood $V$ of $K$ we may shrink $O$ until the associated closed set lies in $V$. Each positive return $t$ of $y$ to $O$ then puts $T^t x$ in $V$ and sends $K$ there too, using the neighbourhood $S^{-t}O$ of $y$ in the definition of $K$. This proves carrying. If $U$ is closed we have $K\subseteq U$. If $U$ is open, any carrying plan inside it gives a passing diary by §4. See [ReturnFibre.lean](lean/src/ReturnFibre.lean).

<a name="proof-171"></a>

For clopen lamps we can require Hausdorff returns. Pass to an irredundant plan. If arbitrarily good upper returns missed one open patch $W$ meeting $K$, then for any neighbourhood $V$ of $K\setminus W$ we could send all of $K$ into $V\cup W$ while missing $W$. Pull back $V$ by that iterate and use carrying. The proper compact subset $K\setminus W$ would carry. A finite cover by small balls now gives both directions of Hausdorff approximation. See [`required_hit`](lean/src/TwoRequirements.lean#L44), [`returns_both`](lean/src/EveryPartReturns.lean#L39) and [`shape_clopen`](lean/src/ShapeTest.lean#L27).

<a name="proof-172"></a>

For an open lamp use the decreasing chain in §4. The criterion [`Chorus.original`](lean/src/OpenTargets.lean#L86) adds a joint requirement. For each $i$, syndetically many $t>0$ satisfy both $T^t x\in V_i$ and $T^tV_{i+t}\subseteq V_i$. To obtain such a chain take a neighbourhood return set contained in the diary, adjoin zero to make $A$ and put $V_i=\bigcap_{j\in A,\,j\le i} T^{-j}U$. Each positive copy of the initial part through $i$ gives both requirements.

Conversely, when turning the joint requirement into positive copies, allow the source level to depend on the date. Let $A$ consist of zero and all $j>0$ such that $T^j x\in U$ and $T^j V_{r_j}\subseteq U$ for **some** $r_j$. Given a finite $E\subseteq A$, take $N$ at least as large as the chosen levels for its positive entries. At each joint date $t$ for level $N$ we have $T^t x\in V_N$ and $T^t V_{N+t}\subseteq V_N$. Thus $t\in A$. For every positive $j\in E$, applying $T^j$ gives $T^{t+j}x\in U$ and $T^{t+j}V_{N+t}\subseteq U$. Hence $t+E\subseteq A$, as required in B1. It is the freedom to use level $N+t$ for the combined date that makes this argument work.

<a name="proof-173"></a>

The core $K=\bigcap_i\overline{V_i}$ has upper returns by compactness and continuity. With the joint requirement it carries $x$ by the same argument, since a sufficiently late closed region lies in any prescribed neighbourhood of the core. Conversely the moving test gives carrying, hence the full test. For each $L$ take $p\in L$ containing the inclusion dates at level $i$ and the mark $y\in K$ agreeing with $x$ on $L$. On those dates $T^t y\in\overline{V_i}$. The boundary argument in K2 puts visits of $x$ to $V_i$ in $p$, giving the joint requirement. See [`visits_after`](lean/src/OpenVisits.lean#L13), [`open_coincidence`](lean/src/OpenVisits.lean#L34), [`three_open_tests`](lean/src/ProximityAndChains.lean#L40), [`three_clopen_tests`](lean/src/ProximityAndChains.lean#L48) and [`near_open`](lean/src/MovingCore.lean#L21).

<a name="k4"></a>

**K4. A closed set for finite inspections.** Right for $D$ is equivalent to a closed subsemigroup $S\subseteq\beta$ meeting every minimal left ideal, with $D\in p$ throughout $S$. Forwards take $\overline{E(R)}$. If $q$ belongs to this closure and $p\in R$, then $q+p=p$. Hence $p+q\in E(R)$ for $p\in E(R)$, and closing in the first variable proves the assertion. Compare [Brian and Hindman, Theorem 2.1 and Lemma 2.6](https://wrbrian.wordpress.com/wp-content/uploads/2020/07/doia-fm886-4-2020.pdf#page=3) on the closures arising from minimal right ideals.

Conversely choose a minimal compact left ideal $M$ of $S$ inside $S\cap L_0$ for one minimal left ideal $L_0$ of $\beta$. Take an idempotent $e\in M$. For any minimal left ideal $L$ and $s\in S\cap L$, we have $S+s+e=M$, so choose $v\in S$ with $v+s+e=e$. Then $z=e+v+s\in S\cap L$ has $z+e=e$. For an idempotent $q\in(e+\beta)\cap L$ we have $z+q=z$ and $e+q=q$. Thus $z=z+e+q=e+q=q$. Every idempotent of this minimal right ideal belongs to $S$.

For a clopen lamp use $K=Sx$. Each $p\in S\cap L$ sends $x,K$ into $K$, giving syndetic returns near $K$ for $x$ and each finite part of $K$. Conversely for any such closed $K$ compactness in each $L$ gives a member sending $x,K$ into $K$. All ultrafilters doing this form a closed subsemigroup. This clopen argument needs no minimality of the machine.

<a name="proof-177"></a>

For open $U$ in a minimal machine, require $K\subseteq\overline U$ and finite inspections into $V\cap U$ for each open $V\supseteq K$. Add the closed conditions $R(y,U)\in p$ for all $y\in K\cup\{x\}$. With $K=Sx$ the formula in K2 gives these conditions for $p\in S\cap L$. Conversely the closed set $D'$ of solutions meets every $L$ by compactness. For $p\in D'$ in a minimal left ideal and $q\in D'$ the same formula gives $p+q\in D'$. Take the closure of the members of $D'$ lying in minimal left ideals. It is a subsemigroup by continuity in the first variable. In both cases the preceding construction puts a whole $Y_R$ inside the original $K$. Each such $Y_R$ consists of marks proximal to the start and pairwise distal, by the common fixing idempotent. If $Y_R$ is finite, taking all its members gives a plan, with entry in the open case by K2. See [`right_closed_iff`](lean/src/ClosedRight.lean#L35), [`right_inspections`](lean/src/InspectionEquivalence.lean#L13), [`open_inspections`](lean/src/InspectionEquivalence.lean#L18), [`finite_inside_iff`](lean/src/InspectionsAndPrice.lean#L24) and [`finite_inner_set`](lean/src/FromInside.lean#L47).

<a name="k5"></a>

**K5. A machine forcing a mark which stays away.** Here are the details of Theorem 1c. Use the compact alphabet of labels $(a,c,g)$ with bit $a$ and binary sequences $c,g$, called colour and tail. Append a badge, a binary sequence starting with zero or the unit vector $e_0$. All arithmetic on bits is modulo two. Blank means all zeros. Take the blank dark seed $(0,0,0)$. Form a compact row of blank lit labels

$$
(1,0,g)\quad\text{for all }g,\qquad
b_i=(1,e_i,h_i),\qquad h_i(j)=1\ \Longleftrightarrow\ j=0\ \text{or}\ j>i .
$$

The pins $b_i$ converge to $b_*=(1,0,e_0)$. Include this endpoint with every badge as well. Use the following countable menu of continuous instructions.

- Reset the flag to either value and add arbitrary finitely supported strings to colour and tail.

- Strike $i$. Set the flag to one and add $e_i$ to the colour only if the old flag was zero. At $j=0$ and at $j>i$ add the old tail bit at $\max(i+1,j+1)$ to bit $j$. This merges the seed with pin $i$.

- Repair. Reset to one, translate the colour by a finite string and change each tail bit below some $N$ by adding a bit depending only on the old bits strictly above it below $N$. Allow all these finite tables. The checked menu only needs the tables specified below.

Every instruction erases the old badge. Independently choose $d\ge1$, index the $d$-bit vectors $v$ bijectively by $i(v)\in[d,d+2^d)$, and print $\sum_v c_{i(v)}v$ using the **new** colour, padded with zeros. Replace an answer starting with one by $e_0$. Varying a single added unit vector through this interval therefore attains every allowed $d$-bit prefix from any colour.

<a name="proof-185"></a>

Compose the instructions for a date's nonzero binary digits, highest place first. More precisely enumerate the full menu and put instruction number $j$ at every level $k$ where the first coordinate of Cantor unpairing of $k$ is $j$ (the square enumeration [`Nat.unpair`](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Data/Nat/Pairing.lean#L43)). Each instruction recurs arbitrarily high. Date zero gives the original dressed label. Write $w(s)$ for the sequence from label $s$. Take the one-sided shift closure of the seed sequence. Positions $w(s)$ are identified by their first symbol. The lamp reads the flag.

At equal flags every composition preserves colour differences. Between **any** two tails it preserves the highest differing bit if one exists. Moreover after a nonempty composition the seed either agrees with some pin or shares flag and colour with the images of the zero-colour part of the row. These properties hold on the first instruction and persist. The badge depends on the last instruction and the final colour.

<a name="k6"></a>

**K6. Why returns have bounded waits.** A prefix of length $2^k$ following an aligned time $2^k t$ is the same calculation on the label obtained from the higher digits. Fix the precision $m$ needed in the initial label and the prefix length needed in its sequence. These can be chosen uniformly for any open neighbourhood of the compact row by compactness and continuity. For a finite menu of corrections choose one occurrence of each above the prefix length in the sense $2^k$ exceeds that length. Take $N'$ above all these levels. In every aligned interval of length $2^{N'}$ we may examine the common high-digit composition and then select one correction by setting just its bit in the interval. The desired prefix follows it.

To reach any single label to precision $m$, use translation and $d=m+1$. Set the desired colour prefix and use the higher bits to set the badge. Thus the seed is uniformly recurrent and every $w(s)$ belongs to its minimal orbit closure.

To return the whole row together with the seed, use $d=m+1$ and repair at precision $N=d+2^d$. Translate so that all lit input colours regain their first $N$ bits. Restore the tails of the first $N$ pins to precision $N$. At a bit $j<N$ the required correction is consistent for pins with the same current higher suffix below $N$. Indeed pins $i<l<N$ originally differed last at $l$, and still do. If $j<l$ their higher suffixes differ. At $j=l$ both old and new bits differ, giving identical corrections. Above $l$ both pairs agree. Set unused corrections to zero. Only finitely many repairs are possible at fixed precision.

<a name="proof-190"></a>

Colours zero to this precision get blank badges and fit the arbitrary-tail part of the row. A pin receiving a nonblank badge has index at least $d$ and therefore matches the endpoint to precision $m$, where every badge is allowed. The seed follows the same alternatives. This proves carrying. See [`snap_pins`](lean/src/Snap.lean#L62), [`dress_mend`](lean/src/RowMenu.lean#L69), [`many_orders`](lean/src/WideBlocks.lean#L51), [`see_label`](lean/src/RowReturns.lean#L22), [`see_row`](lean/src/RowReturns.lean#L34) and [`row_minimal`](lean/src/RowMachine.lean#L11).

<a name="k7"></a>

**K7. What no subplan can lose.** Each pin is proximal to the seed by the strikes at arbitrarily high levels. In any carrying subplan of the row a mark must be proximal to that pin by C. Its colour must therefore be $e_i$, so the pin itself is required. Closedness gives the blank endpoint. Every endpoint stays away from the seed since their tails differ last at zero.

<a name="proof-192"></a>

Consider a joint return to within $m\ge2$ bits of the subplan in colour and badge. Pin colours are now $c+e_i$ for a common $c$. No pin $i<m$ can have a badge starting with one. It would have to match an endpoint, forcing $c=e_i$ on those $m$ bits. A different $j<m$ would then have two visible ones, impossible anywhere on the row. Some pin with index below $d+2^d$ has that badge by the printing rule. Consequently $d+2^d>m$. As $m$ increases we force arbitrarily large badge precision, hence every possible finite badge prefix on the subplan. By compactness every badge occurs. Nonblank ones can occur only over $b_*$. The badge $e_0$ is isolated there and those beginning $01$ form a separate clopen Cantor set in the plan. All become identical after one move. Reduce to an irredundant plan $K$ by C. See [`every_pin`](lean/src/NecessaryLimit.lean#L8), [`high_resolution`](lean/src/NecessaryLimit.lean#L47), [`every_badge`](lean/src/DemandedBadges.lean#L62), [`forced_distal`](lean/src/ForcedDistal.lean#L13).

<a name="k8"></a>

**K8. Delete exactly one.** Let $D$ denote the clopen test for a badge starting with one. Put $W=\{a=1\}\setminus D$ and $J=K\setminus D$. At every positive time some pin has a badge starting with one. Indeed **no** compact plan in $W$ can carry the seed. Otherwise reduce to an irredundant one. By C each of its members lies in every power closure for $2^k$ and so is $w(s)$ for its initial symbol $s$, by alignment on the first $2^k$ letters. The pin argument forces a lit mark of every colour $e_i$, regardless of its badge and tail. On every positive date one of these marks is outside $W$, contradicting carrying.

Fix an open $V\supseteq J$ and a lower index $n$. With bounded waits we can put the seed in $V$ while sending $K$ into any prescribed neighbourhood $O$ of $K$. To see this first find one positive delay $l$ sending $K$ into $O\cap(V\cup D)$ close enough to the row for the two-bit argument in K7. The deleted point then enters $V$, since its badge agrees with pin zero's (the printer ignores colour bit zero). Now request joint returns into

$$
O\cap(V\cup D)\cap T^{-l}O\cap(D^c\cup T^{-l}V).
$$

This contains $K$. If the seed misses $V$, add $l$ to the date.

Use $O$ inside $V\cup D$ requiring agreement to $n+2$ bits with the row. All misses are now pins of index at least $n$ by K7 and the pin-zero observation. We can also bound the indices above. From a syndetic set delete multiples of a power of two larger than twice the waiting bound plus two. Bounded gaps remain, since two consecutive hits can be found closer together than that power. The last instruction is now drawn from finitely many levels, indexed by the least significant one. Hence $d+2^d$ is bounded, and beyond that bound all badges again agree with pin zero's.

<a name="proof-198"></a>

Repeat, starting beyond each previous band. This gives infinitely many syndetic sets of dates with disjoint possible groups of absentees. Take one date from each of the first $k+1$ sets in a common bounded window. If distinct dates are requested, take successive bounded windows. Conversely any $k$ positive dates can be defeated in $W$ by choosing a missing pin on each. This proves [`many_chances`](lean/src/ManyChances.lean#L18), [`sharp_inspection`](lean/src/SharpInspections.lean#L32), [`no_other_plan`](lean/src/NoOtherPlan.lean#L55) and [`one_less`](lean/src/InspectTheRow.lean#L20). By K4 the record passes Right. By the clopen criterion it fails Returns. Its complement passes Returns since the seed itself starts outside $W$.

<a name="k9"></a>

**K9. How repetitive is the record?** Let $p(n)$ count its length-$n$ factors. It is uniformly recurrent by minimality and clopenness. Each modulus has a lit multiple, by the idempotent condition, while day zero is dark. Hence it has no period. The elementary word count gives $p(n)>n$. Otherwise some length would have unique right extensions throughout, forcing eventual periodicity, and recurrence would give periodicity.

<a name="proof-200"></a>

If $n\le 2^k$ and $k\le r^2$, only the first $r$ menu indices occur below level $k$. An aligned block of length $2^k$ is determined by its initial flag and first badge bit, and the $r$ linear functionals of the initial colour giving the first printed bit for these menu entries. Indeed at equal flags differences of colours persist and the final instruction uses just one of these functionals. A window needs only its offset and the summaries of two blocks. Thus $p(n)\le 2^{k+4+2r}$. In integers, [`low_growth`](lean/src/NearLinear.lean#L21) proves $p(n)^d\le n^{d+1}$ for every $d\ge1$ and $n\ge 2^{(7d)^2}$. See [`same_summary`](lean/src/BadgeBits.lean#L44), [`count_windows`](lean/src/PinComplexity.lean#L25), [`at_least_linear`](lean/src/SmallRecord.lean#L30) and [`small_record`](lean/src/SmallRecord.lean#L41).

<a name="k10"></a>

**K10. Why separate radii?** This is a warning about a **given list**. Use as start the blank position with flag one, zero colour and zero tail. Mark the analogous positions with tails $e_0+e_{i+1}$ for all $i$ and their limit with tail $e_0$. Each stays apart from the start by its last difference. Nevertheless every finite group, including the starter, returns simultaneously to its own positions with bounded waits. In each minimal left ideal take a fixing idempotent for the starter. Alignment sends a finite tail change to another such change with blank badge, same colour and flag. It must be fixed, because the idempotent merges a point with its image and two different finite changes stay apart.

<a name="proof-202"></a>

For a given neighbourhood of the start choose $i$ so large that tail $e_{i+1}$ lies inside. A high strike $i$ brings the start and mark $i$ together into the neighbourhood by cancelling the difference at zero. The joint recurrence just proved makes this happen with bounded waits. Thus even one fixed mark per common accuracy can suffice, while the assigned radii test fails by choosing each radius below its mark's separation. This compact list cannot have upper returns, by K3. See [`fixes_changes`](lean/src/TailRecurrence.lean#L20), [`one_for_each`](lean/src/OneRadius.lean#L35) and [`Lens.compact_list`](lean/src/FixedList.lean#L24).

<a name="part-l"></a>

## L. A finite calculation and a sharp bound

<a name="l1"></a>

**L1. Rulers.** For a tape $x$ write $P(x)=\bigcap_{m\ge1}\overline{\{\sigma^{mt}x\mid t\ge0\}}$. Every irredundant plan lies in $P(x)$ by the pruning argument of C. Every idempotent image belongs to it by reduction modulo $m$. Call the ruler bound $d$ if, for each length $l$, at some positive spacing $m$ at most $d$ prefixes of length $l$ occur at the positions $mt$. Then $|P(x)|\le d$, since any $d+1$ different tapes can be distinguished at one finite length. Conversely if $P(x)$ is finite, cover it by its length-$l$ cylinders. Some single power closure is inside their union by compactness, using common multiples. See [`widths_iff`](lean/src/GridAnswer.lean#L65).

<a name="proof-205"></a>

Part K supplies a set $Y_R=\{e x\mid e\in E(R)\}$ in each closed set passing the finite inspections. Here $E(R)$ denotes the idempotents in a minimal right ideal $R$. Whenever $Y_R$ is finite it passes the whole test by taking all its members, and is irredundant by C. Thus under a ruler bound the right-ideal test and $\mathcal C$ agree for a clopen lamp, without requiring uniform recurrence. In particular a digit machine with $d$ states gives the bound $d$. Use spacing a power of the base at least $l$. After the tick number is read, the offset uses a fixed length suffix. See [`grid_inspection`](lean/src/FiniteGrid.lean#L44), [`grid_answer`](lean/src/GridAnswer.lean#L20) and [`ordinary_automatic`](lean/src/BoundedReader.lean#L37).

<a name="l2"></a>

**L2. Losing alignment.** Assume the block hypothesis in §9. Now $x$ can be an arbitrary point of the shift space. If $F\subseteq P(x)$ is finite and distinct members never become equal under a common shift, choose adjacent intervals $[0,n)$ and $[n,k)$ *each* distinguishing all members. Take one of the available block lengths $m>k$. Each length-$k$ prefix in question occurs in $x$ at a multiple of $m$. A long enough prefix of $x$ occurs in the original tape. Thus all the samples occur there with the same offset modulo $m$. One of the two testing intervals fits wholly inside a single block for every sample. So $|F|\le d$. This bounds every pairwise distal subset of $P(x)$. By C, an infinite irredundant plan would contain an infinite such subset. In particular $Y_R$ and every irredundant plan are finite.

Suppose now the tape is uniformly recurrent. For a finite irredundant plan $F$ avoiding $x$, take a minimal idempotent $p$ fixing $x$. The set $pF$ stays in $P(x)$ by divisibility. Its size is $|F|$ by distality, and its members are fixed by $p$. Members of $F$ are proximal to $x$, so none is fixed by $p$, since distinct points fixed by a common minimal idempotent are distal. Thus the copies are disjoint.

If $y\in F$ becomes equal to $pz$ after some number of moves, then $pz$ too is proximal to $x$. Shift the witnessing close encounters forward by that fixed number of moves. Hence $pz=x$ and $\{y\}$ already carries $x$. For $|F|>1$ this is impossible. The two intervals therefore apply to the union of both copies and $2|F|\le d$. For a singleton away from $x$ we need only $d\ge2$. With one block type at a length $m$ the original tape is periodic of period dividing $m$ and $P(x)=\{x\}$. A plan containing $x$ reduces to $\{x\}$.

<a name="proof-209"></a>

Apply K with inside visits for an open lamp. Every closed set passing these inspections contains one of the finite sets $Y_R$ which carries and enters. Conversely entry with carrying gives a passing diary, which gives the right-ideal test. Finally every member of a minimal idempotent is piecewise syndetic. So changing dates on a set which fails that test preserves the right-ideal answer, as well as the dates answer by A1. The record in K separates them, proving the disagreement assertion. See [`tile_bound`](lean/src/SingleTile.lean#L11), [`anywhere_bound`](lean/src/Anywhere.lean#L36), [`tile_extract`](lean/src/TileEntry.lean#L31), [`tile_open`](lean/src/TileEntry.lean#L41), [`tile_dates`](lean/src/TileEntry.lean#L54), [`different_observations`](lean/src/DifferentRecords.lean#L36) and [`no_digit_copy`](lean/src/DifferentRecords.lean#L40).

<a name="l3"></a>

**L3. Compute the table.** Use the original start of the automatic tape. Write $a$ for the initial state and $o$ for the output. Group $h$ digits at a time so that the zero digit in base $B=b^h$ acts by an idempotent $E$. Such a positive power exists by eventual periodicity of powers of a transformation on a finite set. Leading zeros fix $a$, so grouping preserves the tape. Let $\delta_i$ be the grouped digit maps and $\delta(n)$ the action of the digit string of $n$. Composition acts on the right argument first.

Compute $D=\{\delta(n)E\mid n>0\}$ by starting with the empty set and iterating

$$
D'\ =\ \{\delta_iE\mid 0<i<B\}\ \cup\ \{\delta_i r\mid 0\le i<B,\ r\in D\}.
$$

At step $k$ this gives precisely the transformations for $0<n<B^k$ by division with remainder. The first unchanged step ends the search. Two $E$-fixed states generate the same tape exactly when their outputs agree now and after every transformation in $D$. Form $S=ED$ and use **all** its idempotents as cells. A cell $f$ is lit if $o(fa)=1$.

- Strong centrality holds exactly when for every cell $g$ there is a lit cell $f$ with $fg=f$.

- The dates test holds exactly when there is a cell $g$ such that every cell $f$ with $gf=f$ is lit.

- For each $g$ take the set of tapes generated from $fa$ for the cells with $gf=f$. Identify equal tapes, remove duplicate sets and discard strict supersets of other sets on the list. What remains is exactly the list of irredundant plans. Filter for light afterwards.

<a name="l4"></a>

**L4. Why the calculation works.** Put $F_n=E\delta(n)E$ for $n>0$. Then $F_{B^k n}=F_n$. For fixed $n$ we have $F_{n+m}=F_nF_m$ whenever $m>0$ is divisible by a sufficiently high power of $B$. Leave at least one zero between the two digit strings. In particular $S$ is a semigroup. Let $\pi(p)$ be the value of $F_n$ selected by the ultrafilter $p$. Write $D_0$ for the closed subsemigroup of ultrafilters containing the multiples of each power of $B$. It contains all idempotents, maps onto $S$ by compactness and scaling, and $\pi(p+q)=\pi(p)\pi(q)$ whenever $q\in D_0$. The same digit gap calculation, at each fixed offset, shows that an idempotent $p$ sends the tape to the one generated from $\pi(p)a$.

Choose a lift $r_g\in D_0$ of each cell. A minimal left ideal in $\beta+r_g$ forces $\pi(p)g=\pi(p)$ throughout. Conversely, if $p$ is an idempotent of a given minimal left ideal $L$ with $\pi(p)=g$ and $fg=f$, then $L\cap D_0\cap\pi^{-1}\{f\}$ contains $r_f+p$ and is a closed subsemigroup, hence contains an idempotent. This proves the first test.

For a minimal right ideal $R$ choose an idempotent $p\in R$ and set $g=\pi(p)$. If $gf=f$, intersect $R$ with a minimal left ideal in $\beta+r_f$ and choose an idempotent there. Its image $j$ satisfies $jg=g$ and $jf=j$, so $j=j(gf)=(jg)f=f$. In the reverse direction, for any cell $g$ the closed subsemigroup of $q\in D_0$ with $g\pi(q)=\pi(q)$ meets every minimal left ideal, by taking $r_g+p$ for an idempotent $p$ of that ideal. By K it contains all idempotents of some minimal right ideal.

<a name="proof-220"></a>

These arguments apply to membership of the resulting tapes in **any** set $H$. By L1 a plan contained in $H$ exists exactly when $H$ contains some $Y_R$. Thus it exists exactly when $H$ contains a whole row of tapes. Taking the inclusion-minimal sets gives the third test. See [`settled_group`](lean/src/GroupDigits.lean#L56), [`search_step`](lean/src/ReaderSearch.lean#L42), [`search_stops`](lean/src/SearchStop.lean#L14), [`search_table`](lean/src/SearchStop.lean#L32), [`search_words`](lean/src/SearchStop.lean#L41), [`column_mul`](lean/src/ColumnProduct.lean#L11), [`read_column`](lean/src/ReadTable.lean#L13), [`read_strong`](lean/src/ReadTable.lean#L41), [`read_returns`](lean/src/ReadTable.lean#L51), [`covers_row`](lean/src/RowWords.lean#L40) and [`table_plans`](lean/src/TablePlans.lean#L41).

<a name="l5"></a>

**L5. Realisation.** Take finite nonempty sets of rows $I$ and columns $J$, a finite abelian group $G$, and entries $P(j,i)\in G$ with distinguished row $u$ identically zero. Start in $(u,0)$ on $I\times G$. Digit zero acts identically. Give one nonzero digit to each transformation

$$
(i,a,j)\colon (r,b)\longmapsto(i,a+b-P(j,r)).
$$

These transformations are closed under composition. From each state one digit restores the start. To copy a prefix of length at most $B^n$, take any high digits, then a restoring digit, then a suffix of length $n$. This copies the prefix somewhere in every aligned block of length $B^{n+1}$, proving uniform recurrence.

The cells are obtained with $a=P(j,i)$. Each acts identically on its own row, takes the start to $(i,P(j,i))$ and satisfies $gf=f$ precisely when $g$ and $f$ have the same row. For the strong test, cells in a common column satisfy $fg=f$. Conversely apply that test to $g$ in row $u$ of column $j$. If $f$ is in row $i$ and $fg=f$, apply the equality to $(i,P(j,i))$. This shows $f(u,0)=(i,P(j,i))$. Thus strong asks for some lit entry in every column, whereas the right test asks for some entirely lit row.

<a name="proof-225"></a>

Any nonempty finite Boolean matrix can be used by adjoining a dark row and taking $G=\mathbb Z/2$. The $2$ by $2$ identity matrix gives six states separating the tests. For the sharp price take two rows $u,v$, columns $j\in G=\mathbb Z/k$, $P(j,v)=j$, and just the start dark. The only possible lit row gives $k$ different tapes. Indeed the digit $(u,-a,0)$ distinguishes $(v,a)$ from every other state in row $v$ by sending just that one to darkness. See [`matrix_uniform`](lean/src/MatrixWords.lean#L16), [`matrix_strong`](lean/src/MatrixWords.lean#L20), [`matrix_rows`](lean/src/MatrixWords.lean#L32), [`six_state_gap`](lean/src/TableGap.lean#L57), [`only_choices`](lean/src/SharpRow.lean#L31) and [`every_half`](lean/src/HalfSharp.lean#L60).

<a name="l6"></a>

**L6. How few states can separate Strong and Returns?** The sharp lower bounds apply already to the ruler width $d$ of L1. Suppose Strong holds and Returns fails. Then Right fails by L1. In the ultrafilter table put the minimal right ideals in rows and the minimal left ideals in columns. Label the intersection by the point $ex$ for its idempotent $e$. Every column has a lit point and every row has a dark point. An idempotent fixes all points of its row and sends every point of its column to its own label, by the two identities of K1.

Start at a lit point $a$ and move along the row to a dark $b$. In the column of $b$ move to a lit $j$, then along its row to a dark $k$. All four points differ from $x$, since any row containing $x$ has only that one label. The idempotent for $b$ fixes $a$ and sends $j$ to $b$, so $a\ne j$. The idempotent for $j$ fixes $k$ and sends $b$ to $j$, so $b\ne k$. Light separates the remaining pairs. These four and $x$ all lie in $P(x)$, so $d\ge5$.

<a name="proof-228"></a>

If $x$ is uniformly recurrent choose a minimal idempotent $p$ fixing $x$ in the column of $b$. Write $q$ for the idempotent labelling $b$. Then $q(pa)=qa=a$, whereas $qx=b$. Thus $pa\ne x$. It lies in $P(x)$ by divisibility and is fixed by $p$. Every label $ex$ is proximal to $x$ since $e$ merges them. The only one that $p$ can fix is $x$, by distality on its image. This gives the sixth point. See [`two_rows`](lean/src/MixedRows.lean#L51), [`sixth_mark`](lean/src/SixNeeded.lean#L17), [`gap_width`](lean/src/SixNeeded.lean#L48) and [`gap_states`](lean/src/SixNeeded.lean#L75).

Both bounds are attained **in base two**. Number the states from zero, with 0 initial. The digit maps and output bits are in state order.

- Five states have maps $(0,3,4,1,2)$ and $(1,2,1,1,2)$ and output $00101$.

- Six states have maps $(0,1,4,5,2,3)$ and $(3,2,0,1,2,3)$ and output $000101$.

Group two digits so that 00 acts identically. L3 gives respectively 4 and 26 transformations, of which 4 and 11 are idempotent. In the five-state example the four idempotents are the actions of the positive numbers $1,2,3,6$ padded to even length. Their images of 0 in row order are $(1,2)$ and $(4,3)$, with columns $(1,4)$ and $(2,3)$. In particular one lit cell in every column need not give one entirely lit row.

<a name="proof-233"></a>

For each table the Lean certificate gives a positive word for every listed map, checks the nonzero single digits and closure under appending any digit, then verifies both tests of L3 cell by cell. In the six-state example, from states $0,\ldots,5$ respectively, read the numbers $15,3,2,11,1,7$ padded to ten bits to return to 0. This gives the prefix copies of L5 with bounded waits. Uniform recurrence in the five-state example is ruled out by the lower bound. See [`check_columns`](lean/src/CheckReader.lean#L23), [`check_sides`](lean/src/CheckReader.lean#L46), [`restore_words`](lean/src/CheckReader.lean#L68), [`Bits5.example_five`](lean/src/Binary5.lean#L52) and [`Bits6.example_six`](lean/src/Binary6.lean#L98).

Two short deductions from the tables are useful. First, any base $b\ge2$ gives the same sharp bounds. Give every digit above 1 the action of digit 1. After grouping in pairs the set of actions for positive words is unchanged, since replacement preserves whether a word is zero. All restoring words for the recurrent example still work as digit strings.

Second, [Bergelson, Hindman and Strauss, Theorem 2.17](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=10) had already separated Strong and Returns. The five-state binary example above is exactly the **complement on positive integers** of their example. After the first 1, states 1 and 2 indicate an even number of trailing zeros, states 3 and 4 an odd number. The output bit is the parity of the distance from the first 1 to the last 1. Reading 0 changes only the trailing parity. Reading 1 toggles the output precisely when the old trailing parity was even, then clears that parity. This proves the description by induction. Reversing the four noninitial outputs gives their set. Its five states are therefore optimal as well. These deductions use the transition tables directly. The checked examples in the two binary modules use the displayed binary maps.

**Comparisons.** For idempotents acting on infinite words see [Barge and Zamboni, §3](https://arxiv.org/pdf/1301.5745#page=6). The matrix multiplication is classical, as in [Kellendonk and Yassawi, §2](https://arxiv.org/pdf/1908.05690#page=6). For the separate first-order approach to decidability on automatic words see [Charlier, Rampersad and Shallit, §2](https://arxiv.org/pdf/1102.3698#page=3). The calculation above returns the actual minimal comparison sets on the shift of the observed tape. No priority claim is made.

[Return to the paper](paper.md) · [Find a statement](proof-index.md) · [Run the checks](lean/)
