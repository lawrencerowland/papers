# How many lamps must we watch?

*Two fitted displays and the information carried by a record*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Research note · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/six-lamps/) · [PDF](paper.pdf) · [Verification](verification.md)

## 1. The question

A world assigns red (1) or blue (0) to each ordinary address. Two installations have equally long lists of $W$ worlds, including a shared marked present with Ada red. Addresses persist. Worlds are labelled, so a setting may recur. An additional permanent gold beacon is outside every budget and wiring diagram. Each installation has universal access within its own list. Everybody exists.

Use the restricted possession clause from [Whose necessity?](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/whose-necessity/paper.md). A current description qualifies if every accessible world contains a matching bearer. Evaluating positivity at the beacon in the present keeps the six assumptions and the same unique Godlike bearer. This interpretation needs the beacon to remain separate.

The linked list $L$ contains both colours in every world. The loose list $U$ includes the all-blue and all-red worlds. Initially the description is just the current colour. Every ordinary occurrence qualifies on $L$, none on $U$. A fitted display reads a fixed ordered list of addresses, starting with its own. All displays have the same finite number of ports, repetitions allowed. The wiring is identical in the two installations. The observer can select addresses. The descriptions themselves contain no names.

A new description includes the current word on the display. In the **menu** version it includes the set of possible words at that address, in **counts** the histogram, and in **fair** each possible binary word of the specified length at each address must occur equally often, with full support. Each personal record is the same at a given address across installations. We require every original verdict to survive when recomputed. The first port makes failure on $U$ automatic. On $L$ every current word must recur in every world on some address with the same personal record. A **bare** variant mentioned below includes only the current word.

An observation gives the joint histogram of a chosen group, with the present distinguished and every other world name removed. All groups of fewer than $n$ old addresses agree between installations. Some $n$ old addresses distinguish them. At most $k$ fitted displays suffice. The question charges for inspected records. It also keeps track of the number of raw sources inside those records.

### The original three worlds

Here, near and far give Ada the colours red, red, blue on both lists. Ben has blue, blue, red on the first and blue, red, blue on the second. A bit saying that red occurs somewhere has the same present value in both. Only its record across all three worlds settles whether the present red recurs. Giving this bit to both ordinary lamps preserves every verdict in these two tables. Marking Ada alone prevents Ben from matching her. Passing the bit to the beacon as well makes the loose table infeasible under the six assumptions in classical logic. No present profile could recur in the all-blue world. These are the separate assertions in `../lean/src/AdaDisplay.lean`.

## 2. Four old records, two new ones

Here $n=4$ and $k=2$. The entries are least $W$ with at most the specified number of ordinary lamps. **For the tables below every fitted display has two ports.**

| Lamp budget | Menu | Counts | Fair |
|---|---:|---:|---:|
| Up to five | impossible | impossible | impossible |
| Six | 21 | 22 | 40 |
| Seven | 14 | 18 | 24 |
| Eight or more | 10 | 12 | 16 |

If no complete setting may repeat within either list, the answer changes.

| Lamp budget | Menu | Counts | Fair |
|---|---:|---:|---:|
| Up to six | impossible | impossible | impossible |
| Seven | 15 | 20 | 32 |
| Eight or more | 10 | 12 | 16 |

**Reduction to a graph.** At least one inspected row has two contacts that sometimes disagree. Otherwise two old colours determine the joint readings, with the cross-installation personal data fixed. Keep the class of all rows having that row's menu or histogram. Both constant words occur at each by the extremes in $U$ and equality of pair counts. No row in the class is a loop. Each linked world must supply every word of this class inside the class. In particular it supplies an all-red edge.

For the undirected graph underlying the arrows from a row to its other contact, any vertex cover therefore sees red everywhere on $L$. On $U$ it can see all blue. Its size is at least four. Each subgraph has at most as many edges as vertices, by outdegree at most one. Repeatedly remove a vertex of degree at most two, then reinsert in reverse order to get a proper three-colouring. The complement of a largest colour class covers the graph. This excludes at most five vertices. On six or seven vertices a bipartite graph would have a cover of size at most three. There is an odd cycle, necessarily directed because its edges use all available outgoing arrows on that cycle.

A directed cycle showing a mixed pair somewhere also shows the reverse, since the number of changes in either direction agrees around the cycle. Every row in the class can therefore show all four pairs. In the histogram version the two mixed counts agree by summing round the cycle. A vertex with an incoming arrow and no outgoing arrow can now be assigned the reverse of one incoming arrow, preserving the full personal record. This is a relaxation for a lower bound. Discard isolated vertices. With one discarded vertex on seven we may allow repetitions on the six that remain. The six-vertex bounds with repetitions exceed even the proposed seven-vertex bounds without them.

We are left with a loopless map from six or seven points to themselves. Up to renaming, exactly one map on six and thirteen on seven need testing. Each component consists of a directed cycle with rooted incoming trees. Sorting branches recursively, taking the least cyclic rotation, then sorting components gives complete invariants. The script enumerates every map and checks the covering condition before using that invariant.

### A hand check on six lamps

The graph consists of two directed triangles. A cover of size four on six requires independence number at most two. The complement has no triangle and at least nine edges, so by the equality case of Mantel's theorem it is the complete bipartite graph with two classes of three. This also follows from the enumeration above.

Let $d_{ij}$ be loose minus linked counts with $i,j$ reds on the two triangles. All polynomials in $i,j$ of total degree at most three sum to zero against $d$, by expanding the counts into colour indicators. To have all four directed pairs, the linked list can use only

$$
C=\{02,20,13,31\},\qquad F=\{12,21\}.
$$

Here $02$ denotes $(0,2)$. For example, neither triangle on its own can display all four readings. With two reds on one triangle we need a blue-blue edge on the other.

Put $A=d_{00}+d_{33}\ge2$, $B=d_{01}+d_{10}+d_{23}+d_{32}\ge0$, and $D=d_{11}+d_{22}\ge0$. Testing $(i+j-3)^2$ gives

$$
-\sum_C d_{ij}=9A+4B+D.
$$

If the right hand side is below 20, both extreme counts are one, $B=0$ and $D\le1$. Testing

$$
-(i+j-3)(2ij-3i-3j+6)/2,\qquad j(i+j-4)(i+j-3)/2
$$

then gives $d_{11}=d_{22}$ and $2d_{02}+d_{11}=-9$. This is impossible in integers. Thus at least twenty linked rows in $C$ remain after common settings are cancelled. Add back the common present to obtain $W\ge21$. Only twelve distinct labelled assignments of colours belong to $C$, so repetitions are essential on six lamps.

A $C$ row has two mixed edges, an $F$ row four. At $W=21$ the number of mixed edges over the entire linked list is either 42 or 44. Neither is divisible by six, as identical histograms require. In the fair case the total is $3W$, so half the linked rows belong to $C$, giving $W\ge40$.

### Exact certificates and witnesses

The program `../lean/lamps/certificates.py` reconstructs the inequalities without the search program. The variables are nonnegative integers on complete settings. There are three tables. One linked table on good rows omits one present. A loose table on arbitrary rows omits that present and one copy of each extreme. A third table of mass one on good rows supplies the common present. Good means that all four words occur among the arrows. We test the red moments on every subset of at most three lamps, including the empty subset. After reserving the extremes the required signed difference (linked minus loose) is two at the empty set and one elsewhere. Inclusion-exclusion recovers every colour pattern.

The other rows of the system put $W$ strictly below the stated bound, require the mixed words, encode the requested histogram conditions and, when appropriate, forbid repetitions. At each internal node an integral linear form must be at most $t$ or at least $t+1$. Each leaf takes an integer linear combination of the constraints with nonnegative multipliers on inequalities written as lower bounds. Every coefficient on the left is nonpositive, while the right side is positive. The verifier checks all signs and sums using Python integers. It checks 84 files for the two budgets, three modes and two repetition conventions. Six lamps without repetition are tested up to the absolute ceiling of 64 possible assignments. These certificates prove lower bounds on the relaxed problems. No optimiser is needed for verification.

The companion `../lean/lamps/frontier.py` builds and checks fifteen actual witnesses. The distinguished present is first. It tests the menus, all small joint histograms, strict separation of the supports on two fitted displays, the old and new verdicts on every row and all requested frequency and repetition conditions. In one distinct-settings example both watched displays can be blue together on both lists. A different pattern separates the supports. The universal lower bounds for eight or more lamps follow below.

## 3. Cancelling complete assignments

For even $n\ge4$ let $B_0=2^{n-1}$. Write $D$ for the signed table loose minus linked after cancelling equal assignments. Its positive and negative masses coincide. A nonzero integer table whose projections below size $n$ vanish has absolute mass at least $2^n$. Indeed take a smallest nonzero projection of size $m\ge n$. On it every one-coordinate sum vanishes, so values alternate with parity, with a nonzero integer multiplier.

**First gap.** If the positive mass is less than $3B_0/2$, a nonzero projection of size $n$ has multiplier of magnitude one. Call its variables the controls and its signs $\epsilon(x)$. For an additional coordinate $j$, put

$$
g_j(x)=\epsilon(x)\sum_{y:\,y_j=1}D(x,y).
$$

On every two-dimensional face in $x$ the alternating sum of $g_j$ vanishes, by projecting onto $j$ and the other $n-2$ controls. Thus $g_j$ is affine in the bits. A non-Boolean integer affine function on the cube is outside $\{0,1\}$ at least a quarter of the time. If two coefficients are nonzero, every face in those directions has a bad corner. With at most one nonzero coefficient the claim is immediate. Each bad corner contributes at least three to the absolute mass of the fibre instead of one, contradicting the assumed bound.

Every $g_j$ is therefore a constant, a control bit or its complement. Put $D_0$ equal to parity on the graph of the $g_j$ and zero elsewhere. All projections of $D_0$ below size $n$ vanish. The difference $H=D-D_0$ has zero total and zero one-coordinate marginals on each fixed control fibre. Each nonzero fibre has absolute mass at least four by the same smallest-projection argument. Adding back $D_0$ costs at most one there and contributes one on each empty fibre. Hence

$$
\|D\|_1\ge 2^n+\tfrac12\|H\|_1.
$$

If $H\ne0$, its own absolute mass is at least $2^n$, a contradiction. Finally both loose extremes remain after cancellation, excluding constant and complementary wires. We have exactly the odd cube on the linked side and the even cube on the loose side, with copies of the controls. Call these uncancelled worlds the core.

This use of the first gap is close to the trade literature. See [Ghorbani et al., Lemma 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p29/pdf/#page=6) and [Krotov's discussion of the spectrum](https://arxiv.org/pdf/1811.00015#page=1). The argument above includes repeated settings. No claim about later gaps is needed.

## 4. The general price of preserving the menu

Assume $2\le k<n$, put $a=\lceil n/k\rceil$, and let

$$
e=0\quad(a=2),\qquad e=\left\lceil\frac{n-2k}{a-2}\right\rceil\quad(a>2).
$$

For even $n\ge4$, the least number of worlds per list, and then the least number of lamps at that price, are

$$
W=B_0+2^a-2,\qquad S=n2^{a-1}+e.
$$

In the bare version the corresponding answers are $B_0+1$ and the same $S$. This is a successive minimisation. Allowing more worlds sometimes saves lamps.

**Worlds.** The marked present contributes a common world. As $a\le n/2$, any candidate at or below the claimed menu threshold lies within the first gap after cancellation. The inspected rows must jointly touch every control, since a proper subset of controls has identical parity projections. Some row reads at least $a$ distinct controls. Select one port for each of $a$ of them. All $2^a$ words occur on these ports in the odd core. In a core world with only one red control we must find an all-red match on those ports with the same personal menu. That substitute has all those ports on the single red control throughout the core. Its mixed readings need at least $2^a-2$ added worlds. This step is formalised in `src/MenuPrice.lean`. In the bare version the shared present alone gives the lower bound.

For $n=4$ the row using two different controls gives each mixed word twice on the core, so its single-control substitute needs at least four extra worlds for identical histograms. This excludes a price below twelve. If all displays are fair, $W$ is a multiple of four. At twelve the same substitute already has four all-red and four all-blue readings in the core, exceeding the permitted three of each. This proves the universal lower bounds in §2.

**Lamp count.** Fix one display that reads $a$ distinct controls on selected ports. In the menu version consider all displays with that personal menu. In the bare version take every display. Let $F$ be the set of whole words exhibited by this class anywhere on the linked side. Every member of $F$ must appear within the class on every linked world. In particular it occurs in the odd core. Complementing an odd core world gives another odd one, so $F$ is complement-closed.

A word is a subset of the $p$ ports at which the reading is red. For every control $i$, the world with only $i$ red must offer all words in $F$. Across all $n$ such worlds any one display contributes exactly $p$ red positions counted with multiplicity. The sum of the sizes of the words in $F$ is $p|F|/2$, so $2S\ge n|F|$. There are at least $2^a$ words by projection. If there are more, complement pairs add at least two, giving even the extra $e\le n$. This settles $a=2$ too.

Suppose then $a>2$ and $|F|=2^a$. Projection onto the chosen $a$ ports is bijective on $F$. For any display in that class every control it reads is represented at those ports. Otherwise flip that omitted control and another unused on those ports to preserve odd parity. This changes the full word while fixing its projection. There are enough unused controls because $n-a\ge2$. Outside this class in the menu version, any display uses at most $a$ controls at the claimed world price. Indeed $a+1<n$ and the mixed-word argument for $a+1$ would require more worlds. On such a display choose any $a$ ports covering its controls. Thus every row can be reduced to $a$ ports while retaining the joint coverage of the selected rows, and all $2^a$ reduced words are supplied in every single-red world by the original class.

For a subset $J$ of these $a$ positions give it weight

$$
w(J)=\min\{a-2,\max(0,|J|-1)\}.
$$

Complementary weights sum to $a-2$. In a row using $s$ controls, supports at the $n$ single-red worlds partition the $a$ positions into $s$ nonempty parts, plus empties. Their weights sum to at most both $a-2$ and $a-s$. Apply the latter bound on the chosen rows, whose $s$ sum to at least $n$, and the former elsewhere. Thus

$$
n2^{a-1}(a-2)\le S(a-2)+2k-n,
$$

as desired. See `src/Weight.lean` for the two counting inequalities. The reduction to their hypotheses is the mathematical argument above.

### Construction

Pair the $n$ controls. For each pair put in one address for every binary word $s$ of length $a$, indexing positions from zero. On the parity core its own lamp copies the control selected by $s_0$. Port $j$ is to copy the control selected by $s_j$. A pair of controls with unlike values supplies every word, since it gives either the list of all $s$ or its complement. Every odd core world has such a pair.

Here is a way of wiring the same ports through the added worlds. For each word $s$ take a permutation $\pi_s$ of the $a$ port indices, initially the identity. For $1\le j<a$ use the swap of $0,j$ at the two words with little-endian integer codes $2^j-2$ and $2^{j+1}-1$. These pairs are disjoint. The two word codes in each pair differ in exactly bits $0,j$. As $s$ varies, $(s_0,\pi_s(0))$ therefore supplies every bit-index pair. Wire port zero to itself and port $j>0$ to any address $t$ in this pair of controls with

$$
(t_0,\pi_t(0))=(s_j,\pi_s(j)).
$$

All wires are permanent.

For each nonconstant $a$-bit word $c$ add the same world to both lists. Set the primary colour at $s$ to $s_0\mathbin{\mathrm{xor}}c_{\pi_s(0)}$. Thus the display gives $s_j\mathbin{\mathrm{xor}}c_{\pi_s(j)}$ at port $j$. For fixed $c$ this permutes the outputs. Swapping two coordinates of $c$ on the paired codes either exchanges their two outputs or leaves both alone. For fixed $s$ the added worlds supply all words except $s$ and its complement, both available on the core with either parity. At least one additional world is available as a shared present. In the bare variant retain just one. An address showing red there may be called Ada.

Inspect one two-control row from each of $\min(k-e,n/2)$ pairs. If $e>0$, split the remaining controls into $e$ groups of at most $a$, padding the last group with other distinct controls when needed. This is possible since $e(a-2)\ge n-2k$ and $e\le k$. Add one address per group copying its first source and reading the others in order. Its menu is full from the core. This uses at most $k$ rows and sees every control, so the fitted histograms differ. Every proper set of controls has identical core counts. Every word occurs in every linked world, and the loose extremes exclude every qualifying ordinary colour. This proves attainability. `../lean/lamps/lamps.py` checks all even $n$ from 4 through 12 and every permitted $k$.

## 5. If we can spend more worlds

Let $h_a(n)$ be the smallest number of vertices of an $a$-uniform hypergraph with transversal number at least $n$ and a system of distinct representatives, one incident vertex for each edge. Repeated edges can be dropped. Assume $2\le k<n$ and $a=\lceil n/k\rceil$. For the menu version the least lamp count with unbounded worlds lies between

$$
h_a(n)\quad\text{and}\quad h_a(n)+a^2 2^a.
$$

For fixed $a$ and sufficiently large $n$ the same holds for counts and fair displays. The lower bound needs no parity assumption. For the upper bound the construction can in fact be used for odd $n$ as well.

**Necessity.** Lamps with identical colour histories in one list have identical histories within the other, by the two-address observations. Selected displays must between them use at least $n$ history classes, since otherwise one representative per class would determine the joint histogram. Choose a row with at least $a$ classes and select $a$ such ports, including its own. All-red on those ports occurs in the loose list and therefore in the linked list since $a<n$. Every row in the same personal class reads distinct sources on these ports. Otherwise it could not share the possible readings of the selected row. For each row in that class use these $a$ addresses as an edge with its own address as representative. Every linked world contains an all-red such edge by persistence of the selected reading. Every set of fewer than $n$ lamps can be all blue in a linked world. It must then miss an edge. This is the content of the extraction argument in `src/Contacts.lean`, after the choice of ports.

**Sufficiency.** Start from a minimising hypergraph. Add a disjoint family of $a2^a$ new edges of size $a$ on fresh vertices. For any unused address give it an arbitrary $a$-element edge containing itself. Orient the rows with the representative first. Transversal number is now at least $n+a2^a$. Any maximal disjoint collection has union a transversal, so contains at least $\lceil n/a\rceil$ edges. Pick that many, at most $k$, and mark $n$ vertices $X$ among their members.

Call a complete assignment good if $X$ contains red and every binary word of length $a$ occurs somewhere among the displays. Any set $S$ of fewer than $n$ addresses admits a whole free face of good assignments. Fix one red vertex of $X$ outside $S$. Greedily reserve a fresh disjoint edge away from $S$, this vertex and the previous edges for every required word. At the last step we have forbidden at most $n+a(2^a-1)$ vertices. The transversal bound guarantees another edge. Remaining bits, including all of $S$, can vary freely.

For each such $S$ take the alternating sum on its free face, positive at the all-red corner of $S$. Its all-red moment on $T$ vanishes unless $S\subseteq T$, and is one on $S$ itself. Thus any prescribed integer moments through order $n-1$ can be realised on good rows by a signed table. Correct them in order of increasing cardinality. Apply this to the moments of one copy of each extreme and call the interpolating table $H$. Choose an integer table $L$ on every good setting with $L$ and $L-H$ strictly positive there. Set

$$
U=L-H+\delta_{\text{blue}}+\delta_{\text{red}}.
$$

Inclusion-exclusion recovers all joint frequencies below order $n$. In particular personal histograms coincide between installations. Every address has full menu since every $a$-bit observation has a good free face. A common present may be chosen. The selected rows see an all-blue assignment of $X$ only in $U$. The linked displays supply every word at every world. This proves the menu assertion. The interpolation, reconstruction and existence of the two integer lists under the stated hypotheses are checked in `src/Faces.lean` and `src/Contacts.lean`.

**Uniform frequencies for sufficiently large $n$ at fixed $a$.** There are $v=O_a(n)$ vertices because $n$ disjoint edges suffice for the original minimisation. Under independent fair bits, the probability of a bad row is at most

$$
\delta=2^{-n}+2^a(1-2^{-a})^{\lfloor n/a\rfloor}.
$$

Use the disjoint edges for the second term. Let $\Phi$ list all Walsh characters on at most $a$ variables, including the constant one. Its length $d=\sum_{j=0}^a \binom{v}{j}$ is polynomial in $n$ at fixed $a$. Put $M=\mathbb E[1_{\mathrm{bad}}\Phi\Phi^\top]$. Its maximum absolute column sum is at most $d\delta$, eventually less than $1/2$. For $b=(I-M)^{-1}e_{\varnothing}$ the geometric series gives $\|b-e_{\varnothing}\|_1<1$. Therefore $1_{\mathrm{good}}\,b^\top\Phi$ is a rational density, strictly positive on all good rows. Its vector of moments is $e_{\varnothing}$ by orthogonality. It is uniform on every set of at most $a$ coordinates. Clearing denominators and scaling high enough makes this a suitable $L$ above. Uniformity transfers to $U$. Every display now has the same uniform histogram.

This argument uses an elementary integer version of a relation between free faces and polynomial rank. Compare [Moran and Rashtchian, Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.70/LIPIcs.MFCS.2016.70.pdf#page=5). Hypergraph bounds such as [Chvátal and McDiarmid's, with equality cases](https://www.sciencedirect.com/science/article/pii/S0012365X14000260) address the covering side of this reduction.

## 6. Limits of the evidence

The display argument excludes computation, changing the wiring mid-test and using hidden world names to join observations. Those restrictions matter. The 35 named Lean results for the lamps check the three-world correction, the menu argument, the two weighted estimates, the extraction after choosing ports and the finite interpolation and witness lemmas. The exact finite enumeration and witnesses are separate executable checks. Neither the full reduction from experimental assumptions nor the first-gap and asymptotic arguments have been formalised here. These calculations do not settle which properties belong to an individual. Priority and independent verification remain open.
