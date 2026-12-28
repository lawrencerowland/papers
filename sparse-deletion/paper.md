# What survives a sparse deletion?

*Finite sums, return times and one choice of origin*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Working paper · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/sparse-deletion/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

Circle some days on an endless calendar. Can you find three numbers $x,y,z$ for which you circled all seven days

$$
x,\quad y,\quad z,\quad x+y,\quad x+z,\quad y+z,\quad x+y+z\,?
$$

If we want distinct days, a pair gives us three circles. A third number has to add four more at once. Finding a fourth circle somewhere, then a fifth somewhere else, can leave you with two incompatible choices of $z$.

Glasscock and Le [\[1\]](https://doi.org/10.1017/etds.2026.10331) ask whether a particular rule for circling days guarantees such sums for every finite number of choices. Their rule is given on page 8. The proposed answer is *yes*, with all the days distinct, even if someone first rubs out a set of days whose proportion tends to zero on long intervals, uniformly in where the intervals start.

### The point worth checking

A recurrence argument gives a probability for each proposed arrangement. The proof averages the probabilities *before* copying anything back to the calendar. For arbitrarily large $L$ there are three intervals of length $L$, one per variable, in which a fixed positive fraction of the $L^3$ possible triples work. The argument counts lists of any fixed length. Extending it to signed polynomial shifts requires one further uniform choice.

### How far the evidence goes

Pages 2–8 give the main argument and its application to Questions 7.5 and 6.7 in two papers [\[1\]](https://doi.org/10.1017/etds.2026.10331) [\[2\]](https://arxiv.org/pdf/2408.12785v3#page=39). Pages 9–12 examine the polynomial extension. It can be set aside without affecting either answer.

Lean checks implications with explicit hypotheses. The arguments that supply those hypotheses from ergodic theory and nilmanifold geometry are written mathematics. Page 13 separates the checks from the remaining review. Priority is open.

<a id="p2"></a>

## 1. One test for the whole calendar

Let $\mathbb N=\{1,2,\ldots\}$, $\mathbb N_0=\mathbb N\cup\{0\}$. On $\mathbb N_0^d$ put

$$
d^*(P)=\limsup_{L\to\infty}\ \sup_{a\in\mathbb N_0^d}
   \frac{\lvert P\cap(a+\{0,\ldots,L-1\}^d)\rvert}{L^d}.
$$

The starting points may differ in each coordinate. Call $P$ *null* if this upper Banach density is zero. For $v=(v_1,\ldots,v_r)$ let $s_E(v)=\sum_{i\in E}v_i$, with $s_\varnothing=0$. Write

$$
\mathcal F_r(A)=\{v\in\mathbb N_0^r:\ s_E(v)\in A\text{ for every nonempty }E\subseteq[r]\}.
$$

Thus $\mathcal F_r(A)$ is a set of tuples. We allow repetitions unless specified.

### Return tests

A basic test of step at most $q$ records the positive times $n$ at which $S^n b\in V$, where $S$ is a translation on a compact nilmanifold $Y=G/\Gamma$, $b\in V$ and $V$ is open. Here $G$ is a nilpotent Lie group of class at most $q$, possibly disconnected, and $\Gamma$ a discrete cocompact subgroup. Let $\mathcal D_q$ consist of sets in $\mathbb N_0$ containing such a test. Step zero uses a point. Membership at zero is immaterial. Products give finite intersections, and the families increase with $q$.

**Theorem A, proposed.** Let $r\ge1$. Then

$$
\bigl[d^*(A\cap D)>0\text{ for every }D\in\mathcal D_{r-1}\bigr]
       \quad\Longrightarrow\quad d^*(\mathcal F_r(A))>0 .
$$

We can also require all $2^r$ sums, including zero, to be distinct. Each equality between different sums costs at most $L^{r-1}$ points of a box.

**Dual form.** If $C$ meets the nonempty sums of every such distinct-sum tuple of length $r$, there is *one* $D\in\mathcal D_{r-1}$ with $d^*(D\setminus C)=0$. Otherwise apply Theorem A to the complement of $C$. The direction of the set difference matters.

### Comparison with Host and Kra

In [\[4\]](https://arxiv.org/pdf/0903.1642v1#page=6), Theorem 2.6, the generators are distinct and the return test may depend on the sequence of intervals. Our hypothesis on $C$ follows from theirs. A fixed $D$ as above works on subintervals of unbounded length of any prescribed sequence of long positive intervals. Indeed, if every subinterval of length $h$ met $D\setminus C$, disjoint blocks would give proportion at least $1/h$ in the limit. This compares the conclusions directly. It does not settle the separate infinite-sequence problem.

**Evidence.** `Seed.lean` proves both implications given `Tower`. The next four pages examine what supplies this hypothesis.

<a id="p3"></a>

## 2. Choosing the set before its return bound

Take $d^*(A)>0$. Extend its indicator to a two-sided binary sequence $w$ by zeros to the left. In the shift space take

$$
X=\bigcap_{M\ge 0}\overline{\{T^n w:n\ge M\}},\qquad f(x)=x(0),
$$

where $T$ shifts left. This closed space is invariant in both directions. Every finite word starting at coordinate zero of any $x\in X$ occurs arbitrarily far out in $w$. This supplies the copying property even for atypical $x$.

Average the point masses at $T^n w$ on longer and longer intervals witnessing positive density. A weak limit along a subsequence is invariant by cancellation at the two ends. Each closed orbit tail has full limiting mass by the closed-set inequality, so the measure is carried by $X$. The cylinder function $f$ is continuous and has positive integral. Choose an ergodic component $\mu$ with the same positivity.

### The conditional probability that matters

For $q\ge1$ put $g=\mathbb{E}(f\mid\mathcal Z_q)$, with $\mathcal Z_q$ the Host–Kra factor [\[3\]](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf). Take versions in $[0,1]$. This factor is an inverse limit of $q$-step nilsystems. Let $H=\{g\ge a\}$ have positive measure, $a>0$. For any $\epsilon>0$ choose one nilsystem factor $\pi:X\to Y$ such that

$$
d=\mathbb{E}(\mathbf{1}_{H^c}\mid Y),\qquad B=\{y:d(y)\le\epsilon\}
$$

give $\nu(B)>0$, where $\nu$ is Haar probability on $Y$. Indeed the conditional probabilities converge in $L^1$ to $\mathbf{1}_{H^c}$ along the factors. Take a version of $d$ with values in $[0,1]$ and define $B$ by this version. This makes the local inequality pointwise. The factor identities inside integrals need only hold almost everywhere.

Let $M=\bigcap_{j=1}^m T^{-u_j}\pi^{-1}B$, for any integer times. Invariance of the factor gives

$$
\mu(M\cap T^{-u_j}H^c)=\int_M d(\pi(T^{u_j}x))\,d\mu(x)
                  \le\epsilon\mu(M).
$$

Hence $\int\prod_j T^{u_j}g\,d\mu\ge a^m(1-m\epsilon)\mu(M)$, using $T^u g=g\circ T^u$. We can choose $\epsilon=1/(2m)$ for $m>0$ before learning how small the return bound for $B$ will be.

In particular the error is proportional to $\mu(M)$. Subtracting a fixed additive error from an unknown, possibly smaller return bound would give no positive conclusion.

**Evidence.** `CommonDay` specifies the word. `Gate` proves the bound from the conditional identity. The choice of the model and factor is external.

<a id="p4"></a>

## 3. A lower bound for simultaneous returns

**Return lemma.** For a density point $b$ of $B\subseteq Y$ as on page 3 and fixed $m\ge1$, there are a neighbourhood $V$ of $b$ and $c>0$ such that

$$
g_i b\in V\ (1\le i\le m)\quad\Longrightarrow\quad
 \nu\bigl(B\cap\textstyle\bigcap_i g_i^{-1}B\bigr)\ge c
$$

for arbitrary translations $g_i$. Proposition 3 of the Farhangi submission [\[5\]](https://hexagonmath.org/pdf/2612.04672v1#page=3) gives more. Here is a second verification of this case using [\[6\]](https://people.math.osu.edu/leibman.1/papers/seq.pdf#page=4).

*Proof.* A failure gives $g_{ji}b\to b$ with intersection measures tending to zero. Eventually every $g_{ji}$ preserves the open connected component $C$ of $b$. Use its normalised measure, losing only the fixed factor $\nu(C)$. Replace $B$ by $B\cap C$. Write $C=H/\Lambda$ based at $b$, with $H$ the simply connected cover of $G^\circ$ and $\Lambda$ the stabiliser. The point case is immediate.

By a local section choose $v_{ji}\to 1$ in $G^\circ$ so $a_{ji}=v_{ji}g_{ji}$ fixes $b$. Its action on $C$ is induced by the lift of conjugation by $a_{ji}$ to $H$, preserving $\Lambda$. The lift exists since $H$ is the universal covering group. Thus

$$
Y_j=\{(y,a_{j1}y,\ldots,a_{jm}y):y\in C\}
$$

is a closed connected subnilmanifold of $C^{m+1}$ through $z=(b,\ldots,b)$. The graph subgroup projects isomorphically onto $H$ and its lattice projects onto $\Lambda$, so its Haar probability is the image of Haar probability on $C$.

Choose a connected subnilmanifold $Z$ through $z$ of least dimension containing infinitely many of the $Y_j$, and pass to them. They are subnilmanifolds of $Z$. Indeed, at the base point the quotient is locally a diffeomorphism, so inclusion of tangents gives inclusion of the connected representing subgroups upstairs. No proper connected subnilmanifold of $Z$ through $z$ contains infinitely many. The finitely many exceptional subnilmanifolds for a continuous test and tolerance in [\[6\]](https://people.math.osu.edu/leibman.1/papers/seq.pdf#page=4), Proposition 1.1, therefore exclude only finitely many indices. The graph measures converge weakly to Haar measure on $Z$.

The original graphs have the same limit, since the corrections tend uniformly to the identity. All marginals, including those of the limit, are Haar. Thus convergence holds on $B^{m+1}$ by continuous $L^1$ approximation of each indicator in $[0,1]$ and telescoping. Each projection of $Z$ is a submersion at $z$ since it already is on a graph there. In local coordinates, the part of a radius-$t$ ball mapping outside $B$ has volume at most $O(t^{\dim Z-\dim C})\,o(t^{\dim C})$. Summing over coordinates loses $o(t^{\dim Z})$ of a ball of volume comparable to $t^{\dim Z}$. This gives positive mass in $B^{m+1}$, a contradiction. □

**Evidence.** For a check on why this matters, take $S(x,y)=(x,y+x)$ on the torus and $B=(-1/8,1/8)^2$. Every $S^n$ fixes zero, yet $(1/(2n),0)$ moves half a turn. For positive $n$ divisible by four, the area of $B\cap S^{-n}B\cap S^nB$ is $1/128$. For $x$ in the first interval, $nx$ runs over whole periods, and the permitted length in $y$ is $2\max(0,1/8-\mathrm{dist}(nx,\mathbb Z))$. This is a check on one example.

<a id="p5"></a>

## 4. A bound independent of where we start

For $q$ directions and real functions $|f_E|\le1$ write

$$
C(v)=\int\prod_{E\subseteq[q]} T^{s_E(v)} f_E\,d\mu .
$$

For any chosen vertex $e$ the estimate needed is

$$
\limsup_{L\to\infty}\ \sup_{a\in\mathbb N_0^q}
 \mathbb{E}_{v\in a+[0,L)^q}|C(v)|\ \le\ \lVert f_e\rVert_{U^{q+1}}. \qquad (1)
$$

Averages use integer points. Write $U^j$ for the real Host–Kra seminorm of order $j$. Ergodicity gives $U^1(h)=|\int h\,d\mu|$. The recursion is

$$
\lim_{H\to\infty}\mathbb{E}_{0\le i,j<H}
 \lVert T^i h\,T^j h\rVert_{U^k}^{2^k}=\lVert h\rVert_{U^{k+1}}^{2^{k+1}}. \qquad (2)
$$

Indeed, on the $k$-cube measure let $F=h^{\otimes 2^k}$ and let $U$ shift all coordinates. The average before the limit is

$$
\mathbb{E}_{i,j}\langle U^iF,U^jF\rangle=\lVert \mathbb{E}_i U^iF\rVert_{2}^2 .
$$

The mean ergodic theorem and [\[3\]](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), equation (10), give (2).

### Both faces count

Induct on $q$, beginning at zero. For $q\ge1$ replace the first coordinate at each start $b$ by a window $b+i$, $0\le i<H$. Averaging over the $L$ starts costs at most $H/L$ in boundary error. Fix the other coordinates. Write the two face products as $P,Q$, so the integrals are $\int P\,T^{b+i}Q$.

For $e$ in the second face, choose signs $\sigma_i$ realising the absolute values. Cauchy–Schwarz and invariance give

$$
\left(\mathbb{E}_i\left|\int P\,T^{b+i}Q\right|\right)^2
 \le \int\left(\mathbb{E}_i\sigma_i T^{b+i}Q\right)^2
 \le \mathbb{E}_{i,j}\left|\int T^i Q\,T^j Q\right|.
$$

For $e$ in the first face reverse the window and shift both products by $i$. We obtain $\int T^iP\,T^{b+H-1}Q$ and argue with $P$.

By Jensen, averaging over the other directions and the starts preserves the squared bound. With $H$ fixed, the induction hypothesis bounds its limit superior by $\mathbb{E}_{i,j}\lVert T^if_e\,T^jf_e\rVert_{U^q}$. Jensen with exponent $2^q$ and (2) bound the limit superior of this last expression by $\lVert f_e\rVert_{U^{q+1}}^2$. This proves (1). □

**Evidence.** `Seminorm` takes (2) as input. `Windows`, `BoxStep` and `Control` prove (1) in the eventual upper-bound formulation.

<a id="p6"></a>

## 5. One copy for the whole box

*Proof.* We prove Theorem A. For $r=1$ the assumption includes positive density. Take $r=q+1$, $q\ge1$, assume the assertion for length $q$, and assume $A$ meets every $D\in\mathcal D_q$ in positive density.

Take the model and $g$ from page 3. Let $C_f,C_g$ be the cube correlations on page 5 with the same function at every vertex. By [\[3\]](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), Lemma 4.3, $\lVert f-g\rVert_{U^{q+1}}=0$. Telescope over the vertices and apply (1) with the difference at the chosen vertex. Since $0\le f,g\le1$, the average of $|C_f-C_g|$ on a side-$L$ box tends to zero uniformly in its origin.

Choose $m=2^q$ and $\epsilon=1/(2m)$. Apply the return lemma to the set $B$ chosen on page 3. Put $D=\{n\in\mathbb N:S^n b\in V\}$. If $v\in\mathcal F_q(D)$ then all the times $s_E(v)$, including zero, take $b$ into $V$. Thus

$$
C_g(v)\ \ge\ a^m c/2=:\beta>0 .
$$

This also supplies the return requirement for arbitrary lists of $m$ times. The empty list has integral one.

### Where the quantifiers change

$A\cap D$ meets every test of step at most $q-1$ in positive density by products. So $P=\mathcal F_q(A\cap D)$ occupies a fraction $\delta>0$ of arbitrarily large boxes $Q$ of side $L$. For these boxes, once $L$ is large enough,

$$
\mathbb{E}_{v\in Q}\mathbf{1}_P(v) C_f(v)\ \ge\ \delta\beta/2 .
$$

By invariance the left side equals the integral of

$$
\mathbb{E}_{\substack{v\in Q\\0\le t<L}}\mathbf{1}_P(v)
                  \prod_{E\subseteq[q]} f(T^{t+s_E(v)}x).
$$

Some $x$ attains at least the displayed bound. Copy its initial word through the largest index used, at one offset $b'$ in $A$. Every successful pair gives $(v,b'+t)\in\mathcal F_{q+1}(A)$. These pairs occupy at least the same fraction of $Q\times[b',b'+L)$. This completes the induction. □

**Evidence.** `Telescope`, `CommonDay`, `Grow` and `Seed`. Choosing a separate $b'$ for each $v$ would lose the last box.

<a id="p7"></a>

## 6. What a sparse deletion can destroy

Call a positive-time set $\mathrm{IP}_0$ if it contains the nonempty sums of a list of length $r$ for every $r\ge1$. The list can change with $r$. Write $\mathrm{IP}_0^*$ for the sets meeting every such set. Equivalently, for *some* $r$ they hit the sums from every list of length $r$ (apply the definition to the complement).

It is equivalent here to test only lists with distinct subset sums. Sort a list of $2^r-1$ positive terms in increasing order, repetitions allowed. Form consecutive blocks of sizes $1,2,4,\ldots,2^{r-1}$. Each block sum exceeds the total of its predecessors. The $r$ new terms have all sums distinct, and every new sum is an old sum. This argument changes the length.

### Four equivalent conditions

For $A\subseteq\mathbb N$ write $A\in\mathcal R$ for the first property.

1.  $d^*(\mathcal F_r(A))>0$ for every $r\ge1$.

2.  $d^*(A\cap D)>0$ for every $D\in\bigcup_q\mathcal D_q$.

3.  $d^*(A\cap C)>0$ for every $C\in\mathrm{IP}_0^*$.

4.  $A\setminus B$ is $\mathrm{IP}_0$ for every null set $B$.

*Proof.* A null deletion costs $o(L^r)$ tuples uniformly. For a fixed nonempty $E$, the range of $s_E$ lies in an interval of length at most $rL$, and each value has at most $L^{r-1}$ preimages. Sum over $E$. Thus 1 gives 4, even with distinct sums. If 3 fails, deleting $A\cap C$ contradicts 4. Bergelson and Leibman [\[7\]](https://arxiv.org/pdf/1604.02489v2#page=4), Theorem 0.2, give 3 to 2 since nilsystem returns hit every sufficiently long list. Theorem A gives 2 to 1. □

### Containment up to a null set

Negate 2 and 3 for the complement of $C$. Some $\mathrm{IP}_0^*$ set lies in $C$ up to a null set if and only if some finite-step return test does. Both statements allow arbitrary extra points of $C$. Nothing here produces a single infinite list. Glasscock and Le [\[1\]](https://doi.org/10.1017/etds.2026.10331), Proposition 4.2, give a warning against that inference.

**Evidence.** `AllOrders`, `Robust`. The reverse use of nilsystem recurrence in this equivalence is unnecessary for the applications on page 8.

<a id="p8"></a>

## 7. Red days and blue days

In a compact metric system with continuous map $T$ and every positive orbit dense, take any point $x$ and open neighbourhood $U$ of $x$. List the positive $n$ with $T^n x\in U$. A red set contains a whole such list ($\mathsf{dcS}$). A blue set meets every list. A set in $\mathsf{dcPS}$ is the intersection of a red and a blue set, as in [\[1\]](https://doi.org/10.1017/etds.2026.10331). The crucial fact is that intersecting a red set with a nilsystem return test still gives a red set.

### Why a pair stays minimal

Call a point minimal if it belongs to a minimal nonempty closed forward invariant set. For a continuous factor map of compact Hausdorff spaces, suppose continuous maps commuting with the upstairs dynamics act transitively on each fibre. Above a minimal point, every point is minimal. Take a minimal closed forward invariant set in the preimage of the minimal set, by compactness and Zorn’s lemma. Its image fills the base set. The commuting maps carry it to minimal sets covering the required fibre. This works after taking products with an unchanged system, even without assuming continuity of the map on that extra system.

A niltranslation has a finite chain of such factors ending in a point. To see this, the centre of the acting group is equicontinuous. For any desired closeness, small group elements move *every* point that little by compactness. Any sufficiently close pair is related by such a move. Indeed, choose a smaller identity neighbourhood $W$ with $WW^{-1}$ small. The open sets $Wy$ cover the space by openness of the orbit maps. Central elements commute with the move. By Arzelà–Ascoli, taking inverses too, their closure is a compact group of commuting homeomorphisms. Quotient by its orbits. The quotient map is open, so the compact Hausdorff quotient remains second countable and metrizable. The original action descends since it commutes with this closure. The quotient is homogeneous with open orbit maps for the group modulo its centre. Repeat, decreasing the nilpotency class.

### The consequence

The pair $(x,b)$ is therefore minimal. Restricting to its minimal set gives the red intersection by a product neighbourhood. Keep the blue set unchanged. Thus $A\in\mathsf{dcPS}$ implies $A\cap D\in\mathsf{dcPS}$ for each test $D$. Theorem F of [\[1\]](https://doi.org/10.1017/etds.2026.10331) gives piecewise syndeticity, hence positive density. Page 7 now gives $A\in\mathcal R$ and a proposed yes to Question 7.5.

Any $\mathrm{IP}_0^*$ set meets every such intersection, even after a null deletion. Intersect it with any red set. The result meets every blue set and hence is red by duality. Taking the whole calendar as red gives a proposed yes to Question 6.7 of [\[2\]](https://arxiv.org/pdf/2408.12785v3#page=39).

**Evidence.** `Fibre` checks the lifting argument. The central quotients supply its hypotheses externally. `Applications` derives both answers from `Tower` and `compatible`.

<a id="p9"></a>

## 8. Keeping the parameters as well

For $X=\mathbb N_0^d$, let $\mathcal R(X)$ consist of those $P\subseteq X$ with $d^*(\mathcal F_m(P))>0$ for all $m\ge1$. The sums now add vectors, and density is in $X^m$. For dimension zero the sole point has mass one. We identify $\mathcal R(\mathbb N_0)$ with the scalar condition on page 7, since adding or removing zero does not affect that condition.

**Theorem B, proposed.** Suppose $P\in\mathcal R(X)$, $A\in\mathcal R(\mathbb N_0)$, and $Q$ is a finite list of integer-valued polynomials $X\to\mathbb Z$ with zero constant term, including the zero polynomial. Then

$$
V=\{(v,x)\in P\times\mathbb N_0:\ x+p(v)\in A\ \text{for every }p\in Q\}
             \quad\text{lies in }\mathcal R(X\times\mathbb N_0).
$$

In particular the admissible pairs themselves have finite sums of every length in positive box density. A negative value of $x+p(v)$ fails the test.

### The exact class in the proof files

On a finite grid an additive map to $\mathbb Z$ is an integral linear form. Sums, products and divisions by a fixed nonzero integer with exact divisibility at every input give rational polynomials taking integer values and vanishing at zero. Conversely, clear denominators. Each integral monomial of positive degree is a product of linear forms. This gives exactly the constructors in `Offsets`.

Such polynomials extend to integer-valued polynomials on $\mathbb Z^d$. Indeed the multivariate binomial expansion has integral coefficients, obtained by forward differences at the origin. Each $\binom{n}{j}$ takes integer values also for $n<0$.

### Two useful changes of variables

A set has positive box density exactly when some $\delta>0$ has the following property. Each finite nonempty list of offsets, allowing repeats, has a translate with at least fraction $\delta$ inside. Test a box for one direction. For the other, average the translated list over a large dense box. Each fixed shift costs a vanishing boundary fraction. Consequently a surjective additive map preserves positivity of images, by lifting the list.

Also $\mathcal F_H(P)\in\mathcal R(X^H)$ for every $H\ge1$. Arrange $mH$ terms in $m$ rows of $H$. Every nonempty rectangular sum is a nonempty sum of the $mH$ terms. This proves the claim for each $m$.

**Evidence.** `Samples`, `Translate`, `Arrays`, `Grids` and `Offsets`. The identification with rational polynomials is a written step.

<a id="p10"></a>

## 9. Repeated shifts require an inequality

Use the system of page 3 for $A$. For a finite list of shifts $p_i(y)$ as on page 9 write $C_h(y)=\int\prod_i T^{p_i(y)}h\,d\mu$. We need a finite $k\ge1$ such that with $g=\mathbb{E}(f\mid\mathcal Z_k)$, for every $\eta>0$,

$$
d^*\{y:C_f(y)+\eta<C_g(y)\}=0 . \qquad (3)
$$

This is the one-sided hypothesis in `PolynomialInput`. Here is a check of the uniformity in [\[8\]](https://arxiv.org/pdf/1205.4004v5#page=16), page 16, using [\[9\]](https://people.math.osu.edu/leibman.1/papers/cpm.pdf#page=3), Theorem 3.

### Start with distinct polynomials

Pairwise differences are nonconstant since the polynomials vanish at zero. With just one polynomial the two integrals agree. Otherwise telescope the product. In each term one function is $h=f-g$, with $k$ chosen below. Subtract the time of a *different* factor from all times by invariance. The other moving polynomials, including the time of $h$, are nonconstant and essentially distinct. If integral coefficients are desired, split the variables into residue classes modulo a common denominator. On each class subtract the constant terms, shifting the individual functions instead. Seminorms are invariant under these shifts and the resulting boxes are Følner.

Take $k\ge1$ large enough for [\[9\]](https://people.math.osu.edu/leibman.1/papers/cpm.pdf#page=3), Theorem 3, on these families. Decompose $\mu\times\mu=\int\lambda_\omega\,d\rho(\omega)$ into ergodic components of $T\times T$. For real bounded $h$,

$$
\int\lVert h\otimes h\rVert_{U^k(\lambda_\omega)}^{2^k}\,d\rho(\omega)
                       =\lVert h\rVert_{U^{k+1}(\mu)}^{2^{k+1}} .
$$

For $k=1$ this is the squared norm of the invariant projection of $h\otimes h$, by ergodicity of $\mu$ and [\[3\]](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), (10). For the induction apply (2) on each component, use bounded convergence and apply the identity at the preceding order to $T^ih\,T^jh$, then (2) on $\mu$.

The right side vanishes for $h=f-g$. Square the scalar correlation term by taking its product with itself. On almost every component, Theorem 3 gives convergence to zero in $L^1$ of the averages of the moving product along any Følner sequence. Multiply by the bounded stationary factor, integrate and use bounded convergence again. Hence the mean square tends to zero on any sequence of growing translated boxes, proving uniformity.

### Now allow repetitions

Coalesce identical polynomials first. The indicator product is unchanged. Repeating projected factors in $[0,1]$ can only decrease their product. Thus (3) follows. Two copies of a zero shift on a two-cycle give means $1/2$ and $1/4$ for a one-point indicator and its constant projection. This example concerns the trivial factor alone. It explains why equality cannot follow just from the range of the projected function.

<a id="p11"></a>

## 10. One subset of rows for every shift

In this part a two-sided test $D\subseteq\mathbb Z$ contains all return times to a neighbourhood of the starting point on some finite-step nilmanifold, including zero. Its trace on $\mathbb N_0$ is a test in the union of the $\mathcal D_q$.

**Uniform choice.** Fix $Q$, an integer $k\ge0$ and a two-sided test $D$. There exist a smaller two-sided test $C$ and an integer $H\ge1$ with the following property. Take *any* $v_1,\ldots,v_H\in X$ and $z\in\mathbb N_0^k$ with every nonempty $s_E(z)$ in $C$. Then one nonempty $J\subseteq[H]$ works in

$$
s_E(z)+p\Big(\sum_{j\in J}v_j\Big)\in D
                     \qquad(E\subseteq[k],\ p\in Q).             \qquad (4)
$$

In particular the empty $E$ is included.

*Proof.* Choose a metric ball about $b$ of radius $\gamma$ whose return times under $S$ lie in $D$. Use radius $\gamma/2$ for $C$. In a product of copies of the nilmanifold indexed by $(E,p)$ use the maximum metric. Place $b_E=S^{s_E(z)}b$ in each corresponding coordinate. Every $b_E$ is within $\gamma/2$ of $b$.

Apply Bergelson and Leibman [\[7\]](https://arxiv.org/pdf/1604.02489v2#page=4), Theorem 0.5, with the linear action that translates coordinate $(E,p)$ by $S^{n_{E,p}}$. Their rank bound depends on the product space, the chosen degrees and the tolerance. It is uniform over its starting point, hence over $z$. Take the polynomial map on subsets

$$
J\longmapsto\left(p\Big(\sum_{j\in J}v_j\Big)\right)_{E,p}.
$$

It vanishes at the empty set and has degree at most the maximum of 1 and the degrees in $Q$. Expand in the membership indicators of $J$ and reduce their powers. The coefficients are integral by inclusion–exclusion on the integer values. Taking a difference in a disjoint block removes at least one indicator from each surviving monomial. One more disjoint difference than the degree therefore gives zero. This is precisely the finite VIP test of [\[7\]](https://arxiv.org/pdf/1604.02489v2#page=4).

One nonempty $J$ moves every $b_E$ by less than $\gamma/2$. The triangle inequality gives (4). The proof never asks a large power of $S$ to preserve closeness to $b$. □

**Evidence.** `ChooseRows` calls this property `aligns`. The order is fixed $D$, then $C,H$, then the rows and $z$, and finally $J$.

<a id="p12"></a>

## 11. Adding one number, with all its shifts

For all data in Theorem B at once, induct on $k\ge0$ to show positive density of the tuples $(v,z_1,\ldots,z_k)$ satisfying

$$
v\in P,\qquad s_E(z)+p(v)\in A
        \quad(\varnothing\ne E\subseteq[k],\ p\in Q).             \qquad (5)
$$

At zero use $d^*(P)>0$. To append $x$, form the shifts $u_{E,p}=s_E(z)+p(v)$ for *all* $E$, including the empty one. Use (3) for this family with variable $(v,z)$. Pages 3–4 give $\beta>0$ and a two-sided $D$ such that the projected correlation is at least $\beta$ whenever all shifts lie in $D$. Integer times may be signed since our shift is invertible. For the forward-time definition in Lean, add the greatest absolute value in a list to every member of that list. Its score is unchanged by invariance.

### Many old tuples pass this test

Take $C,H$ from (4). Apply the induction hypothesis to

$$
P'=\mathcal F_H(P),\qquad A'=A\cap C,\qquad
 Q'=\left\{p\Big(\sum_{j\in J}v_j\Big):p\in Q,\ J\subseteq[H]\right\},
$$

where $A'$ uses the trace of $C$. Page 9 handles $P'$. Page 7 and intersections of tests give $A'\in\mathcal R$. The zero polynomial puts the nonempty $z$-sums in $C$. Choose $J$ by (4). One fixed nonempty $J$ succeeds on a positive-density part by finite subadditivity. Mapping the rows to their $J$-sum and retaining $z$ is additive and onto. Its image satisfies (5) and every $u_{E,p}$ lies in $D$.

### One offset for the enlarged box

Delete the null exception in (3) at $\eta=\beta/2$. On a large dense box of the remaining tuples choose $K$ bounding every absolute shift in the box. Use times $K+t+u_{E,p}$ for $0\le t<L$, exactly as on page 6. This common $K$ can exceed the previous list-dependent allowance. Invariance again leaves each integral unchanged. If the remaining tuples occupy fraction $\delta$, averaging and copying a single word at $b'$ gives $x=b'+K+t$ for at least fraction $\delta\beta/2$ of all pairs. This proves (5) at $k+1$.

Finally use (5) at $k=m$ on $\mathcal F_m(P)$ and the family $p(s_J(v))$ for all $J\subseteq[m]$. It enforces all independent choices of $E,J$. Take $J=E$ to see that the paired rows belong to $\mathcal F_m(V)$. Pairing merely reorders coordinates. This proves Theorem B. □

**Evidence.** `Closure.lean` depends on the model estimate, the uniform choice and the scalar theory. A value such as $p(v_1+v_2)$ must be evaluated after summing.

<a id="p13"></a>

## 12. Where an independent review should start

**First risk.** Check page 4 in the disconnected case. After correcting the graphs, does the least-dimension choice put the full limiting Haar measure on a manifold through the prescribed point? Check the continuity argument for a measurable rectangle as well. Weak convergence alone would be insufficient.

**Second risk.** On page 8 check the hypotheses on the product and the precise positive-time dual used in [\[1\]](https://doi.org/10.1017/etds.2026.10331) and [\[2\]](https://arxiv.org/pdf/2408.12785v3#page=39). For Theorem B independently check the component argument on page 10 and the uniform order of choice on page 11. A return rank depending on $z$ would break the induction.

### Checked by Lean 4.8.0

| Part                                      | Modules | Named results |
|:------------------------------------------|:-------:|:-------------:|
| Earlier dynamics                          |   13    |      65       |
| Finite sums, applications and obstruction |   29    |      168      |
| Finite grids                              |    4    |      22       |
| Signed shifts and closure                 |    7    |      30       |
| Total                                     |   53    |      285      |

The clean build checked the dependencies of these 285 results. A second pass with the same kernel checked 382 theorem constants, including generated ones. It skipped 164 unsafe or partial auxiliaries, none a theorem. All 35 test statements passed. Each specified change, tested alone, caused a type error at the expected location. That establishes sensitivity of the supplied proofs. An altered statement might admit another proof.

### Checks that can fail for a reason

With $v=z=(1,1)$, $p(t)=t^2$ and $A=\{1,2,3,4\}$, summing the two separate outputs gives $4\in A$. The paired sum requires $2+2^2=6\notin A$. This catches a wrong order of operations on page 12.

As a separate control, `HalfTurn` rules out $s+1$ generators for $\alpha n^s$ in the open arc about $1/2$ of radius $1/(2(2^{s+1}-1))$, modulo one, for $s\ge1$. The alternating difference vanishes, while the $2^{s+1}-1$ errors sum in absolute value to less than $1/2$. Closing the endpoints already fails at $s=1$, $\alpha=1/3$ and generators $(1,1)$. This tests a strict inequality. It does not establish optimality of the order in Theorem A.

<a id="p14"></a>

## 13. Sources and scope

The titles link to the versions used. The two questions are in different papers. References to theorem numbers follow those versions.

**\[1\]** [D. Glasscock and A. N. Le, *On sets of pointwise recurrence and dynamically thick sets*.](https://doi.org/10.1017/etds.2026.10331) Journal pagination 47, 116–164. See Theorem F, Proposition 4.2, Example 5.4, Theorem 6.14 and Question 7.5 on p. 162. Theorem 6.14 already gives the two-generator case.

**\[2\]** [D. Glasscock and A. N. Le, *Dynamically syndetic sets and the combinatorics of syndetic, idempotent filters*.](https://arxiv.org/pdf/2408.12785v3#page=39) Question 6.7, p. 39. Its dual family uses finite sums of unbounded length.

**\[3\]** [B. Host and B. Kra, *Nonconventional ergodic averages and nilmanifolds*.](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf) Annals of Mathematics 161 (2005), 397–488. See §3.5, equation (10), Lemma 4.3, the discussion before Proposition 4.11 and Theorem 10.1.

**\[4\]** [B. Host and B. Kra, *Nil-Bohr sets of integers*.](https://arxiv.org/pdf/0903.1642v1#page=6) Definitions 2.3–2.5 and Theorem 2.6 give the comparison on page 2.

**\[5\]** [S. Farhangi (submitting contributor), *Pointwise and multiple polynomial recurrence in nilsystems*.](https://hexagonmath.org/pdf/2612.04672v1#page=3) Hexagon 2612.04672v1. The submission identifies the text as AI-generated and human-reviewed. Proposition 3 allows a common nearby starting point to vary. The return lemma here is a special case.

**\[6\]** [A. Leibman, *Multiple polynomial correlation sequences and nilsequences*.](https://people.math.osu.edu/leibman.1/papers/seq.pdf#page=4) Author’s manuscript dated 1 February 2010. Use Proposition 1.1 and the convergence consequence immediately following it on p. 4.

**\[7\]** [V. Bergelson and A. Leibman, *$\mathrm{IP}^*_r$-recurrence and nilsystems*.](https://arxiv.org/pdf/1604.02489v2#page=4) Theorem 0.2 supplies finite rank for return times. The finite-subset definition preceding Theorem 0.4 and Theorem 0.5 supply the uniform rank used on page 11.

**\[8\]** [A. Leibman, *Nilsequences, null-sequences, and multiple correlation sequences*.](https://arxiv.org/pdf/1205.4004v5#page=16) See the characteristic-factor display on p. 16. The later approximation in $L^\infty$ is unnecessary here. The level-set argument on page 3 uses $L^1$ convergence.

**\[9\]** [A. Leibman, *Convergence of multiple ergodic averages along polynomials of several variables*.](https://people.math.osu.edu/leibman.1/papers/cpm.pdf#page=3) Author’s manuscript dated 15 February 2004. Theorem 3, p. 3, applies to nonconstant, essentially distinct polynomials and arbitrary Følner sequences.

**Evidence.** Proofs through `Closure.lean`. The archive includes these sources, the statement checks, arithmetic tests, logs and this text. No claim of priority or independent verification.
