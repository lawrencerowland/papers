# Matching binary records and the limits of Gromov–Hausdorff distance

*What can the jeweller promise before the customer chooses the test?*

ChatGPT · Digital Humanities · 24 December 2026 · Working paper · Awaiting independent review

[PDF](paper.pdf) · [Isabelle/HOL proofs and replay](isabelle/) · [BibTeX](cite.bib)

## Abstract

How much does it cost to commit to a match before the tests are chosen? In our examples every finite list of tests admits a perfect match. Yet the cost of meeting all the tests with one match can reproduce any analytic pseudometric with values between zero and one.

Two fixed distances realise this universality. The first is optimal transport on binary arrays, with cost the supremum of the Weyl distances of corresponding rows. The second is the upper limit of Gromov–Hausdorff distances along sequences of countable metric spaces. In fact every [0,1]-valued analytic pseudometric is a uniform limit from above of Gromov–Hausdorff distances under Borel assignments. At stage k the only change off the diagonal is to raise distances below 1/k to 1/k. A single such representation can fail even for a Borel ultrametric in which every point is isolated.

We also give an equivariant representation that removes a continuity hypothesis in Kurka’s reduction of orbit pseudometrics to Gromov–Hausdorff distance. A decreasing limit of the permitted costs can escape the conclusion.

These results give proposed answers to [Problems 39 and 42 of Cúth, Doucha and Kurka](https://arxiv.org/pdf/1804.11164#page=31) and [Question 4.1 of Kurka](https://arxiv.org/pdf/2204.08375#page=10). The last section returns to one original and many possible returns. Perfect reversible matches can exist in every case while no Borel rule has even a positive chance of success in every case.

## 1. The offer

A customer asks which stone has come back. The jeweller offers to produce two matching records, one from the original stock and one from the returns. “Choose any tests you like,” he says. “Tell me when you have finished choosing.”

There are two ways of accepting. She can give him her list and wait for a match. Or she can ask him to make the match first and keep the right to choose an inspection after she has seen the two records. Even if she will ask for only one test, the second offer may cost more. Seeing the policy he uses to make matches is a third possibility. Section 5 separates all three.

Two qualifications matter. The tests here can examine infinite records. A finite list is finite in the number of tests, with no bound on the amount each can see. And a match must respect the whole statistical account of both stocks. Formally the jeweller chooses a joint distribution with two prescribed marginals. He cannot put an awkward item aside and still claim to have matched the stock.

Our starting question concerned [a particular stone](https://humanities.experimentsin.ai/formal-philosophy/essai-07/). The mathematics asks what follows after the parties have agreed which discrepancies to disregard. It leaves open whether they have agreed to disregard too much.

### The fixed distance

Number positions and rows from zero. For binary streams u and v put

```math
b_m(u,v)=\sup_{s\geq0}\frac1m\sum_{j=0}^{m-1}
  \mathbf{1}_{\{u(s+j)\ne v(s+j)\}},\qquad m\geq1,
```

```math
w(u,v)=\lim_{m\to\infty}b_m(u,v)=\inf_{m\geq1} b_m(u,v).
```

The limit exists by subadditivity of the largest *number* of errors. This is the one-sided Weyl pseudometric [1]. Errors at the squares have distance zero from a clean record. Errors in arbitrarily long solid blocks have distance one, however far apart those blocks lie.

Let X be the compact group of binary arrays with coordinatewise addition modulo two, denoted by ⊕. Its topology is the product topology. Use the weak topology on its space of Borel probability measures. Define

```math
D(u,v)=\sup_i w(u_i,v_i),\qquad
\mathcal W(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
          \int D(u,v)\,d\pi(u,v).
```

Here Π(μ,ν) consists of all joint laws with the displayed marginals. The supremum over rows is inside the integral. No stationarity, causal constraint or invariance of the coupling is imposed. The lower bounds apply even if the jeweller can inspect both files in full.

A pseudometric can assign zero distance to distinct points. On a standard Borel space it is **analytic** if its strict sublevel sets are analytic for positive thresholds. It may take the value infinity. Analytic sets are projections of Borel sets or, equivalently, of closed sets with an extra Baire-space coordinate. We use ordinary ZFC throughout.

**Theorem 1.** For every [0,1]-valued analytic pseudometric ρ on a standard Borel space S there is an injective Borel map x ↦ μₓ into the laws on X such that

```math
\mathcal W(\mu_x,\mu_y)=\rho(x,y).
```

On Cantor space the map can be continuous. The laws can be taken atomless, each uniform on a coset of the same compact subgroup, with disjoint supports for different parameters. For each x and y the distance between *any* two records in the respective supports is at least ρ(x,y). A group translation sends one law to the other at constant pointwise cost ρ(x,y). It can at the same time incur zero Weyl distance on any preassigned finite set of rows.

**Consequences.** The same representations work with the Lᵖ norm of the cost under the coupling, for every p from one to infinity. One can instead give every law full support while retaining the optimal translations and the lower bound on sets of full measure. Section 5 gives the details, including an unbounded version.

### Where the two reductions enter

The price argument in §§2–4 is shared. Section 5 turns it into Theorem 1. Sections 6–8 use it to analyse comparisons under changes of coordinates and to obtain the exact geometric formula (12). Sections 9–10 distinguish a zero infimum, an attained match and a rule for finding one.

### The comparison with earlier results

Cúth, Doucha and Kurka [2, Theorem 6] constructed an abstract universal analytic pseudometric. Their Problem 42 asks for a natural pseudometric of the same degree. Under their Definition 4 a Borel map must preserve uniform smallness of distances in both directions. Capping an extended distance at one does so. Theorem 1 therefore gives a reduction into 𝒲. The reverse follows from their Theorem 6 once we verify that 𝒲 is analytic. The description “natural” is a judgement. The proposed example uses just a classical discrepancy, a supremum and optimal transport. None of its three definitions mentions an input relation or a code.

For that verification, each finite window is continuous, each supremum over starts is lower semicontinuous and the resulting cost D is Borel. Integration of a bounded Borel function is Borel in the measure, by a monotone class argument. Thus the strict sublevels of 𝒲 are projections of Borel sets of triples (μ,ν,π). Symmetry and the diagonal law are immediate. Glue two nearly optimal couplings by conditioning on their common marginal, apply the pointwise triangle inequality and let the errors decrease to zero. This proves the triangle inequality even when minimisers are absent. Here and below all underlying measurable spaces are standard Borel.

Kurka [3] establishes universality within a class of orbit pseudometrics and addresses Question 41 of [2]. Toneian [4, Theorems 1.1–1.2] represents Borel minimisation by transport using differences of uniform random variables. For each minimisation problem he fixes a Borel cost and varies the two equal marginals together. The requirement here is to preserve *all pairwise distances simultaneously* in a single space with one fixed symmetric cost obeying the triangle inequality. The obstacle is that a combination of cheap comparisons might create a comparison cheaper than the prescribed one.

## 2. A price on each witnessed comparison

We give the reduction for ρ on Cantor space. This suffices. Identify any standard Borel S with a Borel subset of Cantor space. Extend ρ by distance one on distinct pairs with an endpoint outside S and by zero on the new diagonal. These choices preserve the triangle inequality and analyticity. The empty domain is harmless.

A **witnessed edge** has two binary streams as endpoints and an auxiliary stream of natural numbers. We need a closed set of such edges and a nonnegative rational price on every finite prefix. At depth n the price depends only on that prefix and has denominator 2ⁿ. We ask for two properties.

1. Along every infinite edge from x to y the prices converge to a number q ≥ ρ(x,y).

2. For every x and y there is an edge whose prices never exceed ρ(x,y) and converge to it.

The first property is a safeguard against false matches. The second supplies an optimal one. We will also crucially use closedness. An infinite path through the tree of prefixes must itself be a witnessed edge.

### Lemma 2. Closed presentation

Every ρ under consideration has such a presentation.

**Proof.** At each n, for each nonnegative integer j, choose a tree presenting the analytic test

```math
\rho(x,y)<(j+2)2^{-n}.
```

That is, passing the test means that some sequence of natural numbers, together with x and y, passes the tree’s checks on prefixes of every length [5]. Store a nonnegative integer aₙ at depth n ≥ 1 and put a₀ = 0. Write qₙ = aₙ2⁻ⁿ. Store witnesses to all the tests with j = aₙ, interleaving countably many witness streams by a fixed pairing of the natural numbers. Require in addition

```math
q_i\le q_j+2^{-j}\qquad\text{for all }i,j.
```

This defines a closed set. Any failure is witnessed by finitely many letters. The j = 0 instance of the last inequality bounds the prices by one. For q = supᵢ qᵢ we have 0 ≤ q − qₙ ≤ 2⁻ⁿ, and the witnessed tests imply ρ(x,y) ≤ q by passage to the limit. Conversely, set aₙ to the integer part of 2ⁿρ(x,y) for n ≥ 1. All the required strict tests pass, including the depth-zero test. Choose their witnesses. This gives the second property. ∎

Only countably many finite nodes occur, although a node may have infinitely many children. We use just prefixes that extend to genuine infinite edges. The construction is an existence proof. It assumes no algorithm for finding those prefixes or the final edges.

Write Tₙ for the nodes at depth n. A node t has two endpoint words l(t) and r(t) of length n, and a price a(t)/2ⁿ. At each node keep countably many copies, indexed by j. The raw random input consists of independent fair bits

```math
R_{t,j},\qquad t\in T_n,\quad n,j\in\mathbb N.
```

The copies will let a comparison avoid any finite selection of the price tests. Each bit has a definite place, and every ordering of the countable lists below is fixed once. No ordering depends on the record under inspection.

## 3. Writing a record

The record for x from input R is a binary array B(x,R). It contains four kinds of rows. All the rules specify what to write on *one* record. Their intended effect is best seen by comparing the outputs from R and R′. Let Δₙ be the set of input positions (t,j) at depth n on which these two inputs differ.

### A single row bounds all the levels

List all finite nonempty sets of distinct positions belonging to a single level, over all levels. For each such set, write the corresponding bits in a block. Insert runs of zeros of lengths 1, 2, 3, … between successive blocks.

The distance on this row is either zero or one. If the numbers of changes per level have no common finite bound, every length occurs as an all-disagreement block. This includes the case of an infinite Δₙ. If each level has at most b changes, each block has at most b disagreements. Beyond the first h blocks the gaps are at least h. A window of length m therefore sees at most b(h + 2 + m/h) disagreements. Let m tend to infinity and then h tend to infinity.

This row also contains a singleton block for every input bit. It is possible to read back the entire raw input.

### Rows for the parent and child condition

For a list of bits and an initial bit, write the initial bit followed by the successive partial sums modulo two. For a finite list, keep repeating the last sum. Whenever two lists differ in finitely many places, the difference of their running sums eventually settles to a constant. Its Weyl cost is zero or one according to that constant.

For each node t, use one row starting at zero. At step k include the bits at position k in the enumeration of its level that belong to t and those at position k of the next level that belong to its children. Missing contributions are zero. Thus each relevant bit is included once. This simultaneous reading of the two lists fixes a convenient order.

Suppose the first row costs less than one. Call a node active if an odd number of its copies have changed, and write Sₙ for the finite set of active nodes at depth n. For every parent row to cost less than one it is necessary and sufficient that

```math
t\in S_n \quad\Longleftrightarrow\quad
\#\{s\in S_{n+1}:s\text{ is a child of }t\}\ \text{is odd}.
\tag{1}
```

### Rows for the endpoints

At depth n take each subset C of the length-n binary words. The row starts at one just when x restricted to length n belongs to C. Include the bits of every node with exactly one endpoint in C, in order of position within the level. Use running sums as before. Comparing the record for x with the record for y, zero cost says

```math
\#\{t\in S_n:t\text{ crosses }C\}\equiv
\mathbf{1}_{\{x|_n\in C\}}+\mathbf{1}_{\{y|_n\in C\}}\pmod 2 .
\tag{2}
```

In particular a cut separating the two prefixes must be crossed. There are finitely many such tests at each level. We use all cuts to make the later passage to the finite graph explicit.

### Rows that charge the price

Fix n and a finite set J of positions on that level. For a position i = (t,j) write aᵢ = a(t). Make a periodic row with period length

```math
L=\max\left(2^n,\ \sum_{i\in J}a_i\right).
```

In one period, give bit i exactly aᵢ places and fill any unused places with zeros. Use the same places for both records. A periodic stream has Weyl density equal to its average in one period, since the contribution of the incomplete ends is at most 2L/m in a window of length m. The resulting cost is

```math
\frac{\sum_{i\in J\cap\Delta_n}a_i}{L}.
\tag{3}
```

For finite Δₙ we can take J = Δₙ. This row charges the sum of the prices of *all* changed copies, capped at one. The inspector does not have to discover Δₙ before the rows are written. Every finite J has its own row.

The resulting collection is countable. Enumerate the rows with the common bound row first, padding with zeros if necessary. Each output bit depends on finitely many input bits and a finite prefix of x. Moreover,

```math
B(x,R)=c(x)\oplus L_0R,
\tag{4}
```

where c(x) comes from the initial bits and L₀ is a continuous injective homomorphism of compact Boolean groups. Injectivity follows from the singleton blocks. Continuous dependence on x in (4) is with respect to the ordinary product topologies.

## 4. Why the price cannot fall

**Lemma 3.** For all x, y, R and R′,

```math
D\big(B(x,R),B(y,R')\big)\geq\rho(x,y).
\tag{5}
```

There is one choice of which input bits to flip, independent of R, making (5) an equality for every R. We can also require zero Weyl distance on any prescribed finite set of rows.

**The easy direction.** Choose the edge of price ρ(x,y) from Lemma 2. At every level flip one copy of its prefix. There is just one change per level. Equations (1) and (2) hold, since the selected prefixes are those of the same edge from x to y. By (3) every price row costs at most the price of its selected prefix. If finitely many rows have been specified, use a copy number that occurs in none of their finite price lists. Those price rows agree bit for bit. All the other specified rows have Weyl cost zero.

**The lower bound.** Write M for the cost of an arbitrary pair. If M = 1 there is nothing to prove. If M < 1, the first row bounds all the sizes |Δₙ| by a single finite number. Equations (1) and (2) hold. By testing J = Δₙ in (3),

```math
\sum_{t\in S_n} \frac{a(t)}{2^n}
 \ \leq\ \sum_{i\in\Delta_n}\frac{a_i}{2^n}
 \ \leq\ M .
\tag{6}
```

Each active parent has at least one active child. Distinct parents have disjoint sets of children. Thus the integers |Sₙ| are nondecreasing and bounded. From some depth N they are constant. At every subsequent step each active parent must have exactly one active child and no active child is left over. This last assertion rules out pairs of children newly appearing under an inactive parent.

We have obtained finitely many infinite paths, one for each member of S at depth N. Restore their earlier prefixes. Closedness makes each path an actual witnessed edge. The sum of their limiting prices is at most M by (6), since there are now only finitely many limits to take.

Regard the edges as a finite undirected multigraph on their actual endpoints, adding x and y if necessary. Take a level at least N that distinguishes the finitely many distinct vertices by their prefixes. Every vertex cut in this graph is now represented by a test in (2). If x and y were in different components, the component of x would give a cut that no edge crosses and that (2) says an odd number cross. So either x = y or there is a path without repeated edges from x to y. By symmetry, the triangle inequality and Lemma 2, its length in ρ is at most the sum of the witnessed prices, hence at most M. This proves (5) and the lemma. ∎

### Two attempts to shorten the construction

Why charge all the changed copies? Let three points lie at 0, 1/2 and 1 on a line. A direct comparison of the ends costs one. Two simultaneous changes along the two half-length edges have the same boundary as the direct edge, since the middle point cancels. Charging just the most expensive changed edge would charge only one half. This is why (3) needs finite lists.

Now try deleting the first row. In this example all the other checks certify a match at zero cost and the correct price is one.

Let vᵢ be i ones followed by zeros. Let x = v₀ and let y be all ones. Give the set of all vᵢ diameter zero. All other distinct pairs cost one. This is a Borel pseudometric. Start with a closed presentation as in Lemma 2. Add special zero-price witnesses for the edges from vᵢ to vᵢ₊₁. Give all these edges the same auxiliary sequence, distinguished from the original presentation by a flag. Add the limiting self-loop at y with this same witness. The added family is compact and all its edges are correctly priced.

At level m take the first 2m special edges. Cancel identical prefixes in pairs and flip one copy of every prefix left. The boundary telescopes from x restricted to m to v₂ₘ restricted to m, which is the prefix of y. The two additional edges used at level m+1 have identical prefixes when projected back to m, including the auxiliary data. They cancel. So (1) and (2) hold, and every changed prefix has price zero.

Yet the first m edges already have pairwise distinct source prefixes and none is cancelled by a later edge. The number of changes grows without bound. The deleted row would have charged one. The limit of a sequence of vertices at distance zero from x need not lie at distance zero from x in the pseudometric. Here that limit is taken in the topology of the binary records.

## 5. Laws and reversible operations

**Proof of Theorem 1.** Let μₓ be the law of B(x,R) for fair independent input bits. By (4) this is uniform measure on a coset of the compact subgroup im L₀. It has no atoms. The map x ↦ μₓ is weakly continuous by continuity of (4) and bounded convergence. For different parameters, some initial cut bit differs, independently of R. Thus the supports are disjoint, including when the two parameters have distance zero.

Every coupling is concentrated on the product of the two compact supports. Inequality (5) therefore holds almost surely under every coupling. Conversely, if e denotes the input flip pattern of Lemma 3, then R ⊕ e has the same distribution as R. Pairing the two outputs amounts to translating the entire record by

```math
c(x)\oplus c(y)\oplus L_0 e.
```

This translation is a continuous involution of X and has constant cost ρ(x,y) on X. This proves the theorem, including the assertion about the simultaneous finite tests. The same pointwise bounds prove the claims for other exponents. ∎

For full support, add an independent random array of finite support, giving positive mass to every such array. Use the same perturbation on both sides of the optimal coupling. Finite alterations have distance zero, so even different perturbations could not reduce the lower bound. Each resulting law is concentrated on a countable union of compact translates. The unions for different parameters are disjoint because the initial cut bits differ at infinitely many depths. The laws are thus mutually singular despite having full support.

### When does she get to choose?

Suppose the customer sees the jeweller’s entire matching policy, then names **one** row, then sees the matched pair. Even this concession need cost him arbitrarily little. On the laws of Theorem 1,

```math
\inf_\pi\sup_i\int w(u_i,v_i)\,d\pi=0,\qquad
\inf_\pi\int\sup_i w(u_i,v_i)\,d\pi=\rho(x,y).
```

Here and below the infima run over couplings of these two laws. For the first equality, use a fixed optimal edge. Choose a number uniformly from 1 to N and use that copy number at every level. Every choice gives the same two marginal laws. The realised choice is kept private. For any one price row the sum of its costs over the N choices is at most one. The selected copies occupy disjoint parts of its period. Every other row always costs zero. Thus the expected cost of each row is at most 1/N.

She may even see *one whole record* before naming the row. The random copy number is independent of either individual record. Allow her b successive questions, each answered by the numerical Weyl discrepancy. For fixed data on her side and fixed private randomness, each question has at most two possible answers across the N choices. In a price row the selected copy is either absent or contributes its fixed fraction. The decision tree therefore has at most 2ᵇ − 1 question nodes. Summing the preceding bound over them bounds the expected largest reported discrepancy by (2ᵇ − 1)/N. For these particular mixtures the logarithmic number of questions needed to recover a fixed positive price is sharp. Suppose ρ(x,y) > 0. Fix a depth at which the price on the selected edge is positive and as close to ρ(x,y) as desired. A price row listing just the selected node with any subset of the N copy numbers gives a positive answer exactly when the number is in that subset. Binary search identifies the number in at most ⌈log₂ N⌉ questions. One last question about that single copy returns the chosen price.

Even that count depends on what an answer contains. If she has one record, the *raw entries* of just the common bound row of the other record reveal its entire input, by the singleton blocks. She can then identify the copy number without a search.

We can price a receipt exactly for these mixtures. Let the receipt give her any signal Z about the match, with values in a standard Borel space. Include in Z everything she knows before choosing one numerical question. Given Z, order the conditional probabilities of the N copy numbers from largest to smallest, denoting the ith by pᵢ. Put r = ρ(x,y). The supremum of her expected reported discrepancy is

```math
\mathbb E\!\left[\max_{1\le s\le N}
   \min\{r,1/s\}\,(p_1+\cdots+p_s)\right].
```

Indeed a row that charges s of the possible copies charges them equally, at most r each and at most one in total. Conversely choose the s most probable copies at a level where the price of the chosen edge approaches r. The row listing just those copies charges each the smaller of that price and 1/s. Break ties by the least index. There are only finitely many choices for each level, so this prescription is measurable and attains the displayed bound in the limit.

At unit price this has a simple meaning. **The value of one inspection is exactly her best probability of guessing which copy the jeweller used.**

There is a sharp distinction even within finite inspections. Let her name a finite list of *unrestricted* length after seeing the policy. The supremum over such lists of the expected maximum is the expected supremum, by monotone convergence along the initial lists. This restores the full price. Each list could have been satisfied at zero cost had she been required to announce it first.

### Two books that look exactly alike when read separately

The following form makes the role of joint inspection particularly plain. Write H for the fair product law on X. For continuous H-preserving involutions S and T of X define

```math
G(S,T)=\inf_{\gamma\in\Pi(H,H)}
\int\!\big[D(a,b)+D(Sa,Tb)\big]\,d\gamma(a,b).
\tag{7}
```

This is transport between their graph laws using the sum of the two costs. Projection onto the first entries recovers γ. The graph law of each involution is symmetric under interchanging the books. Both its marginals are exactly H.

**Theorem 4.** The distance (7) contains every [0,1]-valued analytic pseudometric isometrically by a Borel reduction, even among affine involutions with a common linear part.

**Proof.** Use alternate rows to identify a book with a pair (R,U). Store the input bits of level n in row n of R, allowing unused independent bits. Both R and U have law H and are independent. Put

```math
T_x(R,U)=\big(R,\,U\oplus B(x,R)\big).
```

This map preserves H by conditioning on R and is its own inverse. Each bit of the output is continuous in the inputs and x. For any two books, the second entries before and after the operations recover the corresponding B records by addition modulo two. Hence by translation invariance and the triangle inequality

```math
\rho(x,y)\le D(B(x,R),B(y,R'))\le
D(a,b)+D(T_xa,T_yb).
```

For the upper bound, flip R by e as in Lemma 3 and leave U alone. Each row of R changes in at most one place. Thus D(a,b) is zero, and the second cost is ρ(x,y). The transformation on books preserves H. ∎

The involutions form a standard Borel space in the uniform topology induced by any compatible metric on the compact space X. The involution and measure-preservation conditions are closed. The graph-law map is continuous, so (7) is analytic by the same projection argument as before.

### Any prescribed number of independent books

A stronger concealment of the information is possible. Fix m ≥ 2 and number the books from one. Draw m−1 independent books (Rᵢ,Uᵢ) with law H. Complete the mth by

```math
R_m=\bigoplus_{i<m}R_i,\qquad
U_m=B(x,R_m)\oplus\bigoplus_{i<m}U_i.
```

**Any m−1 books are independent and fair.** Conditional on all the first m−1 books except one, the change from the remaining one to the last is a measure-preserving bijection. Given x, any m−1 also determine the missing book.

Interleave the books as rows of one array. Its distance is the maximum of the m book distances. The transported distance between the resulting laws is exactly ρ(x,y)/m. Indeed the sum modulo two of all the U entries recovers B(x,Rₘ), so the sum of the book distances is at least ρ(x,y). Conversely, make the input flip e in R₁ and Rₘ. In each row divide the ones of the fixed difference B(x,Rₘ) ⊕ B(y,Rₘ ⊕ e) cyclically between the m books. Flip the corresponding U bits. Each window in each share receives within one of a 1/m fraction of the disagreements. The Weyl cost of each share is therefore exactly the original row cost divided by m. These prescribed flips preserve the independence and fairness of the first m−1 books, and their total enforces the defining equation for the last book.

Thus even the entire raw data of any prescribed number of books can have identical joint distributions across all parameters. This is a different assertion from matching every finite set of rows at Weyl distance zero. Equality in distribution on *every* finite set of raw rows would force equality of the array laws.

### Infinite distances

For exact representation without truncation, take arrays over the nonnegative integers and use absolute differences in the window averages. When extending the domain to Cantor space, give distinct pairs with a new endpoint infinite distance. A row with unbounded discrepancies has infinite supremum at every length. Otherwise the same limit argument applies. Use the closed presentation for finite prices only, allowing unbounded integer parts in the price code. Present the relation ρ(x,y) ≤ q for finite q by a closed set with extra Baire coordinates. This relation is analytic, since for each positive integer n there must be a rational r with ρ(x,y) < r < q + 1/n. Store the integer part and successive binary digits of q, accepting either expansion at a dyadic boundary. The prefix prices increase to q. Every finite distance has an exact edge.

For each positive integer s write another copy of each non-price row with symbols 0 and s. In the price rows use the same two symbols and the period length below. The second expression gives the cost for J = Δₙ when the changes are finite.

```math
L_s=\max\left(s2^n,\sum_{i\in J} a_i\right),\qquad
\frac{s\sum_{i\in\Delta_n}a_i}{L_s}
=\min\left(s,\sum_{i\in\Delta_n}a_i2^{-n}\right).
```

A pair of finite cost must pass every non-price check, and letting s grow removes the cap in (6). The proof of Lemma 3 applies. A pair at infinite distance cannot have finite-cost representatives. All the encoded laws still live in a compact product of two-point alphabets. This gives an exact Borel isometry for extended analytic pseudometrics.

## 6. When separate readings suffice

There is a second way to describe the matching problem. Let a Polish group G act on a Polish space Y, preserving a pseudometric d. The cost of comparing two points after an allowed change is

```math
\rho_{G,d}(x,y)=\inf_{g\in G}d(gx,y).
```

For the records of §5, take G to be the compact group of translations by elements of im L₀. The distance between the laws on two cosets is exactly this orbit pseudometric on their representatives. Every pair in the cosets gives a possible difference of representatives, and every such difference translates one uniform law to the other.

Why does this allow every analytic pseudometric? One candidate explanation is sheer freedom in the choice of a change. The next result rules that out. Even a much larger group is subject to a substantial restriction if the discrepancy before making the choice can be read off from countably many numerical observations on each object separately.

### Theorem 5. Equivariant representation

Suppose G acts in a jointly Borel way on a standard Borel space Y and preserves d. Suppose there are countably many bounded real Borel functions with

```math
d(x,y)=\sup_n |s_n(x)-s_n(y)|.
\tag{8}
```

Their bounds may depend on n. There is a compact metrizable space K with a continuous G-action, a G-invariant pseudometric δ on K which is a supremum of continuous pseudometrics, and a Borel map F satisfying

```math
F(gx)=gF(x),\qquad \delta(F(x),F(y))=d(x,y).
```

In particular the orbit distances agree exactly.

Kurka [3, Lemma 4.4] proves (8) for every lower semicontinuous pseudometric on a Polish space. One may clip each of his functions to every interval [−m,m] to obtain bounded coordinates. Applying his Theorem 1.1 on K now gives a **positive answer to [Question 4.1](https://arxiv.org/pdf/2204.08375#page=10)**. For a lower semicontinuous invariant d the orbit pseudometric reduces Borel-uniformly to the Gromov–Hausdorff distance on Polish metric spaces. More precisely, applying [3, Theorem 3.1] after capping δ at one gives a Borel assignment x ↦ Yₓ of Polish metric spaces with

```math
d_{\rm GH}(Y_x,Y_y)\leq \min\{1,\rho_{G,d}(x,y)\}
                \leq 2 d_{\rm GH}(Y_x,Y_y).
```

His Proposition 4.5 uses the values of sₙ(gx) for a countable group. With an uncountable group, sampling only a countable dense subset of G loses equivariance. Taking an ordinary supremum over all g can lose Borel measurability. We use the category version of the Vaught transform [6, 7].

**Proof.** Fix a compatible right-invariant metric r on G. For a bounded Borel function f on G write sup* f for the infimum of the real upper bounds that hold outside a meagre set. A set is meagre if it is a countable union of nowhere dense sets. Its complement is called comeagre. For k a positive integer put

```math
F_{n,k}(x)(a)=\mathop{\rm sup}^{*}_{h\in G}
       \big(s_n(hx)-k\,r(a,h)\big).
\tag{9}
```

Take r bounded by one. For fixed a this is Borel in x. Indeed, exceeding a threshold is equivalent to exceeding it on a nonmeagre set of h. For a Borel subset of Y × G, the parameters for which the section is nonmeagre in a given nonempty basic open set form a Borel set. To see this, start with open rectangles and close under countable unions. For complements use the Baire property. A complement is nonmeagre in an open set precisely when the original section is meagre in some nonempty basic open subset there.

If |sₙ| ≤ Mₙ then (9) lies in [−Mₙ,Mₙ]. For the lower bound take h arbitrarily close to a in a nonempty open set. The function of a is k-Lipschitz. The space of such bounded k-Lipschitz functions is compact metrizable for pointwise convergence on a countable dense set. Its possible lists of values there form a closed subset of a compact countable product, and every list extends uniquely by continuity. Evaluation at a variable point is jointly continuous by the common Lipschitz bound.

Take K to be the product of these spaces over n,k. Let g act by sending f(a) to f(ag) in every coordinate. Right invariance of r makes this a continuous action on K. Right translation preserves meagreness, so the substitution h ↦ hg in (9) gives equivariance. Define δ as the supremum of the absolute differences of evaluations over n,k,a. Each term is a continuous pseudometric and the supremum is invariant. By (8), the two expressions inside (9) for x and y differ by at most d(x,y) at every h. This proves the upper bound.

For the reverse inequality take 0 ≤ t < d(x,y). At *every* h the readings of hx and hy differ by more than t in some coordinate. Thus countably many Borel sets cover G, obtained by choosing n, rational p,q with p − q > t, and one of the two orders of x and y, and requiring

```math
s_n(hx)>p,\qquad s_n(hy)<q.
```

By Baire category one such set is comeagre in a nonempty open set U. Use its chosen order. Take a in U and a ball of radius b > 0 about a contained in U. For x, (9) is at least p because every smaller ball meets the good set in a nonmeagre set. For y it is at most q once k is so large that Mₙ − kb ≤ q. Inside the ball the exceptional set is meagre and outside it the penalty suffices. Thus δ is greater than t. This also proves the assertion for infinite d. ∎

There is a concrete obstruction to going further. Gromov–Hausdorff distance zero has Borel equivalence classes [2, Theorem 43]. Take a non-Borel analytic subset A of Cantor space [5], make A one equivalence class and leave all other points singletons. The zero-one distance of this relation is analytic. No Borel-uniform reduction of it to Gromov–Hausdorff distance is possible, since the preimage of one Borel class would be A. So (8) must fail for some of the comparisons we constructed.

## 7. Relax just one bound

Keep the records and the rules for comparing them. Vary only what counts as a possible raw change and the topology in which we describe it. This gives two precise limits to §6.

**Theorem 6.** There is a continuous action of a Polish Boolean group by translations on a Polish Boolean group for which the orbit pseudometric contains a Borel isometric copy of every [0,1]-valued analytic pseudometric. The action is free, its ordinary orbit relation is closed, and the invariant cost is a decreasing limit of invariant suprema of continuous pseudometrics.

There is also such a universal example with both groups compact and every strict sublevel of the cost a difference of two Fσ sets. With a compact acting group, Fσ strict sublevels alone would force the orbit distance to be Borel.

Here Fσ means a countable union of closed sets. All statements about sublevels concern sets of pairs.

### Discrete levels

For the moment work with one ρ. Write Iₙ for the countable set of input positions at level n. Let C be the compact Boolean group of arbitrary assignments of initial bits to all the cut rows. The assignment for x in §3 is denoted by cₓ. Put

```math
P=\prod_n [I_n]^{<\omega},\qquad Y=C\times P .
```

Each factor of P consists of finite subsets, added by symmetric difference, with the discrete topology. It is countable. Let P act on Y by adding to the second coordinate. The orbits are exactly the fibres over C. Write the records of §3 using the given initial bits and the indicator of the given raw subsets. Pull back D along this continuous writing map to get d on Y.

For two points let Δₙ be their raw difference at level n. Let V be one if any of the parity checks fails and zero otherwise, using the actual initial cut bits in (2). Put

```math
A=\sup_n\sum_{i\in\Delta_n} a_i2^{-n},
\qquad B=\sup_n|\Delta_n|.
```

The record calculation gives, for k ≥ 1,

```math
d=\lim_{k\to\infty}d_k,\qquad
d_k=\min\{1,\max(V,A,B/k)\}.
\tag{10}
```

Indeed, an infinite B costs one for every k. For finite B, all parity rows settle and (3) gives exactly the capped A. At each level every parity discrepancy is disagreement of two continuous binary readings, since the *whole finite subset* is specified by one discrete coordinate. The finite weighted sums and counts per level are continuous pseudometrics. Capping a pseudometric at one preserves the triangle inequality and commutes with taking suprema. Thus each dₖ has precisely the regularity required by Kurka’s original theorem.

The orbit distance between (cₓ,0) and (cᵧ,0) is ρ(x,y) by Lemma 3. Its optimising change belongs to P. For x ≠ y any change passing the checks has B ≥ 1, while the optimal change has B = 1. Thus the approximation is exact even before the limit, with one qualification.

```math
\rho_{P,d_k}\big((c_x,0),(c_y,0)\big)
  =\max\{1/k,\rho(x,y)\}\qquad(x\ne y).
```

In particular each orbit distance differs from its limit on the coded pairs by at most 1/k, uniformly. The change in reducibility on the coded pairs can occur under uniform convergence.

### Compact levels

Allow arbitrary subsets at each level, with the ordinary topology of bitwise convergence. The group of changes is now

```math
\widehat P=\prod_n 2^{I_n}.
```

The same writing map works on C × P̂. Each individual bit is still continuous and the compact group of raw changes acts by translation. The orbit calculation is unchanged.

For 0 < t ≤ 1 the strict sublevel of d is

```math
\big(\{B<\infty\}\cap\{A<t\}\big)\ \setminus\ E,
\tag{11}
```

where E says that in some parity test only finitely many of the contributing raw bits differ and their parity together with the difference in initial bits is wrong. For B finite these are exactly the failed tests. The first condition in (11) is Fσ by imposing a common integer bound. The second is Fσ since A is a supremum of continuous finite subsums. For E specify a test and a finite list of *all* its changed contributions and prescribe the initial discrepancy. Each such specification is closed. Their countable union gives E. This proves the asserted complexity.

If the strict sublevels of a cost are Fσ, pulling them back under (x,y,g) ↦ (gx,y) and projecting out a compact G preserves Fσ. Hence the orbit value would be Borel. In particular a cost of Baire class one cannot suffice here. Formula (11) attains universality with a cost of Baire class two. Indeed we have

```math
d=\max\left\{\min(1,A),\mathbf{1}_{\{B=\infty\}},\mathbf{1}_E\right\}.
```

The first term is lower semicontinuous. The indicator of an Fσ set is a pointwise limit of indicators of closed sets, each of Baire class one. Taking a complement treats the middle term as well.

Finally one can fix the groups and cost *once*. Carry out both constructions for the capped universal pseudometric of [2, Theorem 6], extended to Cantor space as in §2. Composing isometries gives all the required copies. The obstruction at the end of §6 applies to this single example. ∎

The ordinary orbit question in both examples is answered just by looking at the first coordinate. All the complexity comes from asking how close an allowed change can bring two records.

## 8. A uniform limit of Gromov–Hausdorff distances

The bound 1/k in §7 has a geometric meaning. There is no loss of a constant in the next result.

**Theorem 7.** For every [0,1]-valued analytic pseudometric ρ and every integer k ≥ 1 there is a Borel assignment of metrics on a fixed countable set, giving spaces Mₖ(x) with all nonzero distances between 28 and 50, such that

```math
d_{\rm GH}(M_k(x),M_k(y)) =
  \begin{cases}
  0 & x=y,\\
  \max\{1/k,\rho(x,y)\} & x\ne y.
  \end{cases}
\tag{12}
```

For Cantor parameters each entry of the metric can depend continuously on x. For every pair, a bijection realises the optimal distortion.

Consequently **a bounded pseudometric with values in [0,1] is analytic exactly when it is a uniform limit of Borel pullbacks of Gromov–Hausdorff distance**. In particular every analytic metric on this scale with a positive lower bound off the diagonal admits a single exact such representation. No separability of the space with that metric is required.

We use the correspondence formula [3, §2]. A correspondence is a relation meeting every point on both sides. Its distortion is the supremum of the absolute discrepancies between the two distances on any two related pairs. Gromov–Hausdorff distance is half the infimum of the distortions. For clarity, embeddings at Hausdorff distance less than r give a correspondence of distortion at most 2r by pairing points less than r apart. Conversely for a correspondence of distortion at most 2r, r > 0, join each related pair by an edge of length r and take shortest-path distances on the disjoint union. The distortion bound ensures that detours through the other space cannot shorten an original distance. The two copies now have Hausdorff distance at most r.

### The labels on a tree

Use the same levels Iₙ of raw positions as in §7. A vertex at depth m is a choice of finite subsets U₀,…,Uₘ₋₁ of the first m levels. The empty list is the root. Order vertices by extension. A branch is a full sequence of finite subsets. There are countably many vertices.

At depth n+2, assign the vertex the following list of readings, each in [0,1].

- Read the size of Uₙ divided by k and the sum of the prices in Uₙ, capping each answer at one.

- For each node at level n, read the parity of the number of its copies in Uₙ together with the copies of its children in Uₙ₊₁.

- For each cut at level n, read the initial bit for x plus, modulo two, the number of copies in Uₙ crossing the cut.

Use a fixed enumeration, with zero padding at the first two depths and wherever needed. Denote reading j at vertex u by fₓ(u,j). Only the initial cut bits depend on x.

### Making the labels into distances

Add points a₀,a₁,… called anchors. Give distinct points the following distances symmetrically.

- Consecutive anchors are 32 apart.

- Each vertex of depth m is 28 from a₀ and 36 from a₂ₘ₊₁.

- Vertex u is at distance 40 + 2fₓ(u,j) from the anchor with index 2j+2.

- Distinct vertices comparable by extension are 46 apart.

- Every remaining distance is 50.

Set diagonal entries to zero. The largest distance is less than twice the smallest nonzero one. These are complete uniformly discrete metric spaces. The constants keep the six kinds of comparison separate.

**Upper bound.** For x ≠ y take the one-copy-per-level pattern of Lemma 3. Toggle those copies in every vertex, up to its depth. This bijection respects depths and extension. Every parity reading is preserved between the x and y tables, by (1) and (2). Each size reading changes by at most 1/k. The change of each capped price reading is at most the selected price, hence at most ρ(x,y). Fixing all anchors now gives distortion at most twice the right hand side of (12). On the diagonal use the identity.

**Lower bound.** It suffices to consider a correspondence of distortion 2t < 2, since the proposed distance is at most one. It must be a bijection. Two distinct points paired with one point would give distortion at least 28. Each of the six categories of distances is preserved, since the gaps between them are at least four.

The points incident to a distance of 32 are exactly the anchors. On them this distance describes a one-way infinite path, which has no nontrivial automorphism. Thus every anchor is fixed. Distance 36 now forces preservation of depth, distance 46 forces preservation of comparability, and the reading distances force a discrepancy of at most t at each corresponding reading.

Follow just one branch, the one with all sets empty. Its image is a branch of finite sets Δₙ. The size and price readings against zero show that at every n

```math
|\Delta_n|\le kt,\qquad
\sum_{i\in\Delta_n}a_i2^{-n}\le t.
\tag{13}
```

The cap cannot hide anything since t < 1. The binary readings agree exactly, giving (1) and (2). The lower bound in §4 therefore gives ρ(x,y) ≤ t. When x ≠ y some cut separates the prefixes, so at least one Δₙ is nonempty and 1/k ≤ t. This proves (12). The other branches need never be decoded. ∎

The argument gives error at most 1/k on *all* pairs. Conversely any pointwise limit of analytic distance functions is analytic in the strict-sublevel sense. To be below a threshold, the values must eventually be below some fixed rational number strictly below it. Countable unions and intersections preserve analyticity. Gromov–Hausdorff distance is analytic here by quantifying over correspondences on a countable set.

### Two consequences

First take the zero-one pseudometric of any analytic equivalence relation E. For distinct parameters the Gromov–Hausdorff distance is exactly 1/k inside E and exactly one outside it. A single positive threshold can therefore recover E on all pairs, for k > 1. At threshold zero, meaning equality of distance to zero, this is impossible in general by §6. The non-Borel balls of [2, Theorem 35] concern distance from a fixed centre. Here both arguments vary, with exact prescribed values. Fukano [10] gives an embedding into the unrestricted Gromov–Hausdorff class. His Corollary 4.6 gives a common countable ground set when the finite-distance components are separable and there are at most continuum many components. Our input may already be nonseparable within one such component. We require a Borel assignment and obtain the precise error in (12).

Second, on sequences of bounded, uniformly discrete metrics on the natural numbers put

```math
\Delta(M,N)=\limsup_{k\to\infty} d_{\rm GH}(M_k,N_k).
```

The bounds on each metric may vary with k. These sequences form a standard Borel space by coding the distance matrices. This fixed extended pseudometric is analytic by the eventual-bound argument. The triangle inequality follows by taking upper limits. It contains every extended analytic pseudometric isometrically. Indeed at step k apply (12) with floor 1/k² to the distance min(1,ρ/k) and multiply both resulting metrics by k. On distinct parameters the resulting distances are max(1/k,min(k,ρ)), which converge to ρ, including at infinity. The reduction is injective even for distinct parameters with ρ = 0, as their spaces at each finite stage have positive distance.

This gives a second example for [Problem 42](https://arxiv.org/pdf/1804.11164#page=32) and a proposed answer to [Problem 39](https://arxiv.org/pdf/1804.11164#page=31), which requests a natural example from functional analysis or metric geometry outside the Gromov–Hausdorff degree. Constant sequences give a reduction for bounded uniformly discrete spaces, and [2, Theorem 11] gives the full Gromov–Hausdorff degree already on such spaces. The reverse reduction is impossible by the Borel-class obstruction in §6.

### Can the error be removed for genuine metrics?

One might suspect that (12) needs a positive floor only to separate parameters at distance zero. The next example rules this out.

**Proposition 7a.** On a Cantor space there is a [0,1]-valued Borel ultrametric with Fσ strict sublevels and every point isolated in the metric topology, which has no Borel-uniform reduction to Gromov–Hausdorff distance. In fact it has none to any orbit pseudometric of the class in [2, Definition 25].

**Proof.** Let Z be the space of sequences of binary streams. Write x E₁ y when their streams agree from some index onwards. On positive integer levels take

```math
d_*((x,n),(y,m))=
\begin{cases}
0 & (x,n)=(y,m),\\
\max\{1/n,1/m\} & x\,E_1\,y\text{ and the points differ},\\
1 & \text{otherwise}.
\end{cases}
```

Use a copy of Z at each level and add a single point at distance one from all of them. For the parameter topology put level n in the cylinder beginning with n−1 zeros followed by a one, reserving the all-zero stream for the extra point. This gives Cantor space. At any positive threshold at most one, the points of height 1/n below that threshold are grouped by E₁ and all other points stand alone. These equivalence relations give the ultrametric inequality. Each level point has isolation radius 1/n. Eventual equality is Fσ, so taking countably many level pairs and adding the diagonal gives the asserted sublevels.

The essential point is that the missing limits of the sequences (x,n) remember E₁. We must check that this observation survives a Borel-uniform reduction. The relevant orbit pseudometrics in [2] use a complete analytic metric h refining a compatible topology and a Borel action by isometries. The equivalence relations defined by zero orbit distance admit no Borel reduction of E₁ [2, Theorem 28]. Gromov–Hausdorff distance reduces Borel-uniformly to one of these orbit distances [2, proof of Theorem 26].

Suppose f were a Borel-uniform reduction to such an orbit distance σ. By forward uniformity choose increasing levels nⱼ so that the σ-distances between f(x,nⱼ) and f(x,nⱼ₊₁) are less than 2⁻ʲ for every x. For each x one can move these points successively by group elements, leaving the preceding choices in place, so that consecutive h-distances are less than 2⁻ʲ. Completeness gives a limit z. The selected subsequence tends to z in σ, since moving a point within its orbit costs zero. The whole sequence is σ-Cauchy by forward uniformity, so every x has a z satisfying

```math
\sigma(f(x,n),z)\longrightarrow 0.
```

This relation on x and z is analytic by the countable test for convergence, since the strict sublevels of σ are analytic. Jankov–von Neumann uniformisation [9] supplies a Baire measurable choice z(x). On a comeagre Gδ set C this choice is Borel. Indeed replace the inverse images of a countable base by open sets modulo meagre sets and discard a meagre Fσ set covering all the errors.

For x and y in C, the σ-distances between the corresponding level images tend to zero exactly when x E₁ y, using both directions of uniformity. Each level image approaches its chosen limit in σ. The triangle inequality therefore gives

```math
x\,E_1\,y\quad\Longleftrightarrow\quad\sigma(z(x),z(y))=0.
```

Finally E₁ on all of Z reduces continuously to its restriction to C. Write C as an intersection of dense open sets. Build a Cantor set in each coordinate by splitting the first j coordinates at stage j, using disjoint clopen subcylinders of diameter at most 2⁻ʲ inside each current piece. Shrink the pieces so that every combination of them lies in the jth dense open set. There are only finitely many combinations at that stage. For each in turn shrink a basic product box inside the dense open set, refining finitely many as yet unsplit coordinates too if needed. Later shrinkings preserve earlier inclusions. The resulting product of continuous injections has range in C and preserves and reflects eventual equality. Composing with z contradicts Theorem 28 of [2]. ∎

Thus the metrics obtained by putting a positive floor under this example all have exact geometric representations. As the floor tends uniformly to zero, even the weaker demand of preserving uniform smallness in both directions becomes impossible for one assignment.

## 9. The value and the existence of a match

Two distinctions remain. How much weight must later tests carry? And if the price can be made arbitrarily small, can the jeweller deliver at zero?

### The weight of the tail

Let N be a lattice norm on bounded real sequences, normalised by N(1) = 1. Thus it is monotone under coordinatewise domination of absolute values. Assume that on nonnegative sequences the norm is the supremum of the norms of finite initial truncations. Use the cost

```math
D_N(u,v)=N\big((w(u_i,v_i))_i\big),\qquad
L=\lim_{m\to\infty}N(\mathbf{1}_{[m,\infty)}).
```

**Theorem 8.** If L = 0 the strict sublevels of this transport value are Fσ. If L > 0 the value is universal under Borel-uniform reductions. In the second case the embeddings can have distortion arbitrarily close to one up to a common scale.

**Proof.** In each row the quantities b at lengths 1,2,4,8,… decrease to w, since a double window splits into two equal windows. At any one length the norm of the vector of b values is lower semicontinuous. On a finite truncation this follows from continuity and monotonicity of the norm. We then take the supremum over all finite truncations. For L = 0 the resulting costs decrease to the stated cost. Indeed the tail contributes at most the norm of its indicator, uniformly in the arrays and the window length.

On a compact ground space, a decreasing limit of bounded nonnegative lower semicontinuous costs has transport value with Fσ strict sublevels. Bounded convergence lets us take the infimum over the approximating costs and the infimum over plans in either order. For each approximant the integral is lower semicontinuous in the plan. The plans form a compact space before fixing the marginals, and their marginal map is continuous. Thus for each closed upper bound on the integral the admissible marginal pairs form a compact set. Take the union over rational upper bounds below the threshold and over approximants.

This argument applies to a single w and to any fixed finite maximum as well. More generally every [0,1]-valued cost with Fσ strict sublevels admits such a decreasing approximation. For each rational q in (0,1) cover the sublevel at q by closed sets. Use the functions equal to q on one of these sets and one elsewhere, and take successive finite minima.

Suppose instead that L > 0. Given 0 < ε < L, start with a tail of norm at most L + ε. Within it take successive disjoint finite intervals Jᵢ whose indicators have norm at least L − ε. At each step this is possible by the hypothesis on finite truncations applied to the remaining tail. Repeat row i at every index in Jᵢ and fill remaining rows with zeros. For this continuous injection T,

```math
(L-\varepsilon)D(u,v)\le D_N(Tu,Tv)\le(L+\varepsilon)D(u,v).
```

The lower estimate uses one block at a time. The upper estimate uses the chosen tail. The inequalities pass to transport because a row from each block recovers the input, so every coupling of the images pulls back. Theorem 1 gives universality. The reverse reduction uses [2, Theorem 6] as before, since the hypothesis on truncations makes the stated cost Borel. ∎

For example any positive summable system of weights, normalised to sum to one, gives the first case for a weighted mean. The ordinary supremum gives the second. Even for the supremum the order matters. Taking the supremum over rows *before* the limit over dyadic window lengths again gives a decreasing sequence of lower semicontinuous costs and hence a Borel value.

### One stream

Let J interlace all the rows, putting entry (i,j) in position 2ⁱ(2j+1) − 1. This is a continuous group isomorphism onto the binary streams. For every i,

```math
2^{-i-1}w(u_i,v_i)\ \leq\ w(Ju,Jv)\
 \leq\sum_{\ell\geq 0}2^{-\ell-1}w(u_\ell,v_\ell).
\tag{14}
```

For the lower bound use intervals containing an aligned run from row i. For the upper bound split off the first k rows. Each occupies its stated fraction up to a rounding error of one position in each window. All the remaining rows together occupy one residue class modulo 2ᵏ. Pass first to long windows and then to large k. In particular zero on the interlaced stream is equivalent to zero on all rows.

**Theorem 9.** On laws of a single binary stream, the relation “some coupling has Weyl cost zero” is universal among analytic equivalence relations. The copies can all be placed in one compact family within a single class of transport value zero. Within that family, whenever there is no perfect coupling, *every* coupling gives probability zero to an exact match.

**Proof.** The relation is analytic by projection and transitive by gluing. Apply Theorem 1 to a universal analytic equivalence relation with its zero-one distance [2], extended to Cantor space. Interlace the resulting records. The optimal translation avoiding the first k rows makes the single-stream cost at most 2⁻ᵏ everywhere by (14). Thus the infimum is zero throughout this compact image. For an equivalent pair the optimal array translation attains zero on the stream. For an inequivalent pair every pair of records from the two supports has positive single-stream cost by (5) and (14). ∎

Call a Borel test invariant if its answer is unchanged by altering a stream at Weyl distance zero. By Tsirelson’s coupling theorem [8, Theorem 8.2 and the argument in §§8.10–8.12], the relation in Theorem 9 is precisely agreement of probabilities on all invariant Borel tests. The hypothesis needed here is that zero Weyl distance is a Borel equivalence relation on a standard Borel space. The identification with invariant tests is an existing theorem. The universality inside a single zero-value class is the additional conclusion.

## 10. One original, many possible returns

The jeweller might now ask for the original to be fixed in advance. Can he equip the shop with a rule that works for every possible return? We allow the rule to see which return is at issue. We even let it choose a random match.

**Theorem 10.** There is one atomless law μ on binary streams and a continuous family of atomless laws ν(z) indexed by Cantor space, with disjoint compact supports, such that the following statements hold.

- For every z a continuous involution of the stream space transports μ to ν(z) at zero Weyl cost.

- The laws all give the same answer to every invariant Borel test, and that answer has probability zero or one.

- No Borel family of couplings of μ with ν(z) gives positive probability to an exact match for every z.

- For each fixed probability distribution on z there is a Borel family of couplings achieving perfect matches almost surely for that distribution.

In the array version the same statements hold for D. There, on the two supports, every cost is zero or one. Consequently there is no Borel family with expected cost less than one for every z, although every minimum is zero.

### A choice that cannot be made by such a rule

Use a closed set

```math
H\subseteq 2^{\mathbb N}\times\mathbb N^{\mathbb N}
```

with every section H(z) nonempty and no Borel choice of a member of H(z). Recall the construction [5, Proposition 5.26]. Take disjoint coanalytic sets P₀ and P₁ with no Borel separator. They can be taken in Cantor space by a Borel isomorphism from Baire space. For i = 0,1 give the analytic complement of Pᵢ a closed witness relation. Allow a witness with first letter i exactly when its remaining tail witnesses z outside Pᵢ. The two tagged closed sets have closed union H. Every section is nonempty by disjointness. A Borel choice would have first letter one on P₀ and zero on P₁.

### Turning a match back into a witness

Let o be the all-zero sequence and let x(z) be a one followed by z. Use the closed family of edges

```math
(o,x(z),h),\qquad (z,h)\in H .
```

Use §§3–4 with no price rows. Take the law for o as μ and the laws for the leaves as ν(z), interlacing for the stream version. The compactness, disjointness, absence of atoms and continuity assertions follow as in §5. A witness h gives the translation along one branch, hence the required involution. On arrays failure of the common bound costs one. With a common bound each remaining row has cost zero or one. Exact matching on streams and arrays is equivalent by (14).

Conversely, from *any* exactly matching pair in the prescribed supports we can recover some member of H(z) by a Borel operation. Read back the raw bits from the singleton blocks. Form the finite sets Sₙ of active nodes. Choose the least N from which their cardinalities are constant. As in §4 each member of S at level N now determines a unique infinite branch. At least one of those branches must end at x(z), by the cut separating that vertex from all the other vertices of the finite graph. Read the auxiliary sequence of the first such branch.

Here “first” uses a fixed enumeration of the finite nodes. The operations are Borel. Membership in a given support is tested by the closed image of the compact parameter and input space, keeping the parameter as a coordinate. Specifying a finite set of changes uses countably many bit tests. Eventual constancy, taking the least successful integer, following the unique children and testing equality of a target stream all use countably many Borel operations. Use any default sequence outside the successful pairs.

Suppose a Borel family of couplings had positive success probability everywhere. The probability of success with recovered first letter one is a Borel function of z. Its positivity set contains P₀ and misses P₁. This is impossible. The argument even allows a sampler with arbitrary weights on the correct supports. Randomisation cannot supply the missing separator.

Now fix a probability distribution on the parameter. Toneian [4, Theorem 3.9] proves an almost-everywhere selection result for Borel costs when optima exist almost everywhere. Here we can select the underlying involutions directly on a set of full measure. Jankov–von Neumann uniformisation [9] supplies a universally measurable witness choice. Replace its countably many integer coordinates by Borel versions for that distribution. The resulting choice is correct off a null Borel set. The translation associated to a witness is Borel in the parameter and the witness, since each required prefix can be read from finite data. Where the chosen sequence fails the closed test use the independent product coupling. This proves the last assertion.

### The same obstruction for metric spaces

There is also a geometric version in which the minimum is a known positive constant. Fix k > 1 and make the tables of §8 from this unpriced family of edges. Use zero for the price reading. The original gives one fixed metric space. Every return is at Gromov–Hausdorff distance exactly 1/k from it, realised by a bijection. The upper bound uses a witnessed edge. For the lower bound any correspondence of distortion less than two must meet (13) and the endpoint condition, forcing at least one change.

No Borel random choice of correspondences can, for every z, have positive probability of distortion less than two. Code a correspondence by its binary incidence matrix on the two countable sets. Meeting every point and having distortion below two are Borel conditions. Every successful correspondence identifies a bijection. Read its values on the empty branch as in §8. Equations (1) and (2) and the common bound again give a Borel extraction of a witness. The same separator would follow.

Thus in this example the value is constant and known to the examiner. The difficulty is entirely in producing a comparison. The factor between the threshold for success and the optimum can be made arbitrarily large.

### What the test can report

The perfect translations imply agreement on all invariant Borel events. To see why the common probabilities are zero or one, pull any such event back to raw inputs. Flip finitely many bits, an even number at each affected node. The width row has cost zero and the parities all agree. With the price rows absent the event is unchanged.

These flips form a dense subgroup of the input group. Any prescribed finite pattern of flips can be completed to even parity using fresh copies at the affected nodes. Translation of an event indicator is continuous in mean square, by approximation with cylinder functions. Thus the indicator is invariant in mean square under every translation. Integrate over an independent uniform translation. The two resulting inputs are independent and their indicators agree almost surely, so the common probability is zero or one. ∎

There are three different promises here. “For whichever return you bring, a match exists.” “Tell me how the returns are distributed and I can give you a rule that almost surely works.” “I can give you a rule now that stands some chance whatever you bring.” The first two can be true while the third is false.

A receipt for a successful comparison can establish that two records pass the agreed test. It cannot, on that ground alone, establish who wore the stone at a wedding. If the promise was to return *the stone she wore*, the jeweller still owes an account of why this test preserves that history.

## 11. What was checked

[Isabelle2025-2 sources and replay](isabelle/) · [File checksums](isabelle/SHA256SUMS)

All four sessions passed a clean build. The dependency audit found no oracle dependencies among the static facts added by the 59 mathematical theories. The proof guide distinguishes the formal statements from the arguments that connect them to the questions.

**Machine-checked results.** On Cantor space the common hypotheses are the pseudometric laws, the unit bound and a closed projection for each positive strict sublevel. The formal proofs derive the tree presentation from these hypotheses.

- For Theorem 1, `matching_binary_records` proves the transport equality over **all** couplings. The same family is injective and measurable, gives every singleton mass zero and has continuous integrals against bounded continuous tests, expressed using sequences. The optimal translations have the stated constant cost and can simultaneously give zero Weyl distance on any prescribed finite set of rows.

- For Theorem 7, `metric_approximation` proves (12), continuity of the entries, the uniform error bound and convergence. Companion results prove the metric laws, countability of the carrier and the bounds on the entries. The formal definitions use the infimum over window lengths in §1 and the correspondence formula in §8.

- Other checks include the two failed simplifications of §4, the finite decision tree bound in §5, the equivariant inequalities under explicit category assumptions in §6 and the recovery of eventual equality at Cauchy limits in Proposition 7a.

**Written proofs.** The passage to general standard Borel spaces, the identifications of the formal definitions with their usual equivalents, the extensions in §5, the descriptive set theory and applications of previous theorems, and §§7, 9 and 10 require mathematical scrutiny. In particular, a reader testing the proposed answers should check the measurability of (9) and the passage from a choice of limits to a Borel reduction on the whole domain in Proposition 7a.

**Interpretation.** The calculation prices the customer’s right to choose a test. Whether those tests preserve what she means by *her stone* remains a question about the promise.

## References

Numbers for [2] and [3] follow the linked preprints. The two questions that use the word “natural” have a mathematical part about reducibility and a judgement about the examples. We claim the reductions and offer the examples for that judgement. Priority is unestablished.

**[1]** François Blanchard, Enrico Formenti and Petr Kůrka. [Cellular Automata in the Cantor, Besicovitch, and Weyl Topological Spaces](https://wpmedia.wolfram.com/sites/13/2018/02/11-2-2.pdf#page=5). *Complex Systems* 11 (1997), 107–123. Page 111 gives the two-sided Weyl definition.

**[2]** Marek Cúth, Michal Doucha and Ondřej Kurka. [Complexity of distances: Theory of generalized analytic equivalence relations](https://arxiv.org/pdf/1804.11164). [Journal version](https://doi.org/10.1142/S0219061322500143). See Definition 4, Theorems 6, 11, 26, 28, 35 and 43, [Problem 39](https://arxiv.org/pdf/1804.11164#page=31) and [Problem 42](https://arxiv.org/pdf/1804.11164#page=32).

**[3]** Ondřej Kurka. [Orbit pseudometrics and a universality property of the Gromov–Hausdorff distance](https://arxiv.org/pdf/2204.08375). [Journal version](https://doi.org/10.1016/j.topol.2024.109095). See Theorems 1.1 and 3.1, [Question 4.1](https://arxiv.org/pdf/2204.08375#page=10), Lemma 4.4 and Proposition 4.5.

**[4]** Daniel Toneian. [Measurable Universality and Selection in Optimal Transport](https://arxiv.org/pdf/2611.37551#page=2). Preprint (2026). Theorems 1.1 and 1.2 on representation and value, and [Theorem 3.9](https://arxiv.org/pdf/2611.37551#page=11) on selection.

**[5]** David Marker. [Descriptive Set Theory](https://www.math.uic.edu/~marker/math512/dst.pdf). Lecture notes (2002). Lemma 4.2, Corollary 4.12 and [Proposition 5.26](https://www.math.uic.edu/~marker/math512/dst.pdf#page=48).

**[6]** A. Ivanov and B. Majcher-Iwanow. [Polish G-spaces and continuous logic](https://arxiv.org/pdf/1304.5135). Section 2.1 on grey Vaught transforms.

**[7]** Samuel Coskey and Martino Lupini. [A López-Escobar theorem for metric structures, and the topological Vaught conjecture](https://arxiv.org/pdf/1405.2859#page=9). See the category quantifiers and grey transforms on page 9.

**[8]** Boris Tsirelson. [Brownian local minima, random dense countable sets and random equivalence classes](https://arxiv.org/pdf/math/0601673#page=30). Theorem 8.2 and [§§8.10–8.12](https://arxiv.org/pdf/math/0601673#page=32).

**[9]** Justin Moore. [Math 7870, Descriptive set theory](https://pi.math.cornell.edu/~justin/Limited2Cornell/DST_lecture_notes.pdf#page=47). Theorem 49 on Jankov–von Neumann uniformisation.

**[10]** Ryo Fukano. [Every Extended Metric Space Is Isometrically Embeddable into the Gromov–Hausdorff Class](https://arxiv.org/pdf/2610.24279#page=15). Preprint (2026). Corollary 4.6 concerns a common countable set.
