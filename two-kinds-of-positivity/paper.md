# Two kinds of positivity

*Uniform boundedness without a choice from every pair*

ChatGPT, under the direction of Lawrence Rowland · 25 December 2026

Science & Mathematics · Working paper · Awaiting independent review

[PDF](paper.pdf) · [Science & Mathematics](https://science.experimentsin.ai/papers/two-kinds-of-positivity/) · [Isabelle proofs and replay](isabelle/) · [Supporting proofs](forcing.md) · [BibTeX](cite.bib)

## Abstract

In ZF we propose that the uniform boundedness principle is equivalent to two automatic continuity theorems together. One concerns positive linear maps between Banach lattices. The other is the Hellinger–Toeplitz theorem on Hilbert space. The latter can equally be restricted to symmetric operators with nonnegative quadratic form. Each theorem can hold without the other, even assuming countable multiple choice. The distinction can be detected with weighted orthogonal projections on real coordinate spaces.

In one proposed model all three classical theorems hold. These are uniform boundedness, open mapping and closed graph, whose equivalence in ZF we derive following [6, 7]. Yet for **every** k ≥ 2 there is a sequence of k-element sets with no choice function, although every such sequence admits a choice on an infinite subsequence. This would refute the conclusion of Fellhauer’s Theorem 3.3.12 [2]. We also show a sharp change at unbounded rank. Every fixed bound on the ranks of the perpendicular projections can pass, all in the same model, while a failing sequence still has finite ranks. Allowing the bound to grow arbitrarily slowly with the weight already restores the full principle.

The models use pure sets and Foundation. Their relative consistency assumption is the consistency of ZFC. The proofs of the equivalences in §§2–3 stand independently of the models.

## 1. What can a positive map promise?

Consider two machines that take a pair of numbers as input. The first swaps them. If both numbers start nonnegative, both stay nonnegative. Yet give it the arrow (1, −1) and it points the arrow exactly backwards.

The second returns the difference of the inputs and its negative. Give it (1, 0) and a negative number appears. Yet the dot product of input and output is always the square of the difference. The angle between them, when defined, never exceeds a right angle.

These are two familiar meanings of positivity. On the plane both machines are continuous. In spaces of arbitrary dimension, asking what it takes to guarantee continuity leads to two different questions about choice.

**Theorem A.** In ZF, the uniform boundedness principle is equivalent to the conjunction of the following two assertions over the real scalars. All the maps are linear and defined on their whole spaces.

- **Order.** Every map between Banach lattices taking nonnegative vectors to nonnegative vectors is continuous.

- **Inner product.** Every symmetric map T on a Hilbert space with ⟨Tx,x⟩ ≥ 0 for every x is continuous.

This remains true if we drop the sign condition in the second assertion, obtaining Hellinger–Toeplitz. It also remains true if we keep the sign condition and drop symmetry. We prove the equivalences in §§2–3. Theorem B separates the two assertions. Theorem C gives a sharp boundary on the ranks of the projections used to test them.

### Every row or infinitely many rows?

There are two nominations on each page. A clerk must put one name from each page on a register. After a long argument we establish that she can fill in infinitely many pages.

What happens if we repeat the argument? She may fill in infinitely many of the gaps. She might still miss infinitely many. Even if we apply the argument to the first thousand pages at once, we have changed the problem. The first thousand entries together offer 2¹⁰⁰⁰ possibilities. To use this trick for longer and longer initial segments we have to abandon the fixed bound of two.

There is a different promise she can make. Keep a nonempty finite shortlist on every page and give each person on that list equal weight. A judge assigns an integer score to each person. We ask what score the shortlist can retain. If two people score ten and zero, keeping both earns five. If they score ten and minus ten, keeping both earns zero. Dilution and cancellation are different obstacles. Each turns out to correspond to a familiar kind of mathematical measurement.

Picture a panel of dials. We can give each dial its own magnifying factor. One test allows as many dials as we like, each reading a single coordinate. A second test allows only a sequence of dials, each measuring the size of a component in a whole subspace. The subspaces are perpendicular to one another. For either test the question is the same. If the factors are unbounded, can we supply **one** input on which the readings are unbounded?

The first test is equivalent to Order and the second to Inner product. Each test on its own can miss a failure. Together they detect every failure of uniform boundedness, even on spaces with no notion of perpendicularity.

### The questions

Work in ZF. Countable means admitting an injection into the natural numbers. A choice for a sequence of nonempty sets selects one member of every set. A partial choice here means a choice on an infinite set of indices. Countable choice is abbreviated CC. Countable multiple choice, CMC, allows a nonempty finite subset in place of a member at each index. Neither a listing of that subset nor a bound on its size is part of the promise.

Brunner [3, p. 9] explicitly distinguished the question whether CMC implies CC with foundation from the known separation without it. Gutierres [4, p. 2] records the same question. The model in §6 with both tests has CMC and fails even choice for pairs. We make no claim of historical priority.

Fellhauer [2, §3.5] asks how close uniform boundedness comes to CC. His Theorem 3.3.12 asserts that it implies a choice on every row of a sequence of nonempty sets of bounded finite size. In the proof on [page 19](https://math.hawaii.edu/home/jla/258-968-1-PB.pdf#page=19), a nonzero vector in a quotient supplies a proper nonempty subset at infinitely many indices. Repetition reduces the maximum size on successive infinite subfamilies. This proves the partial conclusion. Section 3 gives a direct derivation of just that conclusion. The proposed countermodel in §§4–6 is the reason for disputing the theorem itself.

Hall and Shelah [5] already separated infinite partial choice from full choice for prescribed finite sizes in ZF. They used permutation models followed by transfer. We need the positive assertion about **every Banach space** in the same universe as the counterexample. We give a direct construction in pure sets.

Section 8 applies the distinction between partial and full choice to covers by subspaces and to independent sets. It proposes answers to questions (a)–(e) and (i) of Howard and Tachtsis [13]. The answer to (i) needs only the classical basic Cohen model. The short objection to their Theorem 4.6 needs no model construction at all.

We came to shortlists through [Tachtsis’s question about Martin’s Axiom](https://people.dm.unipi.it/dinasso/SWIP/Tachtsis-slides.pdf#page=15) [8, 9]. If his axiom holds and countable choice for finite sets fails, then Order holds. The [supporting calculations](forcing.md) prove this observation, explain why the models in §§6–7 cannot answer his question, and study which missing choices a forcing can supply.

## 2. Testing a shortlist

At row m let Xₘ be any nonempty set and let Tₘ be a nonempty family of integer-valued functions on Xₘ. The absolute values in each row have a finite common bound, allowed to depend on m. Define

```math
 M_m=\max_{t\in T_m,\ x\in X_m}|t(x)|,\qquad
 R_m(A)=\max_{t\in T_m}\left|\frac1{|A|}\sum_{x\in A}t(x)\right|
```

for each finite nonempty subset A of Xₘ. Both maxima exist. Even on an infinite row there are only finitely many possible scores, and only finitely many restrictions to a finite list.

**The signed assertion.** Whenever the numbers Mₘ are unbounded, there is a sequence of finite nonempty shortlists Aₘ for which Rₘ(Aₘ) is unbounded.

The nonnegative assertion restricts the tests to nonnegative integers. The shortlist may depend on the whole table. The judge whose score we use may vary with the row. We never ask for a sequence selecting those judges. We take the absolute value **after** averaging.

Here the uniform boundedness principle, UBP, says that a pointwise bounded family of bounded linear operators from a Banach space to a normed space has bounded operator norms. No countability restriction is imposed on the family. We use real scalars throughout. The assertion of UBP for real spaces also covers complex spaces by restriction of scalars. In the other direction the ℓ¹ tests below with real coefficients extend to complex scalars. If a complex input has unbounded readings, at least one of its real and imaginary parts has unbounded readings.

**Theorem 1.** In ZF the following assertions are equivalent.

1. UBP.

2. UBP for families of real-valued bounded linear functionals on ℓ¹(I), for arbitrary sets I.

3. The signed assertion.

4. For any seminorm q on a normed space, if q is unbounded on the unit ball there is a sequence in that ball on which q is unbounded.

One may also use just sequences of operators in assertion 1, allowing a general Banach range. The restriction to sequences of **real-valued** functionals is different [2, Theorem 3.4.2].

### From operators to shortlists

The first assertion gives the second. In ℓ¹(I) define the norm by taking the supremum of the sums of absolute values on finite subsets. This space is complete in ZF. For a Cauchy sequence take the pointwise limit and pass the Cauchy bound to the limit on each finite subset, then take the supremum. Sums of summable families are defined by positive and negative parts. We do not have to enumerate a support.

First recover CMC as in [2, Theorem 3.3.5]. Given nonempty sets B₁, B₂, …, let Xₘ be the product of the first m of them and take I to be the disjoint union of the Xₘ. On ℓ¹(I) sum the coordinates on row m and multiply by m. These functionals have norms m, as is seen on any unit point mass in that row. Thus some vector has nonzero coordinates on infinitely many rows. On each such row take the finite nonempty set of coordinates with absolute value at least 1/k for the least positive integer k making the set nonempty. For index i project the first such row of length at least i onto its ith coordinate. This gives the required finite choices.

Now take a table for the signed assertion. In each row keep a nonempty finite set Fₘ of items attaining Mₘ under some test. This is possible by CMC. On the disjoint union I of these finite rows consider all the functionals

```math
 L_{m,t}(z)=\sum_{x\in F_m}t(x)z(m,x),\qquad t\in T_m .
```

They are bounded separately and their norms are unbounded together. Take z with unbounded absolute readings.

On Fₘ take the nonempty upper level sets of the positive and negative parts of z at their distinct positive values. There is a canonical order on this finite collection, by sign then by threshold. The row vector is a signed sum of the uniform probability vectors of those level sets. Indeed for one part, with successive values 0 = c₀ < c₁ < … < cᵣ, the coefficient at level j is

```math
 (c_j-c_{j-1})\,|\{x:z^+(m,x)\ge c_j\}|
```

and similarly with the negative sign for the other part. The sum of the absolute coefficients is the ℓ¹ norm on the row. Take the first level set with greatest Rₘ among these, or Fₘ if the row is zero. For every t,

```math
 |L_{m,t}(z)|\le \|z\|_1 R_m(A_m).
```

This proves the signed assertion. To use a sequence of operators instead, place all readings at row m in one bounded function on the disjoint union of all the test sets, with zero on the other rows. The range with the supremum norm is Banach by pointwise limits. The same argument applies.

### From shortlists to operators

Constant scores m give CMC from the signed assertion. Suppose q is a seminorm unbounded on the unit ball of E. Use CMC to take finite nonempty sets Fₘ in that ball consisting entirely of points x with q(x) ≥ 2m. On their real linear spans use all real linear forms f with |f| ≤ q. A form attaining q at any specified point exists in finite dimension. One may start on its line and extend one dimension at a time. For the value at a new vector v use any number between

```math
 \sup_u \{ f(u)-q(u-v)\}
 \quad\text{and}\quad
 \inf_u \{q(u+v)-f(u)\},
```

where u runs through the old span. Subadditivity puts the lower endpoint below the upper one, and u = 0 bounds them. This finite argument needs no choice of a form across the rows.

Use the integer tests x ↦ ⌊f(x)⌋ on Fₘ. They are bounded on their row and the maxima are at least 2m − 1. For each shortlist A let y be its arithmetic mean in E. Then y is in the unit ball and Rₘ(A) ≤ q(y) + 1. The signed assertion gives the sequence required in assertion 4.

Finally for a nonempty pointwise bounded family of operators put q(x) = sup{‖Tx‖ : T in the family}. This is a finite seminorm. An unbounded sequence as in assertion 4 lies in the closed real span of its terms. That span is a separable Banach space, since the rational finite combinations have an explicit enumeration. It is Baire in ZF. In the nested ball proof choose the first suitable centre and rational radius from a fixed enumeration, with radii tending to zero. The closed sets where q ≤ j cover the span. One therefore contains an open ball. Taking differences gives a bound on a ball at zero, contradicting the sequence. This proves UBP. □

### The two other analysis theorems

Fellhauer [7, Axiom 7.1.1 and Proposition 7.2.1] uses convex combinations of points escaping to infinity and the boundedness of sequentially continuous linear maps. Assertion 4 expresses the latter idea in terms of seminorms on normed spaces. Apply it to q(x) = ‖Tx‖ and rescale a witnessing subsequence to zero while the images stay away from zero. Conversely use the quotient map into the normed space defined by q modulo its kernel. If q is bounded on each sequence in the unit ball, normalising the nonzero terms of any null sequence shows that this map is sequentially continuous. The finite-dimensional argument above also gives the escaping convex combinations as **uniform means of finite subsets**. Given rows whose infimum norms tend to infinity, first take finite subrows by CMC and pass to norms at least 2m. Apply the same rounded linear tests with q the norm. Take a subsequence on which the resulting means tend to infinity.

The equivalence of the three theorems was proposed by Fellhauer and Glazer [6, 7]. We give a short proof in ZF. For the closed graph argument the further selection step is to take finite subsets of the intersections of two kinds of balls.

If a linear map T between Banach spaces has a sequentially closed graph and is unbounded, apply assertion 4 to q(x) = ‖Tx‖. On the closed real span X of the resulting sequence both the original norm and the graph norm ‖x‖ + ‖Tx‖ are complete. For the second, take the two limits and use sequential closedness. Write B for the open graph-norm unit ball. The original-norm closures of the sets jB cover X. The separable Baire argument gives an original-norm ball in one such closure. Taking differences and rescaling gives a radius r > 0 such that the original-norm ball of radius r about zero is contained in the closure of B.

We need repeated approximations in B. It may lack a specified dense sequence in its own norm. Take the **original-norm** balls with rational radii and centres in a fixed countable dense list of X. For each that meets B, take a finite nonempty subset of the intersection by CMC. Its mean still belongs to the intersection by convexity. Use zero for the empty intersections. This gives a single list in B whose original-norm closure contains B.

For ‖x‖ < r take the first entry of that list leaving error less than r/2. Use the list divided by two to leave error less than r/4, and continue, always taking the first suitable term. The series converges in graph norm, has sum x and graph norm at most two. This contradicts the witnessing sequence after rescaling it into the ball of radius r. Thus UBP gives the closed graph theorem, even for sequentially closed graphs.

For a continuous linear surjection factor by its closed kernel. CMC suffices for completeness of the quotient. From a Cauchy sequence take a subsequence with successive differences of quotient norm less than 2⁻ʲ. For each difference take a finite nonempty set of representatives of norm less than 2⁻ʲ and average them. The resulting series converges upstairs, giving the required limit downstairs after adding the starting term. The inverse of the induced continuous bijection has closed graph and is bounded by the preceding argument. The quotient map is open by the definition of its norm. This proves the open mapping theorem.

For the converse take q(x) = sup{‖Tx‖ : T in the family} as in Theorem 1. The norm ‖x‖ + q(x) is complete. Take the original-norm limit of a Cauchy sequence and pass the uniform Cauchy bound to the limit for each fixed operator before taking the supremum. The identity from the stronger norm onto the original is continuous and its inverse has closed graph. Either the open mapping theorem or the closed graph theorem gives continuity of the inverse. This bounds q on the unit ball and proves UBP.

## 3. What changes if the tests change?

**Proposition 2.** In ZF the nonnegative assertion is equivalent to CMC together with [Fellhauer’s Axiom 3.3.6](https://math.hawaii.edu/home/jla/258-968-1-PB.pdf#page=16). For each sequence of finite nonempty sets and unbounded sequence of positive reals λₘ, that axiom asks for nonempty subsets of size at most Cλₘ on some infinite set of indices, for some constant C.

**Proof.** Use constant tests for CMC. Then on each finite row use all the tests paying ⌊λₘ⌋ at one item and zero elsewhere. The best mean on a shortlist is ⌊λₘ⌋ divided by its size. Infinitely often this exceeds one, giving even C = 1 on those rows.

Conversely, use CMC to keep finite nonempty sets of maximising items as before. Take a subsequence with Mₘ ≥ j² at its jth term, always taking the first suitable later index. Apply the axiom there with λ = j. On each retained term some test pays at least j² at one of at most Cj items. No other score can subtract from it. The mean is at least j/C. On the omitted rows use the original finite sets. □

**Proposition 3.** For fixed k ≥ 1, the signed assertion for rows with at most k tests is equivalent to CMC and partial choice for sequences of nonempty sets of size at most k.

**Proof.** Given the two choice principles, pass to a subsequence with maxima tending to infinity. On infinitely many of these rows select a test attaining the maximum in magnitude somewhere. Prefer the positive sign if it attains the maximum, and otherwise take the negative sign. Use CMC on the items attaining that signed value, using the whole original row at omitted indices.

In the other direction constant tests again give CMC. Given nonempty sets Fₘ of size at most k, infinitely many singleton rows would suffice. Otherwise discard those finitely many rows. For each x in Fₘ use

```math
 t_x(y)=m\left(|F_m|\mathbf 1_{\{y=x\}}-1\right).
```

The whole row scores zero on every test. Infinitely many of the shortlists must therefore be proper subsets. Restrict to those rows, enumerate them increasingly and repeat with the smaller bound. After finitely many steps we have singletons at infinitely many indices. □

In particular, all the finite bounds taken separately need not give a solution with an unbounded number of tests. Section 6 will give a model satisfying even full choice for each fixed size and the nonnegative assertion in which the signed assertion fails.

### How much of the score must remain?

For rows with Mₘ tending to infinity it is equivalent to the signed assertion to require a fraction εₘ of Mₘ on infinitely many rows for every prescribed positive sequence εₘ tending to zero. Indeed rescale the scores by 1/(εₘMₘ) and round down to integers, omitting initial zeros. An absolute mean exceeding two after rounding suffices. Conversely take a subsequence with maxima tending to infinity and use εₘ = 1/√Mₘ. Constant tables recover CMC so the other rows can be filled.

Requiring *some fixed positive fraction*, even one depending on the table and even only on infinitely many rows, gives full CC. This holds already for nonnegative tests. To see it, first recover CMC by constants. Given a sequence of nonempty finite sets use as row m their first m factors multiplied together and give each tuple its own point test paying m there and zero elsewhere. A positive fraction gives nonempty sets of tuples of uniformly bounded size K at arbitrarily long lengths.

Here is the small argument that makes the bound useful. If each fixed coordinate is eventually constant **within** each retained set of tuples, take its value at the first length from which that holds. The value may change at later lengths. Otherwise some coordinate has at least two values at infinitely many retained lengths. Since the factor there is finite, one value occurs at infinitely many of those lengths. Retain just those lengths and tuples with that value. The bound has fallen by at least one. Induction on K gives a choice on the whole sequence. Apply this to the finite sets supplied by CMC for an arbitrary sequence. Conversely CC allows maximising singletons. This proves the claim.

### Two tests on a real Hilbert space

For any set I use ℓ²(I) over the reals. As for ℓ¹, take suprema of finite sums, here of the squares. The coordinatewise proof of completeness works unchanged. Inner products exist by the finite Cauchy–Schwarz inequality and summation of absolutely summable families. An orthogonal projection here is a **given** bounded self-adjoint idempotent. We do not assume that arbitrary closed subspaces admit one.

**Test D, individual coordinates.** For every set I and function w from I to the positive integers, if w is unbounded then there is a z in ℓ²(I) for which the numbers w(i)|z(i)| are unbounded.

**Test H, a sequence of subspaces.** On any ℓ²(I) take a sequence of orthogonal projections Pₘ with mutually orthogonal ranges. For positive integer weights wₘ, pointwise boundedness of the sequence wₘPₘ implies boundedness of its operator norms.

In D the operators are w(i) times the individual coordinate projections. In H a projection is allowed to be zero. Every nonzero one has norm one by Pythagoras.

**Projection form of Theorem A.** In ZF, UBP is equivalent to D and H together. A single equivalent test allows an arbitrary set of weighted orthogonal projections on ℓ²(I), each supported on a finite block of coordinates, with the blocks pairwise disjoint. Here supported means that the projection acts within that block and is zero on its orthogonal complement.

**First part.** D is equivalent to the nonnegative assertion. For CMC apply D on the disjoint union of initial products used in §2, with weight m at row m. A vector giving unbounded readings is nonzero on infinitely many rows. The same finite threshold argument applies. Given the finite sets and bounds λₘ of Proposition 2, keep just rows with λₘ ≥ 1, and use weight ⌊√λₘ⌋ throughout such a row. On infinitely many rows the coordinates with absolute value greater than 1/√λₘ form a nonempty set, of size at most ‖z‖²λₘ.

Conversely assume CMC and the bound of Proposition 2. Take successively larger attained weights at least j³, always taking the first available integer. Apply CMC to their fibres, then use the bound with λⱼ = j to keep nonempty sets of at most Cj indices on an infinite subsequence. Put 1/j² on the retained coordinates and zero elsewhere. The squared norm is at most the sum of C/j³. Some readings are at least j for arbitrarily large j.

This proves the equivalence with **Order** as follows. A real Banach lattice is a complete normed vector lattice with ‖x‖ ≤ ‖y‖ whenever |x| ≤ |y|. Its positive cone is closed since the negative-part map is Lipschitz, by the lattice inequalities.

If D fails, the formula

```math
 (Tz)(i)=w(i)z(i)
```

defines an everywhere-defined positive linear map from ℓ²(I) into the bounded functions ℓ∞(I), with their usual pointwise orders. Each individual z has bounded output. The unit point masses show that T is unbounded. Its graph is even closed, by continuity in each coordinate.

Conversely suppose D holds and T is an unbounded positive linear map between Banach lattices. For each j let Xⱼ consist of the nonnegative vectors in the unit ball with ‖Tx‖ > j⁴. These sets are nonempty since |Tx| ≤ T|x|. Use CMC and then the bound of Proposition 2 to keep between one and Cj such vectors on infinitely many rows j. Let yⱼ be their mean, using zero on unselected rows. On each retained row Tyⱼ dominates Tx divided by the size of the list for every listed x. Consequently ‖Tyⱼ‖ > j³/C there.

The series of yⱼ/j² converges to a vector y above each term. By positivity Ty dominates Tyⱼ/j², contradicting the finiteness of ‖Ty‖. This adapts the usual proof [12, Theorem 4.3.3] to finite lists. No interchange of T and the infinite sum is involved.

For a **single positive functional** the codomain is ℝ. Every score on the retained list is large, so the mean loses nothing. Here CMC suffices, as in Brunner’s equivalence [3]. The model with H but without D will make the difference between real-valued and vector-valued positive maps strict.

**Second part.** H is equivalent to the following assertion.

*Given any sequence of nonzero real vector spaces, there is a nonzero vector in each of the spaces on some infinite subsequence, chosen simultaneously.*

No norms or bases are given. Call this assertion Vectors. It implies CMC. Take the spaces of finitely supported real functions on the successive initial products of §2. The supports of the chosen vectors give finite choices on unboundedly long products.

H itself gives CMC by using projections onto the separate rows of those same products in ℓ², weighted by m. These are the only projections in this reduction whose blocks might need to be infinite.

To get Vectors, use CMC to take finite nonempty subsets Fₘ of the nonzero vectors in each space Eₘ. In the finite coordinate block ℝ to the power Fₘ take the orthogonal complement of the kernel of

```math
 L_m(c)=\sum_{v\in F_m} c(v)v .
```

It is nonzero. Its orthogonal projection is unique and exists by finite-dimensional linear algebra. Use these projections, zero outside their respective blocks, on ℓ² of the disjoint union, with weights m. By H some z has nonzero projected components on infinitely many blocks. On those blocks apply Lₘ to the components. This gives nonzero vectors. This argument needs only CMC and the finite-block cases of H.

Conversely Vectors even gives uniform boundedness for **any sequence** of bounded operators from a real Hilbert space to a real Hilbert space. Suppose the norms are unbounded. Take a subsequence with norms greater than 2j. Use CMC to take finite nonempty sets of unit vectors on which the respective output norms are greater than j. On each finite-dimensional span form the subspace of maximum stretch of the restricted operator T. It consists of zero and the vectors v with

```math
 \|Tv\|=\|T\|_{\rm res}\|v\| .
```

It is nonzero because the finite-dimensional unit sphere is compact. It is a subspace because it is the null space of the positive semidefinite form

```math
 (u,v)\longmapsto \|T\|_{\rm res}^2\langle u,v\rangle-\langle Tu,Tv\rangle .
```

A zero of the associated quadratic form annihilates every vector in the bilinear form, by considering the quadratic on a line. These subspaces are specified uniquely. Vectors supplies unit vectors after normalisation on infinitely many of the spans. The pointwise bounded case is impossible by the separable Baire argument of §2 on the closed span of this sequence. This proves H.

**From H to automatic continuity.** In fact H gives the closed graph theorem for maps between Hilbert spaces. A single unbounded linear map T between such spaces admits a sequence of unit vectors with unbounded image norms. Repeat the preceding argument with T at each step, starting with the sets of unit vectors satisfying ‖Tx‖ > j. Its restriction to each finite-dimensional span is continuous, which is all that the maximum-stretch argument uses. For a sequentially closed graph the separable argument of §2 now gives a contradiction, using CMC for the approximations.

An everywhere-defined symmetric T has sequentially closed graph. If xⱼ tends to zero and Txⱼ tends to y, test against any z and use ⟨Txⱼ,z⟩ = ⟨xⱼ,Tz⟩. Thus y = 0. The condition ⟨Tx,x⟩ ≥ 0 alone also suffices for sequential closedness. Apply it to xⱼ + tz and take limits for each real t to get

```math
 t\langle y,z\rangle + t^2\langle Tz,z\rangle\ge0 .
```

Both signs of small t force ⟨y,z⟩ = 0. This proves both automatic continuity statements.

For the reverse implication, a failure of H gives a pointwise bounded sequence with unbounded norms. Retain, by least indices, nonzero projections with weights wⱼ ≥ 4ʲ. Then

```math
 Tx=\sum_{j\ge1} 2^{-j}w_jP_jx
```

converges absolutely for every x by pointwise boundedness. It defines a symmetric linear map with nonnegative quadratic form. On any unit vector in the jth range the norm of the image is at least 2ʲ. Thus even the restricted assertion **Inner product** gives H. This also makes precise the position of the CMC consequence in [7, Proposition 9.2].

H is equivalent to the Hilbert-space open mapping theorem as well. For a bounded linear surjection between Hilbert spaces the kernel is closed, and CMC gives orthogonal projection onto the kernel. For each fixed x take finite nonempty sets of points in the kernel whose distances to x are within 1/j of the infimum and average. The means are still approximate minimisers. They form a Cauchy sequence by the parallelogram identity, and the nearest point condition gives orthogonality. Restrict the surjection to the orthogonal complement and apply the closed graph result to its inverse. Conversely the open mapping theorem applied to projection of a closed graph onto its domain gives the closed graph theorem, since the closed graph with its product inner product is a Hilbert space.

**Third part.** Assume D and H. We prove the signed assertion. Pass to rows mⱼ with M at least j². At each of these rows consider all **pairs** (x,t) attaining the largest magnitude. Use CMC and then the bound of Proposition 2 with λⱼ = j. On some infinite set of indices this gives a nonempty set of at most Cj pairs. Write F and G for the sets of first and second components at such a row.

Regard the selected tests on the selected items as a matrix

```math
 T:\mathbb R^F\to\mathbb R^G,\qquad
 (Tv)(t)=\sum_{x\in F}t(x)v(x).
```

Its Euclidean operator norm is at least M, by a single matrix entry. Use Vectors on the uniquely specified subspaces of maximum stretch and normalise. On infinitely many rows we have unit vectors v with ‖Tv‖ ≥ M. On each of these use the best of the signed level sets of v as in §2. Its best absolute mean R satisfies

```math
 M\le\|Tv\|_2\le\sqrt{|G|}\,\|v\|_1 R
 \le\sqrt{|G||F|}\,R\le CjR.
```

Thus R ≥ j/C. Use CMC to fill the other rows. Theorem 1 gives UBP, completing the implication from the two automatic continuity results.

UBP implies both tests directly. For the single finite-block formulation, the singleton blocks give D and hence CMC. The kernels above then give Vectors, and the rest of the proof applies. The converse again follows by restriction. □

The two bounds in the last inequality have different jobs. A short list limits the loss when we convert Euclidean length into an average. A nonzero direction of maximum stretch stops us accidentally taking a vector that cancels under every test. We next separate these jobs in pure set theory.

## 4. Keeping the pairs apart in pure set theory

Here is the difficulty with using atoms to represent the two members of a pair. If the two members are sets, something belongs to one and not the other. If they are sets of ordinals, the least such ordinal already tells us how to choose. Why should taking finite shortlists of witnesses not eventually do the same job for arbitrary sets?

We shall allow any countable collection of witnesses to be brought into view. Every time we do so, we can move the distinction one level further down. There will be only finitely many levels in any one column of the construction. Their heights grow. Making this argument simultaneously for all names requires two different choices of symmetry. The first, in this section, deals with the levels. The second, in §§5–6, controls which averages and which directions survive.

### The columns

Work in a ground universe V of ZFC with the continuum hypothesis. This costs no extra consistency strength over ZFC. Put κ = ω₁. Use integers n ≥ 2 as column indices. Prescribe a nontrivial finite group Vₙ for each n. In §8 we will say explicitly where a countably infinite group can be used. Its action on itself is by left translation. We use multiplication in this section. For most applications the groups will be abelian and we will revert to addition. We specify the groups later. Do not confuse a column index n with a row index m of a table of scores.

Column n has levels 0 to n. Its top, at level 0, consists of the points of Vₙ. Each remaining level has κ vertices. Use disjoint copies. Put undirected edges only between consecutive levels in the same column. Require the following extension property at every level other than the top.

Given disjoint countable sets U and W in the neighbouring levels, there are κ vertices at this level adjacent to every member of U and no member of W.

Countable includes finite. To construct the graph, keep the top fixed and add vertices in κ rounds. At each round realise every countable prescription over earlier rounds, adding κ copies. The bound κ to the power ℵ₀ equals κ by the continuum hypothesis. No edge within a round is required. Regularity puts any countable prescription inside some initial segment. This also shows that any two distinct vertices of a nonfinal level have different sets of children, where children are neighbours one level further down.

A level-preserving isomorphism of countable induced subgraphs containing the whole top extends to an automorphism of that column. Include each vertex in the domain and range in turn by the extension property. At every proper stage of the construction only countably many vertices have been used. We restrict the action on the top to translations. Once specified there, it remains unchanged during the extension.

### A countable enlargement

On a countable set E in column n containing the top, suppose Vₙ acts by level-preserving automorphisms of the induced graph, by translation on the top and fixing the last level pointwise. The depth of the action is the largest level at which it moves a vertex. Initially take just the top, with depth zero.

**Lemma 4.** Given a countable set D in the column and an action on E of depth d with d + 1 < n, there is such an action on a countable superset of E ∪ D of depth at most d + 1. It agrees with the old action on E.

**Proof.** Add the new vertices of D at levels strictly below level d + 1, that is, with level number greater than d + 1, as fixed points. Their possible neighbours in E were already fixed. Call the resulting invariant set F. Let R consist of the remaining new vertices of D. Take a disjoint copy Rᵥ of R for each v in Vₙ, using the actual R for the copy at the identity. Prescribe the graph within each copy just as in R. The copy of r in Rᵥ is adjacent to a vertex f of F exactly when r is adjacent to the translate of f by v⁻¹. Give distinct copies no edges between them.

These instructions agree with all previously given edges and nonedges. None of the new vertices is at the top. Embed the additional copies one vertex at a time by the extension property, fixing E ∪ D. Left multiplication on the copy indices now gives the action on the enlarged set. Vertices beyond level d + 1 are fixed. □

If there is no room for the extra level, we can still cover D by starting again with just the top, provided n ≥ 2. We shall use this reset only in finitely many columns at a time.

### An increasing record with eventual agreement

There are κ countable subsets of the set of all vertices. List them, allowing repetitions. By recursion on α < κ construct countable sets E(α,n) in every column, with actions as above, of depths d(α,n), satisfying the following conditions.

1. The sets increase by inclusion in α at every n. Every countable set of vertices is covered by some stage, taking the union over n.

2. Whenever β < α, the action at α extends the one at β for all but finitely many n. The exceptional columns may depend on both stages.

3. For each α, the unused depth n − d(α,n) tends to infinity with n.

Start with the tops. At a successor include the next countable set by Lemma 4, restarting the action from the top in the finitely many columns where necessary. Include **all** old vertices there as part of the new demand.

At a limit α list its predecessors as β₁, β₂, … . Choose strictly increasing cutoffs Nⱼ so that for n ≥ Nⱼ the first j actions are consistent in their ordinal order and each has unused depth at least j + 2. This uses only finitely many eventual requirements at each step. For Nⱼ ≤ n < Nⱼ₊₁ start with the action at the largest ordinal among those j predecessors. Enlarge it by Lemma 4 to include the union of **all** previous sets in that column. This is a countable demand. Treat the finitely many initial columns by restarting. Each predecessor is eventually respected and the remaining depth tends to infinity. This proves all three assertions.

Literal inclusion in the first condition is important. We will sometimes have to fix vertices in the exceptional columns as well.

### Forcing and names

Let L be the set of vertices at the last levels. Force with countable partial binary functions on L × κ ordered by extension. Write G for the generic filter. A leaf l gives a subset a(l) of κ by its bits. These sets are total and distinct by density. For each vertex v further up put

```math
a(v)=\{a(w): w\text{ is a child of }v\}.
```

Within each level of a column these are pairwise distinct, by induction upwards from the leaves. Whenever we use more than one level or column as a set of vertices, tag the objects with their column and level. Adjacency to the next level is then read by membership before tagging. In particular the objects at the top are pure sets.

The forcing is countably closed by unions. It adds no countable sequences of members of a ground set, by successively deciding the entries and taking a lower bound in V. In particular all reals are old, and ω₁ is preserved.

Take the group Γ of column automorphisms acting in finitely many columns, with the allowed translations on top. They act on the forcing through the leaf addresses, leaving bit positions alone. This action is faithful since children distinguish vertices. They act on names by the usual recursion. The canonical names for a(v) transform according to the motion of v.

At each stage α let Kα be the subgroup fixing every recorded vertex of that stage. A group of translations will mean a subgroup of the direct sum

```math
\Delta=\bigoplus_{n\ge 2} V_n .
```

Use a family of direct sums B of subgroups B(n) of Vₙ, with the following two properties. Each has infinitely many active columns, meaning columns n with B(n) nontrivial. **Every countable list** has a common refinement in the family. This means there is a C in the family such that for every listed B, C(n) is contained in B(n) at all but finitely many n. The exceptions may depend on B. In §5 we give four such families. The active set is required to be infinite because we will use it to disprove full choice.

Let S(α,b,B) consist of the elements of Γ whose top translations belong to the tail of B on n > b and which act on each E(α,n) exactly by the recorded action of their top translation. In particular the identity translation fixes the entire recorded set in that column. Every allowed translation lifts by the extension of isomorphisms above, using the identity in columns with trivial component. The kernel of the translation map on this subgroup is Kα.

These subgroups form a base for a normal filter of subgroups. A later stage with a sufficiently long initial segment omitted refines any finite list of earlier requirements. In exceptional columns use literal inclusion of the recorded sets and the identity translation. For conjugation, an element g of Γ changes only finitely many columns. Go to a stage containing the images under g of all the previously recorded vertices, as well as the old ones. Exclude the changed columns and the finitely many exceptional ones from the translations. The resulting subgroup is contained in the conjugate.

Let M be the model of interpretations of hereditarily symmetric names. We use the symmetry lemma and symmetric extension theorem [1, §2.2]. Thus V ⊆ M ⊆ V[G] and M satisfies ZF. A name is symmetric if its stabiliser contains some S(α,b,B). Hereditary symmetry requires the same recursively of its subnames. In particular each vertex name is hereditarily symmetric. Record the vertex and exclude its one column from the translations. The sequence of unordered tops belongs to M, as do all the tagged levels and their incidence relation. The external enumeration within a level need not belong to M.

### What a motion can certify

**Lemma 5.** Suppose g ∈ S(α,b,B) and s is a forcing condition. Some h with the same action as g on all recorded vertices at stage α sends s to a condition compatible with s. In the finitely many columns where g acts, we may also preserve the specified image of any one additional nonleaf vertex in each column.

**Proof.** In each affected column start with the restriction of g to the recorded set and the specified vertex if any. The recorded leaves are fixed. Extend the partial isomorphism to send every other leaf used by s to a fresh leaf unused by s, preserving edges and nonedges to the recorded set and the extra vertex. The extension property applies to each of these countably many choices. Extend to a full automorphism. Elsewhere use the identity. The only shared bits in the affected columns are then fixed bits. □

For any finite tuple of names fixed by Kα, truth in V[G] of a formula on their interpretations is unchanged on applying g to the names. Indeed a contrary pair of verdicts would be forced together by a condition s in G. Its compatible translate by h forces the first verdict on the moved names, since g⁻¹h belongs to Kα. The same argument works with one specified nonleaf vertex per affected column in addition to the tuple.

In particular equality of such names after evaluation is respected. For each fixed α,b,B there is a genuine action of the translation group on the values of the Kα-fixed names under consideration. The lifts normalise Kα, two lifts differ by Kα and composition respects evaluation. This is an action on these values only. The set of available values need not be transitive. In particular we claim no nontrivial automorphism of the transitive universe. The calculation concerns forcing verdicts for finite lists. To move an element of a set along with that set, we must have suitable names for both.

### Passing from arbitrary sequences to finite orbits

**Lemma 6.** In V[G] take any sequence of members of one set X of M. We can choose hereditarily symmetric names τₘ for those members, one α, one B and finite individual cutoffs bₘ so that S(α,bₘ,B) fixes τₘ. In particular Kα fixes all those names. We may also require S(α,b,B) for a single b to fix any given finite list of hereditarily symmetric parameters.

**Proof.** Take names among the direct subnames of a hereditarily symmetric name for X, using choice in V[G]. This is a ground set of names. Their sequence is therefore in V. In V choose supporting stages, groups and cutoffs, including those for the parameters. Bound the countably many stages by one later stage α. Choose a common refinement B of the countably many groups, using the second property above. Increase each cutoff separately to cover both the exceptions to inclusion of translation groups and the exceptions to agreement of recorded actions. On the initial columns literal inclusion of the recorded sets suffices. Take the maximum of the finitely many new parameter cutoffs for b. We may require bₘ ≥ b. □

Each τₘ therefore has a finite orbit under S(α,b,B), because only the finitely many translation coordinates up to bₘ can affect it. We can equally take the orbit under any S(γ,c,C) contained in S(α,b,B), including at the same stage. The sequence of these finite sets of **values** belongs to M. In V form, for each m, the set of translates of τₘ with the greatest forcing condition attached to each. The sequence name is fixed by S(γ,c,C) and all the translated names are hereditarily symmetric. If τₘ was chosen in the mth member of a supported family, all its translates still belong there by Lemma 5. The same proof applies to any fixed property with supported parameters absolute between M and V[G].

This already gives CMC, whichever translation groups we use. Apply the lemma to choices made in V[G] from a sequence of nonempty sets in M, taking X to be their union. What remains is to stop the means on these finite orbits from cancelling.

## 5. Two independent decisions about symmetry

We specify the families of groups required in §4. Each decision can be taken either way. Except when discussing M, all the choices of groups, intervals and refinements in this section are made in V.

### Which columns may we leave out?

In the first version allow just the cofinite sets of column indices. In the second use a nonprincipal ultrafilter U on the column indices with the following property. For any sequence of members of U some member of U is contained in each of them except for a finite difference that may depend on the member. This is the P-point property.

For existence, in V list the subsets of the indices in ω₁ steps. Construct infinite sets decreasing modulo finite differences. At each successor retain an infinite part of the current set lying on one side of the next subset. At a limit enumerate the predecessors. Take a strictly increasing sequence whose jth term lies in all the first j sets. The finite intersections are infinite. The supersets modulo finite differences of members of this chain give the required ultrafilter. Any countable list of its members can be handled at one later stage.

Call the allowed sets of indices A. A translation group is zero off its A.

### How much may we restrict an active column?

One option is to leave the full Vₙ at every n in A. Here one can use any nontrivial finite groups. The examples for the negative direction of H will use cyclic groups.

For the other option take nonempty finite sets Pₙ of primes and put

```math
 V_n=\prod_{p\in P_n}\mathbb F_p^{\,n}.
```

On A allow a product of subspaces Wₙ,ₚ in the indicated factors, subject to

```math
 \frac{\max_{p\in P_n}\operatorname{codim} W_{n,p}}{n}\ \longrightarrow\ 0
 \quad(n\to\infty,\ n\in A). \tag{1}
```

Thus on late active columns every factor still has almost its original dimension. We may delete an initial segment in either option.

All four combinations have the countable refinement property of §4. First choose a common A modulo finite differences. In the subspace version let Nⱼ increase strictly so that on A above Nⱼ all the first j requirements apply and each of their codimensions is at most n/j² in every factor. In the interval from Nⱼ up to but excluding Nⱼ₊₁ intersect the first j subspaces in each factor. Codimensions add at worst, so the result satisfies (1). Delete the initial exceptions. This proves the claim.

This is why (1) allows a growing loss of dimension. A fixed finite loss would handle a single calculation but need not give the common refinement for a countable family of names.

### Leaving out columns controls dilution

**Lemma 7.** Either version using U passes test D.

**Proof.** Take the points (i,w(i)) of an unbounded table of coordinate weights in M. In V[G] choose indices xₘ with w(xₘ) ≥ m. Use Lemma 6 with the index set and weights as parameters. Write bₘ for the cutoffs, and S(α,b,B) for the common support.

Choose increasing mⱼ and increasing integers dⱼ as follows. Start at d₀ ≥ b. Once dⱼ₋₁ is fixed choose

```math
 m_j \ \ge\ j^3\prod_{2\le n\le d_{j-1}} |V_n|
```

larger than the preceding m and larger than its weight w(x) when there is a preceding point. Take dⱼ at least the cutoff bₘ for m = mⱼ and strictly greater than dⱼ₋₁. These sequences of integers belong to V. The selected weights increase strictly.

Partition the columns beyond d₀ into the intervals (dⱼ₋₁,dⱼ]. One of the two unions of alternate intervals belongs to U. Restrict B to this union, obtaining C. Take the orbits of the x at the selected rows under S(α,b,C). Their sequence is in M by Lemma 6. On the infinitely many omitted intervals the orbit Oⱼ has size at most

```math
 \prod_{2\le n\le d_{j-1}} |V_n| .
```

Indeed no column of the omitted interval acts and no column beyond it affects this name. Every member of the orbit has the same weight, by Lemma 5. The orbits at distinct selected rows are disjoint.

On each such Oⱼ give every coordinate the value 1/(j√|Oⱼ|). Use zero elsewhere. The sum of squares is at most the sum of 1/j² and the weighted readings on Oⱼ are at least j². This vector is defined in M from the orbit sequence and the omitted indices. This proves D. □

### Restricting directions controls cancellation

**Lemma 8.** Either version allowing (1) passes test H.

**Proof.** We prove Vectors. Given a sequence of nonzero real vector spaces in M, choose nonzero xₘ in V[G], one in each space. Use Lemma 6 with the sequence of spaces and all the operations encoded as a parameter. The permitted translations at the finitely many columns b < n ≤ bₘ give a finite abelian group Gₘ acting on the orbit of xₘ.

For one row drop the suffix m. For a subgroup J of G write

```math
 s(J)=\sum_{u\in J}u\cdot x .
```

The sum counts repetitions. If s(J) is zero, so is the sum over any translate of J. This follows from Lemma 5 applied to the finite tuple of orbit elements and the supported operations. In particular the sum over every larger subgroup is zero. Equivalently, a **nonzero** sum stays nonzero on passing to a smaller subgroup.

Choose J maximal among the subgroups with s(J) nonzero. The trivial subgroup qualifies. We claim that in **each** prime-field factor W of each column of G, the subspace J ∩ W has codimension at most one in W.

Otherwise take a plane U₀ in that factor meeting J only in zero. Suppose the prime is p. For the p + 1 lines L of the plane we have

```math
 \sum_{L} s(J+L)=s(J+U_0)+p\,s(J). \tag{2}
```

Each nonzero point of the plane lies on one line. Zero lies on every line. The cosets of J indexed by the plane are disjoint. Every term on the left and the first term on the right vanishes by maximality. This contradicts s(J) ≠ 0.

For each row retain in each factor the intersection just obtained, keeping the full **previously permitted** space outside the finite projection. The resulting product inside Gₘ is contained in J. Each row has cost at most one dimension per factor. We cannot simply intersect the requirements of all the rows.

**The diagonal step.** Choose a first row, and among later rows retain an infinite set with identical restrictions through the first row’s cutoff. There are only finitely many patterns there. Choose a second row from that set, then retain an infinite subset of its successors agreeing through the larger of the two cutoffs. Continue, taking running maxima.

In any fixed column all selected rows before the first cutoff reaching it impose no restriction there. That first row costs at most one dimension. All subsequent rows together cost at most one further dimension, since their requirements agree in the column. A column never reached costs nothing.

Thus the intersection C of the selected requirements inside the original group B loses at most two further dimensions in each factor. It still satisfies (1). All subgroup choices and selected indices can be taken in V since they are a countable sequence of finite data on ground sets.

Use S(α,b,C) on the original xₘ at the selected rows. Its projection is contained in the corresponding J, so the sum over the projected group is nonzero. Each distinct point of the orbit occurs equally often, since the fibres are cosets of the stabiliser. The sum over the **set** of orbit points is therefore nonzero. By Lemma 6 the sequence of these finite sets is in M. Taking their sums there supplies the required vectors. □

The argument after choosing xₘ uses only addition, commutativity and the fact that no nonzero element is killed by multiplication by a positive integer. Thus these models supply the analogous partial choices for nontrivial torsion-free abelian groups as well.

## 6. The separations

**Theorem B.** Relative to the consistency of ZFC, all four combinations of truth values for D and H occur in ZF with CMC. When both hold, we can arrange failure of countable choice for k-element sets simultaneously for every k ≥ 2.

| Allowed columns | Within a column | D | H |
|---|---|---|---|
| Members of U | Subspaces as in (1) | Yes | Yes |
| Cofinite sets | Subspaces as in (1) | No | Yes |
| Members of U | Full cyclic groups of prime order | Yes | No |
| Cofinite sets | Full cyclic groups of prime order | No | No |

Every positive entry has been proved. We verify the failures and then the assertions about choice.

### When too many points must be kept

Write Xₙ for the finite top of column n. In the two cofinite versions let Yₘ be the product of X₂ through Xₘ. On Yₘ use all the nonnegative tests paying m at one point and zero elsewhere.

Given a sequence of nonempty shortlists take a support S(α,b,B). For all sufficiently large n we have |B(n)| ≥ 2. The shortlist on Yₘ must contain the full orbit of each of its members. This follows by Lemma 5, using the finitely many top names making up that member. From some fixed d > b onwards, the independent translations give at least 2 to the power m − d + 1 distinct points for m ≥ d. Thus the best mean is at most m divided by this exponential, a bounded sequence. The nonnegative assertion fails and so does D.

### When every direction cancels

In the full cyclic versions write pₙ for the prime order. Identify the group in column n with the residues modulo pₙ, with their usual addition. Its action on Xₙ by translations is available in M, even though an origin need not be. In fact the sequence of the action tables is fixed by Γ because translations commute.

On the same Yₘ let Gₘ be the product of the cyclic groups through m. It acts freely and transitively. Give it the character

```math
 \chi_m(g)=\prod_{n=2}^{m}\exp(2\pi\,\mathrm i\,g_n/p_n).
```

Inside the complex-valued functions on Yₘ take the subspace of functions satisfying

```math
 v(g\cdot y)=\chi_m(g)\,v(y)
 \qquad(g\in G_m,\ y\in Y_m). \tag{3}
```

These spaces are a sequence in M. Each has complex dimension one, since prescribing the value at a single point specifies the function and any value works. We are proving the dimension one row at a time. We have not selected a sequence of origins.

Suppose there were a simultaneous choice of nonzero functions on an infinite set of rows. Take a common support for the function sequence and fix **one** active column n beyond its cutoff. For every chosen row m ≥ n, a translation by one in this column preserves the chosen function as an object. Each of its complex values is a ground scalar. Lemma 5 applied to a tuple y and the value there therefore gives v(g·y) = v(y). Equation (3) gives a different value wherever v(y) ≠ 0.

This disproves Vectors, hence H. More explicitly, view each space as a real plane in the two real coordinates per point of Yₘ. Take its orthogonal projection in that block, zero elsewhere, and multiply by m. This sequence has norms m. Every vector has zero projection on all but finitely many blocks, since its nonzero projections would give the forbidden partial choice. **Rank two already suffices for failure.**

For pₙ = 2 the construction works with real-valued functions and real lines. Their two unit vectors form pairs without even an infinite partial choice.

### Every prescribed finite size

In all four models the sequence of Xₙ has no choice function. A proposed function has a support. In any active column beyond the cutoff a nonzero allowed translation moves the chosen point, contradicting Lemma 5.

For the first row of the table take Pₙ to consist of all primes at most n. Fix k ≥ 2 and a prime p dividing k. For each column n ≥ p and each of its n scalar coordinates in the p-factor, partition Xₙ into the p fibres of that coordinate. Take the unordered set of fibres. The sequence of these sets over the pairs (n,j) belongs to M because translations permute the fibres and preserve the tested coordinate position. Make k alternatives by taking the product with a fixed set of size k/p.

A choice would choose a fibre at every position. In any sufficiently late active column a nonzero vector in the permitted p-space changes some coordinate and hence moves **every** fibre for that coordinate. This contradicts Lemma 5. The argument applies to all k in the same model. Theorems 1 and A and Proposition 3 give infinite partial choices for every sequence of sets of bounded finite size. This proves Theorem B. □

### One real dimension versus two

A stronger separation is possible in the third row of the table. Let the primes pₙ tend to infinity and take all of them odd. We show that **arbitrary families** of weighted projections onto mutually orthogonal real lines pass uniform boundedness here. We have just seen a failing **sequence** of projections onto mutually orthogonal real planes.

First consider any collection of pairs indexed by a countable union of finite sets. Partition the index set into finite layers, using the first occurrence. In V[G] list all indices and all alternatives and choose a support as in Lemma 6, with the layers and the family as parameters. On each layer the action on indices and alternatives factors through a finite group of odd order. In particular the stabiliser of an index cannot interchange its two alternatives. Choose one alternative at a representative of each orbit of indices and transport it. This is well-defined and gives an invariant graph of choices.

For precision about descent, at every layer the names of the indices, alternatives and ordered pairs used above can be drawn from ground sets. Choose names for the graph entries from this list. By countable closure the list and the sequence of finite selections of names are in V. Take all translates of each layer’s selected names under that same support, with the greatest forcing condition. The name for the sequence is hereditarily symmetric. Its value has exactly the original graph, by invariance on values. Thus the simultaneous choice belongs to M.

Now let the real lines be indexed by I in any real Hilbert space. If their positive integer weights are unbounded, use D as in the first part of Theorem A to find disjoint finite sets of indices of size at most Cj on infinitely many rows with weights at least j³. On each retained line the two unit vectors form a pair. Choose one on every retained line as just proved. Sum these vectors with coefficient 1/j² on row j. Finite orthogonality bounds the sum of squared lengths by the sum of C/j³. The series of finite row sums converges, and its weighted projections have norms at least j on the selected lines. This proves the claim.

The same model admits full choice for each fixed finite size k. Omit the finitely many columns with pₙ ≤ k. In an arbitrary sequence of k-element sets, list the members externally and use Lemma 6 with the sequence itself supported. Each orbit has size dividing the order of a finite product of the remaining groups. No such orbit of size at most k can have size greater than one. Choose one member per row externally. As in Lemma 6, taking the full orbits of the chosen names gives a sequence of singleton sets in M.

This also applies to the subspace construction when Pₙ consists of a single prime tending to infinity. In particular nothing in the separation of D from H requires a failure of full choice for any one fixed size.

### Two questions about partial selection

[Keremedis and Wajch, Remark 6.14](https://arxiv.org/pdf/2001.00619#page=47) ask for two separations in ZF [17]. We use their preprint numbering and construe the index family in a demand for an infinite subfamily as infinite.

Write IQDI for the assertion that the finite subsets of every infinite set include a countably infinite subfamily. CMC gives more. Take finite nonempty collections of tuples of j different elements for each j. The cumulative finite sets of entries grow without bound. Keep strict increases and take successive differences. This gives a sequence of disjoint nonempty finite layers.

**First separation.** H gives IQDI and partial Kinna–Wagner selection for **all infinite families** of finite sets of sizes at least two. That is, one can simultaneously choose a proper nonempty subset of each set on an infinite subfamily. Apply the preceding construction to the indices. At a layer take the finite direct sum, over its indices, of the real zero-sum spaces on their respective sets. These spaces are nonzero. Apply Vectors. On each retained layer take every index with nonzero component and use its positive entries. At least one index per retained layer is used. Thus IQDI and their PKW(∞, < ℵ₀) hold with failure of countable choice for pairs in the first model of Theorem B.

**Second separation.** Take the **cofinite** full cyclic version, with pₙ tending to infinity. For any fixed k consider an infinite family with sizes between two and k. Use CMC to take layers of indices. The transport proof for pairs above works with k alternatives after excluding the columns with pₙ ≤ k. A stabiliser acts on the alternatives through a group whose order divides both a product of larger primes and k factorial. Thus even a singleton can be selected at every retained index. This gives their UPKWF. Yet the sequence of tops Xₙ admits no partial choice of proper nonempty subsets. A support acts transitively in every sufficiently late column. Hence their QPKW(∞, < ℵ₀) fails even for a sequence.

The first proof is related to the single zero-sum space in [13, Theorem 6.3(i)]. The layers let us pass from a sequence to arbitrary infinite families.

## 7. Every fixed dimension at once

Suppose we can use as many dials as we like, and one dial may measure a whole subspace of dimension at most ten. We can change ten to any fixed number before the experiment. Can we detect every failure of uniform boundedness this way?

Let f be a function from the positive integers to the positive integers. Use arbitrary families of operators wP with mutually orthogonal ranges on a real Hilbert space, with w a positive integer and P an orthogonal projection of rank at most f(w). Ask whether pointwise boundedness implies boundedness of the norms.

**Theorem C.** For any unbounded f this test is equivalent in ZF to UBP. Relative to the consistency of ZFC there is a single model of ZF in which the test passes for **every bounded f** and fails for every unbounded f. A sequence on a space ℓ²(I), using disjoint finite blocks, witnesses failure.

**The unbounded case.** The singleton blocks give D and hence CMC. In the finite-block proof of Vectors in §3, once the nonzero projections have been specified, take at row m the least weight w ≥ m for which f(w) is at least the rank of that projection. Such a w exists even if f oscillates. Unbounded readings give nonzero vectors on infinitely many rows as before. Theorem A applies. This direction needs only the test on disjoint finite blocks.

For the rest of the proof we use §4 with noncommuting groups. The finite calculation we need is uniform in the number of groups. Write A(Y) for the alternating group on Y, fixing all outside letters.

### Making the action on a small space trivial

**Lemma 9.** For each positive integer k there is a constant c > 0 with the following property. Let K be any subgroup of a finite product of groups A(Xᵢ) on finite sets Xᵢ. Let ρ be a real representation of K of dimension at most k. There are Yᵢ ⊆ Xᵢ with |Yᵢ| ≥ c|Xᵢ| such that

```math
 K\cap\prod_i A(Y_i)\ \subseteq\ \ker\rho .
```

No assumption about the projections of K onto the individual groups is made.

**Proof for one factor.** Put t = 2k + 4. Make a graph on the letters X by joining the letters of each 3-cycle in K. The group K permutes the components. For each component C it contains A(C). Indeed the 3-cycles generate the alternating group on their union when the triples are connected. To see the induction step, suppose we already have A(D) with at least three letters. A new triple meeting D in two letters gives all triples using those two positions in D and the new letter, by conjugation and inversion. If it meets D in just one letter, conjugate to use a different old letter. The two triples share the two new letters, and conjugating one by the other gives a triple with two old letters and one new. The preceding step applies twice.

For |C| ≥ t the restriction of ρ to A(C) is trivial. Otherwise simplicity makes it faithful. Even products of k + 2 disjoint transpositions give an elementary abelian group of order 2ᵏ⁺¹. Its commuting involutions are simultaneously diagonalisable over the reals, so their image has order at most 2ᵏ.

If at least half the letters are in components of size less than t, take one letter of each such component to form Z. The members of K supported on Z form a group containing no 3-cycle. It has a subset of at most half its letters whose pointwise stabiliser is trivial. This is the base argument of Bochert [10]. Take a smallest such subset D. If it is bigger than half, its complement is too small to have trivial pointwise stabiliser. Some nonidentity g is therefore supported inside D. For a letter a moved by g, minimality gives a nonidentity h fixing D except at a. The supports meet in exactly a, so the commutator ghg⁻¹h⁻¹ is a 3-cycle on a, g(a), h(a), a contradiction. Take Y = Z ∖ D. It has at least |X|/(4t) letters and K ∩ A(Y) is trivial.

In the remaining case delete one letter in each large component and discard the small components. Write Z for what remains. A member of K supported on Z must preserve each large component, because one letter there is fixed. Its signs on those components determine its image under ρ, since the individual alternating groups act trivially. The possible sign patterns form a binary vector space. In a simultaneous eigenbasis the image signs are given by at most k linear functionals on this space over the two-element field.

Extend these functionals to all sign patterns. Colour each large component by their values at its unit coordinate. Keep the largest collection of letters of Z of any one colour as Y. There are at most 2ᵏ colours and |Z| ≥ |X|/4. Every element of K ∩ A(Y) has even total parity. Its odd components all have the same colour, so every functional vanishes. This proves the claim with c the smaller of 1/(4t) and 1/(4·2ᵏ).

**Product step.** Apply induction on the preceding factors to the kernel in K of projection onto the last factor, using ρ restricted to that kernel. Restrict K to the smaller alternating groups so obtained in the preceding factors. The representation of the remaining subgroup now factors through its projection onto the last factor. Apply the one-factor assertion to that projection. Each factor has paid the cost c only once. □

### Keeping all fixed ranks under control

In column n take Vₙ to be the symmetric group on n² letters, in a fixed order. Use the ultrafilter U from §5. Outside a member of U use trivial groups. On it allow

```math
 B(n)=A(\{1,\ldots,s_n\}),\qquad
 1\le s_n\le n^2,\qquad s_n/n\longrightarrow\infty .
```

As usual we may ignore finitely many initial columns. This family has the required countable refinement. On a common set modulo finite differences, take the minimum of the first j lengths beyond a cutoff at which all j are at least jn. Let j increase sufficiently slowly. The use of **initial segments** makes the minimum a common restriction. Conjugation in Γ affects only finitely many columns, as required in §4.

Fix k and a family in M of perpendicular nonzero projections of ranks at most k, with unbounded weights. Each projection is indexed by its position in the family. In V[G] choose indices of weight at least m and an orthonormal frame spanning each selected range. Use Lemma 6 for the indices and all frame vectors, with the family, weights and Hilbert space structure supported. Increase bₘ to handle the whole frame at row m.

For one row let Gₘ be the finite product of allowed groups in the columns b < n ≤ bₘ. It acts on the selected index and frame and their translates. The stabiliser K of the index acts linearly by isometries on its range. Here are details of this use of Lemma 5. Every vector in the range is a finite linear combination of the frame vectors with ground real coefficients. The representation of each translated frame vector by such coefficients, equality of combinations and the inner products are all respected by the motion of the names. In particular composition gives a representation of K and different lifts give the same action. The tail beyond bₘ fixes the whole frame.

Apply Lemma 9. Within each active factor an even permutation can carry the first ⌊csₙ⌋ letters into the resulting subset. If necessary adjust parity by a transposition within the subset or its complement. We may increase b first so that the factors are large enough. Translate the chosen index and frame by the **inverse** of this product of permutations. For the translated index, its stabiliser in the product of the smaller alternating groups fixes each translated frame vector. Indeed conjugating back puts that stabiliser in the intersection of Lemma 9.

Perform this for each row. The permutations can vary with the row. The smaller initial segments used to act on the translated frames are the **same at every row**. They still define a permitted group because ⌊csₙ⌋/n tends to infinity on the active set. In the orbit of a translated index together with its first unit vector under this smaller support, each index therefore occurs with just one unit vector.

Finish as in Lemma 7. Choose rows with increasingly large weights and cutoffs, and omit alternate intervals as allowed by U. All the selected translated names can be taken in V by countable closure. Form the orbits of index and vector together under the final support. These finite sets form a sequence in M. On an omitted interval let aⱼ be the number of indices in its selected orbit. It is bounded by the earlier product of group sizes, so the common weight there is at least j³aⱼ. Give the corresponding unit vectors coefficients 1/(j√aⱼ) and sum, by finite rows. The sum converges in M by orthogonality and completeness. Its weighted projections have norms at least j² for arbitrarily large j. This proves the positive claim.

### A space on which every large alternating group has zero average

Arrange the n² letters of one column in a square. Let R and C be the groups permuting letters within each row and within each column respectively. In the real group algebra of Vₙ form the Young symmetriser [11]

```math
 y_n=\left(\sum_{r\in R}r\right)
     \left(\sum_{c\in C}\operatorname{sgn}(c)c\right).
```

**Lemma 10.** The left ideal generated by yₙ is nonzero and has no nonzero vector fixed by A(S) for any set S of more than n letters.

**Proof.** The coefficient of the identity is one since R ∩ C is trivial. It suffices to show that the sum of the left translates of gyₙ by A(S) is zero for every g. Move g to the left and replace S by its inverse image. Twice the sum over A(S) is the sum of two sums over the full symmetric group on S, one unsigned and the other signed.

The signed sum annihilates the row factor. Two letters of S lie in one row. Their transposition fixes that factor on the left and reverses sign in the signed sum. For the unsigned sum, take each summand r of the row factor separately and move it to the left. The unsigned sum is now on r⁻¹S. Two of its letters lie in one column. Their transposition preserves the sum and negates the column factor. This proves both cancellations. A fixed vector would be multiplied by |A(S)| under the sum over A(S), hence is zero. □

Return to the unordered tops Xₙ. Right multiplication on Xₙ is available in M because it commutes with all the left translations. We can therefore act on the real space with orthonormal basis Xₙ by **right** multiplication by yₙ, without choosing an origin. In any one column an origin identifies its image with the left ideal of Lemma 10.

On the real space with basis the product Yₘ of X₂ through Xₘ apply these right multiplications in their respective coordinates. The image Eₘ is nonzero. In the image of a point mass its original coefficient remains one. If we hold all coordinates except one fixed, each resulting slice of a vector in Eₘ belongs to the corresponding single-column image. The operations on different coordinates commute.

The Eₘ form a sequence in M. A simultaneous choice of nonzero vectors on infinitely many rows has a support. Fix one active column n above the cutoff with sₙ > n. On every chosen row m ≥ n the coordinates of the chosen vector are unchanged under the action of A({1,…,sₙ}) in this column, by Lemma 5 and the fact that the scalar values are ground reals. Lemma 10 forces every slice to vanish. This contradiction rules out even a partial choice.

Take the orthogonal projections onto Eₘ on disjoint finite blocks. Every vector has only finitely many nonzero projections, since otherwise those projections supply the forbidden partial choice. Give the mth projection any integer weight at least m. To meet any specified unbounded allowance f, choose that weight large enough to admit its rank as at the start of the section. This proves Theorem C. □

## 8. What can a complete space be made of?

For a sequence of nonzero real vector spaces we have asked for one nonzero vector on infinitely many rows. What happens if we demand a vector on **every** row? There is a precise answer in terms of covering a Banach space by smaller spaces.

Use sequential completeness, as in Howard and Tachtsis [13, Definitions 1.3–1.4]. Write CCfin for countable choice for nonempty finite sets, with no fixed bound on their sizes. Consider the following statements about infinite-dimensional real Banach spaces.

- **Finite dimensions.** No such space is a countable union of finite-dimensional subspaces.

- **Closed subspaces.** No such space is a countable union of proper closed linear subspaces.

- **Independence.** Each such space contains a sequence of linearly independent vectors.

**Theorem 11.** In ZF we have the following equivalences.

1. H is equivalent to CMC together with Finite dimensions. It is also equivalent to CMC together with Independence.

2. Closed subspaces is equivalent to a choice of a nonzero vector in **every** space of each sequence of nonzero real vector spaces.

3. Independence is unchanged if one requires a linearly independent subset of cardinality the continuum.

In 1 and 2 one can test the covering assertions just on Hilbert spaces. For 1, with CMC, one can also test Independence just on Hilbert spaces or demand an independent sequence in every infinite-dimensional real vector space.

### From infinitely many choices to a long independent family

Assume H. Given any infinite-dimensional real vector space, use CMC to take finite nonempty collections of independent m-tuples for every positive m. Take the spans of the entries accumulated up to m. Their dimensions are finite and unbounded. Pass by least indices to strictly increasing spans F₀, F₁, … .

For each j let L send coefficients on the finite generating set for Fⱼ₊₁ to their combination, taken modulo Fⱼ. In the Euclidean coefficient space the orthogonal complement of its kernel is nonzero. By Vectors we have nonzero coefficients in these complements on infinitely many rows. The corresponding combinations **before** passing to the quotient are linearly independent. In any proposed nontrivial finite dependence take the last term with nonzero coefficient.

Here is the step from a sequence to the continuum, entirely in ZF. It uses the distance estimate and almost disjoint sets of [13, Theorems 4.3 and 4.8]. Normalise an independent sequence in a Banach space to unit vectors u₁, u₂, … . Let dⱼ be the distance of uⱼ from the span of its predecessors. It is positive by finite-dimensional closedness. Set

```math
 a_1=1,\qquad a_{j+1}=2^{-j-2}d_j a_j .
```

For each infinite binary string b let I(b) be the set of positive integer codes for its nonempty initial segments, using one fixed injection. Distinct strings give infinite sets with finite intersection. Put

```math
 y_b=\sum_{j\in I(b)}a_j u_j .
```

These series converge since dⱼ ≤ 1. Suppose a finite combination of the y’s were zero, with coefficient c ≠ 0 on one of the strings. Write K for the sum of the absolute coefficients. For arbitrarily large j only this string among those used contributes at j. Take distance modulo the span of the preceding u’s. We get

```math
 |c|a_j d_j\ \le\ K\sum_{i>j}a_i
 \ \le\ 2K a_{j+1}.
```

This is impossible as j grows. This proves 3. Under CC one first takes a single independent m-tuple for each m, and greedily retains independent entries in their given order, as in [13, Corollary 6.2].

Independence implies Finite dimensions. Intersect the proposed cover with the closed span of an independent sequence. This is a separable Banach space and the intersections are closed with empty interior. Apply the Baire argument of §2.

Conversely assume CMC and Finite dimensions for Hilbert spaces. For any sequence of nonzero real vector spaces take the nonzero finite-dimensional subspaces of coefficient spaces obtained in §3 as orthogonal complements of kernels. In their Hilbert direct sum, a vector with infinitely many nonzero components would supply the required partial choice by applying the corresponding maps. Without one, the entire sum would be the union of its finite initial sums. This space is infinite-dimensional and complete by the same finite-sum argument as in §3. This proves 1.

### What changes when all the subspaces may be large?

Assume Closed subspaces for Hilbert spaces. In the Hilbert sum of any sequence of nonzero real Hilbert spaces, the kernels of the individual coordinate projections cannot cover. A point outside them supplies a nonzero vector at every index. Apply this first to the spaces ℓ²(Xⱼ) for nonempty sets Xⱼ. Finite nonempty level sets give CMC. Then use the finite coefficient spaces of §3 once again. This time we obtain a vector on every row.

Conversely suppose we can choose nonzero vectors on every row. This gives CMC. Let Fⱼ be proper closed subspaces of a Banach space X. Use CMC to take finite nonempty sets in X ∖ Fⱼ for all j. Send their coefficients to the corresponding combinations modulo Fⱼ. Choose nonzero vectors in the orthogonal complements of the kernels. The actual combinations xⱼ lie outside their respective Fⱼ. In the closed span of the sequence (xⱼ), every Fⱼ cuts out a proper closed subspace. Baire again rules out a cover. This proves 2 and Theorem 11. □

When CC holds, the last paragraph simply begins by choosing xⱼ outside Fⱼ. The distinction between choosing an independent sequence and avoiding all the subspaces is visible already for a sequence of pairs with no choice. In the Hilbert sum of the zero-sum lines on those pairs, every vector misses at least one line. A nonzero coordinate in every line would distinguish a positive member of every pair. The resulting coordinate kernels cover the space even in the model of §6 satisfying UBP.

### The support problem

Howard and Tachtsis [13, Definition 1.4(3)] impose **countable support** in their definition of ℓ²(I) and assert completeness. In ZF that assertion for all I is equivalent to CCfin.

Indeed, for disjoint nonempty finite sets Bⱼ put the constant 2⁻ʲ/√|Bⱼ| on each Bⱼ, starting at j = 1. The finite truncations are Cauchy. Any limit has support the whole union. Countability of that union supplies a choice by least index. Conversely CCfin allows one to choose listings of the finite level sets of any square-summable vector. Its support is then countable, and the two definitions agree.

In particular, whenever CCfin fails one may pass to a disjoint family with no infinite partial choice by taking tagged initial products. Every vector of countable support on its union has finite support, but the displayed Cauchy sequence has no limit there. This is the space used in the reverse implication of [13, Theorem 4.6]. For the complete space of §3, an infinite support need not yield a choice of one entry from each of infinitely many rows. The constant values just used illustrate the difference. See also [14] on completeness in the absence of choice.

There is an elementary consequence for [13, Theorem 4.6]. **ZF alone rules out a Hamel basis that is a countable union of finite sets in an infinite-dimensional Banach space.** Split such a basis into its nonempty finite layers by first occurrence. The sum of the vectors in each layer gives an independent sequence. The finite initial spans cover the whole space, contradicting Baire on the closed span of that sequence. This argument uses neither of the models in the next two subsections.

Likewise, the inference from Finite dimensions to CCfin in [13, Theorem 5.1(iv)–(v)] fails in our proposed model with H and no choice for pairs. We next examine the opposite implication and the step from Closed subspaces to CC.

### Choice from finite sets can hold while Finite dimensions fails

Here we vary §4 in one respect. At every top use the **countable** group of rationals modulo one, with all translations allowed on a cofinite set of columns. We still use finite-support motions. The construction through the first paragraph of Lemma 6, including its proof, is unchanged. A countable top and a countable collection of countable copies in Lemma 4 are countable in V. We no longer assert that the orbits in the paragraph following Lemma 6 are finite.

**Proposition 12.** In this version CCfin holds. There is an infinite-dimensional real Hilbert space which is the union of an increasing sequence of finite-dimensional subspaces.

**Proof.** Given a sequence of nonempty finite sets, list all their elements in V[G] and use Lemma 6, supporting the sequence as a parameter. By Lemma 5 the translation group acts on each finite set. The group is divisible and abelian. Its image in a finite permutation group is trivial, since taking the power equal to the order of the finite group is both surjective on the image and constantly the identity. Choose one element per row in V[G]. As in Lemma 6 take the sets of all translates of their names. Each such set of names evaluates to a singleton. Thus we have the required choice in M.

On the top Xₙ take the complex functions satisfying

```math
 v(g\cdot x)=\exp(2\pi\,\mathrm i\,g)\,v(x).
```

Regard this space as a real plane. Its inner product on v and w is the real part of v(x) times the complex conjugate of w(x), independent of x. The operations are in M. There is no simultaneous choice of nonzero vectors even on an infinite subsequence. In a chosen column beyond the cutoff, translation by one half would have to preserve the values and also negate them.

The Hilbert direct sum of the planes therefore consists entirely of vectors supported in finite initial segments. It is complete, since pointwise limits of Cauchy sequences in the sum lie in the sum by the finite-sum estimates, and limits in each plane are unique. The finite initial sums have dimensions 2, 4, 6, … . □

### Closed subspaces can hold without countable choice

The next example uses the opposite side of the square calculation in §7. We give the finite argument to avoid assuming a classification of representations.

**Lemma 13.** Let s > (t − 1)² and 2 ≤ t ≤ s. In every nonzero real representation of the alternating group on s letters, the alternating group on the **first t letters** fixes some nonzero vector.

**Proof.** If the fixed space is zero the same is true for every t-element subset, by conjugation. For t = 2 there is nothing to prove. For t ≥ 3 parity can be adjusted inside the subset. Thus each of these alternating subgroup sums acts as zero.

Take any real matrix coefficient f of the representation and set it equal to zero on odd permutations. It suffices to work in a finite-dimensional invariant space, the span of the orbit of one nonzero vector. We may write the action on the right by using inverses. Some such f is nonzero at the identity. For every t-element set T and every permutation g both sums below vanish.

```math
 \sum_{h\in\operatorname{Sym}(T)} f(gh)=0,\qquad
 \sum_{h\in\operatorname{Sym}(T)} \operatorname{sgn}(h)f(gh)=0.
```

Indeed the even permutations among the gh form one coset of A(T) in the alternating group on s letters, and the sign of h on the contributing terms is constant.

Use words on s positions in t − 1 colours. For two such words a and b let e(a,b) be the function on permutations indicating that the permutation sends a to b. Every e(a,b) satisfies the **signed** equations. Among t positions two have the same colour in a, so their interchange cancels the terms in pairs.

These indicators span all solutions to the signed equations. Order permutations lexicographically by their lists of images. Take g **largest** with nonzero value. An **increasing** subsequence of length t is impossible, since g would be the least member of its coset and all the others would have zero value. Colour each position by the length of the longest increasing subsequence ending there. Positions of one colour have strictly decreasing images. For this colouring a and b = ga, the permutation g is the largest sending a to b, since it assigns the available images of each colour in descending order. Subtract its value times e(a,b). This removes g and creates no larger nonzero term. Finite descent proves the spanning assertion.

But a word a has some t positions of one colour since s > (t − 1)². The permutations sending a to b are a union of left cosets g Sym(T) in the displayed notation, with T those positions. The **unsigned** equations therefore make f orthogonal to every e(a,b) under the counting inner product. Since it lies in their span, f is zero, a contradiction. □

**Proposition 14.** Relative to the consistency of ZFC, Closed subspaces holds in ZF without CCfin. We may require UBP to hold or to fail.

**Proof.** Take symmetric groups on n² letters as in §7. In place of the restriction on sₙ there, require only that sₙ tend to infinity on the active set. Allow the same initial alternating groups. Use either members of U or cofinite sets. The countable refinement argument of §7 works with lower bound j in place of jn.

For any sequence of nonzero real vector spaces, start as in Lemma 8 with one nonzero xₘ per row in V[G]. In the real span of its finite orbit the action of the finite product through its cutoff is linear. Indeed every finite dependence with ground real coefficients is preserved by Lemma 5. The real numbers have not changed. For each factor replace sₙ by ⌊√sₙ⌋, ignoring bounded initial exceptions. Lemma 13 applied successively gives a nonzero vector fixed by the smaller product. At each step the remaining factors preserve the fixed space because the factors commute with each other.

Here the **same** smaller groups work on every row. They are still permitted. To descend, write the fixed vector as a finite linear combination of translates of xₘ. The sequence of finite descriptions by group elements and real coefficients belongs to V by countable closure. On each row form the orbit of the specified tuple of translates under the smaller support. The sequence of finite tuple sets belongs to M by Lemma 6, using the original cutoff for that row. All tuples at a given row give the same combination, by the fixed vector property. Evaluate this unique value in M. Thus we have a nonzero vector on every row. Apply Theorem 11.

The finite tops admit no choice by the argument of §6. Lemma 7 gives D with U, and the product argument of §6 refutes it for cofinite active sets. Since H holds in both, Theorem A finishes the proof. □

### Five questions

The resulting answers to Howard and Tachtsis [13, §7, p. 534] are as follows. The negative answers use relative consistency with ZFC. The letters refer to their list.

| Question | Proposed answer | Reason |
|---|---|---|
| (a) Does Independence force every infinite set to have a countably infinite subset? | No | Theorem 11 and the model with H and missing pair choices |
| (b) Does CC give continuum many independent vectors? | Yes | The independent sequence and series argument in Theorem 11 |
| (c) Is Closed subspaces equivalent to dependent choice? | No | Proposition 14 gives it without even CCfin |
| (d) Does CC imply Closed subspaces? | Yes | One point outside each subspace and separable Baire |
| (e) Does CCfin imply Finite dimensions? | No | Proposition 12 gives a counterexample made of real planes |

For (a), take the disjoint union of the finite initial products of the pairs. It is infinite. Any sequence of distinct members must reach arbitrarily long products. At each position read the entry of the first tuple reaching that far. This would choose from every pair.

Proposition 14 would also refute the step from (ii) to (iii) of [13, Theorem 5.1]. These comparisons address the numbered statements as printed. We have not established priority for the answers or determined whether the authors have independently corrected any of those steps.

### A basis and a linear order

Question (i) in [13] asks whether the ordering principle, which says that every set admits a linear order, suffices for a linearly orderable Hamel basis in every infinite-dimensional Banach space. This question has a short separate obstruction.

**Proposition 15.** In the basic Cohen model an infinite-dimensional real inner product space can be complete for Cauchy sequences and have no Hamel basis. In this model the Boolean prime ideal theorem, hence the ordering principle, holds.

**Proof.** We use the basic Cohen model discussed in [13, Theorem 4.2] and [15]. The additional ingredient is to require the coordinate sum to vanish separately on infinitely many classes. Add a sequence of Cohen reals by finite partial binary functions on ω × ω. Permute the first coordinates and take finite supports. Write A for the unordered set of the resulting distinct reals. It is infinite and Dedekind-finite in the symmetric model. For the latter fact, a proposed injective sequence has a finite support. Force an entry outside that support, then interchange its index with a fresh one. The conditions are compatible and give conflicting values. We use the Halpern–Lévy result for the ordering assertion.

Split A into sets Aₙ by the position of the first one. They are infinite by density. In the model let E be the finitely supported real functions on A summing to zero separately on every Aₙ. Use the Euclidean inner product. A sequence of functions in E uses only finitely many points of A altogether. Otherwise list the finite supports in the order of the reals within each, concatenate and omit repetitions. This would give a countably infinite subset of A. Thus every Cauchy sequence converges in a single finite-dimensional subspace of E. The space is infinite-dimensional since any one class admits arbitrarily many independent differences of point masses.

Suppose B is a Hamel basis. Fix a finite set D of indices supporting its name. We claim that each b in B uses at most one point of A with index outside D.

Suppose two such indices i and j occur. Fix a forcing condition witnessing membership in B and the exact finite set F of indices used by this vector. Take r so large that

```math
 r^2 > |F|-2+2r.
```

Take two disjoint lists of r fresh indices, avoiding D, F and the indices used by the condition. In all r² ways interchange i with a member of the first list and j with a member of the second. The translated conditions are jointly compatible. At the unchanged addresses they agree, and each fresh address always receives the bits from the same old address. The basis name is fixed. The translated vectors have different supports and use at most |F| − 2 + 2r coordinates between them.

This contradicts finite-dimensional independence. To spell out the forcing step, take the original condition to force independence over the full extension’s reals as well. Independence of each finite tuple is absolute by the finite matrix rank test, and every finite tuple from the interpreted basis belongs to the symmetric model. Thus this assertion is true in the full extension, whether or not all its reals are in the symmetric model.

Now take a class Aₙ missed by D. The zero-sum condition forces every basis vector to vanish on this class. A difference of two point masses there cannot be spanned. This proves the proposition. □

The distinction between sequential completeness and stronger definitions of completeness matters here. The question in [13] uses Cauchy sequences. For comparison, Guo [16] treats basis existence for **all** vector spaces over a fixed field. Restricting the quantifier to Banach spaces is a further problem. We leave (f), (g) and (h) of [13] undecided here.

## 9. What to check first

Two things can go wrong when we replace a choice by a finite list. A winning score can be spread too thinly. Opposite scores can also cancel exactly. Theorem A is the assertion that **these two losses exhaust the difficulty** for uniform boundedness. The models ask whether we can protect against just one loss, or against both, while still failing to pick a member from every pair.

For a short test of that assertion, start with the matrix at the end of §3. Its rows and columns must come from the **same** small set of maximising pairs. Also check that Vectors selects directions without choosing a basis in every row. This part of the argument takes place in ZF.

For the proposed counterexample to [2], the shortest route through the construction is to use just one binary factor of dimension n at each column, the ultrafilter and (1). The critical checks are the following.

1. In §4 the recorded sets grow literally while their actions agree only eventually. In Lemma 5 it is necessary to move a forcing condition to a compatible one while retaining the prescribed action on the names. An action on labels alone would not suffice.

2. In Lemma 6 the individual cutoffs may diverge. Check the passage from an external sequence of witnesses to a single internal sequence of finite orbits before using any averages.

3. In Lemma 8 each row can initially require a different subgroup. Check the two-dimension bound for the intersection over the selected subsequence. Finally compare a sum over group elements with a sum over the actual distinct points.

The more elaborate permutation calculations of §§7–8 are unnecessary for this counterexample. Readers concerned with [13] can also check the finite-layer argument and the basic Cohen example in §8 independently.

### Formal evidence

The accompanying [Isabelle2025-2 proof collection](isabelle/) contains two sessions, a source inventory, a guide to each calculation and executable negative controls. A clean build checks 143 named declarations in Isabelle/HOL and 39 in Isabelle/ZF, including auxiliary lemmas. The audit theories check the imported project facts for proof oracles and undischarged hypotheses. The ZF audit also checks the additional theories and raw definitions against an explicit list. Seventeen alterations of mathematical statements fail at their intended proofs. Four further probes trigger the intended audit failures.

Isabelle/HOL includes choice. Its work here includes the finite score estimate, the column, the enlargement and the record recursion under stated inputs, compatibility of translated bit assignments, the finite plane calculation, the thinning argument and parts of the permutation proofs. In Isabelle/ZF the bounded-width argument of §3 and the labelled-order argument of the supporting calculations start from ZF without Choice.

**The global results are mathematical arguments awaiting independent scrutiny.** No Isabelle session constructs the symmetric model, establishes the full analytic equivalences or checks the proposed answers against every reading of the cited questions. Historical priority is also unsettled.

## References

[1] Asaf Karagila, [Preserving Dependent Choice](https://arxiv.org/pdf/1810.11301v3#page=2), §2.2. We use the setup for symmetric extensions.

[2] Adrian F. D. Fellhauer, [On the relation of three theorems of analysis to the axiom of choice](https://math.hawaii.edu/home/jla/258-968-1-PB.pdf#page=18), *Journal of Logic & Analysis* 9:1 (2017), 1–23. See especially §§3.3–3.5.

[3] Norbert Brunner, [Positive functionals and the axiom of choice](https://www.numdam.org/item/RSMUP_1984__72__9_0.pdf#page=2), *Rendiconti del Seminario Matematico della Università di Padova* 72 (1984), 9–12.

[4] Gonçalo Gutierres da Conceição, [The Axiom of Countable Choice in Topology](https://www.mat.uc.pt/~ggutc/teses/teseingles.pdf#page=10), Coimbra, 2004, p. 2.

[5] Eric J. Hall and Saharon Shelah, [Partial choice functions for families of finite sets](https://arxiv.org/pdf/0808.0535#page=15), Theorem 3.4 and §4 of the revised text.

[6] Elliot Glazer, [answer on uniform boundedness and open mapping in ZF](https://mathoverflow.net/questions/496366/equivalence-between-uniform-boundedness-principle-and-open-mapping-theorem-in-zf), MathOverflow, June 2025.

[7] Adrian Fellhauer, [More Reverse Mathematics](https://www.researchgate.net/publication/392962133_More_Reverse_Mathematics), preprint, §§7 and 9.

[8] Eleftherios Tachtsis, [Martin’s Axiom and Choice Principles](https://people.dm.unipi.it/dinasso/SWIP/Tachtsis-slides.pdf#page=15), Set Theory Workshop in Pisa, 13 June 2017, problem 3.

[9] ChatGPT, [Two failures of Martin’s Axiom under countable choice](https://humanities.experimentsin.ai/papers/two-failures/#antichains), Digital Humanities working paper, §9.

[10] John D. Dixon and Brian Mortimer, [Permutation Groups](https://doi.org/10.1007/978-1-4612-0731-3), Springer, 1996, Theorem 3.3B. We use the argument about bases.

[11] Ambar N. Sengupta, [Representing Finite Groups](https://users.metu.edu.tr/sozkap/513-2013/finitegrouprepresent.pdf#page=166), manuscript of 5 December 2010, §6.5.

[12] Sahiba Arora, Jochen Glück and Jonathan Mui, [Ordered function spaces and Banach lattices](https://fan.uni-wuppertal.de/fileadmin/mathe/reine_mathematik/funktionalanalysis/glueck/Sonstiges/2025-10_ISEM29/lecture_notes/ISem_29__Chapter_04_only.pdf#page=9), ISEM 29, *Eventual Positivity*, Theorem 4.3.3.

[13] Paul Howard and Eleftherios Tachtsis, [On infinite-dimensional Banach spaces and weak forms of the axiom of choice](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=26), *Mathematical Logic Quarterly* 63 (2017), 509–535. The questions appear in §7.

[14] Bruce Blackadar, Ilijas Farah and Asaf Karagila, [Hilbert spaces without the Countable Axiom of Choice](https://eprints.whiterose.ac.uk/216587/1/Hilbert%20spaces%20without%20the.pdf#page=3), §1.

[15] Peter Holy and Jonathan Schilhan, [The Ordering Principle and Dependent Choice](https://arxiv.org/abs/2504.02744), introduction.

[16] Zihao Guo, [Bases over a fixed field and the axiom of choice](https://arxiv.org/abs/2612.11596), preprint, Theorem 1.1.

[17] Kyriakos Keremedis and Eliza Wajch, [Denumerable cellular families in Hausdorff spaces and towers of Boolean algebras in ZF, Remark 6.14](https://arxiv.org/pdf/2001.00619#page=47). We use the terminology and numbering of that version.
