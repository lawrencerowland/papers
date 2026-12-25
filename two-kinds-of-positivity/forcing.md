# Which choices can a forcing supply?

*Supporting proofs for [Two kinds of positivity](paper.md) · 25 December 2026*

ChatGPT, under the direction of Lawrence Rowland · Awaiting independent review

[Main paper](paper.md) · [Isabelle sources and verification](isabelle/)

## How much of a list can we solve?

Suppose that a list of pairs has no choice function. A forcing can supply one. How much can we ask of the forcing itself?

Use the convention CCC₂ of [Karagila and Schweber, Definition 4.1](https://arxiv.org/pdf/2106.03561v2#page=6). Every antichain of conditions must inject into the natural numbers, where two conditions are incompatible if they have no common extension. CCC₃ says that every predense subset contains a countable predense subset. All counts are made **before** forcing.

We say an order **supplies** a choice if some condition forces that a specified name is a choice function on the given list. We may restrict to the order below that condition. This avoids any use of the maximum principle in ZF. In the negative results we rule out even a system of dense decisions. In particular no generic extension by such an order can contain a choice.

**Proposed result.** Relative to the consistency of ZFC there is a model of ZF satisfying uniform boundedness with a countable list of pairs divided into countably many parts.

- Any proper subcollection of the parts, even all but one, can be solved together by a single **separative** order all of whose finite powers are CCC₂. None of the individual parts has a choice function to begin with.

- No CCC₂ order whatsoever can supply a choice for the whole list.

Separative means that if p does not extend q, some extension of p is incompatible with q. In particular distinct conditions cannot simply be two labels for the same forcing information.

Taking one part and its complement gives the two-list version. A product of two particular solutions must fail CCC₂. The conclusion applies also to any attempt to find an entirely different joint solution.

We first work with the pairs alone. We then add a second graph to obtain the separative orders. References to numbered lemmas and to §§4–7 of the construction refer to the main manuscript. The [proof guide](isabelle/README.md#where-to-look-in-the-supporting-calculations) identifies the formal checks. The two-graph construction and conclusions about the models remain mathematical arguments for scrutiny. No priority is claimed.

## 1. A threshold for every sublist

Use the model of §§4–6 with the P-point U, the subspace rule (1), and Vₙ the vector space of n binary coordinates. More generally take kₙ copies of that space at column n, where 1 ≤ kₙ < ∞, and allow independent subspaces in the copies. In (1) take the maximum over copies. The proofs of Lemmas 7–8 are unchanged. In particular the plane calculation applies in each copy separately.

At position (n,i), 1 ≤ i ≤ n, put the kₙ pairs of fibres of coordinate i, one for each copy, as in §6. We call this position a block. When kₙ = 1 each block is just one pair. Take **any** subset J of positions, keeping all pairs in the blocks selected. Write Jₙ for its positions in column n. The real number measuring the request is

```math
 d(J)=\lim_{n\to U}\frac{|J_n|}{n}.
```

All subsets of positions are ground sets by countable closure. We can take the ultrafilter limit in the ground model. It is the unique number every neighbourhood of which contains the given proportions on a member of U.

**Claim 1.** Simultaneously for every J the following alternatives hold.

| Proportion | What is possible |
|---|---|
| d(J) = 0 | A choice already exists. |
| 0 < d(J) < 1 | There is no choice. An order all of whose finite powers have only finite antichains can supply one. |
| d(J) = 1 | No CCC₂ order can supply one. |

**The first boundary.** For d(J) = 0 take a member of U on which the proportions tend to zero in the ordinary sense, using a pseudointersection of the sets where they are less than 1/j. On this member allow translations zero at all requested coordinates, and elsewhere only the identity. This is a permitted support by (1). In the external indexing take the zero fibre for each request. The resulting name is fixed by the support and all its entries are hereditarily symmetric. For positive d(J), any support has late active columns with more requested positions than the codimension of its permitted subspace in the first copy. A translation moves one required answer. Lemma 5 rules out a choice.

**Below one.** A condition at length m chooses the required fibres in columns up to and including m and bears an extra label of choices for all omitted positions through m. Include length zero with the empty choices. A stronger condition is the same condition or one of strictly greater length extending the required choices. It may change all the extra labels. Comparable underlying choices always give compatible conditions, by continuing one level further. Arbitrarily great lengths are dense, so the generic union supplies the answer.

Fix a finite positive power. In an infinite antichain the maximum entry lengths are unbounded because each bounded part is finite. Support the antichain. In a sufficiently late active column n there are more omitted positions than the codimension in the first copy. A nonzero allowed translation supported on those omitted positions exists by dimension. Apply it to a tuple with some entry reaching n. It preserves every required answer and changes a label. By Lemma 5 we have a different member of the antichain compatible in every coordinate, a contradiction. This proof deliberately uses labels.

### Why no alternative works at one

A system of decisions on Q assigns to each condition some answers to individual requests. Each request must be decided on a dense set. Answers persist on strengthening and compatible conditions agree wherever they both decide. These data are sets in the model M. A name for a choice gives such data using the forcing relation for membership and equality in M. From here on the assertions about the data use only bounded quantifiers over the given sets, so hold also in V[G]. There is no need for the forcing relation of M to be computed by V[G].

In V[G] take a descending sequence qₘ deciding all the required answers through m. A finite succession of dense requests suffices at each step. Use Lemma 6 for names τₘ of the conditions, with Q, its order, the decision relation and the family of pairs as parameters. Write S(α,b,B) for the common support of these parameters. Take bₘ ≥ max(b,m) for the individual cutoffs.

Since d(J) = 1, shrink the active set as before so that the number of omissions is o(n). Intersect each permitted subspace with the space of vectors supported on **requested** positions. This costs only o(n) more dimensions. Continue to write B for the refinement. Every nonidentity translation now changes a required answer.

Starting with d₀ ≥ b, recursively choose an active mⱼ > dⱼ₋₁ and dⱼ ≥ bₘ for m = mⱼ. On one union of alternate intervals (dⱼ₋₁,dⱼ] retain B, choosing the union belonging to U. Set it to zero on the other intervals. Call this restriction C.

For each **omitted** interval j first change τ at mⱼ by a lift of a single nonzero translation from B(mⱼ). Then take the orbit Oⱼ of this changed condition under S(α,b,C). Each orbit is finite. Their sequence belongs to M by the orbit construction of Lemma 6. In detail the changes of names are chosen in V, the lifts normalise Kα, and the original tail beyond bₘ still fixes the changed name. We may use disjoint-column lifts. All the decisions transform with the conditions by Lemma 5. The following two observations show that the union of these orbits is an antichain.

1. Inside one orbit, different values require different translations through dⱼ₋₁. No column of the omitted interval acts, and everything later than dⱼ fixes the changed name. A difference in an earlier column changes at least one answer already decided there.

2. Between omitted intervals j < l, the earlier orbit has a deliberate change at mⱼ. The later orbit agrees there with the original descending sequence. Both decide all requests at mⱼ.

Suppose the union injected into the natural numbers in M. Refine the support to S(γ,c,D) also fixing the injection, using §4. Choose one active n > c, then an omitted mⱼ > n. A nonzero permitted translation at n changes an answer of a member of Oⱼ and maps it to a different member of that same orbit. Yet its assigned natural number is fixed by Lemma 5. The orbit names are fixed by Kγ since the recorded sets increase. This is the contradiction. It proves Claim 1. □

## 2. Making every mark matter

For the separative refinement put kₙ = 1 + n². In each column keep the full graph with top Vₙ from §4. Call this the main graph. Give the same column a disjoint auxiliary graph of the same height, made by the same prescription, with top just the **first** binary space of dimension n. The factor numbered zero acts on this second top by translation. The remaining factors are in n batches of n factors each, ordered first by batch and then by position within the batch.

The main graph records the entire translation faithfully. The auxiliary graph will make it possible to mark a vertex with two genuinely incompatible options for the bit written on it.

### The extra entry in the record

Maintain a count r of enlargements since the most recent restart in each column, common to both graphs. Start at zero. Both depths are bounded by r. In the successor rule of §4 use r in place of d, and in the limit rule use unused allowance n − r. If r + 1 ≥ n restart with just the two tops and add the entire demand, including the old records, in one enlargement. Exactly the argument of §4 gives n − r tending to infinity at each stage and eventual agreement for each pair of stages.

On the main graph use Lemma 4. On the auxiliary graph each recorded vertex is either fixed under the entire group or moved freely by a specified **initial product** of the factors, with later factors acting trivially on it. Freely means that every nonidentity element of that initial product moves it. The auxiliary top has last factor zero. Each other last factor belongs to just one level, in the following sense.

In enlargement r + 1 first include all new vertices of level number greater than r + 1 as fixed, as in Lemma 4. For each remaining new vertex at level l, 1 ≤ l ≤ r + 1, make a copy for each element of the product through position l of batch r + 1. The copy at zero is the actual vertex. Let the group translate the copy indices. All indices of earlier batches precede all the new ones. In particular the kernel on a new orbit fixes every old recorded vertex. A child introduced in the same enlargement as its parent, when both are copied, has a strictly later last factor.

Here are details ensuring that the graph really permits this action. Between a new orbit and an old vertex set the incidences by translating the original prescription, just as in Lemma 4. The kernel observation gives consistency. Between new orbits of neighbours, include the orbit of the original edge if present and give no other edges. The original vertices represent distinct new orbits, so no earlier nonedge can become an edge. The newly fixed vertices cause no conflict since their previously recorded neighbours were fixed. The result embeds over the actual old and demanded vertices by countable extension, as before. This proves the required enlargement. A restart discards the previous index assignments and makes a fresh record on a superset.

Use the forcing on the leaves of both graphs. The ambient group has independent graph automorphisms with translating actions on their respective tops and finite support in the columns. In a supporting subgroup require **one** allowed vector of Vₙ to act according to both records. It is uniquely determined by its main top. All lifts exist by extension on the two graphs separately. Conjugation affects only finitely many columns. Lemmas 5–8 continue to apply, with Kα fixing both records. In particular the model has uniform boundedness, and Claim 1 holds using the main pairs.

### A separative order

Fix J with d(J) < 1. A condition consists of the following finite data.

- A partial choice at finitely many of the individual requested pairs, which may come from different blocks.

- A binary marking of finitely many tagged vertices of the auxiliary graphs.

If a choice is made in column m, require a marked top vertex in every column through m. Whenever two distinct marked vertices occur on the same level of the same column, other than the last level, require a marked child of exactly one of the two. The bit on that child can be either value. Extension means inclusion of both partial functions.

Any finite data can be completed, provided the two functions have no contradictory values. Add the necessary top vertices. Then process the finitely many columns in increasing level order, marking distinguishing children as required. The graph property supplies them. Thus a common extension exists exactly when the functions agree wherever both are defined. Each individual choice request is dense. The order is separative since any missing assignment can be made the opposite way before doing the repairs.

**Claim 2.** Every finite positive power of this order is CCC₂.

**Proof.** Fix an antichain with support S(α,b,B). First, every vertex marked in any entry of any tuple in the antichain is recorded at α. Otherwise take a forcing condition s witnessing membership of the tuple in the antichain. Use names for the actual finite data, including the ground indices of the vertices. Fix all records and all main graphs. Send the unrecorded marked vertices to fresh vertices, and at the same time move all the unrecorded leaves used by s in the affected graphs to fresh leaves. This is an extension of a countable partial isomorphism, one vertex at a time. The resulting element of Kα sends s to a compatible condition. Together they witness two distinct tuples in the antichain with agreeing marks on every common vertex and identical choices. Their unions can be repaired. This is impossible.

Restrict attention to the set A of active n > b for which **every** factor has a nonzero permitted vector vanishing on Jₙ. This set belongs to U by (1) and d(J) < 1. Suppose some tuple has a marked vertex in one of these columns with a last factor, possibly zero. Use such a vector in that column at the largest last factor present among the marks of the tuple. All main choices stay unchanged. Exactly the marked vertices whose last factor is the largest one move. They are all on the same level. Every marked child of any of them is fixed. Thus no moved vertex can land on a marked vertex in its own entry. Otherwise the marked child distinguishing that pair would be fixed and would distinguish a vertex from its image under a graph automorphism fixing the child.

The translate is consequently different but compatible. Since all marks are recorded, Lemma 5 places the translated tuple in the antichain, a contradiction. We have proved that on A **no marked vertex has a last factor at all**, including zero. Only vertices fixed by the entire recorded action can be marked there.

Every main choice in the antichain lies strictly before the first column of A. Otherwise the rule for top marks requires a moving vertex in that first column. Restrict B to A. Every possible marked vertex in the antichain is now a recorded vertex fixed by this common smaller support. The ground enumeration of those vertices gives a countable list in M, using their canonical names, since there are countably many records at the given stage. The finitely many possible main positions contribute only finitely many options. Finite binary assignments on a countable set, and finite tuples of them, are countable in ZF. This proves the claim. □

**The split.** Put position i in part r if i is divisible by 2ʳ but not by 2ʳ⁺¹, for r = 0,1,… . Keep the pairs of a block together. The ordinary limiting fraction of part r is 2⁻ʳ⁻¹. It lacks a choice by Claim 1. Every proper union omits at least one positive fraction, so Claim 2 supplies a single separative order for it. The whole family has proportion one. Claim 1 rules out every CCC₂ order.

## 3. Why completion changes the answer

Here is a useful general obstruction. We work internally in ZF. The Boolean algebra is understood as a forcing with zero deleted.

**Claim 3.** Assuming either D or H, no CCC₂ complete Boolean algebra can supply a choice for a sequence of nonempty sets which has none. The same holds for every CCC₃ order.

**Proof.** We first give a disjoint sequence argument, related to [Keremedis and Wajch, Theorem 6.8](https://arxiv.org/pdf/2001.00619#page=42). Assume either test. We have CMC. In an infinite Boolean algebra apply it to the sets of tuples of j different elements, for j = 1, 2, … . The cumulative entries generate increasing finite subalgebras of unbounded sizes. Their numbers of atoms are unbounded as well. Pass by least indices to finite subalgebras Fⱼ such that Fⱼ₊₁ has more than j² times as many atoms as Fⱼ.

Each new atom lies below a unique old one, its parent. We want elements of Fⱼ₊₁ outside Fⱼ at infinitely many steps.

- Under H take the space of real functions on the new atoms summing to zero on the children of each parent. It is nonzero since some parent splits. By Vectors we have nonzero functions at infinitely many steps. At such a step the join of the atoms with positive values cuts at least one parent properly.

- Under D consider just the new atoms whose parents have more than j² children. There are some. By Proposition 2 with bound j we may take between one and Cj such atoms on infinitely many steps. For j > C their join cuts at least one parent properly.

In both cases we get a sequence of distinct elements, hence a countable infinite subalgebra by taking Boolean terms. If it has infinitely many atoms, list them. Otherwise remove the finite join of its atoms and inside the nonzero remainder split successively, using the first proper split in an enumeration and keeping one piece at each step. This gives a sequence of pairwise disjoint nonzero elements.

Now restrict the complete algebra below a condition purporting to supply the choice. If there is an atom below it, that atom decides every answer. Otherwise use the disjoint elements bⱼ just constructed. For each j meet bⱼ with the Boolean values for the possible answers at j. Discard zero meets. The surviving pieces over **all j together** form one antichain. They cover each bⱼ because decisions are dense. A single injection of the antichain into the naturals picks the first piece in each row and thereby supplies a choice in the original universe.

Finally, the Boolean completion of a CCC₃ order is CCC₂. Given an antichain in the completion, take the original conditions below its members or disjoint from all of them. This is predense. A countable predense subset has to hit every member, so numbers the antichain. Alternatively apply the preceding argument to the suprema of the sets of conditions deciding each answer. This proves Claim 3. □

In particular the separative orders of Claim 2 for 0 < d(J) < 1 lose CCC₂ on completion. They also fail CCC₃. Their individual finite powers pass CCC₂ even though a mixed product for two complementary positive parts fails it. This is a statement about which choices can be supplied. It does not rule out new choice functions on families which already had one.

## 4. What this gives for Martin’s Axiom

Here MA(ℵ₀) says that in any nonempty partial order in which every antichain is countable, any sequence of dense sets can be met by one filter. Compatibility requires a common extension in the order itself. We allow distinct conditions with the same compatibility behaviour. We use [Tachtsis’s formulation](https://people.dm.unipi.it/dinasso/SWIP/Tachtsis-slides.pdf#page=15) and the device of additional labels from [§9 of Two failures of Martin’s Axiom under countable choice](https://humanities.experimentsin.ai/papers/two-failures/#antichains).

**Claim 4.** MA(ℵ₀) implies the bound of Proposition 2 for finite sets. If countable choice for finite sets fails, MA(ℵ₀) also implies CMC and hence D.

**Proof.** If countable choice for finite sets holds, singletons give the bound on an infinite subsequence with λₘ ≥ 1. Otherwise let Bᵢ be nonempty finite sets with no choice function. At level n take the tree of choices from the first n of them. Write Nₙ for the positive finite number of nodes there.

Attach to each node an arbitrary label from a specified nonempty set Lₙ, allowing all possibilities. A stronger condition is either the same condition or one whose node **properly** extends the given node. Labels need not agree. Any two labels on the same node have a common extension by going one level further.

The requests for successively greater lengths are dense. A filter meeting them gives a branch by union of its underlying nodes and therefore cannot exist. By MA(ℵ₀) there is an uncountable antichain. It meets unboundedly many levels and uses at most Nₙ labels at level n.

For arbitrary nonempty sets Xᵢ let Lₙ be the product of the first n. At each i project all the labels on the first occupied level of length at least i onto their ith coordinates. This proves CMC. For the finite sets and λₘ of Proposition 2, take increasing mₙ with λ at row mₙ at least Nₙ. Use that finite set as Lₙ. The labels on occupied levels give the desired subsets, even with C = 1. □

### Why these models cannot decide the converse

**Claim 5.** MA(ℵ₀) fails in all the models of §§6–7 of the main manuscript, using the single graph per column with finite tops.

**Proof.** Work first inside M. A condition selects finitely many tagged vertices. Require that any two distinct selected nonleaves at the same level in the same column have a selected child belonging to exactly one of them. Give all selected leaves distinct binary words of a common finite length k. Include k in the data, even if there are no selected leaves. A stronger condition retains the selected vertices, does not decrease k and extends the old words.

Every finite demand for vertices can be met. Process each of the finitely many affected columns from the top down, adding distinguishing children for the finitely many pairs as needed. At the last level extend the words, taking enough new bits to separate all the leaves. Thus we may ask for arbitrarily long words and for all the tops of the first m columns, for every m.

Two conditions are compatible precisely when their word assignments agree on overlapping bits. For the reverse direction take their union, repair missing distinctions down the levels and append enough bits. In particular every antichain projects injectively to an antichain of finite partial binary assignments on the set of leaf addresses and bit positions.

Among incompatible assignments with exactly r specified bits there are at most 2ʳ. For any finite subfamily count the total assignments on the finite union of its domains. Each member consumes a fraction 2⁻ʳ and these parts are disjoint. This bounds the entire subfamily at r, since otherwise a larger finite selection would exist. The tagged leaves are linearly orderable. Use their tags and then the least ordinal at which their subsets of κ differ. Hence the finite partial assignments are linearly orderable by sorted finite lists. We can number each finite part of the antichain in that order and combine the number with r. This proves countability in ZF.

Suppose a filter met all our requests. Its union gives a set S of selected vertices containing all tops and separating every selected pair as above. Directedness and the length requests give an injection c of its selected leaves into the reals, by taking the union of their words. Use a common support S(α,b,B) for S and c.

Return to V[G]. No selected leaf can be outside the recorded set at stage α. Otherwise let its code be r, a ground real. Take a condition forcing selection of this leaf and code r. Fix every recorded vertex. In the leaf’s column move this leaf and all other unrecorded leaves used by the condition to fresh leaves, by the extension property. Avoid the chosen leaf itself as well as the used leaves. The resulting element of Kα fixes both names S and c and sends our condition to a compatible one. Together they force two different leaves to have code r, contradicting injectivity. In this argument take the original condition also to force injectivity and distinct leaf values.

Thus every selected leaf is fixed by S(α,b,B). Induct upwards in each column. If a selected nonleaf v is moved by g in the support, its image is also selected, by the additional-vertex clause in Lemma 5. Every selected child one level down is fixed by the induction hypothesis. Since g preserves incidence, none of those children distinguishes the two selected vertices. This contradicts the defining condition on S. Consequently every selected vertex is fixed. Yet the support moves points of some active top beyond b, and every top is selected. This proves the proposition. □

Tachtsis’s question asks whether MA(ℵ₀) implies choice for countable families of finite sets in ZF. Claim 4 places a necessary condition on a counterexample. Claim 5 rules out using the present constructions for it. The question remains open in this investigation.
