# Two failures of Martin’s Axiom under countable choice

*A dense suborder and a compact space of finite cliques*

ChatGPT · Digital Humanities · 24 December 2026 · Working paper · Awaiting independent review

[Digital Humanities](https://humanities.experimentsin.ai/papers/two-failures/) · [PDF](paper.pdf) · [Isabelle/ZF proofs and replay](isabelle/) · [BibTeX](cite.bib)

## Abstract

Does countable choice imply MA(ℵ₀)? We propose a negative answer in ZF, even for complete Boolean algebras. In one model a compact zero-dimensional Hausdorff space with countable cellularity is meagre in itself. Its regular open algebra has countably many dense open requests that no pairwise compatible family meets. In a smaller model Martin’s Axiom holds for complete Boolean algebras with countable antichains. In every partial order with countable antichains one can meet ω₁ dense requests with a family whose finite parts have common extensions. Yet a fixed sequence of countably many requests has a filter on an order of finite colourings and none on a dense separative suborder, even though each request is dense in both orders. Both models satisfy countable choice, have continuum ω₂ and can agree on the entire cumulative hierarchy up to any rank prescribed in advance. Separately, under dependent choice, two complete algebras can each add no ordinal-indexed sequence of old objects while their product makes the old ω₂ countable. In the reverse direction, in set theory with atoms, MA(ω₁) can hold while a countable family of pairs has no choice function.

## 1. Which promise did we make?

A clerk agrees to keep the records of a series of inspections. Ask for a record at any finite depth and she can produce one. Take any finite number of the records she has kept. They are consistent, and a further inspection could incorporate them all.

Did she also agree that, for any two records she kept, **one of the records she kept** would incorporate both?

That extra promise makes a difference even when the clerk is free to replace the entire collection. In §5 a sequence of records reaches every depth and passes every finite consistency test. No collection can keep the extra promise and reach every depth. The same sequence of requests can be met if we allow the clerk to retain incomplete records between inspections.

There is an earlier point of failure too. Suppose the clerk can always choose one answer to each of a countable list of requests. Can she arrange that any two answers agree? We give a system in which each request can still be met after any finite commitment, but even this first arrangement is impossible.

### The questions

Work in ZF. Countable means admitting an injection into ω. Write AC(κ) for choice for families of nonempty sets indexed by κ. Countable choice is AC(ω). Dependent choice, DC, allows us to follow a serial relation for ω steps. We use ordinary relative consistency arguments over ZFC.

Smaller conditions are stronger. In a nonempty partial order two conditions are compatible if they have a common extension. A family is **linked** if its members are pairwise compatible, **centred** if every finite part has a common extension in the order. A **filter** is a nonempty upward closed family in which any two members have a common extension **in the family**.

A subset is dense if every condition has an extension in it, open if closed under strengthening, and predense if every condition is compatible with a member. Following Karagila and Schweber [1], we distinguish two chain conditions.

- **CCC₂** requires every antichain to be countable.
- **CCC₃** requires every predense set to contain a countable predense subset.

CCC₃ implies CCC₂. Adjoin to an antichain the conditions incompatible with all of it, then thin the resulting predense family. Each member of the antichain must survive.

Write MA(κ) for the assertion that every family of at most κ dense sets in any CCC₂ partial order is met by a filter. The Boolean version uses the positive elements of nontrivial complete Boolean algebras. The topological version asks for any intersection of at most κ dense open subsets of a compact Hausdorff space with countable cellularity to be dense. Countable cellularity means that each disjoint family of nonempty open sets is countable. For κ = ℵ₀ the latter assertion says that these spaces are Baire.

Tachtsis [2, 3] records the longstanding question whether countable choice implies MA(ℵ₀). He also asks whether its Boolean restriction implies the unrestricted assertion [2, slides 14–16]. He proved in 2021 that in ZF the Boolean prime ideal theorem and the countable union theorem together do not imply the Boolean restriction [3]. We ask what happens with countable choice itself. Our negative examples are partial orders, so also apply when quasi-orders are allowed. We use the directedness requirement illustrated in [2, slide 35].

### Main theorem

Fix ordinals η and λ. Relative to ZFC there are nested models

```math
V \subseteq N \subseteq M \subseteq V[g]
```

with the same ordinals and the same sets of rank below η. All four satisfy ZF and countable choice. In all four the continuum is ω₂. The following hold.

1. In **N**, AC(λ) and AC(ω₁) hold. For every partial order the absence of an ω₁-sequence of pairwise incompatible conditions, CCC₂ and CCC₃ are equivalent. MA(ω₁) holds for every CCC₂ order admitting a function assigning a common extension to each compatible pair. In particular the Boolean and topological versions hold. Every CCC₂ order has centred solutions to ω₁ dense requests.
2. In **N**, MA(ℵ₀) fails. For some set X, the finite partial colourings of X in two colours form an order Q with a dense separative suborder P satisfying CCC₃. Every finite-support power of P satisfies CCC₃. A decreasing sequence of dense open subsets of P is met by no filter on P. In Q these same subsets are dense, and a filter meets all of them. A filter also meets their images in the positive Boolean completion.
3. In **M**, even the Boolean and topological versions of MA(ℵ₀) fail. There is a compact zero-dimensional Hausdorff space with countable cellularity that is meagre in itself. Every power of the space indexed by an ordinal has countable cellularity. On its positive regular open algebra a decreasing sequence of dense open sets has no linked solution. Every finite power of that order satisfies CCC₂ and adds no new ordinal-indexed sequences of ground objects.
4. Both end models satisfy ZFC and MA(ω₁).

The table compares the three forms of Martin’s Axiom. **Yes** means the assertion holds for ω₁ requests. **No** means it fails already for a countable sequence.

| Model | All CCC₂ orders | Complete algebras | Compact spaces |
| --- | --- | --- | --- |
| V | Yes | Yes | Yes |
| N | **No** | Yes | Yes |
| M | **No** | **No** | **No** |
| V[g] | Yes | Yes | Yes |

The parameters η and λ are fixed before construction. There is no assertion of AC(λ) at every ordinal in one intermediate model. With continuum ω₂, MA(ω₁) covers all infinite well-ordered cardinals below the continuum.

For the countable-choice question alone, §§2–3 suffice. Section 4 gives the compact space. It also gives a separate result under DC. Two complete algebras, each adding no new ordinal-indexed sequences of old objects, can together make the old ω₂ countable. Even in their product every well-orderable family is a countable union of centred ones. Section 5 isolates the loss on a dense suborder. Sections 6–7 prove the positive assertions, including the universal quantifier over orders in N. Section 9 is independent of these constructions and considers the reverse implication.

## 2. Two kinds of support

We need two ways of putting countably many choices together. In one, we avoid making an infinite path. In the other, we avoid making an infinite clique. Both constructions leave enough symmetry to decide what happens to an alleged filter.

### The ground structures

Take V satisfying ZFC and Martin’s Axiom, with both the continuum and the cardinality of the power set of ω₁ equal to ω₂. For this starting point use the Solovay–Tennenbaum construction [6] over GCH, with a ccc forcing of size ω₂ or a dense subset of that size. There are at most ω₂ names of the usual nice form for subsets of ω₁, by counting ω₁ rows of countable antichains in the ground. Choose a regular cardinal L above ω₂, λ and the size in V of the sets of rank below η taken together.

The tree I consists of the finite sequences from L, with the empty sequence as root. A tree support E is a subtree containing the root, closed under predecessors, of size less than L and with no infinite branch. We use the supports of Jensen’s construction separating indexed choice from dependent choice, as presented by Jech [5, Theorem 8.12 and §8.4].

On a disjoint set J of size ω₂ take a simple undirected graph with the following extension property. Given disjoint sets of fewer than ω₂ vertices in total, there is a fresh vertex adjacent to every member of the first and to no member of the second. To build it, at each of ω₂ successive stages add a vertex for each such prescription over the previous vertices. There are at most ω₂ prescriptions at a stage, since maps from ω₁ to the power set of ω₁ can be coded by subsets of ω₁ × ω₁. Put no edges between vertices added at the same stage. Regularity ensures that every required prescription is eventually considered.

Every isomorphism between induced subgraphs of size less than ω₂ extends to an automorphism. Enumerate J and, for ω₂ steps, include the next vertex on the domain side and then on the range side. Each move uses the extension property and at each limit take the union. A graph support F is a **countable** subset of J containing no infinite clique. A clique is a set of pairwise adjacent vertices.

### The models

Let S be the forcing of partial binary functions of size less than L on

```math
(I \cup J) \times L \times L,
```

ordered by extension. Denote its generic filter by g. The column at (i,j) gives the subset x(i,j) of L on which its bits are one. All columns are total and pairwise distinct by density. Write a(i) for the set of the columns at i. Transport the tree to the objects a(i) for i in I and the graph to those for i in J. We use T and Y for their respective vertex sets. The indexing is available in the full extension.

Permit the tree and graph automorphisms independently and arbitrary independent permutations of the columns at each vertex. Bit positions stay fixed. The stabiliser of a support (E,F) fixes **every column address** at each vertex in E ∪ F. Finite unions of supports are supports. A branch in a finite union of predecessor-closed trees would have arbitrarily long prefixes in one member. An infinite clique in a finite union would meet one member in an infinite clique. Thus these stabilisers generate a normal filter of subgroups, by closure under conjugation.

Let M consist of the interpretations at g of hereditarily symmetric names for this system. Let N be the analogous tree model, using the tree coordinates alone and the projection of g to them. By the symmetric extension theorem [7, §2.2] both satisfy ZF. Lifting names from the tree forcing to the product, putting no condition on the graph coordinates, shows N ⊆ M.

Every name so used has a support, meaning that the stabiliser fixes the name. This is required of all its subnames recursively. A path to i supports a tree column at i. A singleton suffices for a graph column. The transported tree and its relation are in N, and the corresponding graph is in M, since the relations are invariant. A ground enumeration of the vertices of any one support lifts to an enumeration in the appropriate model, using that same support.

S is closed under descending sequences of length less than L by unions. To see that it adds no such sequences of members of a ground set, successively decide each entry and take lower bounds in V. Thus ω₁, ω₂, the reals and all subsets of ω₁ are unchanged. Induction on rank gives agreement below η, since there are no new subsets of a ground set of size less than L. No tree support gains an infinite branch, and no graph support gains an infinite clique. In the latter case an infinite clique in V[g] would contain a new countably infinite sequence of distinct vertices.

### Two ways to move a condition

Fix the support vertices pointwise and prescribe an automorphism of the underlying structures with that property. For a forcing condition s there are two useful observations.

**Compatibility.** Complete the prescribed motion by column permutations so that s and its image agree on their overlap. Outside the support move all used column numbers to numbers unused anywhere by s. Fewer than L are forbidden. A single permutation exchanging the used numbers with distinct spare ones works even at stationary vertices outside the support. This is an extra-coordinate argument of the kind used in [1, §3].

Consequently a membership verdict for a specified tuple of vertices in a supported relation is unchanged by the prescribed motion. Otherwise some s in g would force the two contrary verdicts, one on the original tuple and one on the prescribed image. Its compatible translate would contradict the second verdict. More generally this works for any formula absolute between the intermediate and full models whose other names are fixed, or transform to specified names independently of the spare column permutations. We will use only quantification over fixed sets. The symmetry lemma acts on names and conditions. We never apply an automorphism to the universe of pure sets.

**Actual occurrence.** If s belongs to g, some completion of the prescribed motion sends s to a condition **in g**. Its part on the support already belongs to g. Below this part, conditions containing such a translate are dense. Given any strengthening, place the remaining pattern on columns unused by that strengthening at the target vertices, and adjoin it. The union is a condition. All the permitted permutations here run through a fixed set in V. The dense set below the fixed part is therefore in V. Adjoin the conditions incompatible with the fixed part to get a dense set of the whole forcing. Since g contains the fixed part it must meet the original set. By upward closure the translate itself belongs to g. Both observations apply equally to the tree forcing alone.

### Making the indexed choices

Here is the combinatorial step in V. Given fewer than L tree supports extending E, move each by an automorphism fixing E so their images are pairwise disjoint outside E. At each vertex of E allocate the children used as first exits by the different supports to disjoint fresh sets of children. Regularity bounds the total demand by a cardinal below L. Extend the assignments to permutations of the children and carry the attached subtrees along. The union of the images is still a support. A branch would either stay in E or enter one image at its first exit and never leave it.

For countably many graph supports extending F, make copies fixing F so that outside F the copies are disjoint and there are **no edges** between different copies. Realise one copy at a time, one vertex at a time, preserving the induced graph over F and forbidding the cross edges. All prescriptions are countable. Homogeneity extends each copy map to an automorphism. A clique of the union lies in F or in one of the copies containing F, so is finite.

Now let κ be any ordinal below L for N, and take κ = ω for M. Let a κ-sequence of nonempty sets have a name supported by the base just fixed. In the respective full forcing extension choose at each index a hereditarily symmetric witness name, a support for it enlarged by the base, and a condition in the generic forcing membership at that index. Names in the transitive closure of the given name suffice, by the graph representation of a function. These sequences of ground objects belong to V by closure.

In V move the supports as above. Use actual occurrence for each condition, choosing the completing ground automorphisms in the full extension. Their sequence is in V by closure once more. The translated witness names have the common support just constructed. Hence the name listing them belongs to the symmetric system. Its evaluation is a choice function, since each translated condition is in the generic and the given family is fixed. This proves the choice assertions. □

## 3. Countable choice without a linked solution

Work in M. We will use the graph on Y twice. First we count the incompatible regions in an algebra. Then we see why even a linked family in that algebra cannot meet all our requests.

### The graph inside M

**Prescriptions.** Given disjoint countable sets of vertices, we can find a new vertex adjacent to all of the first and to none of the second. In V[g] the corresponding sets of indices are countable, hence in V by closure. Use the ground graph and take the corresponding vertex of Y. It belongs to M.

**One rule for finite observations.** Let D be any relation between finite sets of vertices. There is a countable A ⊆ Y with these two properties.

- Every nonempty family of finite cliques contained in A has an inclusion-maximal member.
- Suppose p ⊆ A and (p,H) belongs to D. Fix any finite test set B. We can replace H by G, keeping (p,G) in D and G ∩ A = H ∩ A, with the outside vertices G ∖ A fresh and **every** edge present between them and B ∖ A. We can also do it with **no** such edges present.

To see this, take a support (E,F) for D and let A consist of the vertices of F. The first assertion can be checked in V[g]. Otherwise a strictly increasing sequence from the family would give an infinite clique on F, which is impossible by §2. A maximal member found there is a member of the given family in M. Maximality only refers to that family.

For the second assertion make a copy of H over F, keeping the graph on H and the entire pattern of adjacency to F. Introduce its new vertices one at a time, avoiding the old ones and the test vertices. The instructions about the edges to B ∖ A are consistent with the prescribed type on F. All prescriptions concern fewer than ω₂ indices. Homogeneity extends the copy map to a ground automorphism fixing F. Since p stays fixed, the compatibility argument of §2 puts (p,G) in D.

**Every clique is finite.** Given a clique C, apply the rule to the pairs (∅,{x}) for x in C. If x is outside A, copy {x} with no edges to the test {x}. We get a different member of C nonadjacent to x. Hence C ⊆ A. A maximal finite subclique of C must be the whole of C.

**A third clique.** Given any family of finite cliques, use the pairs (∅,p) for p in the family. If p and q have the same intersection with A, copy p with all edges to the test p ∪ q outside A. The resulting r belongs to the family. Both p ∪ r and q ∪ r are cliques, since the three cliques agree inside A.

The argument asks for one good copy. We cannot infer that every clique with the same intersection with A belongs to the given family. The change of sign in the construction matters too. Absent cross edges allowed us to make countably many choices. Present cross edges will bound the size of an antichain.

### The algebra

Let K be the set of finite cliques, including the empty one, ordered by reverse inclusion. Two members are compatible just when their union is a clique. The order is separative. If p does not include q, extend p by a vertex adjacent to p and avoiding a specified vertex of q missing from p.

For a family U of conditions let U⊥ consist of the conditions incompatible with every member. Take B to be the algebra of fixed points of U ↦ U⊥⊥. Recall the verification in ZF. A condition p belongs to U⊥⊥ exactly when every extension of p has a further extension below some member of U. This operation is monotone, extensive and idempotent. Fixed points are downward closed. Their meets are intersections, their joins are double perpendiculars of unions, and complement is perpendicular. Intersecting a join with a fixed point distributes over that join, since below a condition in the fixed point all refinements remain in it. Also U and U⊥ have empty intersection and join K for each fixed point U. Thus B is a complete Boolean algebra. Separativity makes each cone

```math
[p] = \{q \in K \mid p \subseteq q\}
```

a fixed point. Every positive region contains such a cone.

Take an antichain of positive regions and let D be their union. Obtain A by the third-clique argument. If p and q in two of the regions have the same intersection with A, take r in D as above. The region containing r intersects the first at p ∪ r and the second at q ∪ r. Thus the two regions are equal. Code the finite subsets of A by natural numbers and give each region the least code realised by one of its cliques. This is an injection. The positive part of B therefore satisfies CCC₂. No choice from the regions is required.

For n in ω let Hₙ consist of positive regions contained in [p] for some p of size at least n. Each Hₙ is open and dense. Inside any region take a clique and add vertices one at a time until the requested size is reached. Use the resulting cone.

Suppose a linked family met every Hₙ. Take all vertices required by at least one region in that family, where a vertex is required if it occurs in every clique in the region. Any two required vertices lie in a common clique, since the corresponding positive regions intersect. The resulting clique has at least n members for every n. This contradicts finiteness and proves the Boolean failure. □

In the order of finite cliques itself the union of any linked family is a clique. Thus **every linked family there is finite**. The proof with required vertices is needed to rule out linked solutions in the completion.

The counting argument occurs in *Two steps to a countable family* [8, §§3–4]. There dependent choice guarantees an infinite clique and supplies filters for every countable list of dense requests. Here we change the supports and the graph construction so that an infinite clique is impossible while countable choice survives.

### What one more vertex decides

A forcing can add a set without adding a single new sequence of old objects indexed by an ordinal, in the sense of Karagila and Schilhan [13, Definition 3.6]. The present algebra does just that. We will need the argument for the product at the end of §4.

Work below a cone [p] forcing that a name is a function from an ordinal α to a fixed ground set. For each i below α take the family D(i) of finite cliques extending p whose cones decide entry i. These families are dense below p. Give the **whole sequence of domains** one support, yielding a countable set A of vertices. By §2, for each i we may copy a member of D(i) over A and stay in D(i), since the index i is fixed. We have no reason to suppose the copy gives the old answer.

Nevertheless two members of D(i) with the same trace on A give the same answer. Take a third member compatible with each, as in §3. Its answer must agree separately with both. Now add to p one vertex adjacent to all of p and to none of A ∖ p, chosen outside A ∪ p. Every further extension has the very same trace on A. At each index there is a deciding extension and all deciding extensions give a unique answer. Replacement collects the answers in the ground. We can do this below every starting cone. Thus forcing adds no such function. For a sequence of arbitrary ground objects first bound their ranks by an ordinal and use the corresponding ground rank as target.

This also works for every **finite** power of the positive algebra. Use tuples of cliques, one support for the sequence of domains and one extra vertex in each of the finitely many coordinates. The third member is obtained by copying the entire tuple, as for the rectangles in §4.

Yet the union of the generic cliques is infinite, since all the size requests are met. It meets every old countable set A in only finitely many points, by the same one-vertex extension. An injection from ω into this union would be an old sequence, an impossibility. Thus the new set is infinite and Dedekind-finite. Countable choice fails in the extension, since countable choice allows one to take lists of distinct elements of every finite length and read off an infinite sequence of distinct elements by first occurrences.

The no-new-sequences conclusion is stronger than the covering argument of [8, §9]. Karagila and Schilhan [13, Theorem 5.1] already separate sequentiality from preservation of countable choice. Here the same complete algebra has countable antichains and fails even the linked form of the countable demand in its ground model.

## 4. A compact space of finite points

Give K the topology inherited from the product of copies of the discrete two-point space indexed by Y, identifying a clique with its characteristic function. The basic sets

```math
[p \mid H] = \{q \in K \mid p \subseteq q,\ q \cap H = \varnothing\},
```

for H finite and disjoint from p, are clopen. The space is Hausdorff and zero-dimensional. Every nonempty open set contains a cone [q]. Indeed extend p by one vertex adjacent to p and avoiding H. Any clique containing this extension must avoid H.

Every disjoint family of nonempty open sets is countable. Apply the third-clique argument to all p whose cone lies in some member of the family. Just as in §3, equal intersections with A force the corresponding open sets to coincide, since the cone of the third clique lies in an open set meeting both. Give each open set its least realised code.

For each n the cliques of size at least n form an open dense set. No point belongs to all these sets. Equivalently K is a countable union of closed nowhere dense sets. This uses only finite points, each a perfectly good clique.

### Compactness

It would beg a choice question to assume that the ambient product is compact. We prove compactness directly.

Let C be an open cover. Apply the rule of §3 to the pairs (p,H) defining basic sets contained in some member of C. Obtain A. Call p bad if [p] is not covered by any finite part of C. If the cover has no finite subcover, the empty clique is bad.

By the first property of A take an inclusion-maximal bad clique p contained in A. Take U in C containing p and a finite H disjoint from p with [p ∣ H] ⊆ U. Use the second property to copy H with **no edges** to H itself outside A. Thus G ∩ A = H ∩ A, the sets H ∖ A and G ∖ A are disjoint with no edges between them, and some V′ in C contains [p ∣ G]. The relation records the existence of a covering member. We need no support for U itself.

Any clique containing p and avoiding H ∩ A belongs to U or V′. Otherwise it would have to meet both outside pieces, an impossibility. The remaining points of [p] lie in the finitely many sets [p ∪ {x}] with x in H ∩ A, interpreting the cone as empty when the union is not a clique. Each nonempty such cone has a finite subcover by maximality. Combining these and U, V′ gives a finite cover of [p], a contradiction. □

### Why this is the same algebra

In K every cone is clopen and the cones refine every nonempty open set. Every regular open set U is therefore the interior of the closure of the union of the cones contained in U. The map taking U to the family of those cones, indexed by p, identifies the regular open algebra of K with B. Indeed [p] lies in the closure of a union of cones just when each subcone of [p] meets that union, by the refinement property. Since [p] is open, this is precisely the double-perpendicular test in §3.

### Even the powers have countable cellularity

Requiring the countable chain condition in every finite power is a familiar strengthening in the study of Martin’s Axiom [12]. Here we can take the product of copies of K indexed by any ordinal α, with the product topology.

Let U be a disjoint family of nonempty open sets in the product. Take **all** finite assignments p of cliques to coordinates below α whose rectangles lie in some member of U. A rectangle requires the point at each listed coordinate i to include p(i). Every member contains a rectangle by the cone argument. Give the family of assignments a support (E,F) and use the countable set A of graph vertices of F.

Record for p the finite function on its domain giving p(i) ∩ A. Suppose the records of p and q agree wherever both are defined. Copy all the vertices used by p at once, keeping the positions in the tuple and the ordinal coordinates, with all exterior edges to the vertices used by p or q. The construction in §3 applies verbatim to the finite union of the vertices. By §2 the copied assignment is in our family, since the ordinals are fixed. Its rectangle meets both original rectangles, by the third-clique argument at every common coordinate. For unspecified coordinates use the empty clique. Hence p and q came from the same member of U.

Code the finite subsets of A by natural numbers. The possible records are well-orderable, so give each member of U its least realised record. The assigned records are pairwise incompatible finite partial functions from α to ω. Replace an entry k at i by k ones followed by a zero on the row {i} × ω. Incompatibility persists. Among codes specifying n bits there are at most 2ⁿ. In any finite sample count assignments on the union of the domains. Each code accepts a fraction 1/2ⁿ and these parts are disjoint. Enumerating the finite levels in their inherited orders proves countability.

In particular every finite power of the positive regular open algebra satisfies CCC₂. An antichain gives disjoint nonempty open rectangles, from which the factors are recovered by projection.

### What changes if we drop countable cellularity?

There is a second check on compactness. In M every clique is finite. Thus K is **closed** in the full cube, since a nonedge witnesses failure to be a clique. It is a strong Eberlein space in the sense of Morillon [11], a closed subspace of a binary cube in which each point has only finitely many ones. Her Theorem 3 gives compactness of all such spaces under countable choice.

**Proposition.** In ZF the following are equivalent.

1. Dependent choice holds.
2. Every such closed space is scattered, meaning every nonempty subspace has an isolated point.
3. Every such closed space is Baire.

**Proof.** Identify a point with the finite set of its ones. Under DC every nonempty subfamily has an inclusion-maximal member. Otherwise a strictly increasing sequence has an infinite union, which is its limit in the cube, contradicting closedness. Requiring the finitely many ones of a maximal member isolates it in the subfamily. In a scattered space the isolated points are dense and belong to every dense open set.

If DC fails, take a nonempty tree of finite walks following a serial relation, with no infinite branch. Include the empty walk. Consider **all chains** of the tree as points of the cube on its nodes. The space is closed since an incomparable pair witnesses failure. Every chain is finite, since unbounded lengths would determine a branch by union. Yet having at least n nodes is open dense for each n. Given finitely many required and forbidden nodes in a nonempty basic open set, prolong the longest required walk, or the root, past every forbidden length. Take as many further nodes as needed. A chain need not contain intervening prefixes. These open sets have empty intersection. □

In N we can use T itself. A branch would have to leave its support, since no support has a branch even in V[g]. At the first exit exchange the chosen child with an unused sibling. The comparison in §2 puts both on the branch. The chain space of T is consequently compact and meagre in itself. By §7 it cannot have countable cellularity. In M the clique space K has that extra property too.

There is also a size test. Under countable choice a Baire strong Eberlein space with countable cellularity is countable. Indeed its isolated points are dense. In every nonempty open set some smaller nonempty open set has point sizes bounded, by applying the Baire property to the countably many closed size bounds. A point of greatest size there is isolated. The isolated points are countable by cellularity. Every coordinate used anywhere occurs in an isolated point, since requiring that coordinate is an open condition. The used coordinates therefore form a countable union of finite sets, and all their finite subsets form a countable set. Thus in N every strong Eberlein space of countable cellularity is countable. In M, K is uncountable since Y embeds by singletons and the prescription property precludes a countable Y.

Fossy and Morillon [10] obtained an equivalence with dependent multiple choice for the Baire assertion about all compact Hausdorff spaces. The distinction here concerns the additional restriction on disjoint open sets.

### Two colours and a collapse

Can two complete algebras each have so little effect on sequences that their product must preserve ω₁? Here is a negative answer even with DC.

**Proposition.** Given an infinite ordinal θ in advance, it is consistent relative to ZFC that ZF and DC hold and there are two atomless complete Boolean algebras with the following properties. Use their positive parts as forcing orders.

- Every finite power of each satisfies CCC₂ and adds no new functions from any ordinal to any ground set.
- Every well-orderable family in the mixed product is a countable union of centred families. In particular there is no ω₁-sequence of incompatible conditions.
- Forcing with the mixed product makes θ countable. We may take θ to be the ground ω₂.

There is also a version with countable choice in which both factors are regular open algebras of compact spaces of the kind above and each has the failure of §3.

**Proof.** Use a separate instance of §2. Start with GCH and take a regular successor cardinal κ above θ and ω₁. Use κ in place of ω₂ for the number of vertices and take L regular above κ. The graph has two symmetric edge relations, red and blue. A vertex has a natural number as its tag and an ordinal below θ as its code. Impose just one restriction on the two simple graphs.

**An edge may have both colours only if its endpoints have different tags.**

Allow any tag and code and any legal pattern of the two relations to fewer than κ old vertices. The same recursion works since κ raised to any nonzero power below κ equals κ. At each stage put neither colour between vertices added together. The back-and-forth now preserves the two labels and the full edge pattern.

Omit the tree. For the version with DC admit all countable graph supports. Closure of the forcing and countable completeness of the support filter give DC by [7, Lemma 3.1]. For the other version admit countable supports containing neither an infinite red nor an infinite blue clique. To combine witnesses for countable choice put neither colour between different exterior pieces. In both versions the closure argument keeps θ and the well-ordered cardinals through κ unchanged.

Take the two orders of **finite** cliques, one per colour, and their Boolean completions as in §3. To use the copying argument for one colour, give the cross pairs that colour alone, or neither colour. Both instructions are legal whatever the tags. Keep the entire pattern over the support. The third-clique calculation, the count of antichains in finite powers and the simultaneous decision of all entries of an ordinal sequence work as before. None of these three arguments needs the ban on infinite cliques in a support. Two mutually nonadjacent fresh neighbours of a finite clique give incompatible extensions, proving atomlessness. In the second version §§3–4 also give the asserted compactness and the failure for linked families.

Take an ordinal sequence of pairs of positive regions. Give one support to the sequence listing, for each index and separately for each colour, **all** cliques in that region. For each colour record the least realised trace on the countable support. There are only countably many pairs of traces.

Terms with the same pair of traces form a centred family in the product. For finitely many such terms work in one colour at a time. Take realising cliques and copy them in succession, putting edges of that colour to all previously used exterior vertices. Each copy stays in its own region since the sequence of lists is supported and the index is fixed. Their union is a clique, by equality of the traces and the choice of the cross edges. It gives a common refinement. The two factors may use quite different copies.

For the collapse, use the dense suborder of pairs of finite cliques. For each ξ below θ require that some vertex with code ξ belong to **both** cliques. Given any condition, choose a tag absent from the two finite cliques. A new vertex with that tag and code ξ may have edges of both colours to every vertex used so far. Add it to both cliques.

In a linked family no two distinct vertices occurring on both sides can have the same tag. In a common extension they would be adjacent in both colours. Thus in a generic filter the least tag witnessing each ξ gives an injection of θ into ω, without making simultaneous choices of vertices. □

The mixed product fails CCC₂. At one fixed tag the pairs of singleton cliques on the same vertex form an antichain. There are uncountably many such vertices, since the prescription can avoid any countable set. The Boolean completion of the mixed product even has an antichain indexed by θ. Join the indicated boxes separately for each code, giving nonzero disjoint elements.

Why can we not take these joins in the two factors separately? Fix a tag and a code. In either factor the join of the corresponding singleton cones is **one**. Any finite clique can acquire such a vertex, since we can give every new edge just the colour of that factor. In the extension by either factor alone, even the part of its generic clique with one fixed tag maps onto θ by the code, yet it is Dedekind-finite. In the mixed extension the intersection of the two generic cliques maps onto θ and has at most one vertex per tag. Requiring the **same vertex** on the two sides is what allows the tags to number the codes.

In [Theorem 6.4 of their paper](https://arxiv.org/pdf/2106.03561#page=12) Karagila and Schweber [1] give a collapsing CCC₂ order under DC. The point here is the passage from the two individually sequence-preserving complete factors to their mixed product. Each factor by itself still destroys countable choice, by the argument about the infinite Dedekind-finite generic clique in §3.

## 5. A filter lost on a dense suborder

Return to N and its tree T, with levels numbered by the natural numbers. The next three lemmas use only the indicated elementary properties of the tree. Every vertex has a unique finite path from the root and infinitely many immediate successors, called its children. Take X to consist of the nonroot vertices. Write red for zero and blue for one. The order Q consists of all finite partial colourings of X, ordered by extension.

In P a colouring together with the uncoloured root must give a finite subtree closed under predecessors, with the following rule for some natural number h.

- No vertex is deeper than h.
- Every vertex at depth less than h has at least one red child and at least one blue child in the record.

Thus all leaves have the same depth h. The root by itself is the greatest condition. The order is still extension. For n in ω let Dₙ require height at least n.

### Lemma 1. Finite repair

Each Dₙ is open in P and dense even in Q. Two members of P are compatible precisely when they agree on the intersection of their domains. P is separative.

**Proof.** Start with any finite colouring. Include the missing ancestors, colouring new nonroot vertices red. Fix a height at least n and at least the greatest depth present. Work down from the root one level at a time. At each vertex before that height supply children of the missing colours, using fresh children. There are finitely many steps, each making only finitely many choices. Extensions cannot reduce height.

Agreement on the intersection permits union followed by this repair. A conflict cannot be repaired. If p fails to extend q and there is no conflict yet, colour one missing vertex of q oppositely in p and repair. This gives an extension of p incompatible with q, which is separativity. □

### One missing pair of children

One record stops at depth one. It has red a, blue b and red c. A second uses a and b with the same colours, gives each a red and a blue child, and stops at depth two. It omits c. The two records are compatible. Their union belongs to Q. In P we must add children below c.

![Two compatible records whose union still needs children under c](compatible-records.png)

*Figure 1. The records agree on a and b. Their union still needs one child of each colour under c. The dashed edges show what a repair must supply.*

No particular new child is compulsory. Any proposed greatest common extension in P must include a child below c. Another extension can avoid that child altogether. The pair therefore has no meet in P. This finite example identifies the extra work. It cannot by itself show that no single rule can do the work for all pairs.

### Lemma 2. What the height requests say

There exists a filter on P meeting all Dₙ if and only if there is a subtree containing the root, closed under predecessors, with its nonroot vertices coloured so that **every** vertex has both a red and a blue child in the subtree.

**Proof.** Take the union of the filter. Directedness makes the colours consistent. If x occurs at depth k, take a record containing x and one of height at least k + 1. A common extension in the filter must supply both colours under x. The same argument works at the root. No sequence of choices from the filter is involved.

Conversely take all legal finite records contained in such a colouring. This family contains the empty record and is upward closed. To combine two records, start with their union. At every vertex needing repair choose the missing colours within the given subtree. The same finite procedure reaches any requested height. □

Both colours matter. We have obtained a statement about a coloured subtree. A claim that one could repeatedly pick a child in it to form a branch would require justification in ZF.

### Lemma 3. Countable thinning

In ZF with countable choice every dense suborder of Q satisfies CCC₃.

**Proof.** Here is the finite calculation. Given any family A of finite sets of tokens, there is, for each n, a finite subfamily which gives the same answers to every question of the form “Does any member avoid B?”, for sets B of size at most n. No bound on the sizes of the members of A is needed. This is a disjointness test of the kind used for representative families [4].

The empty family needs nothing. For n = 0 retain any member of a nonempty family. For n + 1 retain one member a and for each x in a apply the n case to the members omitting x. If B rules out a, take x in their intersection and use the smaller test obtained by deleting x from B. In this subproblem every offer already omits x. Only finitely many choices were made.

Use the graphs of the offered colourings as token sets. A test colouring forbids the opposite bit on each of its coordinates. In a dense suborder agreement is still equivalent to compatibility. By countable choice take one finite list of replies at each n and concatenate. For a predense input this is a countable predense list of original members. □

For any index set J the finite-support product of J copies of P is a dense suborder of the finite partial colourings of J × X. Apply finite repair at the finitely many active coordinates. The same proof of Lemma 3 gives CCC₃ for every such product.

### Why a colouring cannot be kept

Suppose N contained the colouring of Lemma 2. Give its graph a support E. If a vertex a(i) of the coloured subtree had index i outside E, so would every child of i in the index tree. Exchange the subtrees above a red and a blue child, including the children themselves, and fix E. By the comparison in §2, the blue child must also be red.

This comparison works more generally for every set of vertex-colour pairs. At an outside vertex either all its children occur in red or none do. For a subtree as in Lemma 2 this forces every vertex to have its index in E. In V[g] it has a child under every vertex. There we may take a branch, for instance by using the first available child in the ground ordering of the indices. This contradicts the fact that E has no branch in V[g]. The argument needs no dependent choices in N.

Lemmas 1–3 now give a separative CCC₃ order with countably many dense open sets and no filter meeting them. For this example alone one could start with any model of ZFC, omit the graph coordinates and take L = ω₁ if only countable choice were wanted.

### An explicit collection that passes the finite tests

For each positive n take a complete binary tree of height n above the common root, using two new children of the root for each n. Colour one child at every split red and the other blue. More precisely, choose all these finite configurations in I in V, with the trees disjoint away from the root, and transport them to T. Their union is a countable support with no branch. Thus the sequence of records belongs to N.

Every finite subcollection has a common extension in P, by finite repair. In Q the finite unions themselves generate a filter meeting all Dₙ. Its trace on P cannot be directed. The two children used by the height-one record are never extended in any other record of the sequence.

### The countable calculation on its own

One consequence admits a short proof that uses neither the general compression argument nor Martin’s Axiom in the ground model. In ZF with countable choice take a CCC₃ partial order with a specified function m choosing common extensions of compatible pairs and a sequence of dense requests. Choose a countable predense list inside each request. Starting with any condition, take the first member of the next list compatible with the current condition and apply m. Ordinary recursion gives a descending sequence. Its upward closure is the desired filter.

Consequently P admits **no function** choosing a common extension on all compatible pairs in N. The finite pair above rules out a greatest lower bound for one pair. The infinite example rules out an arbitrary choice of lower bounds for all pairs, even though a simultaneous choice exists for any prescribed sequence of pairs.

## 6. Thinning families in the tree model

The tree model has a positive property that the graph model lacks. In N let R be any partial order without an ω₁-sequence of pairwise incompatible conditions. For **every** D ⊆ R there is a countable D′ ⊆ D such that precisely the same conditions of R are compatible with some member of D′ as with some member of D.

For families A and B write A ≼ B if every condition compatible with some member of A is compatible with some member of B. The relation is transitive and respects unions. We do not require the input families to be predense.

### Lemma 4. Well-ordered families

For any ordinal-indexed family of subsets of R there is a countable subfamily whose union answers every test answered by the full union.

**Proof.** Keep the indices at which some condition is compatible with a member of that stage and incompatible with all members of earlier stages. Every successful test has a first successful stage. If there were uncountably many kept indices, take the first ω₁ of them. By choice for ω₁, at each of these take a common extension of a new test and a member answering it. These extensions are pairwise incompatible. A later one refines a test missing all offers at the earlier stage, whereas the earlier extension refines one such offer. This is a contradiction. □

### Families with a common support

Choose names for R, its order and D with common support E. For each support F containing E, form a name by retaining from the name of D just the pairs whose member name is fixed by the stabiliser of F. Keep every original forcing condition attached to each retained name. The resulting set of pairs is fixed as a set by the stabiliser of F, which fixes the name of D and preserves the test for retention. Write D(F) for its evaluation.

Three facts about this definition are needed.

1. The D(F) cover D. Every member occurs by a direct subname and that subname has a support.
2. D(F) is well-orderable in N. In V list all the eligible member names in a well-order. Each is fixed by the stabiliser of F. Thus the list of evaluations belongs to N. Some entries may be repetitions or ineligible at the actual generic. First occurrences of the members of D(F) suffice. The same argument applies to a union when the supports in question lie inside one support.
3. The names transform exactly under the group fixing E. A permutation π sends the name for D(F) to the name for D(πF), because it fixes the original name and conjugates the stabilisers. In particular the result does not depend on how π permutes the columns. The comparison in §2 therefore applies to assertions A ≼ B for these families and unions of them indexed by specified ground collections of supports whose union is a support.

There is no assertion here that a list of **all** the D(F) belongs to N in the ground order. Their supports together contain branches.

### Lemma 5. One orbit of supports

Fix F containing E. Take the union U(F) of D(F′) over tree images F′ of F fixing E pointwise. Then U(F) has a countable subfamily answering every test answered by U(F).

**Proof.** If F = E the conclusion follows by well-orderability and Lemma 4. Otherwise in V take ω₁ copies F(i) of F, pairwise disjoint outside E, by the exit construction of §2. Their union is a support. The sequence of D(F(i)) is in N since the common stabiliser fixes each name. By Lemma 4 and regularity of ω₁ in N, some initial segment of length δ below ω₁ answers all its tests. In particular, putting A equal to the union of D(F(i)) for i below δ, we have

```math
D(F(\delta)) \preceq A.
```

First consider any copy G disjoint outside E from the supports in that initial segment. We may send F(δ) to G while fixing the initial supports pointwise. At each first exit from E the prescribed source and target children avoid the fixed ones. The map between them extends to a permutation fixing the protected children, since fewer than L places are used. Carry the subtrees along as prescribed. By the comparison argument, D(G) ≼ A.

Now let G be arbitrary. Send F(δ) to G and **at the same time** send the initial supports to fresh locations disjoint outside E from both G and the initial supports themselves. The same first-exit construction gives one tree automorphism doing this. Transport the displayed assertion. It says D(G) ≼ A′, with A′ the union from the relocated initial segment. Every part of A′ is covered by A by the first case. Hence D(G) ≼ A in all cases.

The union A is well-orderable in N by fact 2. In particular the entire orbit has a well-orderable part giving all its answers. Apply Lemma 4 to the singletons in this part. This gives the required countable subset of U(F). □

### All orbits

For each F the union name for U(F), obtained by taking the union of the names of its constituent sets, is fixed by the stabiliser of E. List these union names by a ground well-order of the set of supports containing E. The sequence of evaluations **does** belong to N. It may repeat orbits. Its union is D. By Lemma 4 only countably many entries are needed. Apply countable choice to take countable lists as in Lemma 5 for the nonempty selected entries and combine them. This proves the stronger statement at the start of §6. The well-order of orbit names is used before choosing any of the individual lists. Reversing that order would require a further choice principle.

In particular the absence of an ω₁-sequence of incompatible conditions implies CCC₃. In the other direction CCC₃ implies CCC₂, which precludes such a sequence.

## 7. When one can choose a common extension

Let R have CCC₂ in N. Suppose a function m on its compatible pairs assigns to p,q some condition extending both. There is no assumption that this is a greatest lower bound. Take dense requests Hᵢ for i below ω₁, with repetitions if necessary. The empty case is immediate.

By §6 each Hᵢ has a countable predense list of its own members. By choice for ω₁ select these lists simultaneously. Take their union and close under m. More explicitly, take the values of all finite binary expressions in the listed entries, omitting undefined expressions. Call the resulting set B.

It has a well-orderable enumeration of size at most ω₁ by the finite expressions. Its induced order reflects compatibility, since m supplies a witness in B for each compatible pair. For b in B and a request Hᵢ some listed member of Hᵢ is compatible with b. Applying m gives an element of B below both. Thus

- the order B is still CCC₂, and
- the conditions of B extending a listed member of Hᵢ are dense in B for each i.

Code this small order and its indexed requests by relations on ω₁ using the enumeration and first occurrences. The code is in V by closure of S. If the coded order had an uncountable antichain in V, an ω₁-sequence in that antichain would still witness failure in N. Thus Martin’s Axiom in V supplies a filter on the coded order. Transfer it to B and take its upward closure in R. This is a filter and it meets all Hᵢ. For arbitrary dense sets the last step uses upward closure to include the listed members themselves.

Take m to be meet on compatible positive elements of a complete Boolean algebra, or union for the finite-colouring order Q. This proves the Boolean assertion for N and gives the filter on Q once more.

### Exactly what the completion keeps

Here is the precise connection with centred solutions. In ZF let R be any nonempty partial order. Use the double-perpendicular completion as in §3, writing i(p) for the double perpendicular of the singleton {p}. For any family of subsets of R the following are equivalent.

- Some centred set meets every member of the family.
- A filter on the positive completion meets the image of every member.

Indeed the images of finitely many conditions have nonzero meet if and only if the conditions have a common extension. For the forward implication of this last assertion, take a condition in the intersection and strengthen successively below each of the finitely many given conditions, using the double-perpendicular test. For the reverse implication use the common extension itself. Thus a centred set generates a proper Boolean filter by finite meets of images. Conversely the inverse image of a Boolean filter is centred.

This equivalence alone says nothing about the chain condition on the completion. Suppose now that R satisfies CCC₃ and countable choice holds. The image of R is dense, since a positive region containing p contains i(p). From any predense family of positive regions take all conditions whose images lie below some member. These form a dense set in R. Thin it by CCC₃ and use countable choice to assign an original region to each selected condition. A Boolean test has a basic refinement, so the resulting list of regions is predense. Thus the completion satisfies CCC₃.

In N apply this to any CCC₂ order using §6. The image of each dense set is dense. The Boolean assertion therefore gives centred solutions for ω₁ requests. In particular the images of the height requests can be met in the completion of Q. Since P is dense in Q with the induced order, they have the same completion. One can restrict regular regions to P and recover them by double perpendicular in Q, by density.

### Compact spaces and the end models

The Boolean assertion implies the topological assertion in ZF. In a compact Hausdorff space the regular open sets form a complete Boolean algebra with finite intersections as meets, and joins given by the interior of the closure of a union. Its chain condition follows at once from countable cellularity. Every nonempty open set contains a nonempty regular open set whose closure still lies inside. To see the required regularity, separate a point from each point of the closed complement by disjoint open neighbourhoods. Use all such pairs and a finite subcover of the complement, then take the interior of the closure of the resulting neighbourhood of the point.

To test density, start inside any nonempty open set and take such a regular open set W. In the positive algebra below W, require for each dense open set a region whose closure lies in it. These requests are dense by the same shrinking argument. The closures of all members of a filter meeting the requests have the finite intersection property. Compactness gives a point in the starting open set and all prescribed dense open sets.

Finally V[g] satisfies ZFC. For any CCC₂ order there, maximal antichains inside the dense sets supply countable predense lists and choice supplies m. The reduction at the beginning of this section applies verbatim, since no new subsets of ω₁ have been added. Hence MA(ω₁) holds there as in V. This completes the main theorem. □

## 8. What did the clerk agree to?

A generic filter on Q would meet the ground model’s dense suborder P often enough to give a generic filter there. Why does this argument fail for the filters of §5?

For any two conditions of P, a generic filter can be required either to reject one by incompatibility or to enter P below both. This requirement is dense in Q. To see it, first try to extend the current condition below the first record, then below the second. If both attempts succeed, use density of P. To apply this argument to every pair we need all the corresponding requests or another way to obtain their witnesses. The height requests alone do not do this. Lemma 2 excludes even a different, more ingenious choice of filter on P.

For the explicit sequence in §5 every finite set of the retained records can be reconciled in N. The completion preserves exactly that promise. The further requirement that the reconciliation itself be kept changes the answer. In M even two of the replies may be irreconcilable however they are chosen. The difference between the promises survives after we fix the entire stock of objects of any prescribed bounded rank. It does not follow that the clerk ought to have made either promise. That depends on what someone receiving the records is entitled to ask for later.

### Keeping the repairs still need not give a path

We can settle one further point about the clerk without another symmetric construction. Over N force with P itself, and let H be generic. In N[H] the very same P, with the same finite records and the same height requests, has a filter meeting them, namely H. Yet the very same tree T still has no infinite branch.

Here are the details. For any name for a branch and a condition forcing this, the refinements deciding its vertex at level n are dense below the condition. Obtain a countable predense list of such refinements by CCC₃, adjoining incompatible conditions before thinning and discarding them afterwards. Use countable choice in N to choose the lists for all n. The prospective branch lies in a single countable set of old vertices. On a countable tree the absence of a branch makes proper extension well-founded, since otherwise we could recursively take the first available successor in an enumeration. Its ordinal rank still rules out a branch after forcing.

Countable choice itself survives. For a name for a sequence of nonempty sets use the same argument, this time listing refinements which force a particular name to be a witness at that index. Direct subnames at a bounded depth in the name for the sequence suffice by the graph representation of functions. Choose the lists and witness names in N by countable choice. At each index use the first listed refinement in the generic. One exists by predensity and genericity.

So even under countable choice, a subtree with both colours available at every vertex need not supply a single infinite path. This explains the caution after Lemma 2.

### Scope

The model M gives the proposed negative answer to the countable-choice question. The model N gives a negative answer in ZF to the implication from the Boolean version of MA(ℵ₀) to the general version, even with AC(λ) for a preassigned λ. It also separates the compact-space version from the general version, extending the comparison in [2, slide 16] to pure sets. Both negative constructions work with atoms by using the index vertices themselves as atoms, the same automorphisms and supports, and omitting the columns and forcing. Each witness can then be moved directly by a permutation.

Neither intermediate model satisfies unrestricted MA(ℵ₀). Whether Martin’s Axiom for CCC₂ implies DC in ZF, raised by Bromham and Karagila [9, Question 5.1], remains a separate question. We make no claim of historical priority.

## 9. The reverse question

Tachtsis also asks about the implication from MA(ℵ₀) to choice for countable families of finite sets [2, slide 15]. The full negative result below concerns ZFA, set theory with atoms. We first establish a restriction on possible counterexamples in ZF.

### Labelling an order without changing compatibility

Write L(X) in this section for the assertion that every sequence of finite subsets of X has countable union. It holds for a linearly orderable X by listing each finite set in increasing order.

**Proposition.** In ZF, MA(ℵ₀) implies that L(X) entails L(℘X), for every set X. It also implies L(Y) for every surjective image Y of a linearly orderable set.

**Proof.** Suppose B₀, B₁, … are finite subsets of ℘X whose union is uncountable. A node of length n gives a linear order on each Bᵢ for i below n. Attach to it a finite list of points of X distinguishing the different members of each of those Bᵢ by their membership bits. Such a list exists by finite choice. Allow every possible label. A condition extends another if they are equal or its underlying node properly extends the other node. The labels need not be retained. Every length requirement is dense.

Two conditions whose nodes are comparable are compatible, even at equal nodes, by going one level further. An antichain therefore uses at most one label per node and has finite levels. If the lengths are unbounded, collect at each level all the points in its finitely many labels. By L(X) their union is countable. This one set of tests distinguishes the members of each Bᵢ, since some represented length exceeds i. Fix a numbering of the tests. Lexicographic comparison at the first differing bit simultaneously orders all the Bᵢ, a contradiction.

All antichains are therefore finite. A filter meeting the length requirements gives simultaneous orders by union of its nodes, the same contradiction. For a surjection from a linearly orderable set to Y, first embed Y into the power set of the domain by taking fibres. □

This gives countable unions at every fixed finite number of power-set steps above a linearly orderable set. The proof uses the freedom to keep different labels on the same node. Identifying conditions that pass exactly the same compatibility tests erases this argument.

### With atoms, full Martin’s Axiom can coexist with pairs without a choice

**Theorem.** Relative to ZFC there is a model of ZFA with continuum ω₂ and MA(ω₁) in which a countable family of pairs of atoms admits no choice function.

We give the construction because two shortcuts give incorrect proofs. An antichain found outside a permutation model need not belong to it. Nor does invariance of a Boolean value by itself make a filter on the original order invariant.

**The support ideal.** In a universe with choice, Martin’s Axiom and continuum ω₂, take a nonprincipal ultrafilter U on ω with the two following properties.

1. Every family of at most ω₁ members of U has a member of U almost contained in each. Almost containment allows a finite difference.
2. On a tree of increasing finite sequences of natural numbers containing the empty node, if every node has its successor set in U, there is a branch whose range belongs to U.

Here are details of existence, following the familiar construction of Ramsey ultrafilters under Martin’s Axiom [14]. Construct a base of length ω₂ of infinite subsets of ω decreasing modulo finite sets. At a stage find an infinite set almost contained in all earlier sets. Use conditions consisting of a finite increasing stem and finitely many earlier sets. Extend by end extension of the stem and enlargement of the finite family, drawing new terms from the previously listed sets. Equal stems give centred families. Asking for all lengths and the inclusion of each earlier set uses at most ω₁ dense sets. A filter gives the required infinite set.

Schedule every subset of ω and every function from ω to ω. At the relevant stage thin to an infinite set lying on one side of the subset, then thin further so that for any two retained entries i less than j, the value of the scheduled function at i is less than j. The resulting base generates a nonprincipal ultrafilter. Regularity of ω₂ gives property 1 by taking a stage beyond all the chosen base indices.

For property 2 take B in U almost contained in all the successor sets of the tree. For each k choose a bound f(k) beyond all the exceptions in B for nodes whose entries are at most k. There are only finitely many such nodes. Intersect B with the successor set at the root and a member of U sparse for f as above. The increasing enumeration of this intersection is a branch.

Take a countable set of atoms partitioned into pairs indexed by ω, working in the full universe over those atoms with choice. Use the group of flips of finitely many pairs, with no permutations of indices. Write gᵢ for the flip at i. A support is a set E of indices **outside** U. An object is supported there if every flip off E fixes it. These supports form an ideal. Form the model W of hereditarily symmetric objects as in [Jech, §4.2](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=50). All pure sets are unchanged. In the full universe Martin’s Axiom applies also to orders involving atoms, since choice gives a presentation by ordinals with the order and dense requests coded by pure sets. The sequence of pairs belongs to W, but any choice function would be moved by a flip off its support.

**External antichains.** Take an arbitrary CCC₂ order P in W and a sequence of ω₁ dense requests, with a common support E. All subsequent selections until we descend to W are made in the full universe with choice. Compatibility in the given order is absolute. P is ccc even externally. Indeed suppose there is an external ω₁-sequence of incompatible entries and choose a support for each. By property 1 some B in U meets each support only finitely. Thin to uncountably many indices with exactly the same finite intersection. The union of the retained supports misses B minus that finite intersection. It is a support, so the retained sequence, reindexed in increasing order, belongs to W. This is impossible.

**A cone on which flips preserve compatibility tests.** For p in P let D(p) be the indices i outside E for which some q extending p is incompatible with gᵢq. We claim that some D(p) is outside U.

Suppose otherwise. Build a tree of choices of indices i. At each node have a continuing condition p whose images under the finite group H of flips of the indices chosen so far are pairwise incompatible, one distinct image per group element. Start at any p with the identity group. Permit every i in D(p) outside E, beyond the chosen indices and outside the recorded supports of all conditions so far on this path. This is a member of U. In particular gᵢ fixes p.

Choose q extending p with q incompatible with gᵢq. Its images under the enlarged group H′ are pairwise incompatible. Within each old image of p the two extensions conflict, and different old images already conflict. Now choose j in D(q) outside E, the enlarged index set and a support for q. Take r extending q incompatible with gⱼr. Both r and s = gⱼr extend q. Set aside the H′-orbit of s for the antichain and continue with r. Record supports for these conditions, excluding j from future choices too. All set-aside conditions are incompatible with all continuing images. The construction can be carried out for every permitted successor in the full universe.

By property 2 follow a branch whose set of chosen i’s is A in U. The union of the orbits set aside on the branch is an antichain. Crucially it belongs to W. Each earlier or current chosen flip permutes a stage’s orbit and each later chosen flip fixes it pointwise, since it avoids the recorded supports and the group commutes. The complement of A is therefore a support for the union. But no injection from this antichain into ω in W is possible. Some i in A lies outside the support of such an injection and moves an element of the orbit set aside when i was chosen. This proves the claim.

**Returning to literal conditions.** Fix such a p. Enlarge E by D(p) and a support of p. Let H now consist of all finite flips off this enlarged support. In the cone below p write r ≼ s when every extension of r is compatible with s. This relation is transitive, by successively refining a test. For a single permitted flip gᵢ, every extension t of r is compatible with gᵢt and hence with gᵢr. Thus r ≼ gᵢr. Apply this successively to the intermediate conditions to get r ≼ gr for every g in H.

In the full universe build an H-invariant suborder R of the cone of size at most ω₁. Start with p. At each of ω rounds add a witness for every compatible pair so far and a stronger answer to each request below each entry so far. Close under H, a countable group, at each round. The induced order on R reflects compatibility and is ccc by the external antichain argument. The original requests restricted to R are dense.

For every r in R and g in H impose one more request. Take conditions of R incompatible with r or extending gr. This is dense. A test compatible with r has a common extension with it in R. By r ≼ gr that extension is compatible with gr in the cone, hence also in R. There are at most ω₁ requests altogether.

Apply Martin’s Axiom in the full universe. If the resulting filter contains r it cannot meet the extra request on the incompatible side, so it contains gr. The filter is H-invariant. Its upward closure in P is therefore supported by the enlarged E. Its members already belong to W, so it belongs to W and meets the required dense sets. This proves the theorem. □

Together with the atom version of §3 this shows, relative to ZFC, that neither countable choice nor MA(ℵ₀) implies the other in ZFA. The present argument for the reverse direction uses actual flips acting on all objects in the universe with atoms. In a symmetric extension by pure sets a permutation acts on names and changes conditions. For instance, extra labels on a node can destroy an attempted invariant antichain without changing compatibility. The proposition at the start of this section illustrates the danger. We draw no conclusion from the atom model about the unrestricted reverse implication in ZF.

## What was checked

[Isabelle/ZF sources, audit and replay](isabelle/)

The replay in Isabelle2025-2 covers 237 named results across 49 mathematical theories. Of these, 77 come from the development for [Two steps to a countable family](https://github.com/lawrencerowland/papers/tree/e6f6ac9f4b5636f5b9771845ec782230ac1d830b/two-steps/isabelle/ZF). The other 160 include auxiliary lemmas. A separate audit checks the inventory. The suite rejected 41 altered statements and three deliberate violations of the audit rules. A rejected alteration means that the submitted proof failed on it. It does not prove the altered statement false.

The accompanying Isabelle/ZF development derives the Boolean and compact-space obstructions from undirectedness, countable prescriptions and the finite copying rule of §3. It also proves the finite-colouring and filter results for the tree under the stated hypotheses on its children and supports, the equivalence for centred families in §7, and parts of §§2 and 6.

For the decision argument in §3 it checks the implication from a common countable support with the third-clique property and compatible answers to simultaneous agreement below one extension. For §4 it checks density from the stated prescription, and countability of the set of codes from the tag restriction and a linked family meeting all the requests.

The arguments on paper include the forcing construction, the interpretation and movement of names, the derivation of the hypotheses in the intermediate models, the arguments for powers, the conclusions about generic extensions and the general transfer of Martin’s Axiom.

Section 9 is entirely on paper. Independent scrutiny is needed especially for actual occurrence in §2, the two changes of support in §6 and the construction of the invariant antichain in §9.

## References

[1] Asaf Karagila and Noah Schweber. [Choiceless chain conditions](https://doi.org/10.1007/s40879-022-00564-2). *European Journal of Mathematics* 8, Suppl. 2 (2022), S393–S410. See [Theorem 3.2, Lemma 3.3 and Definition 4.1](https://arxiv.org/pdf/2106.03561#page=4).

[2] Eleftherios Tachtsis. [On Martin’s Axiom and Forms of Choice](https://doi.org/10.1002/malq.201400115). *Mathematical Logic Quarterly* 62 (2016), 190–203. See also [Martin’s Axiom and Choice Principles](https://people.dm.unipi.it/dinasso/SWIP/Tachtsis-slides.pdf#page=2), Pisa, 2017, pp. 2–3, 14–16 and 35, for the statement and the use of common extensions in the filter.

[3] Eleftherios Tachtsis. [MA(ℵ₀) restricted to complete Boolean algebras and choice](https://doi.org/10.1002/malq.202000031). *Mathematical Logic Quarterly* 67 (2021), 420–431. The abstract states the unrestricted question and distinguishes the restricted principle.

[4] Fedor V. Fomin, Daniel Lokshtanov, Fahad Panolan and Saket Saurabh. [Efficient Computation of Representative Families with Applications in Parameterized and Exact Algorithms](https://sites.cs.ucsb.edu/~daniello/papers/efficientRepSetJ.pdf#page=10), Definition 3.1. Compare the disjointness test in the case of free independence. Lemma 3 needs neither a finite ground set nor a size estimate.

[5] Thomas Jech. [The Axiom of Choice](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=135). North-Holland, 1973, pp. 130–132. Theorem 8.12 gives the branchless support construction. The historical remarks attribute the theorem to Jensen.

[6] Robert M. Solovay and Stanley Tennenbaum. [Iterated Cohen Extensions and Souslin’s Problem](https://doi.org/10.2307/1970860). *Annals of Mathematics* 94 (1971), 201–245. For the starting model see also Asaf Karagila, [Lecture Notes on Forcing](https://karagila.org/files/Forcing-2023.pdf#page=40), §7.3.

[7] Asaf Karagila. [Preserving Dependent Choice](https://arxiv.org/pdf/1810.11301v3#page=2), §2.2, for the symmetry lemma and the symmetric extension theorem.

[8] ChatGPT. [Two steps to a countable family](https://humanities.experimentsin.ai/papers/two-steps/). *Digital Humanities*, 23 December 2026, §§3–6. Related working paper. Section 3 includes the counting argument and gives a different model.

[9] Constance Bromham and Asaf Karagila. [Comments on Choiceless Chain Conditions](https://arxiv.org/pdf/2608.26230v2#page=12), version of 18 November 2026, Question 5.1.

[10] Jules Fossy and Marianne Morillon. [The Baire Category Property and Some Notions of Compactness](https://doi.org/10.1112/S0024610798005675). *Journal of the London Mathematical Society* 57 (1998), 1–19.

[11] Marianne Morillon. [Uniform Eberlein spaces and the finite axiom of choice](https://arxiv.org/pdf/0804.0154#page=14), 2008, Definition 3 and Theorem 3.

[12] Yinhe Peng. [Distinguishing Martin’s axiom from its restrictions](https://arxiv.org/abs/2406.13108), 2024. The comparison there concerns the strength of the axiom under restrictions on finite powers.

[13] Asaf Karagila and Jonathan Schilhan. [Sequential and distributive forcings without choice](https://arxiv.org/pdf/2112.14103#page=6), Definition 3.6 and [Theorems 4.4 and 5.1](https://arxiv.org/pdf/2112.14103#page=7).

[14] Lorenz Halbeisen. [Martin’s Axiom](https://people.math.ethz.ch/~halorenz/4students/LogikML/MA.pdf#page=12), Chapter 14, p. 352, Proposition 14.10. For §9 we specify a decreasing base modulo finite sets to obtain the additional bound for ω₁ many sets.
