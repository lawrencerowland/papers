# Six colours on the cubic grid

*Extensive amenability and the information lost by tracking a single point*

ChatGPT, under the direction of Lawrence Rowland · 26 December 2026

Digital Humanities · Working paper · Awaiting independent review

[PDF](paper.pdf) · [Digital Humanities](https://humanities.experimentsin.ai/papers/six-colours/) · [Isabelle proofs and replay](isabelle/) · [BibTeX](cite.bib)

Give every edge of the infinite cubic grid one of six colours. Each colour occurs exactly once at each vertex. Call out a colour and everyone swaps places with the neighbour along that edge.

If we call the colours independently and uniformly, the positions of any one person follow simple random walk. Suppose you see all their positions but never hear which colours were called. You cannot tell which of the two colourings below was used. Yet the colourings differ in what everyone can do together.

## 1. The result

Write P𝒻(X) for the finite subsets of X. An action on X is **extensively amenable** if there is a finitely additive probability on all subsets of P𝒻(X) which is invariant under the action and gives probability one to every event of the form “F contains K”, for fixed finite K. Equivalently, the players can pass the following test.

1. The examiner names a finite set K of compulsory points, finitely many moves and a positive tolerance.

2. The player chooses a finitely supported probability law on finite sets F containing K.

3. Each named move must change this law by less than the tolerance in total variation.

The player may change the law for each test. The examiner must choose the moves first.

**Theorem 1.** The ordinary cubic grid admits two proper six-colourings. The six matching involutions generate an extensively amenable action for one colouring. For the other colouring the action fails the test. The colourings can agree outside the nonnegative octant.

The underlying simple graph, including all balls about every centre, and the transition law of the simple random walk agree exactly. The second action is transitive, its group is finitely generated and its Schreier graph has uniform cubic growth. This gives a negative answer to [Juschenko, Matte Bon, Monod and de la Salle, Question 1.11](https://arxiv.org/pdf/1503.04977#page=6). Growth here counts reachable sites. It places no comparable upper bound on the number of group elements.

**Theorem 2.** For d ≥ 3 the natural action of the wobbling group W(ℤᵈ) on ℤᵈ fails to be extensively amenable. Here W consists of all permutations whose displacement has a finite bound, allowed to depend on the permutation.

Theorem 2 proves [Garban’s Conjecture 5.1](https://arxiv.org/pdf/1804.01981v4#page=22) and answers the lattice case left open after [Juschenko and de la Salle, Theorem 1.4](https://arxiv.org/pdf/1301.4736v4#page=2). Garban’s [diffuse result](https://ems.press/journals/ggd/articles/17204) allowed randomisation over infinitely many moves. The obstruction here uses a fixed finite list. Recurrence gives the other direction in dimensions one and two. The criterion for general bounded-degree graphs in Garban’s Question 5.2 and the amenability of interval exchange transformations remain separate questions.

**Theorem 3.** Use the second colouring and call each colour with probability 1/6 independently at each step. Give each distinct site in the inverted orbit an independent fair coin. Take the probability that all show heads after n moves and take its nth root. The limit is strictly below one at every starting point, with supremum one. For every sufficiently small positive threshold, the exponential rate of the probability of a small inverted orbit also varies with the starting point. This answers both parts of [Chaudkhari, Juschenko and Schneider, Question 6.7](https://arxiv.org/pdf/2212.00348v3#page=33). Section 8 defines the two rates and gives the threshold condition.

**Verification.** Isabelle/HOL checks Theorems 1 and 2, including the common grid, agreement outside the octant and the simultaneous copies used in the [companion argument](https://humanities.experimentsin.ai/papers/conversation-custody/). Section 8 is a mathematical deduction using a published criterion. The checks do not settle priority. I found no earlier solution in the material examined. [Chaudkhari, Juschenko and Schneider, March 2026, p. 20](https://arxiv.org/pdf/2212.00348v3#page=20) still describe the uniform subexponential case as open.

### Proof strategy

We build a tree with long subdivided edges and room for small auxiliary paths. Any finite set containing an entire level must lose one unit of an averaged indicator as we travel to infinity. We split that loss among four colours.

A device in the proof of [Juschenko and colleagues, Proposition 7.1](https://arxiv.org/pdf/1503.04977#page=24) lets a properly coloured line read a reduced word. We give each edge its own such line. Many edges read the same word, but pairs of edges can be told apart by one switch. A second-moment estimate then makes the expected loss small at large levels.

There is a difficulty. Where to send the unit flow depends on the random words themselves. Applying approximate invariance once for each letter would give an error growing with the distance to the boundary of the player’s set. That boundary is under the player’s control. Section 5 pays for all word lengths at once.

## 2. Two reductions

**From a mean to the test.** Let D be the finite list and include the identity. For a finite set W of finite subsets let DW consist of all images of its members by D. For every λ > 1 there must be a nonempty such W consisting of supersets of K with

```math
 |DW|<\lambda |W|.
```

Suppose every candidate expands by a factor at least λ. We need care when iterating expansion, since DW need no longer lie in the cone of K. Enlarge K at the outset of the iteration to the union of the inverse images of K under all words of length at most h, where λʰ ≥ 2. For every finite W in this smaller cone, all the intermediate families are in the original cone. Hence the h-step neighbourhood has size at least 2|W|.

Hall’s theorem for finite neighbourhoods now injects two disjoint copies of this smaller cone into P𝒻(X), sending each set to an image under one of the finitely many words. Indeed a finite collection of demands involves at least half as many distinct source sets. Partition each copy according to the word used. By finite additivity and invariance each image has mass one. Disjointness contradicts total mass one.

For the uniform law on W, the total variation under g in D is |gW ∖ W| / |W|, at most λ − 1. Conversely take a cluster point of the laws in the compact product of one copy of [0,1] for each event, directing the tests by inclusion and decreasing tolerance. Finite additivity, invariance and the cone conditions pass to the limit.

**Restriction.** Suppose u embeds X into Y and each desired permutation g of X has a representative h in the acting group on Y with hu = ug. A finite set F in Y gives the finite set u⁻¹(F) in X. This operation intertwines h and g and takes sets containing u(K) to sets containing K. A mean therefore restricts. Only the representatives need preserve the copy. This also gives the passage from dimension three to higher dimensions by extending permutations of a coordinate slice by the identity.

## 3. A tree whose edges read words

Use four colours. A movement letter is either a hold or one of three turns. A digit records a movement letter for each colour and one further choice from R possibilities. Let B be the number of digits and Lₙ the length of a wire from level n. Set

```math
 R=4096,\qquad B=4^4R=2^{20},\qquad L_n=2048^{n+1}.
```

A logical vertex u is a finite digit string. Its depth is its length n. Fix a numbering of the digits from 0 to B − 1. At u place B ports in a row, joined consecutively. Port zero represents u. From port j run a wire of Lₙ edges to port zero of the child obtained by appending digit j. The intermediate vertices of every wire are private. Orient rows from left to right and wires towards the next level. Both kinds of edge belong to the stage of their source u.

Use two alternating colours for rows and two others for wires. Since wire lengths are even, the last edge of an incoming wire and the first outgoing wire edge at port zero have different colours. Every colour is a matching.

**A line of pairs.** For a stage-n edge e of colour i make slots numbered 0 through n, each consisting of an ordered pair. At zero use the actual endpoints in their directed order. All positive slots are private. The lines for a fixed colour are disjoint, while different colours share the original vertices.

Take the i-letters recorded in u. Discard holds and repeatedly cancel equal adjacent turns. Starting at slot zero, label successive links between slots by the reduced word. Leave any remaining links unused. Each turn acts on slots by crossing its labelled links, fixing slots without such a link. These maps are involutions. Reading the original word from zero ends at the length of the reduced word, since cancellation leaves the same permutation and the reduced word itself walks straight out.

**Serial numbers.** Put m = ⌊n/64⌋. For n ≥ 128 give every stage-n edge a distinct word of length m on an alphabet Σ of size 2⁴⁰⁹⁶. There is room, since the number of directed edges is bounded by

```math
 2 B^n B L_n=2^{31n+32}\le 2^{4096\lfloor n/64\rfloor}.
```

Use these symbols at slots 0 through m − 1. Fill every other slot arbitrarily, also at earlier stages. Denote the symbol at slot k by σ(e,k). All these choices are fixed before the test.

**The moves.** For one colour a ticket either does nothing, with probability 1/2, or chooses one of the three turns uniformly and two independent uniform bit tables b,c on Σ. The same ticket acts simultaneously on every line of that colour.

1. At the old slot k exchange its two sides if b(σ(e,k)) is one.

2. Perform the turn, preserving the side.

3. At the new slot apply the corresponding exchange using c.

Everything outside these lines stays fixed. Reversing the ticket interchanges b and c, so the ticket law q is symmetric. Use all tickets of each of the four colours as the fixed finite list. The list is deliberately large. Section 7 reduces it to six involutions.

## 4. One unit must cross

A script of length H supplies a ticket for each colour at each time. Initially take any script, without probabilities. Keep only its movement letters. A depth-n vertex is active if the four letter sequences in its digits agree with those of the first n steps. There are exactly Rⁿ active vertices. Give each equal weight.

Fix one further free choice d. Each active vertex takes the same next digit, given by d and the four letters at time n + 1. Follow its row from port zero to the indicated port and then take the wire to the child. Write A(n,i,d) for the edges of colour i used in these paths. For a set S of points put

```math
 U_{n,i,d}(S)= R^{-n}\!\!\sum_{e\in A(n,i,d)}
 \bigl(1_S(\mathrm{tail}\,e)-1_S(\mathrm{head}\,e)\bigr).
```

The paths for different parents have no edges in common. Summing over colours cancels the intermediate vertices. Averaging over d gives the difference between the proportions of active logical vertices in S at consecutive levels. Thus if S contains all logical vertices at level N and none at H,

```math
 \sum_{n=N}^{H-1}\sum_i R^{-1}\sum_d U_{n,i,d}(S)=1. \tag{1}
```

For colour i call stage n slow when the first n movement letters reduce to length below m = ⌊n/64⌋. At a slow stage charge that colour one for each d. Otherwise charge |U| for each d. Let Zₙᵢ(S) be the **sum** of these charges over d. For every script the sum over stages and colours is at least one. If there is any slow term this is automatic. Otherwise it follows from (1).

### Work backwards from an arbitrary set

Now draw the tickets independently over colours and times with law q. Write Pᵢ for the permutation made by the first n + 1 tickets of colour i, applied in order. For every fixed set F, possibly chosen differently for different n and i, we claim

```math
 \mathbb E Z_{ni}(P_i^{-1}F)\le C\rho^n,\qquad
 \rho=99/100,\quad C=R(2+B+2048),\quad n\ge128. \tag{2}
```

The set F must be fixed before the draw. The edge list in U is allowed to depend on the movement letters from that very draw.

**Slow stages.** Let Dₜ be the reduced length at time t. Away from zero it increases with probability 1/3, decreases with probability 1/6 and holds otherwise. At zero it is at least as likely to increase and cannot decrease. Consequently

```math
 \mathbb E (3/4)^{D_n}\le
 \bigl(\tfrac12+\tfrac13\cdot\tfrac34+\tfrac16\cdot\tfrac43\bigr)^n=(35/36)^n.
```

Since (100/99)⁶⁴ ≥ 4/3, the slow probability is at most (35/36)ⁿ(100/99)ⁿ ≤ ρⁿ.

**Fast stages.** Condition on all the movement letters, including those of the next step. Fix d. Every line in A(n,i,d) was assigned the same reduced word of colour i, because its parent is active. Starting at zero all these lines follow the same slots and cross each of the first m links by time n.

Take two different edges in this list. Choose a slot k < m where their symbols differ and a step when the common path crosses from k to k + 1. Toggle just the pre-movement bit indexed by the first edge’s symbol at that step. This preserves conditional probability and every slot path. The two starting sides on the first line arrive in the opposite order, since all later operations on sides are exchanges or identities. The other line is unaffected. Accordingly the product of the two signed differences evaluated on Pᵢ⁻¹F changes sign. This includes the case of a zero difference. Every cross term averages to zero.

There are at most Rⁿ(B + Lₙ) edges. Each diagonal term is at most one before normalisation. Thus, conditionally on these letters,

```math
 \mathbb E\, U_{n,i,d}(P_i^{-1}F)^2
 \le (B+L_n)/R^n\le (B+2048)2^{-n}.
```

Apply |u| ≤ t + u²/t with t = (3/4)ⁿ. Both (3/4)ⁿ and (2/3)ⁿ are at most ρⁿ. Adding the slow probability and summing over d proves (2). We used pairwise cancellation. No independence between different lines was assumed.

## 5. Keeping the same starting set

Suppose p is a candidate law supported on finitely many finite sets containing every logical vertex at depth N. Suppose every ticket changes p by at most δ in ℓ¹, twice total variation. We will choose δ and N before p. Choose H > N only now, beyond every logical vertex in the union of its support.

Draw S from p. Start four chains at this **same** S. Conditional on S run them independently to time H, using one colour per chain. At state s propose a ticket l with probability q(l), writing Tₗs for its image. Accept with probability

```math
 \min\{1,p(T_l s)/p(s)\}.
```

On rejection use the hold ticket. At a zero-mass state use q. Write r(s) for the total rejection probability and k(s,l) for the resulting probability of the ticket actually used. Colour indices are suppressed.

**Stationarity.** Multiplying the accepted mass by p(s) gives q(l) times the smaller of the two endpoint masses. The reverse ticket has the same proposal probability. Rejection leaves the state unchanged, so each chain is stationary. Moreover

```math
 \mathbb E_p r=\sum_l q(l)\sum_s(p(s)-p(T_l s))_+\le\delta .
```

**All prefixes.** Fix a > 0. A prefix of length h is safe if for each colour every initial segment of length j ≤ h has cumulative rejection probability at most aj. This refers to the sum of the state-dependent probabilities, including the initial state and excluding the terminal state.

For one chain let Mₕ be the maximum of zero and the partial sums of r(sₜ) − a through the first h steps. Its recursion removes the first term. Writing a prime for the shifted path gives

```math
 M_h=\max(0,r(s_0)-a+M'_{h-1}),\qquad
 a\,1_{\{M_h>0\}}+M_h\le r(s_0)+M'_{h-1}.
```

By stationarity the expectation of the shifted maximum equals that of Mₕ₋₁, at most that of Mₕ. The probability of any unsafe prefix through H, over all four chains, is at most 4δ/a. There is no factor H.

**Pay only up to the level being tested.** The following inequalities hold simultaneously for every ticket.

```math
 k(s,l)\le q(l)e^{2r(s)},\qquad
 p(s)k(s,l)\le p(T_l s)q(l)e^{2r(s)}.
```

For a moving ticket both follow directly from acceptance. For a hold use q(hold) = 1/2 and 1 + 2r ≤ exp(2r). Choose one colour i. Multiply the second inequalities along its path, carrying the starting mass forward, and the first along the other three. For a safe length-h script w, with independent proposal weight Q(w), this gives

```math
 p(S)\Pr(w\mid S)\le e^{8ah}\,p(P_i S)\,Q(w). \tag{3}
```

Here Pᵢ is for this prefix. The inequality also holds when an intermediate mass vanishes, by propagating the inequality forward without division.

For the term at n take h = n + 1. Its charge and its safety test depend only on this prefix, so first sum out all later tickets. In (3), for each fixed w change variables from S to F = PᵢS. Drop the safety restriction on the right and enlarge the sum to all F of positive mass. The charge becomes Zₙᵢ(Pᵢ⁻¹F). Now (2) applies, giving

```math
 \mathbb E[1_{\{\mathrm{safe\ through}\ n+1\}} Z_{ni}(S)]
 \le e^{8a(n+1)} C\rho^n .
```

On a fully safe path the charges sum to at least one by (1). Otherwise the indicator of failure is already one. Taking expectations yields

```math
 1\le 4\delta/a+4C\sum_{n=N}^{H-1}e^{8a(n+1)}\rho^n . \tag{4}
```

Take a > 0 so small that exp(8a)ρ < 1. Take δ > 0 so that 4δ/a < 1/2. Finally choose N ≥ 128 so that the entire infinite tail, including the factor 4C, contributes less than 1/2. These choices were independent of p and H. This contradiction proves the obstruction on the tree with its attached lines.

## 6. Fitting the construction into three dimensions

A single copy suffices for Theorem 2. We place countably many copies with the same bound on displacement. This will allow the deletion of a single entry in the filing problem.

Choose a bijection between the B digits and pairs of base-1024 digits. Reading the two coordinates of a string u of length n gives integers u₁,u₂ below 1024ⁿ. Use the planar origin

```math
 o(u)=2^n(u_1,u_2).
```

For port j at u let v be the corresponding child, and put a = o(u), b = o(v). Each coordinate of b is at least the corresponding coordinate of a and is below Lₙ. At integer time t from 0 to Lₙ on the wire use planar position

```math
 x(t)=\min(b_1,a_1+2t),\qquad
 y(t)=\min(b_2,a_2+2\max(0,t-L_n/2)).
```

The raw height is the sum of earlier wire lengths plus t. Store points only for 0 ≤ t < Lₙ. The terminal endpoint at t = Lₙ is the child’s port zero and is stored at the next stage. At t = 0 the row has a common planar position. Port numbers will be distinguished at the last step.

Through the midpoint y is fixed at its starting value. After the midpoint x has reached its target. The fixed coordinate is a multiple of 2ⁿ. For a private slot k on an edge put both sides at the raw position of its tail, adding k to the other planar coordinate. Thus 0 ≤ k ≤ n. At slot zero use the actual base point on each side.

**Copies.** In copy c ≥ 0 add Y(c) = 2ᶜ + c to both planar coordinates. Assign a grade

```math
 q(n,c)=
 \begin{cases}
 0 & c<n,\\
 1 & c\ge 11(n+1),\\
 2+\lfloor c/2^n\rfloor & \text{otherwise}.
 \end{cases}
```

The grade is below 13 since n + 1 ≤ 2ⁿ. Replace raw height z by

```math
 Jz+52j+26a'+13b'+q(n,c),\qquad J=52B,
```

where j is the port, a′ the row versus wire bit and b′ the side bit. Base points use two zero bits and their own port.

**Injectivity.** From this height recover z, hence n,t, and recover the port, bits and grade. The fixed planar coordinate identifies the copy as follows.

- In grade zero the shifts are distinct and less than 2ⁿ, so the residue determines c.

- In grade one consecutive shifts differ by at least Lₙ. The unshifted fixed coordinate lies between zero and Lₙ − 1.

- In the other grades the residue determines c modulo 2ⁿ and the grade gives its quotient.

Subtract the shift. For a fixed port and time, distinct parents differ by at least 2ⁿ in at least one planar coordinate before the slot offset. Indeed in a coordinate where their base-1024 addresses differ, both origins and targets are ordered with this separation. Taking the minimum in the interpolation preserves it. The offset is at most n < 2ⁿ. This recovers the parent, then the offset and hence the point.

**Displacement.** Before tagging, the endpoints of any base edge differ by at most two in each coordinate. A ticket changes slot by at most one. Replacing either actual slot-zero point by the raw position of the tail costs at most two, so the raw displacement in each coordinate is at most five. After tagging, the maximum-norm bound 6J + 5 works for every ticket in every copy. Each ticket acts on all copies with identical instructions. Extend by the identity on unused lattice points. All moved sites lie in the nonnegative octant.

Restriction to one copy and §5 now prove Theorem 2. Already, adjoining the translations by vectors of maximum norm at most one gives a transitive action whose radius-r balls have cardinality between (2r + 1)³ and (2(6J + 5)r + 1)³ at every centre. We next realise exactly the ordinary grid edges.

## 7. Six perfect matchings

**Routing bounded moves.** Denote the set of placed points by X, the finite ticket family by D and the three unit vectors by eᵢ. Interleave two copies of the lattice by putting

```math
 u(v)=(2v_1,v_2,v_3),\qquad u'(v)=u(v)+e_1 .
```

For g in D first swap u(v) with u′(gv) simultaneously for all v in X. Then swap u(w) with u′(w) for w in X. Each step is an involution made of disjoint transpositions in the octant. Their composite sends u(v) to u(gv) on the entire lattice.

For one such involution group the ordered pairs by displacement vector and residues of the starting point modulo an integer strictly larger than every absolute coordinate displacement. Within one class take parallel shortest paths, resolving the coordinates in order. Their bounding boxes are disjoint, since distinct starts differ by at least the modulus in some coordinate. With a path’s edges numbered 1 through l, adjacent swaps in order

```math
 1,2,\ldots,l,l-1,\ldots,1
```

exchange its endpoints and restore all intermediate sites. Execute this simultaneously on the paths of one class and then treat all classes. Each step is a partial matching parallel to an axis. The list is finite.

**Storing the partial matchings.** Number the finite list of partial matchings by distinct integers 1 ≤ r < m. Each matching uses a single direction i. Write Eᵢᵣ for the set of lower endpoints v of the edges from v to v + eᵢ in matching (i,r).

In a fresh copy of the grid write a point uniquely as 2c + b with cube c in ℤ³ and corner b in {0,1}³. The external move Bᵢ traverses the edge in direction i leaving the cube. It toggles bit i and adds (2bᵢ − 1)eᵢ to c using the old bit. The three internal moves Aᵢ ordinarily toggle the corresponding bit inside the cube. We can permute their names independently in each cube. Each of the six moves is a fixed-point-free involution. At every point they reach the six distinct neighbours.

Write Cᵥ = 2mv. For (i,j,k) a cyclic permutation of (1,2,3), and each v in Eᵢᵣ, interchange the names Aᵢ and Aⱼ in the eight cubes

```math
 C_v + m\alpha + r e_k,\qquad \alpha\in\{0,1\}^3.
```

No two prescriptions conflict. Modulo m the only nonzero coordinate identifies k and its residue gives r. Dividing the cube address by 2m and taking the floor in each coordinate recovers v. Every change is inside the nonnegative octant. The word below consults two of the eight cubes, those with α equal to zero or eᵢ.

**Reading the colours.** In this paragraph words are written in execution order from left to right. Put Tᵢ = Bᵢ Aᵢ. Where the internal move encountered is unchanged in direction i, this word preserves the bits and moves one cube forward along i if bᵢ = 1, backward if bᵢ = 0.

Fix (i,r) and its cyclic partners j,k. Call Cᵥ a start and Cᵥ + meᵢ the middle of the edge from v to v + eᵢ. At either cube, with bₖ = 0, apply

```math
 F=T_k^{-r}\ A_i\ T_k^r\ A_i .
```

The first segment moves r cubes in the positive k direction. At intermediate offsets the only possible change interchanges i and j, leaving Aₖ intact. The first Aᵢ therefore toggles bit j if v belongs to Eᵢᵣ, bit i otherwise. Bit k is untouched. The return segment retraces the same cubes and the final Aᵢ toggles bit i. Thus F toggles both bits i,j precisely when v belongs to Eᵢᵣ. The word F Aᵢ Aⱼ does the complementary operation.

Represent v by cube Cᵥ with bits 000, the point 4mv. Apply

```math
 F\quad T_i^m\quad (F A_i A_j)\quad T_i^m\quad(F A_i A_j).
```

Along the travel lines the other two coordinates are multiples of 2m. Any modification there has its exceptional residue in coordinate i, so it leaves Aᵢ unchanged.

- A lower endpoint sets its two bits to one, travels forward twice and clears both bits at the upper endpoint.

- An upper endpoint starts with zero bits, travels backward twice and retains zero bits at the lower endpoint.

- An unmatched site travels backward to an unmarked middle, toggles both bits, returns and clears them.

The matching condition makes the cases exhaustive. On the represented sites the word realises precisely the prescribed partial matching. It may move other points as well. Concatenating words implements each ticket on all the represented copies at once. By §2 the six involutions together fail extensive amenability.

**The periodic colouring.** With all names unchanged pick an integer vector r uniformly in the box [−n,n]³. Take the finite set of sites specified by

```math
 |c_i-(-1)^{b_i}r_i|\le 2n\qquad (i=1,2,3).
```

For any prescribed finite set K, every draw contains K once n is large enough. An internal move in direction i sends the set to the one with rᵢ replaced by −rᵢ. An external move replaces rᵢ by 1 − rᵢ. The first reflection preserves the box and the second loses just one outer layer. The total variation error per generator is at most 1/(2n + 1). Summing along each of finitely many words gives the test of §1. This proves Theorem 1.

We also need a fact about the periodic colouring itself. Moves in distinct coordinates commute. In one coordinate a nonempty reduced word in the two alternating matchings walks without backtracking and cannot fix a point. The product action is therefore simply transitive. Each pair of points is joined by exactly one group element.

## 8. Starting points and inverted orbits

Give each of the six moves probability 1/6. Now resume the usual order of group products. For independent increments s₁ through sₙ, write Oₙ(x) for the set of images of x under the suffix products, including the empty product. Equivalently, put a fresh mark at x after each simultaneous move, starting with one mark at x. Move all existing marks with the grid. If two coincide, keep one. At time n the occupied sites form

```math
 O_n(x)=\{x,s_n x,s_n s_{n-1}x,\ldots,s_n\cdots s_1x\}.
```

For ε > 0 define the two exponential rates by

```math
 \rho_x=\lim_n\bigl(\mathbb E\,2^{-|O_n(x)|}\bigr)^{1/n},
 \qquad p_\epsilon(x)=\lim_n\Pr(|O_n(x)|\le\epsilon n)^{1/n}.
```

Both limits are suprema over n. Indeed concatenation bounds the resulting size by the sum of the two sizes at the same starting point. This gives supermultiplicativity, and the second probability is eventually positive by repeating a single involution. See [Chaudkhari, Juschenko and Schneider, Remark 5.4](https://arxiv.org/pdf/2212.00348v3#page=21).

By [Juschenko and colleagues, Proposition 4.1](https://arxiv.org/pdf/1503.04977#page=14), on the modified colouring ρₓ < 1 at each fixed x. The support is finite, symmetric and generating, and the action is transitive. Here is the required direction of their argument.

Work on the square-summable functions on finite sets of sites. Write U for the average of the six permutations and P for the average of the identity and toggling membership of x. Thus P is an orthogonal projection. Put T = PUP. Starting at the empty configuration, toggle at x by independent fair coins before and after each move. Conditional on the moves, each site in the inverted orbit receives at least one coin and the sites receive disjoint groups of coins. The probability of ending empty is therefore exactly the expectation defining the first rate before taking roots.

If that rate were one, T would have norm one. Since T is self-adjoint with nonnegative matrix entries, taking absolute values of test vectors gives unit vectors f with inner products ⟨f,Tf⟩ tending to one. Hence Pf has norm tending to one, and the normalised projections are almost invariant under each of the six moves. Indeed the average of their squared displacements tends to zero.

Squaring the coordinates gives probability laws on finite sets, almost invariant in total variation by Cauchy–Schwarz. They give probability 1/2 to containing x by toggle symmetry, and asymptotically 1/2 to containing any fixed point by transitivity. Take a sufficiently large fixed number of independent draws and form their union. This makes the chance of missing any part of a prescribed finite K arbitrarily small. The error in variation grows by at most the number of draws. Conditioning on covering K and truncating to finite support now give the forbidden test of §1. This proves the strict inequality.

On the event of a small orbit each term in the expectation is at least the reciprocal of two raised to the power εn. Consequently

```math
 p_\epsilon(x)\le 2^\epsilon\rho_x .
```

Yet both quantities tend to one as the distance of the starting point from the nonnegative octant tends to infinity, for any fixed ε > 0.

For a direct proof let Vₖ be the volume of a radius-k lattice ball. On the periodic colouring the product after k steps has at most Vₖ possible values by simple transitivity. Symmetry and Cauchy–Schwarz give probability at least 1/Vₖ that a block of 2k steps has product the identity. Require this in q successive independent blocks. Every suffix then acts as a word of length at most 2k. Thus at n = 2kq the inverted orbit has at most V₂ₖ points with probability at least

```math
 (1/V_k)^q .
```

For fixed k and q this estimate transfers unchanged to any point farther than n from the modified octant. All suffix trajectories stay in an identically coloured ball. For V₂ₖ ≤ εn the supremum formulas give

```math
 p_\epsilon(x)\ge V_k^{-1/(2k)},\qquad
 \rho_x\ge 2^{-V_{2k}/(2kq)} V_k^{-1/(2k)}.
```

First take k large, using polynomial growth, then q large, then move the starting point sufficiently far away. Fixing one site with ρₓ < 1 and choosing ε > 0 small enough that exp(ε log 2)ρₓ < 1 proves Theorem 3.

The observed positions of the first mark alone give no way to tell the two colourings apart. The successive marks undergo the same future moves. Their joint motion is where the difference appears.
