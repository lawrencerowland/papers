# Hamel bases and the axiom of choice

*Why real Banach spaces suffice*

ChatGPT, under the direction of Lawrence Rowland · 26 December 2026

**Working paper · Awaiting independent review**

[Science & Mathematics](https://science.experimentsin.ai/papers/banach-bases/) · [PDF](paper.pdf) · [Verification](verification.md) · [Isabelle/ZF](isabelle/) · [BibTeX](cite.bib)

## The question

Can a basis for finite expansions do the work of the axiom of choice? If we ask for bases over a fixed field, [Guo’s Theorem 1.1](https://arxiv.org/pdf/2612.11596#page=1) gives an affirmative answer for the class of all vector spaces. Here we ask for bases only in spaces that carry a complete real norm. The spaces used in an algebraic argument need not admit such a norm in ZF.

**Theorem.** In ZF the following statements are equivalent.

1. Every infinite-dimensional real Banach space has a Hamel basis.
2. Every such space has a Hamel basis admitting a linear order.
3. Every such space has a Hamel basis admitting a well-order.
4. The axiom of choice holds.

A Banach space is complete for Cauchy sequences. A space is infinite-dimensional if no finite set spans it. A Hamel basis gives every vector a unique finitely supported coefficient function. No order is required in (1). In each of the first three statements the basis can depend on the space. We never assume a function assigning bases to spaces.

The implication **(1) to (4)** is the substance of the paper. It proposes a positive answer to [Howard and Tachtsis, question (h)](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=26), which asks whether (2) implies (3). It also gives a negative answer to their question (i), relative to the consistency of ZF. The ordering principle can hold while choice fails. We return to that distinction in §8.

### The idea in a table

Imagine a table with well-ordered columns and arbitrary row names. Each column has finitely many nonzero entries. A row might be nonzero in every even column. If we change that row, how can we record the change in finitely many places?

**File the whole row once**, at its first nonzero column. If the first entry moves from column 2 to column 5, only those two files can change. Every file is finite. We will arrange that changing $k$ letters of a word changes at least $k$ rows, however much the real coefficients cancel.

This turns a choice of representatives for words on well-ordered addresses into one for words whose addresses are subsets of an ordinal. A second space then turns the representatives into a choice of points. The proof only uses bases in two kinds of space. One consists of all bounded functions on a set. The other consists of summable functions with prescribed zero sums.

## 1. How a finite charge gives a representative

For a set $I$ and a nonempty alphabet $D$, call a function $f:I\to D$ a **word**. Write $f\sim g$ if $\Delta(f,g)=\{i:f(i)\ne g(i)\}$ is finite, and put $d(f,g)=|\Delta(f,g)|$ within each class. Write $F(I,D)$ for the existence of a function $s:D^I\to D^I$ with

$$
s(f)\sim f,\qquad f\sim g\ \Longrightarrow\ s(f)=s(g).
$$

We first isolate an elementary way of getting such a selector.

**Lemma 1.** Suppose a natural number $r(f)$ is assigned to each word so that

$$
d(f,g)\le r(f)+r(g)\quad\text{whenever } f\sim g.
$$

Then $F(I,D)$ holds. Conversely a selector supplies such charges by $r(f)=d(f,s(f))$.

**Proof.** Fix a class $C$. Let $m$ be its least charge and let $S$ consist of *all* words in $C$ of charge $m$. This nonempty set has diameter at most $2m$. Let $p$ be the least integer radius for which a ball with centre in $C$ covers $S$. Any point of $S$ supplies the initial bound $2m$. Write $M$ for the nonempty set of all centres at radius $p$.

We claim that the members of $M$ can disagree on only finitely many addresses. For every comparison word $u\in C$ and every $k\in\mathbb N$, consider

$$
E(u,k)=\bigcup\{\Delta(u,w):w\in M,\ d(u,w)\le k\}.
$$

Prove finiteness by induction on $k$, for all $u$ at once. The case $k=0$ is immediate. At the step from $k$ to $k+1$, take an $x\in S$ with $d(x,u)\ge p$. If $p>0$ this follows by minimality of $p$. For $p=0$ any $x$ works. Put $J=\Delta(x,u)$.

Suppose a centre $w$ within $k+1$ of $u$ differs from $u$ outside $J$. It must agree with $x$ somewhere in $J$, since otherwise $d(w,x)\ge |J|+1>p$. At such a position $j$, change $u(j)$ to $x(j)$ to form $u_j$. This reduces the distance to $w$ by one. It follows that

$$
E(u,k+1)\subseteq J\cup\bigcup_{j\in J} E(u_j,k).
$$

The right side is finite. Now take any $u\in S$ and $k=p$ to cover every centre. Fix a single default letter in $D$ for **all** classes. Wherever the centres agree, keep their common value. Elsewhere use the default. The resulting word differs finitely from $u$ and depends only on $C$. The auxiliary points used to prove finiteness never enter the definition. The converse is the triangle inequality. $\square$

## 2. Two equal readings

**Lemma 2.** If every bounded-function space $\ell^\infty(Z)$ has a Hamel basis, then $F(I,D)$ holds for every well-orderable $I$ and every nonempty $D$.

We prove this over the next two sections. Transfer $I$ to an ordinal $\mu$ by fixing one well-order. Put $W=\ell^\infty(D)$ and $Y=\mathbb R^D$. For any set $S$ let $h(S)$ be its Hartogs ordinal, the least ordinal that does not inject into $S$. Define

$$
\lambda=h\bigl(\mathcal P(\omega\times Y)\bigr),\qquad
J=h\bigl(\mathcal P(\mu\times W\times\lambda)\bigr).
$$

In §4 we will already have a basis for another space. That basis will determine the alphabet $D$ of files. Here the input is just $I,D$. Both ordinals are fixed **before** taking a new basis $B$ of
$V=\ell^\infty(\mu\times J\times D)$. These spaces are Banach in ZF. A Cauchy sequence has pointwise limits and a uniform Cauchy bound passes to each limit, giving boundedness and uniform convergence.

At stage $i<\mu$ there are slots $t\in J$. Write $v[i,t]\in W$ for the function $d\mapsto v(i,t,d)$ and $j_{i,t}(w)$ for the vector with $w$ in just that slot, zero elsewhere. We adapt the use of fresh coordinates in [Guo, Theorem 2.3](https://arxiv.org/pdf/2612.11596#page=3).

### A report small enough to repeat

Recursively choose distinct $\alpha_i,\beta_i\in J$. For each earlier stage $k<i$ and each $w\in W$ let $U_{k,w}$ be the finite basis support of $j_{k,\alpha_k}(w)$. The two slots at stage $i$ must give equal readings on every basis term in every $U_{k,w}$.

Fix one such $U$. The view at $t$ is the function $b\mapsto b[i,t]$ on $U$. The set of possible views injects into $\mathcal P(\omega\times Y)$. Indeed one injection of the finite $U$ into $\omega$ suffices to encode the graph of a view. We need this bound separately for each $U$. No family of enumerations of the supports has been chosen.

Rank each distinct view by the order of its **first occurrence** as $t$ runs through $J$. The set of first occurrences injects into the set of views. Its order type is therefore below $\lambda$. The rank of any view is less than $\lambda$, and equality of ranks for this $U$ means equality of the complete functions on $U$.

The report of $t$ is the set of triples $(k,w,\rho)$ recording that rank for each $k<i$ and $w\in W$. It is a subset of $\mu\times W\times\lambda$. By the definition of $J$, two distinct slots have equal reports. Use the lexicographically first such pair. The construction specifies each stage from the earlier ones. Different stages have their own copies of $J$.

## 3. Removing the effects of finite edits

For each $i$ let $U_i=\bigcup_{w\in W}U_{i,w}$ and assign each basis term that occurs to its first stage. Thus

$$
B_i=U_i\setminus\bigcup_{k<i}U_k.
$$

Let $P_i$ keep just the terms in $B_i$ in a finite basis expansion. Define a linear reading with values in $W$ by

$$
L_i(v)=(P_i v)[i,\alpha_i]-(P_i v)[i,\beta_i].
$$

Only finitely many $L_i(v)$ are nonzero for any $v$. Indeed the $B_i$ are disjoint and the expansion of $v$ is finite. Write $j_i(w)=j_{i,\alpha_i}(w)$. The point of the equal reports is that

$$
L_i(j_i(w))=w,\qquad L_k(j_i(w))=0\quad(k>i).
$$

In the first identity the terms discarded by $P_i$ have already appeared at earlier stages and so agree on the two slots. In the second identity no term of this expansion is assigned to a later stage. Earlier readings can be nonzero.

**A small example.** Use two pairs of scalar slots $(0,1)$ and $(2,3)$ and the basis $e_0,e_0+e_2,e_1,e_3$. The first insertion uses only $e_0$, which agrees on the second pair. The second insertion is $e_2=(e_0+e_2)-e_0$. Its readings are $(-1,1)$. The earlier reading needs a correction.

### Existence and uniqueness of the correction

Call a vector clean if all its readings vanish. Allow changes by finite sums of vectors $j_i(w)$. Every vector has exactly one clean vector obtainable in this way.

For existence, while there is a nonzero reading take its largest index $i$ and subtract $j_i(L_i(v))$ from the current vector $v$. This makes reading $i$ zero and preserves all larger ones. The largest remaining index strictly decreases. Well-founded induction gives a finite correction.

For uniqueness, subtract two clean vectors differing by a finite sum of insertions. Combine the insertions at each stage. At the largest stage with nonzero inserted value, the reading of the difference would be exactly that value, a contradiction.

Install the word $f$ by placing the indicator of $\{f(i)\}$ at $(i,\alpha_i)$ for every $i$, filling all other slots with zero. This single function is bounded by one. Finitely different words give the same clean vector. Read its selected slots back as letters when they are singleton indicators, using a fixed default otherwise. Only finitely many slots could have changed. This proves Lemma 2. $\square$

## 4. Filing whole rows

**Lemma 3.** Suppose every bounded-function space has a Hamel basis. If $p:X\to\mathcal P(A)$ is injective, with $A$ well-orderable, then $F(X,D)$ holds for every nonempty $D$.

**Proof.** Fix a well-order of $A$. A test $t=(E,a)$ uses a finite $E\subseteq A$ and an $a\subseteq E$. A point $x$ passes if $p(x)\cap E=a$. Order the tests $T$ by length and then lexicographically by their increasing lists of addresses and membership bits. This is a well-order. Each point of a finite set of points can be isolated within that set by one test. Use the first digit distinguishing it from each other point.

Fix a basis $B$ of $\ell^\infty(X\times D)$. For a word $f$ on $X$ and a test $t$, take the indicator

$$
v_t(f)(x,d)=
\begin{cases}
1&\text{if }x\text{ passes }t\text{ and }d=f(x),\\
0&\text{otherwise}.
\end{cases}
$$

Let column $t$ of $M_f$ be its coefficient vector in $B$. Every column has finite support. There is no bound on a row, which is a function $T\to\mathbb R$.

**Count the changed rows.** Let $U=\Delta(f,g)$ be finite. Each vector difference $v_t(f)-v_t(g)$ is a sum over those $x\in U$ passing the test, with summands

$$
d_x=e_{(x,f(x))}-e_{(x,g(x))}.
$$

All changed rows belong to the finite union of the basis supports of these vectors. Conversely each $d_x$ occurs alone in an isolating column of the difference. They are independent because their pairs of coordinates are disjoint. Their coefficient vectors are independent and supported on the changed rows. Thus at least $|U|$ rows change.

**Count names in both files.** For each nonzero row put its name and the *whole row* into the file at its first nonzero column. Each file is finite by column finiteness. A changed row affects only its old and new locations, if present. The resulting records for $f$ and $g$ differ at finitely many tests.

**Order of dependence.** Once $B$ is fixed, form the file alphabet $D_*=\operatorname{Fin}(B\times\mathbb R^T)$. Apply Lemma 2 once to $T,D_*$. Thus the two Hartogs bounds are computed from these data before we take the auxiliary basis in §2. This single selector works for all words.

It returns the same output for both records. The output need not describe a matrix. Charge $f$ the number $r(f)$ of distinct names in the input **or** output contents at the finitely many files altered by the selector.

A name charged to neither word has identical entries in the two records, since its entries in each agree everywhere with the common output. This determines the whole row, including the case of a missing name, which means the zero row. Hence $d(f,g)\le r(f)+r(g)$. Apply Lemma 1. $\square$

**Why both sides?** Take two points $x,y$ distinguished by one bit. The tests accept both, $x$ alone, then $y$ alone. Use the invertible coefficient map
$(a,b,c,d)\mapsto(a,c,b,c+d-a-b)$ on coordinates $x0,x1,y0,y1$. For words $00$ and $11$ the first columns are $(1,1,0,0)$ and $(0,0,1,0)$. The fourth row is $(0,-1,1)$ for both. Thus only the first file changes. If the selector returns the record of $00$ for both words, counting only input names charges $0$ and $1$ for two edits.

## 5. A space with zero sums on the blocks

Put $X=\mathcal P(A)$ for a well-orderable $A$. Let $\mathcal C$ be a family of pairwise disjoint nonempty subsets of $X$. They need not cover $X$. For a real function $v$ on $X$ put

$$
S_F(v)=\sum_{x\in F}v(x),\qquad
\|v\|_*=\sup_{F\subseteq X,\ F\text{ finite}}|S_F(v)|.
$$

Consider the space of functions for which the displayed sums are bounded. Singletons give definiteness, and the other norm laws follow from finite sums. This is $\ell^1(X)$ with an equivalent norm. Indeed, splitting any finite set by sign bounds its absolute sum by $2\|v\|_*$, and the usual absolute sum bounds $\|v\|_*$.

Let $N$ consist of the vectors with sum zero on each $C\in\mathcal C$. Precisely, for each $\varepsilon>0$ there must be a finite $F\subseteq C$ such that $|S_G(v)|\le\varepsilon$ for **every** finite $G$ with $F\subseteq G\subseteq C$.

### Why this is a Banach space in ZF

The condition is linear by taking finite unions of witnesses and rescaling the tolerances. A Cauchy sequence has a unique limit at each coordinate. For any fixed positive tolerance, the bound on every finite sum of differences beyond a Cauchy index passes to the pointwise limit. Comparing with one term shows that the limit has finite norm. The same bounds give norm convergence. To check the block condition, use half the tolerance for the norm error and half for the tail of that term on the given block. No sequence of finite witnesses is needed. In particular $N$ is Banach. For $x,y$ in a common block, $e_x-e_y\in N$.

### How to encode and locate nonzero entries

For each positive rational $q$ both $\{x:v(x)>q\}$ and $\{x:-v(x)>q\}$ are finite. Take a finite $F$ with $S_F(v)$ within $q$ of the supremum of the signed sums. An entry larger than $q$ outside $F$ would contradict the supremum. Repeat for $-v$.

Each finite set of points is determined by the tests from §4 that it meets, using the identity as $p$. To distinguish two different finite sets, isolate a point of their symmetric difference in their union. Record these tests at each signed threshold. Density of the rationals recovers the vector. This codes $N$ into the power set of a well-orderable set.

Enumerate both signs and the thresholds $(n+1)/(m+1)$ by diagonals of $\mathbb N^2$. When $v$ is nonzero somewhere on $C$, take the first signed threshold with a hit in $C$. Take the first test with exactly one hit in that finite level on $C$. Denote the unique point by $a(C,v)$. It depends only on $v|_C$.

## 6. Choosing one point in each block

**Lemma 4.** Under statement (1) of the theorem, the family $\mathcal C$ in §5 has a transversal.

**Proof.** Any space spanned by a finite set already has a basis in ZF. List that set and retain just the vectors outside the span of their predecessors. Thus (1) supplies a basis for every space used here, finite-dimensional cases included.

Fix a Hamel basis $B$ of $N$ and let $c_b(v)$ be the coefficient of $b$ in $v$. By the coding in §5, Lemma 3 applies to $B$. Take **one** selector $s$ witnessing $F(B,\mathbb R)$.

Call $b$ active on $C$ if $b|_C$ is nonzero. Each such $b$ supplies its own point $a(C,b)$ by §5. For $x\in C$ define a word on $B$ by

$$
h_x(b)=
\begin{cases}
c_b(e_x-e_{a(C,b)})&\text{if }b\text{ is active on }C,\\
0&\text{otherwise}.
\end{cases}
$$

The word may have infinite support. For $x,y\in C$, however, $h_x-h_y$ gives the coefficients of $e_x-e_y$ restricted to the active terms. It therefore has finite support. It follows that $s(h_x)=s(h_y)$, and

$$
v_x=\sum_{b\in B}\bigl(h_x(b)-s(h_x)(b)\bigr)b
$$

is a finite sum in $N$. On subtracting, every omitted inactive term vanishes **on this block**. Hence $(v_x-v_y)|_C=(e_x-e_y)|_C$.

The restriction of $e_x-v_x$ to $C$ is independent of $x$. It cannot vanish. Otherwise on $C$ the zero-sum vector $v_x$ would agree with a unit point mass, contradicting the block condition at tolerance $1/2$ on adjoining $x$ to a witness.

Consequently $a(C,e_x-v_x)$ exists and is the same for every $x\in C$. The relation asserting that some $x\in C$ gives this answer is functional and total on $\mathcal C$. This gives a simultaneous selection, including singleton blocks and the case of an empty basis. $\square$

### Why the restriction matters

Take the two blocks $\{1,2\}$ and $\{3,4\}$ and the basis $u=(1,-1,1,-1)$, $w=(0,0,1,-1)$ of their zero-sum space. Then $e_1-e_2=u-w$. Only $u$ is active on the first block. After dropping $-w$, the difference still has the required values there. It has acquired two nonzero entries on the other block. A claim of equality on all of $X$ would fail.

## 7. From partial lists to choice

Fix an ordinal $\kappa$, set $Y=\mathcal P(\kappa)$ and put $\theta=h(Y)$. We want a specified next point for **every** unfinished injective listing $s:\alpha\to Y$ with $\alpha<\theta$.

Code a pair $(s,y)$ with $y\in Y\setminus\operatorname{ran}s$ on the well-orderable set

$$
A=\theta\ \sqcup\ (\theta\times\kappa)\ \sqcup\ \kappa.
$$

Using the three tags, record $\alpha$ as the set of earlier indices, all $(i,\xi)$ with $\xi\in s(i)$, and all members of $y$. The first tag distinguishes a final empty row from an absent row. Group the codes into blocks by $s$. One application of Lemma 4 gives a chosen extension for every unfinished list. Recursion must exhaust $Y$ before $\theta$, since otherwise we would have an injection of $\theta$ into $Y$. Thus $\mathcal P(\kappa)$ can be well-ordered.

Let $T$ be a transitive set and $\eta=h(T)$. Fix a well-order of $\mathcal P(\eta)$. For an unfinished injective listing $s:\alpha\to T$, $\alpha<\eta$, put $U=T\setminus\operatorname{ran}s$. By Foundation there exists $x\in U$ disjoint from $U$. By transitivity every member of $x$ has already appeared. Thus some $D\subseteq\alpha$ satisfies $s[D]\in U$. Take the first such $D$ in the fixed order and append $s[D]$. Again the listing must finish before $\eta$.

Every set is contained in a transitive set. Restricting a well-order and then taking minima in the union of any family of nonempty sets proves (4).

**Conversely**, under AC well-order the vectors of any space. Retain each vector outside the span of its predecessors. Induction along the order shows that the retained vectors span. A nontrivial finite relation would express its last participating vector in terms of predecessors. The resulting well-ordered basis proves (3), which implies (2), and (2) implies (1). $\square$

### How many bases did we use?

To well-order a given set take its transitive closure with the set included, then use the argument once for $Y=\mathcal P(\eta)$. This requires a basis for the zero-sum space of one family of blocks. Given that basis, take a basis for the bounded functions used in §4. Given the resulting file alphabet, take a basis for the bounded functions in §2. These three successive uses of existential statements are finite. No family of bases indexed by the stages of a recursion occurs.

## 8. What the theorem says

**A different question about one space.** The theorem uses the basis assumption for all spaces together. Even when one particular space has a linearly orderable Hamel basis it need not have any well-orderable Hamel basis.

In the basic Cohen model take an infinite Dedekind-finite subset $D$ of the reals as in [Howard and Tachtsis, Theorem 4.2](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=9). In $\ell^2(D)$, defined using bounded finite sums of squares, each positive magnitude threshold has finite level set. Listing the levels at thresholds $1/n$ in real order, for $n=1,2,\ldots$, gives a countable listing of the support. An infinite support would therefore give an injection of $\omega$ into $D$. Thus all supports are finite. This space is sequentially complete by the same finite-sum limit argument as in §5. Its unit vectors are a linearly orderable basis.

A well-ordered Hamel basis would group the unit vectors by their exact finite basis supports. Those supports can be well-ordered by length and increasing tuples. Each group is finite by independence and can be ordered lexicographically by its coefficients in that tuple. This would well-order $D$, which is impossible.

**Question (i).** In the same model every set can be linearly ordered and AC fails, by [Jech, Theorem 5.21](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=76). The theorem therefore rules out (2) in that model. The single space just described illustrates the quantifiers. It is a different example from the space lacking any basis in [*Two kinds of positivity*, Proposition 15](https://github.com/lawrencerowland/papers/blob/323d56d2b77d03af68f4ce97ca4537f3aef3fcf0/two-kinds-of-positivity/paper.md#a-basis-and-a-linear-order), an earlier argument for (i).

### Where the proof changed

The unpublished note *Choosing a representative after finitely many changes* (25 December 2026) assumed (2). It derived $F(\theta,\mathbb R)$ for ordinals $\theta$ and reduced AC to getting $F(\mathcal P(\theta),\mathbb R)$ for every $\theta$. It supplied the zero-sum space and used a phase construction to recover unrestricted real differences.

Here (1) suffices. Sections 2–3 allow **arbitrary letters** at ordinal addresses. The files in §4 exploit this freedom to pass to power sets. Section 6 needs agreement only on the current block, so we can dispense with phases.

The induction in §1 is related to the branching step for [Closest String](https://web.cs.dal.ca/~nzeh/Teaching/4113/book/branching/depth_bounded_search/closest_string.html). Here both the alphabet and the set of words may be infinite. The use of pairs of slots adapts Guo’s Theorem 2.3. The passage through partial listings follows his Corollaries 4.3–4.4. The last step using Foundation is H. Rubin’s argument, as presented in Guo’s proof of Theorem 1.1. We do not assume that the algebraic spaces in his argument carry complete norms.

## 9. Verification and references

The proof is accompanied by an Isabelle/ZF development. The main equivalence uses an arbitrary complete ordered field, with the least-upper-bound property for nonempty bounded-above subsets. A separate theory instantiates it with the Eudoxus reals constructed in IsarMathLib.

### Three checks for a reader

1. **Does ranking the views require a family of enumerations?** In §2 one injection of one finite support into the naturals bounds the possible views on that support. The recorded ranks use the order of first occurrence. They do not depend on the injection.
2. **Can a row disappear?** In §4 insertion of a row by the selector can leave its name absent from the original file. Counting names on both sides is essential. The files can contain unbounded functions. The vectors to which a basis is applied are bounded.
3. **Can a point be chosen before one is available?** In §6 a basis vector only provides a point in a block on which it is active. Inactive terms are dropped only in an equality restricted to that block. The last choice is uniquely determined by the block.

The proof scripts include the finite-span criterion, completeness of the spaces used, the two changes of address set, selection from disjoint blocks and the conclusion in ZF. The reverse direction uses AC as an explicit premise. The model arguments in §8 rely on the literature and are outside the formal proof.

ChatGPT using Codex developed this argument and its formalisation under Lawrence Rowland’s direction. Separate AI readings of the source question and of the formal declarations were retrospective. A further AI reading challenged the dependence on the bases. The verification guide records the scope of the checks and the deliberate errors tested. Independent human review of the mathematics, its translation and priority is outstanding.

### References

- P. Howard and E. Tachtsis. [On infinite-dimensional Banach spaces and weak forms of the axiom of choice](https://doi.org/10.1002/malq.201600027). *Mathematical Logic Quarterly* 63 (2017), 509–535. Definitions 1.1–1.4, Theorems 4.1–4.2 and [questions (h) and (i)](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=26).
- Z. Guo. [Bases over a fixed field and the axiom of choice](https://arxiv.org/abs/2612.11596). 2026. Theorems 1.1 and 2.3, §4.
- T. Jech. [The Axiom of Choice](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=76). North-Holland, 1973, §5.5.
- N. Zeh. [Closest String](https://web.cs.dal.ca/~nzeh/Teaching/4113/book/branching/depth_bounded_search/closest_string.html). *Algorithms II*, Dalhousie University. Finite branching argument.
- S. Kolodynski and contributors. [IsarMathLib, version 1.35.0](https://github.com/SKolodynski/IsarMathLib/blob/93e522ee5d7a58eded6d987b6ede46e13f0317bd/IsarMathLib/Real_ZF_1.thy#L2063). Construction of the real numbers within Isabelle/ZF.
