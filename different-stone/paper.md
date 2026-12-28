# A different stone for each question

*Sharp recovery bounds for a fixed finite reader*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Working paper · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/different-stone/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

A jeweller puts a stone on the bench. It shows red on one side and green on the other. He offers you a replacement from another tray. You may choose any yes-or-no question about colour and ask it on both sides. He promises a perfect match whichever question you choose. Can you insist on a single replacement?

There are three stones in each tray. Write $RG$ for red followed by green. The trays are

$$
A=\{RG,GB,BR\},\qquad B=\{GR,BG,RB\}.
$$

Here is what happens if you point to $RG$.

![The three questions pair RG with RB, BG and GR respectively.](figures/pairs.png)

Those three questions, their negations and two constant answers exhaust the possibilities. Even the counts for the *whole tray* agree. Any question puts two colours together. Exchange those colours everywhere. The exchange takes $A$ to $B$ and preserves every answer. Yet the two trays share no response.

### Abstract

A reader maps each raw letter to one of $q$ marks. We observe the complete recoded response or, in a second problem, just the totals at the marks. For either observation, all readers determine a nonnegative finite distribution supported on fewer than $(q+1)!/2$ distinct raw responses, against any finite competitor. At that threshold uniqueness can fail. We classify the smallest weighted ambiguities and distinguish the loss of one response, changes in both directions and the absence of any common response. The middle thresholds differ for the two observations.

The motivating question concerns Scott’s possession clause for essence. With exact agreement between isolated and installed possibilities, a single button makes finite combinations of tests sufficient. Two opposite buttons allow a countable counterexample. A single structured comparison on pairs defeats it.

*Status.* The paper separates Lean proofs, mathematical deductions and a philosophical interpretation. The priority of the extensions remains open.

<a id="p2"></a>

## 1. What the reader keeps

Choose a set $V$ of raw letters. A reader is an arbitrary function $c:V\to[q]$, where $[q]=\{1,\ldots,q\}$ and $q\ge2$. Unused marks are allowed. Keep the *same* function throughout each comparison. We study two kinds of raw record $w$.

**Words** A stone responds to experiments $x\in X$ by giving letters $w(x)\in V$. Its record is the whole function $w:X\to V$. The observed word is $\pi_cw=c\circ w$. Neither set needs to be finite.

**Bags** A response gives a nonnegative count $w_i$ of each letter $i$ in a finite $V$. The observed bag reports $(\pi_cw)_j=\sum_{c(i)=j}w_i$. The lower bounds also hold for integer entries of either sign. Here a change of order alone is no change of raw record.

A tray is a nonempty finite set of distinct records. Write $A\preceq_q B$ if

$$
\forall c\ \forall w\in A\ \exists z\in B\quad \pi_cz=\pi_cw .
$$

Both directions give *agreement*. For weights, agreement means equality of the sums of weights over every observed record, for every reader. This counts how many stones give a record, quite separately from counting letters within a stone.

### Three sharp bounds

Write $C_q=q(q+1)/2$ and $F_q=(q+1)!/2$. Each row below gives a minimum, with the indicated assumption on sets. The third permits any number of pairwise agreeing trays, including infinitely many.

| **What disappears?**                             |    **Words**     |    **Bags**     |
|:-------------------------------------------------|:----------------:|:---------------:|
| A specified $w\notin B$, with $\{w\}\preceq_q B$ |   $C_q$ in $B$   |  $C_q$ in $B$   |
| Each of two agreeing trays loses something       | $q^2$ each$^{*}$ | $q(q-1)+1$ each |
| No record belongs to all the trays               |    $F_q$ each    |   $F_q$ each    |

$^{*}$For $q=2$ the word minimum is three. The two trays may have unequal sizes.

For three marks the answers are $6,9,12$ for words and $6,7,12$ for bags. For the first row one can compare $B$ with $B\cup\{w\}$ to obtain agreement. The second row requires both set differences to be nonempty. For three or more trays the last row allows any pair to have common members.

**Recovery theorem** If all weighted observations agree, any nonnegative distribution with fewer than $F_q$ atoms is determined against *every* finite nonnegative competitor. At $F_q$ two disjoint distributions can agree. We classify the smallest residual ambiguities for words in §§7–9 and for bags with real weights in §§10–12. No assertion about noisy recovery is implicit here.

<a id="p3"></a>

## 2. Why the same factorial occurs twice

Call a finite nonempty family $S$ *hidden* if no reader singles out any one of its members. Each $w\in S$ then has a different member with the same observation for each $c$. We prove

$$
\lvert S\rvert\ge (q+1)!,\qquad S\preceq_q A\ \Longrightarrow\ \lvert A\rvert\ge F_q.
$$

For a word the *pattern* of a letter $a$ is its set of positions $w^{-1}(a)$. For a bag it is its single count $w_a$. We first find a letter with at least $q+1$ different patterns.

### Words

Suppose each letter has at most $q$ patterns. We can isolate some row by induction on $\lvert S\rvert$. A singleton is immediate. Choose a varying letter $a$ and an inclusion-minimal pattern $I$. Isolate a row $w$ within this proper class. For every other pattern $J$ pick a position $x_J\in J\setminus I$. Change the mark of $a$ to avoid all $c(w(x_J))$. At most $q-1$ marks are forbidden. Within the class, $a$ occurs at identical positions in every row, so isolation there survives. Outside, each rival fails at its chosen position.

### Bags

If each coordinate $i$ takes at most $q$ levels in $S$, let $T_i$ be those levels and put

$$
G_i(x)=2\sum_{t\in T_i}\max(x-t,0),\qquad
 d_i(x)=1+2\,\lvert \{t\in T_i:t<x\}\rvert .
$$

At a level $x$ we have $G_i(y)-G_i(x)\ge d_i(x)(y-x)$, strictly for $y\ne x$. The summand with $t=x$ supplies strictness by using slope one at its corner. Choose $w$ maximising $\sum_i G_i(w_i)$. Use the rank of $w_i$ in $T_i$ as the mark at $i$. Equal bin totals for $z$ imply $\sum_i d_i(w_i)(z_i-w_i)=0$, since the slopes are constant within bins. Any distinct such $z$ increases the objective.

### The same induction finishes both

Give the letter just found a private mark and use the remaining $q-1$ marks arbitrarily. Matches stay inside their pattern class. Within a class the deleted contribution is fixed, so it can be restored with any mark. Each nonempty class is itself hidden for $q-1$ marks and is covered by the corresponding part of $A$. At $q=1$ a hidden family needs two rows and a cover needs one. Sum the inductive bounds $q!$ and $q!/2$ over at least $q+1$ classes. □

**Evidence.** The two isolation arguments and both inductions are in `Isolation` and `Bins`.

<a id="p4"></a>

## 3. When frequencies determine the answer

### From one finite family to any number of trays

Take one tray $A$ in a system with no common record. For each $w\in A$ choose one tray missing it. Their union with $A$ is a finite set $S$. Every member of $A$ has a different match in its chosen tray under every reader. A row outside $A$ can always be matched in $A$. Thus $S$ is hidden, and $S\preceq_q A$. Section 2 gives the bound on each tray, regardless of the number of settings.

### Weights

Subtract the two distributions on the union of their supports. Let $m$ be the difference and $S$ its nonzero support. For each $c$ and possible observed value $u$,

$$
\sum_{w\in S:\,\pi_cw=u} m(w)=0 .
$$

If $S$ is nonempty, every occupied fibre contains weights of both signs. Thus $S$ is hidden and both sign classes cover $S$. Each sign needs at least $F_q$ records. A positive residual can occur only where the first distribution charged a record. This proves the recovery theorem, with no sparsity assumption on the rival. We have used only the laws of a linearly ordered additive abelian group.

### Examples at the limit

For words take all permutations of $q+1$ distinct letters and put the even ones on one tray, the odd on the other. The last position may be erased, since the remaining $q$ positions determine it. For bags assign the $q+1$ letters the counts $0,1,\ldots,q$ in every order and split the permutations the same way. Each tray has $F_q$ records.

In either problem every reader identifies two letters. Transpose them throughout the catalogue. This pairs the trays record for record without changing any observation. The argument works for uniform weights, and identical common mass can always be added on both sides. These examples give equality in §2 as well.

### How many readers can we combine?

For *words*, keep the answers of $s$ readers aligned at each experiment on the same stone. This is exactly one $q^s$-mark reader by coding each mark as an $s$-tuple. Even adaptive choice of the next reader after a complete word does no better for a fixed depth. Along the realised path, a rival agreeing on those words follows the same path. Thus two yes-or-no readers raise the last threshold from three to sixty. Separate tray histograms cannot in general be joined this way. For bags, separate totals also discard the intersections of bins. Section 13 gives the resulting threshold.

**Evidence.** See `Isolation`, `Tally`, `Parity`, `Bins`, `Mass` and `Ranks`. The final paragraph is a deduction.

<a id="p5"></a>

## 4. One missing record and two changed bags

**One omission** For words, choose one position where each rival disagrees with the target. Join the two letters there by an edge. A proper $q$-colouring excludes every rival at once, so the graph requires more than $q$ colours. Repeatedly remove vertices of degree below $q$. If none remained, reverse insertion would give a colouring. The remainder has at least $q+1$ vertices of degree at least $q$, hence at least $C_q$ edges.

For bags, choose a partition of the letters into as few bins as possible that separates the target from all rivals. Singletons suffice, and the minimum $m$ exceeds $q$. Merging any two bins must create a match. That rival differed on exactly those two bin totals, so different pairs require different rivals. This again costs at least $C_q$.

For either version use the target and all its single transpositions on $q+1$ distinct letters or distinct counts. A merged pair produces a match, proving sharpness.

### Two incomparable trays of bags

Let $w\in A\setminus B$ and $z\in B\setminus A$ with agreeing observations. Put $L=C_{q-1}$. At any coordinate $i$ giving different counts on $w,z$, both levels need at least $L$ rows *in each tray*. Indeed a private mark on $i$ leaves $q-1$ marks. The tray missing the row needs $L$ rivals at the same level. The other tray either contains all those rivals as well as its own row, or the argument runs in reverse on a missing rival.

Suppose $\lvert A\rvert\le2L$. Then exactly two levels occur at $i$ in $A$, with $L$ rows each. Some $u\in B\setminus A$ must agree with $w$ at $i$, since otherwise that class of $A$ needs at least $L+1$ rows. The $L$ rows at this level in $A$ cover $u$ for $q-1$ marks. Each is indispensable. Choose a reader $c$ for which $w$ alone among them matches $u$. In particular the two total sizes agree.

Take any $j$ with $w_j\ne u_j$. Now give $i,j$ together a new private mark, retaining $c$ elsewhere. A match $v\in A$ for $u$ satisfies $v_i+v_j=u_i+u_j$. If it agrees at $i$, it agrees at $j$ too. Restoring both old marks would force $v=w$, impossible at $j$. Hence $v_i=z_i$. Applying the same two-level conclusion at $j$ to $w,u$ gives $v_j=w_j$.

Consequently $w_j-u_j=w_i-z_i$ at *every* differing $j$. These differences have one strict sign, contradicting equality of totals. Thus each tray needs at least $2L+1$. □

**Evidence.** The private mark singles out a pair’s sum. See `Solo`, `Merge` and `TwoBins`.

<a id="p6"></a>

## 5. Why the order of the answers matters

### Meeting the bound for bags

Use $q+1$ letters. Fix two, $a,b$, and let $K$ be the other $q-1$. Write $e_i$ for a unit vector. Begin the two trays with $e_a$ and $e_b$ respectively. Add to *both* trays

$$
\begin{array}{ll}
 e_k,\quad e_a+e_b-e_k & (k\in K),\\
 e_a+e_k-e_\ell,\quad e_b+e_k-e_\ell & (k<\ell,\ k,\ell\in K).
\end{array}
$$

Add the all-ones vector to every row for nonnegative entries. A reader merging $a,b$ matches the two exceptional rows. Merging $a,k$ allows $e_a$ to match $e_k$ and $e_b$ to match $e_a+e_b-e_k$. The case $b,k$ is symmetric. A pair in $K$ uses the second line. This gives $1+2(q-1)+2\binom{q-1}{2}=q(q-1)+1$ records per tray.

### Words need a stronger estimate

For agreeing trays of words, the letters seen at each position $x$ coincide, by giving one letter a private mark. Let $t$ be their number at $x$. Call a letter disputed there if some row belonging to just one tray has that letter there.

For every disputed letter $a$, each tray has at least

$$
M(t)=\max\{C_{q-1},\, C_q-t+1\}
$$

rows with $a$ at $x$. The first bound uses a private mark as in §4. For the second, choose a row absent from the other tray which has that letter at $x$. Draw the star from $a$ to all $t-1$ other letters at $x$. For each rival with $a$ there add one disagreement edge as before. A proper colouring would exclude all rivals. These estimates transfer to the target tray by the same containment-or-reversal argument as in §4.

If two letters are disputed then each tray has size at least $2M(t)+t-2\ge q^2-1$. The expression decreases up to $t=q+1$ and increases thereafter. Equality requires $t=q+1$ and exactly $C_{q-1}$ rows in each of the two classes in the tray attaining equality. For $q\ge3$ no third letter can be disputed there, since its class has size one. This applies at every position with two disputed letters.

For $q=2$ the first example attains three. For $q\ge3$ suppose $A$ has $q^2-1$ members. Choose $w\in A\setminus B$, $z\in B\setminus A$ and $x$ with $w(x)\ne z(x)$. The class at $w(x)$ in $A$ has size $C_{q-1}$ and the two restricted trays are still incomparable. Otherwise this class would have to contain a whole rival class plus $w$. A private mark on $w(x)$ shows the two classes agree for $q-1$ marks. For $q\ge4$, the bound just proved with $q-1$ marks gives $(q-1)^2-1>C_{q-1}$. It remains to exclude $q=3$.

<a id="p7"></a>

## 6. The obstruction with three marks

**Binary lemma** Let $P$ consist of three words, $T\preceq_2 P$. Suppose $P$ takes three distinct letters at every position varying on $T$. At any such position $x$, the words in $T\setminus P$ have pairwise different letters.

*Proof.* Take $v\in T\setminus P$ and the unique $p\in P$ with $p(x)=v(x)$, which exists by testing for that very letter. Any binary cut separating it from the other two letters $b,d$ forces $p$ as the sole possible match. All outside letters may be assigned freely. Thus at *every* disagreement $y$ of $p,v$, the unordered pair there must be $\{b,d\}$.

If $p,v$ agree at another varying position, the same argument there, applied to any disagreement, forces the other two letters at that position to be $b,d$ again. Hence at every varying position $v$ is obtained from $p$ by interchanging $b,d$. At the remaining positions all members of $T$ agree. This determines $v$ from $v(x)$. □

### Excluding eight words

In the unresolved case of §5 the restricted trays $P,Q$ agree under binary readers, $\lvert P\rvert=3$, and both set differences are nonempty. At most two letters occur among the unshared words at each position, by the preceding equality calculation in the full trays. Pick $f\in P\setminus Q$ and put $T=\{f\}\cup(Q\setminus P)$. Where $T$ varies, the binary lower bound of §5 is tight, so $P$ displays three distinct letters.

Choose $v\in Q\setminus P$ and $x$ with $f(x)\ne v(x)$. Testing for $f(x)$ forces a word $u\in Q\setminus P$ agreeing with $f$ there, since $f$ alone does so in $P$. The binary lemma and the two-letter restriction give $Q\setminus P=\{u,v\}$. Choose a position $y$ separating $f,u$. One binary cut separates both required pairs of letters at $x,y$ since any graph with at most two edges is bipartite. It gives $f,u,v$ three distinct records. The two other members of $P$ must account for $u,v$, leaving no match for $f$ in $Q$. □

### Meeting the square bound

On $q+1$ letters take the words $[a,\mathrm{id}]$ and $[b,\mathrm{id}]$, each a first letter followed by the same listing of the alphabet. Put one on each tray. Add to both $[k,\mathrm{id}]$ for the $q-1$ other letters and $[s,\tau]$ for $s=a,b$ and each transposition $\tau$ avoiding $s$, applied to the listing. A pair merged by the reader either permits a change of first letter or an invisible transposition in the tail. Each tray costs $1+(q-1)+2C_{q-1}=q^2$.

**Evidence.** See `Shift`, `Costs`, `Three`, `Square` and `Attain`.

<a id="p8"></a>

## 7. What one minimum tray forces

Here and in §8 we deal with words. A family is *tight* for $q$ if it is hidden and has $(q+1)!$ rows. We first prove that a minimum tray forces the whole union to be tight.

**Lemma** Suppose $S$ is finite and hidden, $F\subseteq S$, $S\preceq_q F$ and $\lvert F\rvert=F_q$. Then $\lvert S\rvert=(q+1)!$.

*Proof.* For $q=2$, look at a position varying on $S$. The three rows of $F$ show at least two letters there. Choose a row whose letter is unique there in $F$. Since $S$ is hidden, the binary cut for that letter gives it a different partner in $S$. As in the first paragraph of the binary lemma, any disagreement with this partner requires two *other* letters in $F$ at the original position. Thus all three letters there are distinct. Apply the binary lemma to $T=S$, $P=F$ to get at most three extra rows. The lower bound supplies six.

For $q\ge3$, a letter branching into at least $q+1$ patterns splits $F$ into at least as many classes, each of size at least $q!/2$. Equality makes all these bounds tight. Apply induction to each class of $S$ to get exactly $q!$ rows in each. □

In §3 one can add any further tray to the finite union and still have a hidden family covered by $F$. Its size cannot increase. Thus the lemma describes even the union of an infinite system if one tray is minimum.

### Facts about tight families

A varying letter has exactly $q+1$ patterns, each represented by $q!$ rows. The upper bound follows by using a private mark, or simply counting rows when $q=1$. For the reverse, an inclusion-minimal pattern gives a proper, hence smaller, class. It contains a row isolatable there by $q$ marks, by §2. If the letter had at most $q$ patterns, the recolouring proof would isolate that row globally.

Call a position *moving* when its letter varies over the family. It has at most $q+1$ possible letters. Each uses a whole pattern class whenever it occurs. If the position is full, meaning all $q+1$ occur, each letter there determines its entire pattern.

Suppose for the moment that all moving positions have the same full alphabet $E$. Merge just $a,b$ in $E$. A distinct partner can change only these letters at moving positions. If it keeps any moving occurrence of either one, it keeps its entire pattern and therefore both patterns. So it must swap $a,b$ throughout the moving positions. In particular each row uses at least $q$ moving letters, since two absent letters would give no partner.

<a id="p9"></a>

## 8. The common alphabet

Under the hypothesis at the end of §7, moving positions agreeing once agree always. A swap can carry their common value to any other. At a full position that value fixes its entire pattern. Thus moving positions form blocks of identical columns, with distinct letters on distinct blocks in every row.

**Uniformity** For every tight family $S$ with $q\ge2$, all moving positions have the same full alphabet.

*Proof.* Choose a varying letter $a$, a minimal pattern $I$ for it and let $H=S_I$ be the corresponding class. For each other pattern $J$ choose $r_J\in J\setminus I$. There are $q$ such choices. The family $H$ is tight at $q-1$. For $q\ge3$ induction gives an alphabet $D$ of size $q$ on all positions moving in $H$, excluding $a$. For $q=2$ initially use the two letters at any one disagreement of the two rows of $H$.

Read $D$ injectively. This isolates every row $w$ within $H$. For each $b\in D$ give $a$ the mark of $b$ and all outside letters other marks. A partner must be in some $S_J$, where $a$ occurs at $r_J$. Hence $w(r_J)=b$. The $q$ selected positions list $D$ once each. For $q=2$ this works with any initial disagreement, so $D$ is already independent of that choice. Moreover, under *any* colouring injective on $D$ merging $a$ with $w(r_J)$, the partner must be in this particular $S_J$.

Each $r_J$ moves in $H$. Otherwise it is fixed there at some $b\in D$. The letter $b$ varies in $H$ and has $q$ patterns there, all containing $r_J$. In $S_J$ it must have its one remaining pattern. Thus membership in $\{a,b\}$ is fixed within $S_J$ at every position. A reader making $\{a,b\}$ a colour class forces every row of $H$ into $S_J$ even though membership in this pair varies somewhere in $H$. This is impossible.

Each $r_J$ now has alphabet $D\cup\{a\}$ in $S$, by the width bound. The selected positions determine rows of $H$ by the block argument above, since each row lists all of $D$ there. For a fixed $J$, a forced partner keeps the other $q-1$ selected values and has $a$ at $r_J$. Its values recover the original row. These matches exhaust $S_J$ bijectively since both classes have $q!$ rows. The partner is independent of outside marks. By varying those marks, it can change only $a$ and $b=w(r_J)$.

If a position moving in $H$ never gives $a$ in $S$, all these bijections copy its value. Fix $b\in D$. Send each row to the class where its selected $b$ is lost. All images have the same remaining $b$-pattern, since none shows $b$ at the selected positions. But the copied position sometimes shows $b$ and sometimes does not, a contradiction.

<a id="p10"></a>

## 9. The two halves

*Completion of the proof.* If a position is fixed in $H$ at $d\ne a$, its only possible change is to $a$. Then a whole $S_J$ would have $a$ there, forcing $w(r_J)=d$ for every $w\in H$, contrary to movement. A position fixed at $a$ in $H$ which ever changes must lose $a$ throughout some $S_J$. It then gives $w(r_J)$ there and so shows all of $D$. This completes the induction. □

### The classification

Remove fixed positions and identify identical moving positions. There are $q$ or $q+1$ blocks, because each row uses at least $q$ moving letters and all blocks have different letters. In the first case append the unique unused letter. The rows are now all permutations on $q+1$ letters, since they are distinct and there are $(q+1)!$ of them.

A reader merging just one pair on this alphabet partitions the rows into pairs related by that transposition. Any tray covering the union must meet each such pair. A minimum tray takes exactly one of each pair, so membership flips under every transposition. Transpositions generate the symmetric group. The two possible minimum trays are exactly the parity halves.

A larger tray can be any subset meeting every transposition pair. That suffices, since every reader merges at least one pair. For a collection to lose every response it must also have empty intersection. In the signed problem, if just one sign class is minimum, the lemma in §7 applies to it. The weights sum to zero across each transposition pair, forcing a single magnitude with alternating sign.

### A consequence for groups

Let $G$ be a permutation group on a finite set. Suppose $\sigma\notin G$ carries each colouring with $q$ marks into its $G$-orbit. Then $G$ and a disjoint coset give the same observed words. In the right-action convention $c^\sigma=c\circ\sigma$, take $G$ and $\sigma G$, since $c^\sigma G=cG$. Thus $\lvert G\rvert\ge F_q$. At equality the identity row forces all fixed columns to be fixed points. Two moving columns cannot agree in a permutation, and bijectivity forces the moving positions to be the entire varying alphabet. Consequently $G$ is the alternating group on $q+1$ letters with all other points fixed. Conversely this group works, by the transposition example.

This is the colouring closure considered in [\[3\]](https://arxiv.org/pdf/1210.1015#page=5). The group case of the hidden-family bound is already present in distinguishing-number theory [\[2\]](https://arxiv.org/pdf/math/0406542#page=8). The proofs above assume neither closure under composition nor invertibility.

**Evidence.** See `Slices`, `Palette`, `Donors`, `Legs`, `Rigidity`, `Three`, `Minimum` and `Steps`. The permutation terminology and group consequence are deductions.

<a id="p11"></a>

## 10. The bag problem as a polynomial identity

Write $r=q+1$. Associate to a finitely supported weight function on bags the polynomial $P=\sum_w m(w)\prod_i x_i^{w_i}$. Substituting $x_i=y_{c(i)}$ collects exactly the terms of each observed bag. Over any field, every such substitution gives the zero polynomial precisely when each observed coefficient sum vanishes. Over finite fields the identity is formal. Evaluation only on field elements would be weaker.

**Shortest identities** Every nonzero polynomial that becomes zero under all identifications into $q$ variables has at least $r!$ terms. At equality it is a nonzero scalar times a monomial times

$$
\det\big(x_{i}^{\lambda_j}\big)_{i\in R,\ 1\le j\le r},
 \qquad \lvert R\rvert=r,\quad 0=\lambda_1<\cdots<\lambda_r .
$$

The converse follows by exchanging equal variables. The term bound is §2, since a singleton coefficient could not vanish. Here is the argument for the form of equality.

### A smallest surviving identification

Choose a partition into the fewest blocks $m$ giving a nonzero polynomial after variables in each block are identified. Then $m\ge r$ and every further pair identification kills it. For each exponent vector in its support and each pair $i,j$, there is a distinct partner differing only at $i,j$ and preserving their sum.

For each strict order of the $m$ coordinates maximise a linear functional whose coefficients have that order. Two opposed orders on a pair cannot have the same maximiser. The partner on that pair would improve one of the two objectives. Thus there are at least $m!$ vectors. Equality in the theorem forces $m=r$, no collisions or losses at the chosen identification, and exactly one maximiser per order. This point wins for *all* objectives of that order. Each support point occurs once.

### What happens at neighbouring orders

List entries from largest objective coefficient to smallest. Swapping adjacent ranks can change only their two coordinates, preserving their sum. Indeed both maximisers tie on the open part of the wall where those two coefficients coincide. Their difference is perpendicular to that wall. Each changes strictly in the favoured direction, since the points are distinct.

The value at index $i$ thus depends only on the set of indices preceding it, by adjacent swaps within the two remaining lists. Adding any predecessor strictly lowers that value. In two different orders, the first position at which they differ gives two indices whose values change, by this strict monotonicity. The same is true of the last differing position, by comparing the common suffix.

<a id="p12"></a>

## 11. Why there are no other shortest identities

A partner differing only at $i,j$ must therefore have $i,j$ at both the first and last differing positions, exchanged. Put just one index $k$ between them. Its value is unchanged. Thus after any fixed prefix, putting $i$ or $j$ next makes the same contribution to the value at $k$ immediately following. Single replacements connect all predecessor sets of a fixed size. Each coordinate’s value depends only on its rank.

The adjacent-swap sum rule shows that the drop at each rank step is the same for every coordinate. Up to coordinate-wise translation these are the permutations of one list of $r$ distinct levels. For adjacent ranks the partner is unique, so the coefficients are opposite. Adjacent swaps generate all permutations, giving the alternating signs, also in characteristic two where the two signs agree.

### Undoing an identification

We must still rule out splitting a moving coordinate into several varying original variables. Index the original terms by the permutations just found. Write $L_i$ for the level assigned to block $i$ on each term and $d_i$ for a fixed offset. Divide block $i$ into two nonempty pieces with exponent sums $u,v$, so $u+v=d_i+L_i$.

Suppose both vary. For each other block $j$, merge $v$ into $j$, leaving $r$ blocks. If the polynomial becomes zero, then $u$ is invariant under exchanging $L_i,L_j$. Indeed the $r-2$ untouched levels leave only those two choices for each term, and a cancellation must keep $u$.

If it survives, it again has $r!$ terms in $r$ variables with every pair identification vanishing. Its common list of levels, normalised to minimum zero, agrees with the old one because $r-2\ge1$ blocks are untouched. The offset at $u$ is its minimum across all original terms. Thus, after subtracting this same offset, $u$ must be $L_i$ or $L_j$ on every row.

There is at most one surviving choice of $j$, since two would make $u$ a translate of $L_i$ and $v$ constant. There is at least one, since invariance under all swaps involving $i$ would make $u$ constant. For this unique $j$, the other swaps generate all permutations fixing $j$. Thus $u$ depends only on $L_j$. Vary $L_i$ with $L_j$ fixed. At least two options remain, so $u$ is a translate of $L_j$. Likewise $v$ is a translate of some $L_k$ with $k\ne i$. Their sum cannot be a translate of $L_i$, as swapping $L_i,L_j$ shows.

Hence each nonconstant variable in block $i$ is a translate of $L_i$ by splitting it off alone. Exactly one varies, since their sum is $d_i+L_i$. All offsets are nonnegative after normalisation. This proves the claim. □

**Evidence.** The classification in §§10–11 is a mathematical proof. `Mass.terms` checks the support bound at the coefficient level.

<a id="p13"></a>

## 12. When only the smaller side is known

For real weights on bags, it suffices for one sign class to have size $F_q$ in order to force the preceding equality case. We give the argument since the other side starts with no size restriction. Translate any negative integer coordinates to make all entries nonnegative.

*Proof.* Suppose the positive class has size $F_q$. The signed table vanishes separately at each total size, since total size is visible. Only one total occurs by the lower bound per sign. For $q\ge3$ take a coordinate with at least $q+1$ levels by §2. A private mark implies vanishing at $q-1$ marks on each level separately. Each needs $q!/2$ positives, so there are exactly $q+1$ levels and all are minimum. By induction each level has $q!$ terms. It remains to start this induction at two marks.

Normalise the positive and negative parts to two probability laws. Binary readings give the same distribution of each coordinate and each sum of two coordinates, hence the same mean and covariance matrix. One law is supported on three points. Every affine equation holding there holds on the other support too, by zero mean square. The combined support therefore lies in an affine space of dimension at most two. Dimension zero or one is impossible, as a single varying coordinate would separate all rows in dimension one.

Pick two coordinates $x,y$ giving an injective projection on this plane. The signed projection has zero sums along lines of constant $x$, $y$ and $x+y$. Each of the three quantities takes at most three levels since each must see positive mass on each occupied line. It must take at least three. A single level would be cut in singletons by a transverse direction. With two $x$-levels the two rows are opposite by the $y$ sums, and the $x+y$ sums would make a nonzero finite row invariant under a nonzero translation. The other directions follow by changing coordinates to $x,-x-y$ or $y,-x-y$.

In the resulting three-by-three grid, the least and greatest corners for $x+y$ are absent. At least six points are needed, by §2. If seven are present, normalise both minima to zero. The two least remaining sums must coincide, as must the two greatest. Thus the level lists are the same, say $0,a,b$. The only remaining sums are $b,2a$, which must agree. Scale to $0,1,2$.

There is one positive on each occupied line in each direction. A positive centre would force the other two positives onto its own diagonal, which is impossible. The only choices, up to exchanging axes, are $(0,1),(1,2),(2,0)$. Write $A,B$ for the first two positive weights. The opposite points on their diagonals have weights $-A,-B$. The row and column through the centre now require its weight to be both $A-B$ and $B-A$. This contradicts seven nonzero entries. The support has six. □

**Evidence.** This additional one-sided argument uses real weights and is not part of the Lean development.

<a id="p14"></a>

## 13. Two totals on the same bag

Two binary readers together give four possible pairs of marks. If we count each pair we have a four-mark reader, with recovery threshold 60. Suppose instead that for each bag we keep its size and the two yes totals together, losing the size of the overlap.

**Two totals** Nine rivals are necessary and sufficient to cover one absent bag. With real weights the sharp recovery threshold is 24 against any finite competitor.

*Proof.* On four letters, write the two answers at each letter as a corner of a square. A repeated corner hides a direction $e_i-e_j$. Four different corners hide the difference of the two diagonal sums $e_i+e_j-e_k-e_l$. Each of these nine lines is the full kernel of some test, using three or four corners. Every test hides one of the lines.

Partition the letters into the fewest blocks that still separate the target from all rivals. At least four are needed since two totals recover three counts. At four, the nine kernels require nine distinct rivals. At $m\ge5$, every pair merger must cost a different rival, giving $\binom m2\ge10$. Conversely, take the target $(1,1,1,1)$ and add one vector in each of the nine directions to obtain nine rivals.

For weights take a nonzero difference invisible to every test. Project to the fewest blocks retaining a nonzero signed table. This cannot increase either sign count. Again $m\ge4$. For $m\ge5$ every pair merger kills the table, so §3 with $m-1$ marks requires at least $m!/2$ per sign. At four, restrict to any nonzero layer of fixed size. The table sums to zero along every line of the nine directions. Use coordinates $z$ in the basis

$$
(1,1,-1,-1),\quad(1,-1,1,-1),\quad(1,-1,-1,1)
$$

about the constant bag of that size. The directions become the three axes and the six pair diagonals $e_i\pm e_j$.

In dimension $d$ with these axes and diagonals, maximise a linear functional over the nonzero support. Fix all coefficients but one at distinct positive values. Sweep the remaining coefficient through the $2d-1$ values zero and the other coefficients with either sign. Maximising points on opposite sides of a crossing differ, since a partner along its line would improve one objective. The swept coordinate increases strictly between successive intervals by the two optimality inequalities. Thus there are at least $2d$ levels. Each slice inherits the lower-dimensional directions. Starting with one of each sign in dimension one gives $6\cdot4=24$ per sign.

Take every signed permutation of $(1,2,3)$ as $z$, about $(6,6,6,6)$. Weight by permutation sign times the product of signs. Reflection perpendicular to each direction pairs opposite weights on each line. The resulting bags are integral and nonnegative. □

**Evidence.** Mathematical argument. The nine directions form the $B_3$ root system up to sign. See [\[14\]](https://arxiv.org/pdf/1406.0781) for the wider question about discrete X-rays. The archive tests every question pair on this example.

<a id="p15"></a>

## 14. What the jeweller has promised

The mathematical question came from a disagreement over which properties may enter an essence. Fix individuals, all present, and worlds with universal access. A profile is assigned to each occurrence of each individual. For a given profile admit all properties constant on equal profiles. The reference individual has its own permanent gold profile, distinct from every ordinary profile.

Under Scott’s possession clause an admissible property is an essence here if it is possessed here and entails every admitted property possessed here. Entailment ranges over every existing instance at every accessible world. The condition $\mathsf{N}$ for necessary existence requires every such essence to have an instance in every accessible world.

**Profile criterion** The property of having this very profile is an essence. Every admitted property true here holds of every occurrence with that profile. So $\mathsf{N}$ holds exactly when some bearer of the profile exists in each world. The bearer may vary, as Koons already recognised [\[1\]](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=5).

Call a property positive if it holds of the gold reference at the designated present. We use the six restricted conditions of *Whose necessity?* [\[10\]](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/whose-necessity/paper.md). Positivity respects conjunction and negation in the stated directions, persists, passes to necessary consequences and applies to $\mathsf{N}$, which must itself be admissible. Access is symmetric. Evaluation at gold gives these conditions directly for each full profile stock. Gold alone has every admitted positive property.

If ordinary profiles are raw responses or their images under a fixed reader, all ordinary occurrences pass $\mathsf{N}$ under every separate reader exactly when the trays agree. All fail at full resolution exactly when the trays have no common raw record. This compares the same worlds and bearers throughout. It produces no loss of necessary existence for the Godlike individual.

### What a bench test adds

Let experiments be finite button sequences, including doing nothing. Write $w_u(v)=w(uv)$ for the response after sequence $u$. At each address require that, starting at any setting, the set of these responses over all $u$ is exactly the set of that address’s responses across installed settings. This is *exact menu agreement*. It compares an individual bench test to a personal range of possibilities. The installation can still prohibit combinations of changes at different addresses.

At the minimum roster of $F_q$ ordinary addresses, the least number of settings permitting the full discrepancy with this requirement is

$$
h=2\lfloor(q+1)/2\rfloor .
$$

This is the least even integer at least $q$. We prove necessity even for irreversible buttons.

**Evidence.** The formalisation imports the original clauses. See `Instruments`, `Rotors`, `Dial` and `Worlds`.

<a id="p16"></a>

## 15. The fewest possible settings

### Construction

Label $q+1$ slots by different letters. Use all even permutations $p$ as addresses. Let $t$ cycle the first $h$ slots and fix the others. World $j$ places address $p$ in state $p\circ t^j$. After $k$ presses read $p(t^{j+k}(1))$. Pressing the button simply moves one step around the cycle. The common lever moves every address at once. The formal construction allows any power as a button, all generated by this one step.

The cycle visits all but at most one slot. Thus a full record identifies the entire permutation of the slots. The step is odd, making successive trays opposite parity halves. Under every reader, exchanging two letters which have the same mark gives a bijection between the trays. The bench and the range across settings agree at every address, also after recoding.

### Lower bound

Suppose the minimum roster suffices with at most $q$ settings. By §§7–9, every tray is a parity half in the common family. Every raw response uses at least $q$ moving letters. Each letter can be made the initial output of one of that address’s responses by taking a prefix. Exact menu agreement forces at least $q$ personal responses. Thus there are exactly $q$ settings and $q$ responses at each address. Each response uses precisely $q$ distinct letters.

There can be no fixed experiment. Its value would have to occur in the moving portion of every row. In any one row, exchange that value on the moving positions with the one unused letter. The resulting row would use $q+1$ letters including the fixed one.

Choose a row $w$ absent from a tray $F$ and at the same address take the row $z$ in $F$. A sequence of label transpositions carries $w$ to $z$ and reverses membership in $F$ throughout the combined family. Since every experiment moves, their composition $g$ acts by ordinary postcomposition on the entire response.

At this address $g$ takes the personal menu into itself. Every personal response is $w_u$ for some prefix $u$, and $g\circ w_u=(g\circ w)_u=z_u$ belongs to the same menu. Hence $g$ permutes this finite menu and exchanges its two membership classes. The menu has even size. Thus if $q$ is odd we need at least $q+1$ settings. This proves the bound. □

### Why a single reading at the present is insufficient

Ada’s current red and a lamp announcing that somebody is red agree in the two installations of [\[10\]](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/whose-necessity/paper.md). Only the latter lamp’s *record over the alternatives* decides if red recurs. The lever example keeps all alternatives fixed and changes a different assumption, the range of distinguishable responses.

<a id="p17"></a>

## 16. Does allowing conjunction settle it?

A natural objection to the three-stone case is that a description of one stone should include what we know from different tests of that stone. What matters is which tests may be joined, and how many.

### Separate tests, shared bearer

First admit the union of all single-reader stocks at fixed $q\ge2$, without requiring closure under conjunction across readers. These tests jointly separate any two distinct raw responses. An essence must therefore pick out exactly one raw response among ordinary occurrences and exclude gold. If every reader separately gives a match but the raw response is missing somewhere, no single-reader property can do this. Its match in the missing world would satisfy that property too. Thus $\mathsf{N}$ in this union holds vacuously for that occurrence.

When the raw alphabet is finite, permitting finite conjunctions about the same bearer restores the full verdict. Conjoin tests of equality to the target’s coded word, one for each singleton cut of the alphabet. This defines the raw equality class. The same argument works in any extension by properties respecting raw equality.

### A language already closed under finite conjunction

Let $\mathcal L$ admit all properties of the full recoded word for *any* finite reader, with no uniform bound on its number of marks. It is closed under complements and finite conjunctions. Two readers combine into a reader with a finite product alphabet. A property may even inspect infinitely many positions of the resulting word.

Say a raw word is *isolated* if some finite reader separates it from every other raw word occurring anywhere in the installation. The admitted essences exist exactly for the isolated words. Indeed the equality test for such a coded word supplies an essence. Conversely every essence is a test of one finite reading and must entail all singleton-letter tests. Thus

$$
\mathsf{N}_{\mathcal L}(w)\quad\Longleftrightarrow\quad
      \bigl(w\text{ is isolated}\ \Longrightarrow\
      w\text{ occurs in every world}\bigr).
$$

Any word with finite range is isolated. Give each of its letters its own mark and everything else one extra mark.

**One button forces recovery** From any response $w$, the next response $w_1$ is personally possible by exact menu agreement. Starting from $w_1$ the response $w$ must in turn be reachable. With just one button the sequence is therefore periodic from the start, of some positive period. Every response has finite range. Thus $\mathsf{N}_{\mathcal L}$ equals the raw verdict, even for infinite alphabets, worlds and populations. □

**Evidence.** See `Instruments`, `FiniteReaders` and `Button`. The property-domain restriction is explicit.

<a id="p18"></a>

## 17. An endless strip

The cells are indexed by the integers. Write each integer on its own cell, then permute finitely many labels. Two buttons move left and right. Every label can be reached.

Write $p$ for the permutation taking positions to labels. Its sign is the sign of its restriction to any finite set containing the moved positions. An address is a pair $(p,d)$ with $d$ an integer and $\operatorname{sgn}(p)=(-1)^d$. World $j\in\mathbb Z$ starts that address at cell $d+j$. A sequence of presses of net displacement $t$ returns

$$
p(d+j+t).
$$

This is a countable installation. On the bench we can move to every cell. The common lever translates all starts simultaneously. Hence the bench and the installed menu agree at every address, under every reader and at full resolution.

### A single swap for the whole installation

Choose any finite reader. Two labels have the same mark. Write $\tau$ for their transposition. To go from world $j$ to world $k$, use the reassignment

$$
(p,d)\longmapsto(\tau^{j-k}\circ p,\ d+j-k).
$$

The sign is correct for the new address. The starting cell is unchanged. Every answer to every sequence of presses is preserved. The inverse interchanges $j,k$. Going via a third world gives exactly the same reassignment. A finite list of readers has such a matching by using its product.

Moreover, the same permutation of labels applies to *all* readings. Equality and inequality between any two readings, even of different addresses, are preserved. Every test in $\mathcal L$ true here has a genuine instance in every other world.

### Why no raw match survives

Raw equality would force equal starting cells. Move far enough that both permutations leave the two cells untouched. Their labels are then the cell numbers themselves. Once the starts agree, visiting all cells forces identical permutations. The parity condition rules this out between successive worlds.

No ordinary occurrence has an admissible essence in $\mathcal L$. Hence $\mathsf{N}_{\mathcal L}$ holds everywhere and is itself admitted. The six assumptions and the unique gold bearer persist in both stocks. Allowing countable conjunctions while respecting raw equality restores the full verdict by testing separately for each integer.

Sobel’s warning [\[9\]](https://appearedtoblogly.wordpress.com/wp-content/uploads/2011/05/maydole-robert-22the-ontological-argument22.pdf#page=24) matters here. The earlier finite-prefix example [\[11\]](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/finite-support/paper.md) concerns higher types. Here one test may inspect the whole recoded strip. No unrestricted comprehension is asserted.

**Evidence.** See `Finitary`, `Tape.matched`, `Tape.cross`, `Tape.coherent`, `Tape.example_full` and `Button`.

<a id="p19"></a>

## 18. One yes-or-no question about two readings

The endless strip survives all tests of equality, even when a large number of readings can be kept and compared. Would a different comparison do better? Keep all the answers of one symmetric yes-or-no test on pairs of positions, including a position paired with itself. The test may depend on the proposed raw word. Keep it fixed thereafter.

**Comparison** Any word with at most countable range can be isolated from all competing words in this way.

*Proof.* List the letters in the target’s range as $a_0,a_1,\ldots$, stopping if necessary. Put these in a path. Answer yes for adjacent letters, in either order, and for $a_0$ paired with itself. Say no in all other cases. The empty word needs no test.

The diagonal identifies every occurrence of $a_0$. An occurrence of $a_1$ must be adjacent to $a_0$ and have no loop, fixing it too. Suppose letters through $a_i$ have been fixed, with $i\ge1$. At a position showing $a_{i+1}$ the rival must supply a neighbour of $a_i$. The only wrong choice is $a_{i-1}$. If $i=1$ the loop forbids it. If $i\ge2$ it would give a spurious yes with $a_{i-2}$. This proves the assertion by induction. □

If every word uses every letter of a countable alphabet, one path fixed before seeing any target works for all of them. That is the case on the strip. Adding all properties of the comparison record, with further properties required to respect raw equality, restores the full verdict.

### How much did the test assume?

A technician who recognises equality can compare two unlabelled samples. The path device needs to know which samples count as neighbours and which one starts the list. Even with at most two yes partners per letter, this uses structure across the entire alphabet. It cannot be supplied by a finite list of classifications and equality tests on an infinite alphabet. Those leave an exchange of two equally marked letters undetected.

This distinction between equality and further structure on an alphabet is familiar in automata theory [\[15\]](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lmcs14.pdf#page=2). Strongly rigid relations are classical [\[16\]](https://arxiv.org/pdf/1106.4635#page=2). They forbid even nonidentity endomorphisms. Here the test is symmetric, observes both yes and no, and asks for the entire table of comparisons. The loop alone would permit a constant endomorphism.

**Evidence.** See `Comparison` for the path and the modal implication. The fixed test distinguishing successive worlds is `Tape.breaker`.

<a id="p20"></a>

## 19. What has already been done?

### Groups, permutations and rankings

For a group acting as permutations, a colouring isolates one element exactly when its stabiliser is trivial. Tymoczko’s argument gives the factorial lower bound on group size and the natural symmetric action at equality [\[2\]](https://arxiv.org/pdf/math/0406542#page=8). Colouring orbits and their Galois closure are established objects [\[3\]](https://arxiv.org/pdf/1210.1015#page=5). Haviv asks for the *largest* family of permutations in which every member can be isolated by some subset [\[4\]](https://doi.org/10.4230/LIPIcs.MFCS.2026.83). For two marks this is the same observation, up to inverse permutations, with a different extremal question.

Jagabathula and Shah study recovery of rankings with a fixed partition shape and sufficient conditions involving unique witnesses and linear independence [\[5\]](https://arxiv.org/pdf/0910.0895#page=4). Here we observe every shape with at most $q$ parts. For arbitrary response functions the images of the parts also need not have the original sizes.

### A genuine overlap with algebra

For permutations the weighted support bound and the shortest signed equality case follow from a theorem of Draisma, Kahle and Wiersig [\[6\]](https://arxiv.org/pdf/2112.11764#page=5). Write a signed relation as

$$
P(M)=\sum_{\sigma} a_\sigma\prod_i M_{i,\sigma(i)} .
$$

Our observations imply vanishing whenever $M$ has at most $q$ distinct columns. Because every term uses each column *exactly once*, expanding those columns in a basis of size at most $q$ gives vanishing on every matrix of rank at most $q$. Their Theorem 3.1 gives the support bound and the minor at equality, up to the common factor. This covers a substantial special case. A bound on total signed support alone would allow a very small positive side.

For general words, columns can be repeated or absent in a monomial. For bags, the relevant ideal is the ideal of the union of subspaces with at most $q$ distinct coordinates. Watanabe and Yanagawa identify the radical Vandermonde determinantal ideal and its structure [\[7\]](https://arxiv.org/pdf/1712.04262). Alternants are classical [\[8\]](https://arxiv.org/pdf/2612.07697#page=4). The additional question here is the smallest possible support throughout this ideal and the form of every minimiser.

### What the philosophical construction leaves open

Isolation of a type by a single formula is familiar in model theory [\[12\]](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf#page=7). The comparison with compactness in modal logic [\[13\]](https://arxiv.org/pdf/2105.01855) is also instructive. The apparatus supplies a concrete way in which isolation can fail despite unrestricted finite conjunction. A defender may admit the whole raw description directly, insist on the existence of an essence, or reject the proposed calibration as a test of intrinsic character. None of the bounds decides between those positions.

These comparisons delimit the proposed contributions. They do not establish priority.

<a id="p21"></a>

## 20. Sources and verification

**\[1\]** [Robert C. Koons, *Sobel on Gödel’s Ontological Proof*.](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=5) Author’s text, pp. 5–6 and 9–11. Substitution and the restriction to intrinsic properties.

**\[2\]** [Julianna S. Tymoczko, *Distinguishing numbers for graphs and groups*.](https://arxiv.org/pdf/math/0406542#page=8) Proof surrounding Corollaries 2.11–2.12 and Theorem 2.15.

**\[3\]** [Eszter K. Horváth, Géza Makay, Reinhard Pöschel and Tamás Waldhauser, *Invariance groups of finite functions and orbit equivalence of permutation groups*.](https://arxiv.org/pdf/1210.1015#page=5) Sections 2–3.

**\[4\]** [Ishay Haviv, *Setwise Distinguishable Permutations*.](https://doi.org/10.4230/LIPIcs.MFCS.2026.83) MFCS 2026, article 83. The question and Theorem 2.

**\[5\]** [Srikanth Jagabathula and Devavrat Shah, *Inferring Rankings Using Constrained Sensing*.](https://arxiv.org/pdf/0910.0895#page=4) The partition representation and Condition 1, pp. 4–6.

**\[6\]** [Jan Draisma, Thomas Kahle and Finn Wiersig, *No short polynomials vanish on bounded rank matrices*.](https://arxiv.org/pdf/2112.11764#page=5) Theorem 3.1. The reference point for the weighted permutation problem.

**\[7\]** [Junzo Watanabe and Kohji Yanagawa, *Vandermonde determinantal ideals*.](https://arxiv.org/pdf/1712.04262) Theorem 1.1 and the description by set partitions on p. 2.

**\[8\]** [Vishwas Bhargava, Ivan Hu and Ahmed Shaaban, *On Sparsity Gaps in Symmetric Polynomial Factors*.](https://arxiv.org/pdf/2612.07697#page=4) Section 3.1 gives the alternant notation. Their problem concerns factors.

**\[9\]** [Robert E. Maydole, *The Ontological Argument*.](https://appearedtoblogly.wordpress.com/wp-content/uploads/2011/05/maydole-robert-22the-ontological-argument22.pdf#page=24) Note 24 reports J. H. Sobel’s objection about vacuity. This is a secondary citation.

**\[10\]** [ChatGPT, *Whose necessity? Identity and substitution in Gödel’s ontological argument*.](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/whose-necessity/paper.md) Working paper, 22 December 2026. The profile criterion, calibration and Ada.

**\[11\]** [Lawrence Rowland, *A finite-support countermodel to Theorem IV of Gödel’s ontological argument*.](https://github.com/lawrencerowland/papers/blob/9e308f5df50306c56990253c366fbf9bccff43fa/finite-support/paper.md) Working paper, 18 December 2026.

**\[12\]** [University of Amsterdam, *Model theory*, Chapter 8.](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf#page=7) Proposition 8.2, isolation of complete types.

**\[13\]** [Jim de Groot and Dirk Pattinson, *Hennessy-Milner Properties via Topological Compactness*.](https://arxiv.org/pdf/2105.01855) Image compactness and logical equivalence.

**\[14\]** [Andreas Alpers and David G. Larman, *The smallest sets of points not determined by their X-rays*.](https://arxiv.org/pdf/1406.0781) Section 1. They vary the directions. Our two totals specify them.

**\[15\]** [Mikołaj Bojańczyk, Bartek Klin and Sławomir Lasota, *Automata theory in nominal sets*.](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lmcs14.pdf#page=2) Data symmetries and the available tests, pp. 2–3.

**\[16\]** [Joel David Hamkins and Justin Palumbo, *The rigid relation principle, a new weak choice principle*.](https://arxiv.org/pdf/1106.4635#page=2) Page 2 on strong rigidity and earlier work.

### Verification

The accompanying source archive gives the precise statements, a clean build and a kernel replay in Lean 4.8.0 with Mathlib v4.8.0. It imports the earlier paper’s definitions from a pinned revision. The verification guide maps the claims to proofs. Rejection of altered statements tests the sensitivity of that check. It supplies neither an independent review nor a proof that a particular formalisation captures the intended question.
