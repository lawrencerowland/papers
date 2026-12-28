# The last intersection

*Idempotence for dynamically central piecewise syndetic sets*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Working paper · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/last-intersection/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

**Abstract.** We propose an affirmative answer to Glasscock and Le’s Question 7.6 [\[1\]](https://doi.org/10.1017/etds.2026.10331). The proof on page 2 uses their finite-intersection criterion. We apply the strongest available condition to all the shifted factors first. For the one remaining factor a bound on gaps suffices. Page 3 gives a direct proof of the criterion for positive integers.

### The question

Write $\mathbb N=\{1,2,\ldots\}$ and $\mathbb N_0=\mathbb N\cup\{0\}$. A minimal system consists of a nonempty compact metric space $X$ and a continuous map $T:X\to X$ with every positive orbit dense. For $x\in U$, where $U$ is open, write

$$
R(x,U)=\{t\in\mathbb N:T^t x\in U\}.
$$

Let $\mathcal S$ be the family of sets containing such a return set. These are the dynamically central syndetic sets. Let $\mathcal T$ be the family of sets meeting every such return set. These are the sets of pointwise recurrence. Write

$$
\mathcal P=\{Y\cap D:Y\in\mathcal S,\ D\in\mathcal T\}.
$$

This is the family denoted by $\mathrm{dcPS}$ in [\[1\]](https://doi.org/10.1017/etds.2026.10331). Put $A-n=\{t\in\mathbb N:n+t\in A\}$.

**Theorem.** For every $A\in\mathcal P$ we have

$$
\{n\in\mathbb N:A-n\in\mathcal P\}\in\mathcal P.
$$

Equivalently, $\mathcal P\subseteq\mathcal P+\mathcal P$ in the authors’ convention for sums of families. The question asks for this inclusion alone. The stronger suggestion $\mathcal P\subseteq\mathcal S+\mathcal P$ would require the displayed set of shifts to belong to $\mathcal S$. Our argument leaves that open.

### Why the starting point matters

If $n\in R(x,U)$ then $R(x,U)-n=R(T^n x,U)$ is again a return set to a neighbourhood of the starting point. For an arbitrary $n$ the same formula gives only a visit set. The proof selects the starting times inside a genuine return set.

<a id="p2"></a>

## 1. Save one factor for the end

A set is *syndetic* if gaps are bounded. For finite $E\subseteq R$ put

$$
I(R,E)=R\cap\bigcap_{e\in E}(R-e).
$$

When $R=R(x,U)$ this is the return set to $U\cap\bigcap_{e\in E}T^{-e}U$, an open neighbourhood of $x$. Every such set is syndetic. Indeed, the positive inverse images of the neighbourhood cover $X$ and a finite subcover bounds the wait from every orbit point. Glasscock and Le prove the following converse in [\[1\]](https://doi.org/10.1017/etds.2026.10331), Theorem 2.13(iv), and [\[2\]](https://arxiv.org/pdf/2408.12785v3), Theorem B.

**Criterion.** If $I(R,E)$ is syndetic for every finite $E\subseteq R$, including $E=\varnothing$, then $R\in\mathcal S$.

### Pass to complements

Write $\mathcal H^*$ for the sets meeting every member of a family $\mathcal H$. For upward closed $\mathcal H$, membership of $B$ in $\mathcal H^*$ means $B^c\notin\mathcal H$. We have

$$
\mathcal F:=\mathcal P^*=\{B:B\cap Y\in\mathcal S\text{ for every }Y\in\mathcal S\}.
$$

Indeed $B\cap Y$ meets every member of $\mathcal T=\mathcal S^*$ precisely when $B\cap Y\in\mathcal S$. Also $\mathcal P$ is upward closed, since one can enlarge both factors by the same set.

It suffices to prove that if $D=\{n:B-n\in\mathcal F\}\in\mathcal F$ then $B\in\mathcal F$. Indeed, taking $B=A^c$, we have

$$
D=\{n:A-n\in\mathcal P\}^c.
$$

The implication $D\in\mathcal F\Rightarrow B\in\mathcal F$ is precisely the contrapositive of the theorem.

### Two uses of the hypothesis

**First.** For every $Y\in\mathcal S$, the set $B\cap Y$ is syndetic. Choose a genuine return set $R\subseteq D\cap Y$ and $n\in R$. Then $Y-n\in\mathcal S$ and $B-n\in\mathcal F$. Thus $(B\cap Y)-n\in\mathcal S$, giving bounded gaps for $B\cap Y$.

**Second.** Fix $Y\in\mathcal S$ and again choose $R\subseteq D\cap Y$ as above. Put $C=B\cap R$. For finite $E\subseteq C$ the set

$$
Z=I(R,E)\cap\bigcap_{e\in E}(B-e)
$$

belongs to $\mathcal S$. Start with $I(R,E)\in\mathcal S$ and intersect one factor at a time, using $E\subseteq D$. Now $I(C,E)=B\cap Z$ is syndetic by the first step. The criterion gives $C\in\mathcal S$. As $C\subseteq B\cap Y$, this proves $B\in\mathcal F$. □

<a id="p3"></a>

## 2. A direct construction on the line

Here is an interval proof of the quoted criterion. Glasscock and Le use a shift-punch system [\[2\]](https://arxiv.org/pdf/2408.12785v3). For a related construction with finite patterns on groups see Li and Yang [\[3\]](https://arxiv.org/abs/2610.30554). We include the details so the proof can be checked from the dynamical definitions.

### Build a sequence under a constraint

Use positions $0,1,2,\dots$ and write $R_0=R\cup\{0\}$. A finite binary word $P$ *fits* at $s$ if each of its ones lands in $R_0$ when its first symbol is placed at $s$. Zeros are unrestricted. If $P$ fits at zero, the criterion’s hypothesis supplies $d_P$ such that every interval of $d_P$ consecutive positions contains a fitting start. Apply it to the positive positions of the ones in $P$.

Begin with $W_0=1$. Given $Q=W_j$, put one copy at zero and a second at a fitting start $s\ge |Q|$. Fill the intervening gap by the following rule and end the new word $W_{j+1}$ at the end of the second copy.

> In a gap place a longest word from $W_0,\ldots,W_j$ that fits wholly inside. Apply the rule in both remaining gaps. If none fits, fill the gap with zeros.

Each step terminates. Lengths at least double and all the words fit at zero.

### Why later words cannot erase all earlier copies

Fix $P=W_i$, of length $p$. Inductively, every $W_j$ with $j\ge i$ begins and ends with $P$ and contains $P$ in every window of length $h=d_P+3p$. The assertion about windows is vacuous for $W_i$. The end copies persist by construction.

Consider such a window in $W_{j+1}$. It contains a fitting slot for $P$ with at least $p$ positions to spare at each end. Indeed, for a window starting at $a$, take a fitting start among the $d_P$ positions beginning at $a+p$. Follow that slot through the filling rule, starting with the two reserved copies of $Q$. Until a placed word meets the slot, the entire slot stays in one gap and $P$ remains an option. Thus some placed word of length at least $p$ meets the slot. If the window contains either endpoint of that word, the margin puts the corresponding end copy inside the window. Otherwise the word contains the window and induction applies.

The nested prefixes define a sequence $w$ starting with one. Every prefix occurs with bounded gaps, as it is a prefix of some $W_i$. Its shift orbit closure is minimal. Indeed, every sufficiently long piece of each point in the closure contains any given prefix of $w$, so each positive orbit accumulates on $w$. The positive return times of $w$ to the initial-one cylinder lie in $R$. □

<a id="p4"></a>

## 3. What the proof uses

### An adjacent request

After Question 7.6 the authors ask for a proof that $\mathrm{dcPS}\subseteq\mathrm{dPS}$ avoiding the shift-punch machinery. Here is the extra step, recovering a consequence of their Theorem F. Take $A=Y\cap D$ with $Y\in\mathcal S$, $D\in\mathcal T$. Choose a return set $R\subseteq Y$. The set $C=R\setminus A$ misses $D$, so $C\notin\mathcal S$. By page 3 some finite $E\subseteq C$ gives arbitrarily long gaps in $I(C,E)$.

In any such gap, each $t\in I(R,E)$ has $t+e\in A$ for some $e\in E\cup\{0\}$. As $I(R,E)$ has bounded gaps, $A$ has arbitrarily long stretches with a common gap bound. Thus $A$ is piecewise syndetic. By [\[1\]](https://doi.org/10.1017/etds.2026.10331), Lemma 2.11, it is the intersection of a dynamically syndetic set and a thick set. Thick sets meet every syndetic set, hence are dynamically thick. This proves the requested inclusion.

### Scope

The proof on page 2 can be stated for any additive semigroup. Replace syndeticity by an upward closed family $\mathcal L$ excluding the empty set, such that $B-n\in\mathcal L$ implies $B\in\mathcal L$. Define $\mathcal S$ by containment of some $R$ with $I(R,E)\in\mathcal L$ for every finite $E\subseteq R$. Each $I(R,E)$ then has the same property. To test a finite $K\subseteq I(R,E)$, use the offsets $E\cup K\cup(E+K)$ in $R$. This gives the two return-set facts used above. No topological realization in general is claimed.

### Verification

The archive checks the displayed theorem from the dynamical definitions in Lean 4.8.0 with Mathlib v4.8.0. It also checks the general implication and the bounded-gap conclusion above. The use of Lemma 2.11 is external. A clean build audited 65 named theorems, including lemmas. A replay with the same kernel skipped no theorem. Sixteen altered statements failed with the supplied proofs. Independent scrutiny of the definitions, the argument and priority is still needed.

### References

**\[1\]** [D. Glasscock and A. N. Le. *On sets of pointwise recurrence and dynamically thick sets.*](https://doi.org/10.1017/etds.2026.10331) Ergodic Theory Dynam. Systems 47 (2027), 116–164. Online 30 July 2026. See pp. 127–129, 135–136, 162.

**\[2\]** [D. Glasscock and A. N. Le. *Dynamically syndetic sets and the combinatorics of syndetic, idempotent filters.*](https://arxiv.org/pdf/2408.12785v3) arXiv:2408.12785v3 (2025), Theorem B and §4.

**\[3\]** [J. Li and Y. Yang. *Return time sets of minimal points for countable group actions.*](https://arxiv.org/abs/2610.30554) arXiv:2610.30554v1 (2026), Theorem A and §3.
