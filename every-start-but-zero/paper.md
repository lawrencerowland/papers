# Every start but zero

*An IP-free set with dynamically central syndetic shifts*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Working paper · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/every-start-but-zero/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

**Abstract.** We propose a negative answer to Glasscock and Le’s Question 6.5 [\[1\]](https://arxiv.org/pdf/2408.12785v3#page=38). There is a set $A$ of positive integers such that every positive shift $A-n$ is dynamically central syndetic, while $A$ is not even an IP set. One minimal subshift supplies all the positive shifts. The complement of $A$ is a set of pointwise recurrence with no positive shift of that kind.

### What one day can change

Write $\mathbb N=\{1,2,\ldots\}$ and $\mathbb N_0=\mathbb N\cup\{0\}$. By a minimal system we mean a nonempty compact metric space $X$ and a continuous map $T:X\to X$ for which every positive orbit is dense. For $x\in U$ with $U$ open, put

$$
R(x,U)=\{t\in\mathbb N:T^t x\in U\}.
$$

Write $\mathcal D$ for the family of sets containing some such $R(x,U)$. These are the dynamically central syndetic sets. Write $\mathcal R$ for the family of sets meeting every such $R(x,U)$. These are the sets of pointwise recurrence.

**Theorem.** There exists $A\subseteq\mathbb N$ with

$$
A\notin\mathcal D,\qquad A-n=\{t\in\mathbb N:n+t\in A\}\in\mathcal D
                 \quad\text{for every }n\in\mathbb N.
$$

In fact $A$ contains no return set to a neighbourhood of a recurrent point, even without minimality. For every infinite sequence in $\mathbb N$, some nonempty finite sum of terms at distinct indices lies outside $A$.

For any family $\mathcal F$, membership of $A$ in $\mathcal F+\mathcal F$ means that $\{n\in\mathbb N:A-n\in\mathcal F\}$ belongs to $\mathcal F$. For $\mathcal F=\mathcal D$ that set is $\mathbb N$. Thus $\mathcal D\ne\mathcal D+\mathcal D$. Likewise $A^c\in\mathcal R$ but $\{n:A^c-n\in\mathcal R\}$ is empty, so $\mathcal R\not\subseteq\mathcal R+\mathcal R$.

**Evidence.** The proof occupies four pages. The last page gives previous work and checks. All shifts in the theorem are positive integers.

<a id="p2"></a>

## 1. A diary in three symbols

Use a dot, a red mark R and a blue mark B. A bar exchanges red and blue and leaves dots alone. Number positions from zero. We make words $W_s$ of length $L_s=5^s$ and, for $0\le a<L_s$, variants $V_s(a)$ with a red mark at $a$. Our set $A$ will consist of the red days of the limit of the $W_s$.

Choose $a_s\le s$ visiting every nonnegative integer infinitely often. For a concrete choice, on the integers from $j^2$ to $(j+1)^2-1$ use $a_s=\min(j,s-j^2)$. Start with a single dot for $W_0$ and a single red mark for $V_0(0)$.

### Make the next word

Put $D_s=V_s(a_s)$. Form the five consecutive blocks

$$
W_{s+1}= W_s\quad D_s\quad D_s\quad
                                 \overline{D_s}\quad \overline{D_s}.
$$

The first block preserves the earlier diary. The two copies of each orientation allow one whole block to be replaced later.

### Make its variants

For $a=0$, exchange the colours throughout $W_{s+1}$ and put R in its first position in place of the dot. This gives $V_{s+1}(0)$.

For $a>0$, write $a=jL_s+r$ with $0\le r<L_s$. In $W_{s+1}$ replace just block $j$ by $V_s(r)$, irrespective of what used to be in that block. The result is $V_{s+1}(a)$. The replacement may change other positions as well as $a$.

### An example worth checking

|           |                                 |
|:----------|:--------------------------------|
| $W_1$     | `.RRBB`                         |
| $W_2$     | `.RRBB RBBRR RBBRR BRRBB BRRBB` |
| $V_2(15)$ | `.RRBB RBBRR RBBRR RBBRR BRRBB` |

The change gives us red at day 15. It also gives red at days 18 and 19, originally blue. A return three days later would give a false positive. We will remove these early returns by shrinking a neighbourhood.

By induction, $W_s$ begins with a dot and $V_s(a)$ has red at $a$. When $a>0$, the variant still begins with a dot. Write $w$ for the diary with prefixes $W_s$ and set $A=\{t\in\mathbb N:w(t)=\mathrm{R}\}$.

<a id="p3"></a>

## 2. Which changes can the diary absorb?

Call a word of length $L_s$ admissible at level $s$ if it is $W_s$, one of the $V_s(a)$, or the colour exchange of any of these. The blocks of level $s$ in a longer word begin at multiples of $L_s$. This alignment is essential.

**Lemma 1.** Each admissible word at level $s+1$ splits into five admissible words at level $s$. At least one of the five is $D_s$ in the original orientation.

*Proof.* In $W_{s+1}$ the assertion is immediate. In $V_{s+1}(a)$ with $a>0$ one block changes, leaving at least one of each of $D_s$ and $\overline{D_s}$. In $V_{s+1}(0)$ the first block becomes exactly $V_s(0)$ and the other four exchange colours. Again both orientations remain. This argument persists under exchanging colours in the entire word. □

Every aligned block of length $L_s$ in $w$ is consequently admissible. Every aligned block of length $L_{s+1}$ contains $D_s$. In particular copies of $D_s$ occur with bounded gaps.

### A mark at any positive address

Fix $a>0$. Once $L_s>a$, the variant $V_{s+1}(a)$ starts with $V_s(a)$, and outside that first block it agrees with $W_{s+1}$. These variants define a word $v_a$ with

$$
v_a(a)=R,\qquad
                v_a(t)=w(t)\quad(t\ge L_s).
$$

Every prefix of $v_a$ occurs with bounded gaps in $w$. Choose a sufficiently large level $j$ with $a_j=a$. The prefix occurs at the start of $D_j$, so Lemma 1 applies.

Every prefix of $w$ itself occurs with bounded gaps too. To see this for $W_s$, take $a=L_s$. The mark in $V_{s+1}(a)$ replaces the second block, leaving the first block $W_s$ intact. Thus $W_s$ starts $v_a$.

### Why zero is different

The rule for $a=0$ exchanges the remaining colours at every level. Its limiting variant has red at zero and agrees with $\overline{w}$ at every positive position. Since red occurs with bounded gaps in $w$ by Lemma 1 at $s=0$, these two words disagree arbitrarily far out. In §4 we exclude *every* proposed return set at zero.

<a id="p4"></a>

## 3. One system witnesses every positive shift

Let $X$ be the set of one-sided words over the three symbols whose every prefix occurs with bounded gaps in $w$. Give the alphabet the discrete topology and use the product topology. Write $T$ for the left shift.

**Lemma 2.** $X$ is a compact metric minimal system under $T$. It contains $w$ and every $v_a$ for $a>0$.

*Proof.* Membership of these words follows from §2. A single offending prefix witnesses nonmembership, so $X$ is closed in a compact metrisable space. It is closed under the continuous shift since occurrences of a longer prefix give occurrences of the shifted one.

Take a prefix $P$ of a point of $X$. Every sufficiently long interval of $w$ contains $P$. Each prefix of any $x\in X$ occurs somewhere in $w$, so a sufficiently long prefix of $x$ contains $P$ at a positive position. This gives density of every positive orbit. □

**Lemma 3.** $w$ is not eventually periodic.

*Proof.* Suppose $d>0$ were an eventual period. Choose $s$ with $a_s=0$ and $L=L_s$ larger than $d$ and the cutoff. The equal blocks starting at $L$ and $2L$ give

$$
w(2L-d)=w(3L-d).
$$

Periodicity would give $w(2L)=w(3L)$. The two entries are R and B, respectively, by the choice of $a_s$. □

### Removing the early errors

Fix $a>0$ and let $x=T^a v_a$. It starts with red. Choose $s$ with $L_s>a$. For $t\ge L_s$ we have $T^t x=T^{a+t}w$. Thus $x$ cannot return exactly to itself after a positive time, by Lemma 3.

From the open set of words in $X$ beginning with red remove the finitely many points $T^j x$ with $1\le j\le L_s$. The result $U$ is open and still contains $x$. Every positive return of $x$ to $U$ now gives $w(a+t)=\mathrm{R}$, whence

$$
R(x,U)\subseteq A-a.
$$

This proves $A-a\in\mathcal D$ for all $a>0$. Both the point and the neighbourhood may depend on $a$. The system is fixed. □

<a id="p5"></a>

## 4. An obstruction at the original start

**Lemma 4.** For every $u\in A$ there is $b>0$ such that

$$
b\mid t,\quad t\in A
                     \quad\Longrightarrow\quad t+u\notin A.
$$

*Proof.* Choose $b=L_s>u$. An aligned block of length $L_s$ beginning with red can only be $V_s(0)$. Indeed the ordinary word and all variants of positive address begin with a dot, as do their colour exchanges, and the exchange of $V_s(0)$ starts with blue. In $V_s(0)$ the entry at $u$ is the opposite of $w(u)=\mathrm{R}$. It is blue. □

### Finite sums

Suppose an infinite sequence of positive integers has every nonempty finite sum in $A$, with each index used at most once per sum. Let $u$ be the first term and take $b$ from Lemma 4. Among the first $b+1$ partial sums of the remaining sequence, including the empty sum, two agree modulo $b$. Their difference $t$ is a nonempty sum of consecutive terms. Both $t$ and $t+u$ belong to $A$, contrary to the lemma. Hence $A$ is not an IP set.

### A direct argument for recurrence

A recurrent point $x$ visits each of its open neighbourhoods at a positive time. For any $b>0$ it also does so at a positive multiple of $b$. Here is a proof for any continuous map $T$.

Say a residue works if every open neighbourhood of $x$ receives a positive visit in that residue modulo $b$. Some residue $r$ works. Otherwise the intersection of one offending neighbourhood for each of the finitely many residues would receive no positive visit.

Working residues are closed under addition. Given two of them and an open neighbourhood $U$, take a visit at time $s$ to $U$ in the first residue. Then take a visit at time $t$ in the second residue to the open neighbourhood $T^{-s}U$ of $x$. This gives a visit at $s+t$ to $U$. Thus $br=0$ modulo $b$ works.

Now assume $R(x,U)\subseteq A$ for a recurrent $x\in U$ and take $u\in R(x,U)$. Choose $b$ by Lemma 4. A positive return at a multiple $t$ of $b$ to the neighbourhood $U\cap T^{-u}U$ gives $t,t+u\in A$, a contradiction. Every point of a minimal system is recurrent. This finishes the proof. □

<a id="p6"></a>

## 5. The scope of the example

### Two quantifiers

The point $w$ in §2 belongs to the minimal system $X$. Thus $A$ is itself a set of visits to a nonempty open set, the red cylinder, from a point outside that cylinder. It is dynamically syndetic. No choice of system makes it contain the visits of a point to its *own* neighbourhood. For every positive shift such a choice works.

Glasscock and Le [\[1\]](https://arxiv.org/pdf/2408.12785v3#page=38) isolate this stronger hypothesis immediately after Question 6.5. They also raise the possibility of thick syndeticity under that hypothesis. Here even thickness fails. Take $u=1\in A$ in Lemma 4. Any interval of $b+u$ consecutive integers would contain a multiple of $b$ followed $u$ places later by another point of the interval.

### Earlier descriptions

The family $\mathcal D$ also occurs under the name *very strongly central* [\[1\]](https://arxiv.org/pdf/2408.12785v3#page=38), [\[2\]](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=8). Bergelson, Hindman and Strauss give disjoint members of this family, a syndetic set none of whose translates is strongly central, and a separation between two centrality conditions. The direction of the translation requirement is important. Ghosh [\[3\]](https://arxiv.org/abs/2612.04005) studies which maps preserve a family for every input. Here a single input must pass every positive shift and fail at zero.

### Checks

The companion archive builds with Lean 4.8.0 and Mathlib v4.8.0. Start with `ShiftProblem.lean`. The statements `extreme`, `answer` and `dual_answer` use positive times. The proof of `excludes_FS` is separate. The build audited 81 named results including lemmas. A replay with the same kernel skipped no theorem. Fourteen alterations failed to type-check with the supplied proofs. The intended definitions, the prose proof and priority require independent review.

### References

**\[1\]** [D. Glasscock and A. N. Le. *Dynamically syndetic sets and the combinatorics of syndetic, idempotent filters.*](https://arxiv.org/pdf/2408.12785v3#page=38) arXiv:2408.12785v3 (2025), §§1, 2.3, 3.3 and Question 6.5, pp. 38–39.

**\[2\]** [V. Bergelson, N. Hindman and D. Strauss. *Strongly central sets and sets of polynomial returns mod 1.*](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=8) Proc. Amer. Math. Soc. 140 (2012), 2671–2686. Definition 2.10 and Theorems 2.13, 2.15 and 2.17.

**\[3\]** [A. Ghosh. *Dynamically large sets under non-homogeneous spectra.*](https://arxiv.org/abs/2612.04005) Preprint, arXiv:2612.04005 (2026), §1.3.
