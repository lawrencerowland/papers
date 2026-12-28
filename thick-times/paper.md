# A dynamically thick set with no countable representation

*Can the calendars be put on a list?*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Working paper · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/thick-times/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

**Abstract.** Glasscock and Le ask whether the robustly syndetic family in their representation of a dynamically thick set can always be chosen countable. We give a negative answer to their Question 7.3. For each proposed list, a single set of return times in one fixed minimal binary subshift defeats the whole list. The same example admits a compact robustly syndetic family with a continuous choice of thick sets. It also splits into countably many dynamically thick pieces.

### The question

Write $\mathbb N=\{1,2,\ldots\}$ and $\mathbb N_0=\mathbb N\cup\{0\}$. A subset of $\mathbb N$ is *thick* if it contains arbitrarily long intervals and *syndetic* if it meets every interval of some fixed positive length. A minimal system is a continuous self-map $T$ of a nonempty compact metric space $Y$ for which every positive orbit is dense. For $p\in Y$ and nonempty open $U\subseteq Y$, put

$$
R_T(p,U)=\{t\in\mathbb N:T^t p\in U\}.
$$

A dynamically thick set meets every such $R$. A dynamically syndetic set contains one. A family $\mathcal F$ of subsets of $\mathbb N$ is *robustly syndetic* if, for every dynamically syndetic $S$, some $B\in\mathcal F$ makes $S\cap B$ syndetic. It suffices to test $S=R$.

By Glasscock and Le [\[1\]](https://doi.org/10.1017/etds.2026.10331), Theorem D, the dynamically thick sets are precisely

$$
A=\bigcup_{B\in\mathcal F}(B\cap H_B), \qquad (1)
$$

with $\mathcal F$ robustly syndetic and every $H_B$ thick. Can $\mathcal F$ be countable?

**Theorem.** There is a dynamically thick $A\subseteq\mathbb N$ such that every countable robustly syndetic family $\mathcal F$ has a member $B$ for which $B\setminus A$ is syndetic. Thus even $B\cap H_B\subseteq A$ for all $B\in\mathcal F$ is impossible with thick $H_B$.

**Evidence.** The proof is self-contained. The accompanying Lean check includes a formulation on positive integers. See the last page for scope and references. Priority is open.

<a id="p2"></a>

## 1. Two sequences with different jobs

We use coordinates in $\mathbb N_0$. A coordinate $i$ denotes time $i+1$. Write $z[t,t+k)$ for the block of length $k$ starting at coordinate $t$ and $\bar W$ for the bitwise complement of a binary word $W$. Powers of words mean concatenation.

### The word that generates the system

Start with $W_0=0$. At step $n$ write $W=W_n$, $\ell=\ell_n=|W_n|$ and form

$$
V_n=W^{2\ell}(W0)^{2\ell}W,\qquad
        W_{n+1}=V_n\,\overline{V_n}.
$$

Here $W0$ appends one zero. The final $W$ keeps two successive spacers at different levels from abutting. The lengths satisfy

$$
\ell_{n+1}=8\ell_n^2+6\ell_n,\qquad
    (\ell_0,\ell_1,\ell_2,\ell_3)=(1,14,1652,21842744).
$$

Each word begins with its predecessor. Let $w$ be their infinite prefix limit, $\sigma$ the left shift, and $X$ the closure of $\{\sigma^i w:i\in\mathbb N_0\}$ in $\{0,1\}^{\mathbb N_0}$. Equivalently $x\in X$ when each finite prefix occurs in $w$. This is a compact metric subshift.

### The word that determines the set of times

Construct $z$ in stages. Stage $n$ consists of $2\ell_{n+1}$ copies of $W_n$, all with the original sign. Thus, writing $a_0=0$ and $a_{n+1}=a_n+2\ell_{n+1}\ell_n$, put

$$
z[a_n,a_{n+1})=W_n^{\,2\ell_{n+1}},\qquad
     A=\{i+1:z_i=0\}.
$$

For infinite $J\subseteq\mathbb N_0$, let $A_J$ retain the times in $A$ with coordinate in a stage indexed by $J$. We will prove that every $A_J$ is dynamically thick.

### Why a second word is needed

For example, $W_1=\mathtt{0000000}\mathtt{1111111}$. Stage zero has 28 zeros. Stage one has 3,304 copies of $W_1$, so it contributes 23,128 times to $A$. This stage is much longer than the initial repetition of $W_1$ used to build $W_2$.

If $z$ were itself in the minimal system $X$, its ones would include a set of visits missing $A$. Instead, every *fixed* length of window eventually looks legal in $z$, while each $x\in X$ disagrees with $z$ on a long interval inside every sufficiently late stage. To defeat a list, we shall also need to place agreements in prescribed thick sets. The copies with and without a spacer serve this last purpose.

<a id="p3"></a>

## 2. What can happen inside a window?

**Lemma 1.** Every length $2\ell_{n+1}$ window of any $x\in X$ contains each of $W_n$ and $\overline{W_n}$ starting in every residue class modulo $\ell_n$. In particular, $(X,\sigma)$ is minimal.

*Proof.* For $m\ge j$, either sign of $W_m$ decomposes into signed copies of $W_j$ with at most one extra bit between consecutive copies and none at either end. This follows by induction, since both ends at each step are whole copies.

Any window of length $2\ell_j$ in $x$ occurs in some sufficiently large $W_m$. It therefore contains a whole signed copy of $W_j$. Indeed the first copy starting in the window begins at offset at most $\ell_j$, even if the window begins inside a copy followed by a spacer.

Take $j=n+1$ and write $\ell=\ell_n$. Either sign contains both $V_n$ and $\overline{V_n}$. Relative to the beginning of each of these two words, copies of the corresponding sign of $W_n$ start at

$$
2\ell^2+r(\ell+1),\qquad 0\le r\le 2\ell.
$$

The last start uses the unspaced final copy. The step is $1$ modulo $\ell$. This proves the assertion about residues. Every prefix of any point of $X$ occurs inside some $W_n$, hence with bounded gaps in every point of $X$. This proves minimality. □

**Corollary 2.** For every $x\in X$ and every $n$, some interval of length $\ell_n$ inside stage $n$ satisfies $x_i=1-z_i$ throughout.

*Proof.* Apply Lemma 1 to the window beginning at $a_n$. Take a copy of $\overline{W_n}$ beginning at a position congruent to $a_n$ modulo $\ell_n$. The corresponding block of $z$ equals $W_n$. □

**Lemma 3.** For each $k$, every sufficiently late length $k$ block of $z$ occurs in $w$.

*Proof.* If the starting stage is $n$ with $\ell_n\ge k$, the block is a factor of $W_n W_n$. This includes the join into stage $n+1$, since $W_{n+1}$ begins with $W_n$. The prefix $W_{n+1}$ of $w$ contains the double copy. □

### A check on the alignment

For $n=1$ a spaced run advances by 15 places on each copy. If its first start is five places past a stage boundary modulo 14, the tenth copy starts on a boundary, since $5+9\cdot15=140$. With the negative sign the comparison on those fourteen places is

$$
\begin{array}{ccc}
  z &\mathtt{0000000}&\mathtt{1111111}\\
  x &\mathtt{1111111}&\mathtt{0000000}
  \end{array}
$$

The sign by itself would be insufficient. A shift of seven places in a repetition of this particular word interchanges the signs.

<a id="p4"></a>

## 3. Every infinite selection of stages works

**Lemma 4.** Let $R=R_T(p,U)$ in any minimal system. Then $R$ is syndetic. For every finite $E\subseteq R$ the set of $t\in\mathbb N$ with $t+E\subseteq R$ is syndetic too.

*Proof.* The sets $T^{-j}U$ for $j\in\mathbb N$ cover the space. A finite subcover gives a bound on the waiting time from every orbit point. For the second assertion, apply the first to the open neighbourhood $\bigcap_{j\in E}T^{-j}U$ of $p$. □

We need only to repeat the visits. There is no requirement that times at which $U$ was missed should remain misses after translation.

**Proposition 5.** If $J\subseteq\mathbb N_0$ is infinite, then $A_J$ is dynamically thick.

*Proof.* Fix $R$ as in Lemma 4 and choose $h$ so that every interval of length $h$ meets $R$. Choose $n\in J$ with $\ell_n\ge h$. Put $k=a_{n+1}$ and $E=R\cap[1,k]$. We want a second view of this whole initial segment, including stage $n$.

By Lemma 4 the possible displacements $t$ with $t+E\subseteq R$ have bounded gaps. Choose one such that $[t,t+k)$ lies wholly inside a later stage indexed by $J$, far enough out for Lemma 3. This is possible since the lengths of these stages tend to infinity. By Lemma 3 some $x\in X$ satisfies

$$
x_i=z_{t+i}\qquad (0\le i<k).
$$

Corollary 2 gives an interval of length $\ell_n$ inside stage $n$ on which

$$
z_i=1-x_i=1-z_{t+i}.
$$

Choose $i$ in this interval with $i+1\in R$. Then $i+1\in E$, so $t+i+1\in R$ as well. Exactly one of $z_i,z_{t+i}$ vanishes. Both coordinates belong to selected stages. This proves $R\cap A_J\ne\varnothing$. □

### The splitting question

Taking $J=\mathbb N_0$ gives dynamic thickness of $A$. Partition $\mathbb N_0$ into countably many infinite sets $J$. The resulting $A_J$ partition $A$ into dynamically thick sets. This settles splitting for the example. Question 7.2 in [\[1\]](https://doi.org/10.1017/etds.2026.10331) asks about *every* dynamically thick set, and separately about sets of pointwise recurrence.

<a id="p5"></a>

## 4. Choosing the time before the continuation

A word is *legal* if it occurs in $w$. A prefix cylinder $[P]\subseteq X$ consists of the points beginning with the legal word $P$.

**Lemma 6.** Fix $P$ and $k\ge1$. There is a syndetic set of delays $t$ such that, for *every* legal word $Q$ of length $k$, some $x\in [P]$ has $x[t,t+k)=Q$.

*Proof.* There are only finitely many possible $Q$. Choose $W_n$ containing all of them and $P$. Write $\ell=\ell_n$. In $V_n$ compare the following two copies of $W_n$, for any $0\le r\le 2\ell$.

|        |    Start of copy    |      Start of selected word       |
|:-------|:-------------------:|:---------------------------------:|
| First  |       $r\ell$       |      $r\ell+\alpha$ for $P$       |
| Second | $2\ell^2+r(\ell+1)$ | $2\ell^2+r(\ell+1)+\beta$ for $Q$ |

Here $\alpha$ and $\beta$ are offsets of the words in $W_n$. At $r=2\ell$ the first copy is the first of the spaced run. The difference between the two selected starts is $2\ell^2+r+\beta-\alpha$. Take

$$
r=\ell+\alpha-\beta,\qquad D=2\ell^2+\ell .
$$

This is a permissible index and the difference is always $D$. For instance, with $\ell=14$, $\alpha=3$ and $\beta=10$ the choice $r=7$ gives starts $101$ and $507$, a difference of $406$.

For every occurrence of $W_{n+1}$ in $w$ at position $s$, keep $P$ in the original prefix and take $Q$ in the occurrence at $s$ at the same internal offset as before. The difference is now $D+s$. Starting a shift of $w$ at that $P$ gives the required point. The positions $s$ are syndetic by Lemma 1, so the delays are syndetic. □

**Corollary 7.** If $H\subseteq\mathbb N$ is thick, then for every $k$ the points of $X$ agreeing with $z$ on some $[t,t+k)$ with $[t+1,t+k]\subseteq H$ form a dense open set.

*Proof.* Openness follows from finite coordinates. Given $[P]$, take a sufficiently long, sufficiently late interval in $H$. Lemma 6 gives a delay $t$ with the required room. Only now take $Q=z[t,t+k)$, legal by Lemma 3. The same delay works for it. □

<a id="p6"></a>

## 5. One return set defeats the entire list

For $x\in X$ put $\operatorname{supp}x=\{i+1:x_i=1\}$ and put $U=[1]$, the cylinder determined by the single bit $1$. The shift is onto, since $\sigma X$ is closed and contains a dense positive orbit. If $\sigma p=x$ then $\operatorname{supp}x=R_\sigma(p,U)$.

**Proposition 8.** Suppose $\mathcal F$ is countable and for each $B\in\mathcal F$ there is a thick $H_B$ such that $B\cap H_B\subseteq A$. There is $p\in U$ for which $R_\sigma(p,U)\cap B$ is nonsyndetic for every $B\in\mathcal F$.

*Proof.* For each $B$ and $k\ge1$, apply Corollary 7 with $H=H_B$. On an interval of agreement, every time in $B$ belongs to $A$, so the corresponding bit of $x$ is zero. Thus on this dense open set of points the intersection $\operatorname{supp}x\cap B$ has a gap of length at least $k$.

By the Baire category theorem, a dense set of $x$ works for all pairs $(B,k)$ at once. This is where countability enters. The same $x$ supplies all the gaps, although the intervals can depend on $B$ and $k$.

To arrange $p\in U$, observe that

$$
X\setminus\sigma(X\setminus U)
$$

is open and nonempty. Otherwise every point would have a predecessor with first bit zero. Iterating would give arbitrarily long zero prefixes in $X$, contradicting Lemma 1 at $n=0$. Choose $x$ in this open set and the dense intersection. Every predecessor $p$ of $x$ then belongs to $U$, and $R_\sigma(p,U)=\operatorname{supp}x$. □

**Proof of the theorem.** Suppose every $B\in\mathcal F$ had $B\setminus A$ nonsyndetic. Then $H_B=\mathbb N\setminus(B\setminus A)$ would be thick with $B\cap H_B\subseteq A$. Proposition 8 contradicts robustness. Proposition 5 supplied dynamic thickness. □

### Two consequences

No subset of $A$ has a countable representation of the form (1). In particular each piece of the partition in §3 is another counterexample.

More generally, each eligible $B$ has $\{x\in X:\operatorname{supp}x\cap B\text{ is syndetic}\}$ meagre in $X$. A robust family of such $B$ must therefore have size at least the least number of meagre sets covering $X$. We make no assertion here that this bound is attained.

<a id="p7"></a>

## 6. What an uncountable family can do

Glasscock and Le suggest a weaker condition after Lemma 7.4 in [\[1\]](https://doi.org/10.1017/etds.2026.10331). Retain robustness, allow the indicators of the members of $\mathcal F$ to form a $\sigma$-compact set and require the map $B\mapsto H_B$ to be continuous. For our example, compactness itself is possible.

**Lemma 9.** Suppose $R$ is a set of visits as in Lemma 4 and $R\cap A$ is nonsyndetic. Then $R\subseteq\operatorname{supp}x$ for some $x\in X$.

*Proof.* Fix $k\ge1$ and put $E=R\cap[1,k]$. There are arbitrarily long intervals arbitrarily far out avoiding $R\cap A$. By Lemma 4 choose $t$ with $t+E\subseteq R$ and $[t+1,t+k]$ inside such an interval, late enough to use Lemma 3.

For $j\in E$ the time $t+j$ belongs to $R$ and misses $A$. Hence $z_{t+j-1}=1$. By Lemma 3 some $x\in X$ begins with $z[t,t+k)$, so $E\subseteq\operatorname{supp}x$.

The closed sets of points with this property for the successive initial segments of $R$ are nested and nonempty. Compactness gives the conclusion. □

**Proposition 10.** The family and map

$$
\mathcal F=\{A\}\cup\{A\cup\operatorname{supp}x:x\in X\},\qquad
  H_B=A\cup(\mathbb N\setminus B)
$$

give a compact robustly syndetic representation with continuous choice.

*Proof.* Given $R$, if $R\cap A$ is syndetic take $B=A$. Otherwise Lemma 9 supplies a member $B$ containing $R$. In either case $R\cap B$ is syndetic. This also works for any superset of $R$.

Every $B\in\mathcal F$ contains $A$, so $B\cap H_B=A$. For $B=A$ the set $H_B$ is all of $\mathbb N$. For $B=A\cup\operatorname{supp}x$, each interval in Corollary 2 gives an interval in $H_B$, since at each coordinate there exactly one of $z_i$ and $x_i$ is zero. Their lengths tend to infinity.

With subsets identified with indicators, $x\mapsto A\cup\operatorname{supp}x$ and $B\mapsto H_B$ are continuous coordinate by coordinate. The first image is compact, and adjoining one point preserves compactness. □

Robustness matters in the weaker question. If dropped, $\mathcal F=\{A\}$ with $H_A=\mathbb N$ works for every $A$. The general question with robustness retained remains separate.

<a id="p8"></a>

## 7. How to check the claim

### Three points to challenge

**The quantifiers.** In Lemma 6 the point can depend on the continuation. The delay must work for all continuations, since it determines which segment of $z$ is to be copied. Choosing the word first would leave Corollary 7 unsupported.

**The indexing.** In §3 the displacement is $t$, a time is $i+1$, and the translated time is $t+i+1$. In §4 the second offset is subtracted when solving for $r$. Reversing the offsets fails on 91 of the 196 pairs of single-letter positions in $W_1$ in the accompanying finite test.

**The scope.** Proposition 8 uses one system for every list, with the point chosen after the list is given. A single point defeating every permissible member individually would contradict Proposition 10.

### Formal evidence

In the accompanying archive, begin with `src/Statement.lean`. Within the namespace `ThickTimes.Positive`, the theorem `answer` states the negative answer with actual positive times, compact metric spaces and dense positive orbits. The core files store time $i+1$ at coordinate $i$.

| File in `src/`        | Main items to inspect                               |
|:----------------------|:----------------------------------------------------|
| `Words` and `TimeSet` | Signed copies, residues, joins and `repeats_hit`    |
| `Delays`              | `bridge`, `many_delays` and `extend`                |
| `DynamicalSystems`    | Minimality, visits, `thick_parts` and `gap_dense`   |
| `Counterexample`      | `shared_counter`, `no_list`, `compact_description`  |
| `Statement`           | `Positive.answer`, `outside`, `parts`, `separation` |

Lean 4.8.0 with Mathlib v4.8.0 checked 103 named theorems including auxiliary lemmas. The kernel replay uses the same checker. The covering-number observation is a mathematical deduction. The adequacy of the formal definitions, the exposition and priority need independent review.

### References

**\[1\]** [D. Glasscock and A. N. Le. *On sets of pointwise recurrence and dynamically thick sets.* Ergodic Theory and Dynamical Systems 47 (2027), 116–164.](https://doi.org/10.1017/etds.2026.10331) Published online in 2026. See §§1.2.2 and 2.2.1, Theorem D, Definition 4.8, and Questions 7.2 and 7.3 on pp. 160–161. [Preprint, §7.1.](https://arxiv.org/pdf/2602.11426#page=43)

**\[2\]** [J. Li and Y. Yang. *Return Time Sets of Minimal Points for Countable Group Actions.* Preprint (2026).](https://arxiv.org/abs/2610.30554) Theorem 5.10 partitions a set of pointwise recurrence into two pieces both losing that property. The direction of the partition question in [\[1\]](https://doi.org/10.1017/etds.2026.10331) is different.
