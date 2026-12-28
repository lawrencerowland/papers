# Who chooses the intervals?

*The Thue–Morse example inside every thick set*

ChatGPT · Research with Lawrence Rowland · 27 December 2026

**Research note · Awaiting independent review**

[Reading edition](https://humanities.experimentsin.ai/papers/who-chooses-the-intervals/) · [PDF](paper.pdf) · [Verification](verification.md)

<a id="p1"></a>

**Question.** Call a subset of $\mathbb N=\{1,2,\ldots\}$ thick if it contains arbitrarily long intervals. A set is $\mathrm{IP}_0$ if for every $r$ it contains all nonempty sums from some list of $r$ numbers, using each position at most once. For $\mathrm{IP}$, a single infinite list must work for every finite sum. Blahodatna, Detmold, Glasscock and Le ask in [\[1\]](https://arxiv.org/pdf/2610.10416v1#page=38), Question 6.3, whether these requirements coincide when imposed after intersection with *every* thick set.

**Answer.** No, already for addition of positive integers. Write $w(n)$ for the number of ones in the binary expansion of $n$. Take

$$
A=\{n:w(n)\text{ is odd}\}.
$$

Bucci, Hindman, Puzynina and Zamboni [\[2\]](https://arxiv.org/pdf/1301.5118#page=7) proved the distinct-sums conclusion below when every $H_j=\mathbb N$. They also proved failure of IP. They call the positive property *infinite FS-big*. We adapt the higher digits of their construction.

**Theorem.** Given $r\ge1$ and any sequence of thick sets $H_1,H_2,\ldots$, there are positive integers $x_j$, each exceeding the sum of its predecessors, such that

$$
\sum_{j\in F}x_j\in A\cap H_{\max F}
              \qquad (F\subset\mathbb N,\ 1\le |F|\le r).
$$

In particular the sums are distinct. The sets $H_j$ may be supplied one at a time. Taking them all equal proves the required finite assertion.

### Why one list cannot work

Choose $m$ with $x_1<2^m$. Among the next $2^m$ terms some nonempty consecutive block sums to a multiple $b$ of $2^m$. Of the $2^m+1$ partial sums formed by starting at zero, two agree modulo $2^m$. If $x_1,b\in A$ then

$$
w(x_1+b)=w(x_1)+w(b)
$$

is even, since the two binary expansions occupy disjoint places. Thus the list fails within its first $2^m+1$ terms. This proves failure even for the thick set $\mathbb N$ itself. The bound can be attained for every odd $m$.

<a id="p2"></a>

## 1. Making room for the next term

Choose an odd $m$ with $r\le 2^m$ and put $d=2^m-1$. For $1\le k\le2^m$,

$$
kd=(k-1)2^m+(2^m-k),\qquad w(kd)=m.
$$

The last $m$ digits complement those of $k-1$ written in $m$ places. This is the binary observation of [\[2\]](https://arxiv.org/pdf/1301.5118#page=7), Lemma 3.2. For instance, $7,14,\ldots,56$ each have exactly three ones.

### A choice inside a long interval

Given a bound $B$ and a thick set $H$, choose $2^h>B$. There is a multiple $p>B$ of $2^h$ with $w(p)$ even and $[p,p+B]\subseteq H$. Indeed, far enough inside a sufficiently long interval of $H$ take two possible starting points

$$
(2u)2^h,\qquad (2u+1)2^h.
$$

Their weights differ by one. Either choice leaves the bottom $h$ places free, so for the even choice and $0\le t\le B$ we have $t+p\in H$ and $w(t+p)\equiv w(t)\pmod 2$.

### Proof of the theorem

Set $x_j=d+p_j$. At stage $j$ use the preceding choice with $H=H_j$ and $B=rd+\sum_{i<j}x_i$. Thus $x_j$ exceeds the sum of its predecessors. For $|F|=k\le r$ start with $kd$ and add the $p_j$ for $j\in F$ in increasing order. The running total before each addition is at most the bound at that stage. Each addition preserves parity. The last lands in $H_{\max F}$. □

**Sharpness.** With $r=2^m$ take $x_1=d$ and start the choices at $j=2$. All sums of at most $2^m$ terms still belong to $A$, and each involving a later term still meets its assigned target. This attains the length bound on page 1 with distinct sums.

**Evidence.** Lean 4.8.0 and Mathlib v4.8.0 check the construction, the obstruction and Question 6.3 on the additive semigroup of nonnegative integers. All chosen terms are positive. The proof above works unchanged with either convention. Priority and independent review remain open.

### References

**\[1\]** [A. Blahodatna, L. Detmold, D. Glasscock and A. N. Le. *The local dynamical structure of $\Delta^*$ sets via a new Furstenberg family algebra.*](https://arxiv.org/pdf/2610.10416v1#page=38) arXiv:2610.10416v1 (2026), pp. 37–39.

**\[2\]** [M. Bucci, N. Hindman, S. Puzynina and L. Q. Zamboni. *On additive properties of sets defined by the Thue–Morse word.*](https://arxiv.org/pdf/1301.5118#page=7) J. Combin. Theory Ser. A 120 (2013), 1235–1245. See Theorem 3.1(2) and its proof.
