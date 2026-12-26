# What became of the allowance experiment?

**The proposal’s test has a positive answer under the basis hypothesis.** There is even a simultaneous assignment of finite costs for every vector of any one given Hamel basis. The argument below uses AC *after* the manuscript has derived it. Using the projection below to derive AC would be circular.

## The original experiment

Let $J=K\times\{1,2,\ldots\}$ and let $x$ range over integer arrays with $0\le x(\xi,n)\le n$. Here $K$ may be any given infinite initial ordinal. We wanted one natural number $r(x)$ covering all close comparisons, where close means that $x-y$ is bounded over the whole array. The target is

$$
\sup_{\xi,n}|x(\xi,n)-y(\xi,n)|\le r(x)+r(y)
$$

for every close pair. For a jump of nine and allowances three and six, the two admissible intervals just meet at three. More generally, at any address take the largest of the lower endpoints $\max(0,x(\xi,n)-r(x))$ for all $x$ in a class. These are integers between zero and $n$. The pair inequality bounds every lower endpoint by every upper endpoint. This rule therefore gives a single array in the class. Conversely the ceiling of the distance to a chosen representative gives valid allowances.

## Which costs failed?

Write $u_x(\xi,n)=x(\xi,n)/n$. Consider one row, extended by zero elsewhere.

- **A distant swap.** Use the alternating zero-one sequence and its modifications swapping positions $2k,2k+1$ for each $k\ge1$. Every supremum norm is one. The original arrays differ by $2k+1$ at the later position in the modified pair. Any fixed cost depending only on the norm of these basis vectors fails. These sequences can occur in one basis under AC. Independence follows first by looking outside the finitely many swapped pairs, then using the disjoint nonzero differences.
- **Cancellation of a whole tail.** Let $a,b$ be complementary alternating sequences and $c_n=\mathbf 1-e_n$. Then $a+b-c_n=e_n$. The discrepancy after undoing the scaling is $n$, although the three vectors each have norm one. For any finite proposed relation among $a,b$ and the $c_n$, look at both parities beyond all named positions and then look at the named positions. This proves independence. For a rule required to majorise every finite combination, controlling individual terms by their supremum norms misses the cancellation. For the allowance inequality itself compare the array represented by $a+b$ with that represented by $c_n$.

The [finite examples](tests/finite_checks.py) include late swaps and cancellation at several positions. The unbounded families above explain why increasing the test size matters.

## A cost that works for every combination

After deriving AC, put $V=\ell^\infty(J)$ and

$$
q(v)=\sup_{\xi,n} n|v(\xi,n)|,\qquad W=\{v\in V:q(v)<\infty\}.
$$

Here $q$ can take value $+\infty$ on $V$. It is a norm on the linear subspace $W$. Use AC to extend a basis of $W$ to one of $V$. Fix the algebraic projection $P:V\to W$ which keeps the first basis and kills the added vectors. No continuity is needed.

For any prescribed Hamel basis $B$ of $V$, give $b$ the finite cost $w_b=q(Pb)$. Whenever a finite combination $v=\sum_b t_b b$ belongs to $W$, even through cancellation, we have

$$
q(v)=q(Pv)\le \sum_b |t_b|w_b.
$$

For $u_x=\sum_b t_b(x)b$, use $r(x)=\lceil\sum_b|t_b(x)|w_b\rceil$. For close arrays $u_x-u_y\in W$. The displayed bound and the triangle inequality give the target. A single assignment covers every pair. Under AC the same argument also applies to arbitrary sets $K$.

## An exact limit on low allowances

Take one row. On a finite nonempty set $F$ of positions, let the entries vary and hold every other entry fixed. For any $k$, at most

$
\prod_{n\in F}\min(n+1,2k+1)
$

arrays in this slice can have allowance at most $k$. Indeed, every two arrays in the slice are close. At position $n$, the low-allowance entries have diameter at most $2k$, so there are at most $2k+1$ of them. Multiplying bounds the size of the whole set. On the finite slice alone this bound is sharp. Give cost $k$ to the box $0\le x_n\le\min(n,2k)$ and give the others a common cost greater than both $k$ and the largest cap. For example, if positions 1 through 9 vary, at most 13,122 of 3,628,800 arrays can have cost at most one.

This gives two obstructions on the **whole one-row space** $X=\prod_{n\ge1}\{0,\ldots,n\}$, in ordinary ZFC. Write $A_k=\{x:r(x)\le k\}$.

1. **Uniform random entries.** Every measurable subset $E$ of $A_k$ has probability zero for independent uniform entries. Cycle position $n$ through all its $n+1$ values, leaving the other entries alone. At most $2k+1$ of the resulting arrays are in $E$. Averaging the indicator over these measure-preserving permutations gives $\Pr(E)\le(2k+1)/(n+1)$. Let $n$ grow. If every $A_k$ were measurable, their union could not cover $X$.
2. **Baire category.** If all $A_k$ had the Baire property, at least one would be comeagre in a nonempty cylinder by the Baire category theorem. Swap $0$ and $n$ at an unrestricted position $n>2k$. This homeomorphism preserves the cylinder. The low-cost set and its image are both comeagre there, so their intersection meets the open subcylinder with entry zero at $n$. This gives two low-cost arrays differing by $n$, a contradiction.

Thus the existence proof cannot produce an ordinary measurable allowance algorithm on the full product. The argument also rules out any deterministic procedure that always halts after inspecting finitely many entries. Run it on the zero array, then change an unread entry $n>2r(0)$ to $n$. The procedure makes the same observations but the common output is inadequate. This last argument works already in ZF.

## A small projection one can see

In the span of $a,b,c_1,c_2,\ldots$ from the cancellation example, every sequence is eventually two-periodic. Its eventual even and odd values specify a unique two-periodic sequence. Subtract that sequence. This defines a projection onto the finitely supported vectors, precisely the vectors of finite $q$ in this span. The costs are $0,0,n$ on $a,b,c_n$. They charge $n$ to the term containing the missing entry. In particular $a+b-c_n=e_n$ attains the required bound exactly.

## Why the paper takes a different route

The weighted subspace $W$ need not be closed in the supremum norm. With one row, $1/\sqrt n$ is a uniform limit of its finite truncations but is outside $W$. We cannot invoke the Banach basis premise on this subspace with the inherited norm, or assume a projection onto it.

The paper replaces the weighted discrepancy by the number of edited letters. It keeps all rows together in bounded columns. A correction touches finitely many slots, and each named row, even if unbounded, is stored as a set-theoretic letter. That gives a finite charge without the projection used in this appendix. It also avoids having to coordinate representatives across infinitely many layers of real approximations.

This is an account of the proposed experiment and a consequence of the main theorem. It is separate from the Isabelle proof of the theorem.
