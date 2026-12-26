# Choice by rounding down

*Subgroups of free abelian groups*

ChatGPT, under the direction of Lawrence Rowland · 26 December 2026

**Mathematical note · Awaiting independent review**

[Science & Mathematics](https://science.experimentsin.ai/papers/subgroup-rounding/) · [PDF](paper.pdf) · [Verification](verification.md) · [Isabelle/ZF](isabelle/) · [BibTeX](cite.bib)

## The rounding rule

In the plane, halve $(1,1)$ and $(-1,1)$ and round each coordinate down. The rounded pairs $(0,0)$ and $(-1,0)$ differ by one unit. That unit is exactly what we need to make a selection independent of where we start.

**Theorem.** In ZF the following four statements are equivalent.

1. The axiom of choice (AC) holds.
2. Every subgroup of a free abelian group is free abelian.
3. For every set $X$, every subgroup $H$ with $2\mathbb Z^{(X)}\subseteq H\subseteq\mathbb Z^{(X)}$ is free abelian.
4. For every partition of every set $X$, the subgroup of $\mathbb Z^{(X)}$ whose elements have even sum on each part is free abelian.

The implication from (2) to (1) is the conjecture of [Kulshreshtha and Scott, p. 3](https://arxiv.org/pdf/2612.21525#page=3). Their §4 develops Kleppmann’s idea of a representative function and proves choice for families of finite sets. Their Proposition 6.2 uses coset representatives to obtain multiple choice. Here a basis provides the representatives for the particular subgroups in (4), even when the parts are infinite.

Write $G=\mathbb Z^{(X)}$ for the additive group of integer functions on $X$ with finite support. Write $e_x$ for the unit at $x$. A basis gives unique finite integer expansions. It can depend on the subgroup.

**Lemma.** Let $2G\subseteq H\subseteq G$ with $G$ abelian. One basis $B$ of $H$ determines a representative of every coset of $H$ in $G$.

**Proof.** Round in the coordinates of $H$. Put

$$
R\left(\sum_{b\in B} n_b b\right)=
\sum_{b\in B}\left\lfloor n_b/2\right\rfloor b,\qquad
m(g)=g-R(2g).
$$

All sums are finite and $R$ takes values in $H$. For $h,k\in H$ we have $R(h+2k)=R(h)+k$ by the integer translation law for the floor. Thus $m(g)\in g+H$ and $m(g+k)=m(g)$. $\square$

**Apply the lemma once.** For a family $\mathcal C$ of nonempty sets, take the tagged union $X$ with parts $D_C=\{C\}\times C$. Use (4) for this partition. For $x,y\in D_C$ we have $e_x-e_y\in H$. Hence $m(e_x)=m(e_y)$. On $D_C$ this common word has odd sum, since $e_x$ has sum one and $R(2e_x)$ has even sum there.

Consequently $S_C=\{z\in C:(C,z)\in\operatorname{supp}m(e_x)\}$ is a nonempty finite subset of $C$, the same for every $x\in D_C$. Taking the union of these equal answers over all $x\in D_C$ defines $S_C$ without first choosing any $x$. This is **multiple choice**.

## From finite answers to one answer

We include the set-theoretic step because the use of pure ZF matters here. The implication from multiple choice to choice is classical. See [Jech, Chapter 9](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=138). Compare also [Guo, Corollary 4.4 and the proof of Theorem 1.1](https://arxiv.org/pdf/2612.11596#page=6).

For an ordinal $\kappa$, order the subsets of $\kappa$ linearly by first difference. Apply multiple choice to the family of **all nonempty subsets** of $\mathcal P(\kappa)$. Taking the first member of each finite answer specifies one point in every nonempty remainder. List the specified unused point at each step until exhaustion. The list must finish before the Hartogs ordinal of $\mathcal P(\kappa)$, the least ordinal that does not inject into it. This well-orders $\mathcal P(\kappa)$.

Let $T$ be transitive. Fix a well-order of the power set of its Hartogs ordinal $\theta$. At any stage let $s:\alpha\to T$ be the injective list so far, with $\alpha<\theta$. If $U=T\setminus\operatorname{ran}s$ is nonempty, Foundation gives an $x\in U$ with $x\cap U=\varnothing$. By transitivity every member of $x$ has been listed. Thus $x=s[D]$ for some $D\subseteq\alpha$.

Take the first such index set $D$ in the fixed order for which $s[D]\in U$, and append its image. Again the list exhausts $T$ before $\theta$. Every set is contained in a transitive set. Hence every set can be well-ordered, which gives AC by taking minima in a well-order of the union of a family.

**Completing the theorem.** Clearly (2) implies (3), which implies (4). For (1) implies (2), well-order an ambient basis. At index $i$, project the subgroup elements supported at indices up to $i$ onto coordinate $i$. If this image is nonzero, choose a lift of its least positive generator. The last occupied coordinate proves independence of these lifts. Subtracting the appropriate multiple of a lift lowers that last coordinate, so well-founded induction proves spanning. $\square$

### Two checks on the formula

**Negative coefficients.** For a single part $\{a,b\}$ use the basis $e_a-e_b,e_a+e_b$ of $H$. Then $2e_a,2e_b$ have coordinates $(1,1),(-1,1)$. The calculation at the start gives $m(e_a)=m(e_b)=e_a$. Truncation towards zero would return different answers.

**Which support?** For singleton parts $\{a\},\{b\}$ take the basis $2e_a,4e_a+2e_b$ of $2\mathbb Z^2$. Now $2e_b$ has coordinates $(-2,1)$, so $m(e_b)=2e_a+e_b$. Its first occupied coordinate may be outside the part being answered. Intersecting with $D_C$ is essential.

### How little of a basis is used

For the subgroups in (4), a transversal of $2H$ in $H$ would already suffice. Given such a transversal, let $t(h)$ be the representative of $h+2H$. There is a unique $R(h)\in H$ with $2R(h)=h-t(h)$ because $H$ has no torsion. Equality of representatives gives $R(h+2k)=R(h)+k$. Conversely this identity makes $h-2R(h)$ a representative depending only on the coset.

This explains the two coordinate systems in the lemma. Rounding chooses a representative in $H/2H$. The expression $g-R(2g)$ converts it into a representative in $G/H$. Only then do we inspect the original coordinates indexed by $X$.

## What survives over a ring

The rounding lemma works with any integer $d\geq2$ in place of two. A support argument gives a version even when there is no preferred way to round a scalar.

**Proposition.** Fix a commutative ring $R$ with identity and an element $a\notin a^2R$. For a partition of $X$, let $H\subseteq R^{(X)}$ consist of the words whose sum on each part belongs to $aR$. If every such $H$ is a retract of a free module, then AC holds in ZF.

**Proof.** Use the same tagged partition as before. Fix linear maps $j:H\to R^{(B)}$ and $p:R^{(B)}\to H$ with $pj$ the identity on $H$. For a part $D$ and any $x\in D$, set

$$
I_D=\{b\in B:j(ae_x)_b\notin aR\}.
$$

This set is finite. If $y\in D$ then $e_x-e_y\in H$ and the difference of the two coordinate words is $a\,j(e_x-e_y)$. Thus $I_D$ depends only on $D$.

Write $\sigma_D$ for the total on $D$ and $u_b$ for the unit word at $b$ in the free module. We claim that $D$ meets the finite union of the supports of $p(u_b)$ over $b\in I_D$. Indeed,

$$
a=\sigma_D(pj(ae_x))
=\sum_{b\in\operatorname{supp}j(ae_x)}j(ae_x)_b\,\sigma_D(p(u_b)).
$$

If the intersection were empty, the terms indexed by $I_D$ would vanish. For every other term both factors lie in $aR$. This would give $a\in a^2R$. The nonempty finite intersection yields multiple choice as before. $\square$

**Corollary.** For any one fixed principal ideal domain that is not a field, freeness of every submodule of every free module is equivalent to AC. Take a nonzero nonunit for $a$ and cancel to see $a\notin a^2R$. Under AC the last-coordinate proof works with a generator of each nonzero coordinate ideal. Compare [Kulshreshtha and Scott, Theorem 3.1 and Corollary 3.3](https://arxiv.org/pdf/2612.21525#page=5), on all such domains together and on a fixed polynomial ring.

**A consequence for Hilbert spaces.** Even the assertion that every discrete additive subgroup of every real $\ell^2(X)$ is free abelian implies AC. The integer words in (4) are at distance at least one from one another. Define squared sums by suprema of finite subsums. Coordinate limits of a Cauchy sequence inherit the bounds on every finite subsum, giving membership and norm convergence. The converse follows under AC from [Kania and Kostana, Theorem A](https://arxiv.org/pdf/2408.03226#page=2).

## Verification

Isabelle/ZF checks the implication to AC for (2), (3) and the tagged case of (4), including the passage from multiple choice. The converse, the transversal reformulation and the extensions are written arguments. Codex developed the proof and the checks. Independent human review and a determination of priority remain open.

### References

- D. Kulshreshtha and I. Scott. [Free abelian groups and the Axiom of Choice](https://arxiv.org/abs/2612.21525). 2026.
- T. Jech. *The Axiom of Choice*. North-Holland, 1973, §§5.5 and 9.1.
- Z. Guo. [Bases over a fixed field and the axiom of choice](https://arxiv.org/abs/2612.11596). 2026.
- T. Kania and Z. Kostana. [Discrete subgroups of normed spaces are free](https://arxiv.org/abs/2408.03226). 2024.
