# Planar mountain passes at fixed height distribution

*A sharp Osgood threshold*

Lawrence Rowland · Experiments in AI · 21 December 2026

**Draft 1 · Not reviewed** · Written with GPT-6

[Typeset PDF](paper.pdf) · [Verification](verification.md) · [TeX source](paper.tex) · [Cite](cite.bib)

**Question.** Two specified summits stand at height one. Suppose we know the area of ground above every height. How far can the pass joining the summits move in height while all those areas and the positions of both peaks and the pass stay fixed?

![The two branches merge at one quarter on the left and three quarters on the right.](passes.png)

Two possible merger trees for the uniform height law. At the dashed level half the disc is above water in each case. On the left the peaks stand on separate islands. On the right a path joins them above water. The horizontal spacing is schematic.

**Abstract.** For a planar $`C^1`$ function whose gradient has concave modulus $`\omega`$, the integral $`\int_0^1\,\mathrm{d} r/\omega(r)`$ gives a sharp boundary. If it diverges, the value distribution has infinite symmetric density at every interior pass, even without an isolated critical point. We give a lower bound of optimal order. At fixed distribution such a pass cannot vary continuously through an interval.

If the integral converges, a single pass can take every height strictly between zero and one under the uniform law. More generally, on a disc we realise any finite binary merger tree with prescribed distinct merger heights, fixed critical sites and smooth positive allocations of area to the branches. The construction gives an isolated saddle of exactly constant local area density and needs no additional extrema.

**Draft status.** Lawrence Rowland initiated and directed the study. GPT-6 developed the mathematical arguments, drafted the text and wrote the checks. The proofs have not received independent human review.

## 1. Pass heights and area

On the closed unit disc $`D`$ let $`m=\,\mathrm{d} x\,\mathrm{d} y/\pi`$ and $`\mu_f=f_*m`$. Thus $`\mu_f(E)=m\{f\in E\}`$ for Borel $`E`$. Two functions are equimeasurable when these measures agree, equivalently when all their superlevel areas agree. For distinct interior points $`P,Q`$ define

```math
b_f(P,Q)=\sup_{\gamma:P\leadsto Q}\min_{x\in\gamma} f(x),
   \qquad
   B_f(s,\varepsilon)=\frac{\mu_f((s-\varepsilon,s+\varepsilon))}{2\varepsilon}.
```

Paths are continuous in $`D`$. Call $`s=b_f(P,Q)`$ an *interior pass* if $`s<\min(f(P),f(Q))`$ and $`s\notin f(\partial D)`$. No optimal path is assumed to exist.

Let $`\omega`$ be continuous, nondecreasing and concave on $`[0,1]`$, with $`\omega(0)=0,\ \omega(1)=1`$. For $`C^{1,\omega}`$ functions we require $`|\nabla f(x)-\nabla f(y)|\le M\omega(|x-y|)`$ at distances at most one, for some $`M<\infty`$. Put $`I_\omega=\int_0^1\,\mathrm{d} r/\omega(r)`$, the Osgood integral.

**Theorem 1.** If $`I_\omega=\infty`$, every interior pass of a $`C^{1,\omega}`$ function satisfies $`B_f(s,\varepsilon)\to\infty`$ as $`\varepsilon\downarrow0`$. At fixed law all possible interior passes belong to one Lebesgue null set. On any connected family in the uniform norm with that law, $`b_f(P,Q)`$ is constant if it remains an interior pass.

### Prescribing the mergers

Take a rooted full binary tree with $`n\ge2`$ named leaves at height 1. Give the internal vertices distinct heights in $`(0,1)`$, increasing towards the leaves. Descending through such a height joins the two child components, with equality included. An ordinary topological saddle of height $`s`$ is locally equivalent to $`s+x^2-y^2`$ by a homeomorphism of the domain.

**Theorem 2.** If $`I_\omega<\infty`$, assign the $`2n-1`$ vertices to any distinct interior sites. Choose smooth $`p_i>0`$ on $`[0,1]`$ with $`\sum_i p_i=1`$. There exists $`f:D\to[0,1]`$ in $`C^{1,\omega}`$, smooth off its saddles and equal to $`1-|x|^2`$ near the boundary, with precisely these critical sites. Its strict peaks and topological saddles realise the given tree and heights. For each component $`C`$ of $`\{f\ge t\}`$, $`0\le t\le1`$, with leaf set $`B`$,

```math
f_*(m|_C)(\,\mathrm{d} z)=\chi_{[t,1]}(z)\sum_{i\in B}p_i(z)\,\mathrm{d} z. \tag{1}
```

In particular $`\mu_f`$ is uniform on $`[0,1]`$. For fixed tree, order, sites and weights, the functions can be chosen continuously in $`C^1`$ as the merger heights vary, with locally uniform $`C^{1,\omega}`$ bounds.

For the constructed functions $`b_f(P_i,P_j)`$ is the height of the lowest common ancestor. Section 9 produces path connected closed superlevel components, a property preserved by the subsequent changes of coordinates.

## 2. What the two theorems distinguish

**One pass.** On taking $`n=2`$ and $`p_1=p_2=1/2`$, every $`s\in(0,1)`$ is possible for the same two peaks and the same saddle site under the uniform law. For $`s=1/4`$ the set above $`1/2`$ has two components of area $`1/4`$ each. For $`s=3/4`$ it has one of area $`1/2`$. Theorem 1 forbids even a single interior pass under this law when $`I_\omega=\infty`$.

**Scope of the obstruction.** With divergent integral the obstruction is a restriction on the set of possible heights. A singular law can have many levels of infinite density. Theorem 1 alone does not determine which of them, if any, can be passes.

**Endpoint.** The integrals for $`r`$ and $`r(1+\log(1/r))`$ diverge. For a convergent example take

```math
\omega_*(r)=r(1+\tfrac14\log(1/r))^2,\qquad I_{\omega_*}=4.
```

Differentiating verifies monotonicity and concavity. This modulus is $`O_\alpha(r^\alpha)`$ for each $`0<\alpha<1`$, so the same examples belong to all those Hölder classes at once. Here and below $`C^{1,\alpha}`$ refers to Hölder continuity of the gradient.

### Relation to previous work

The local shape of the critical set at a mountain pass is a classical variational question [1]. Here a short topological argument locates a critical point whose level meets every small surrounding circle. The logarithmic density singularity at a smooth nondegenerate planar saddle is classical [2]. López de Medrano and Pérez Esteva [3] read critical levels from the area function for stable surface functions. Vũ Ngọc [4] distinguishes hyperbolic critical values by divergent limiting spectral density. Theorem 1 is a direct area estimate without a Morse or isolation hypothesis.

Izosimov, Khesin and Mousavi [5] classify simple Morse functions on closed symplectic surfaces using measured Reeb graphs. Their compatible measures have logarithmic behaviour at trivalent vertices. Kirillov [6] treats surfaces with boundary. Izosimov and Khesin [7] shift mass between branches at fixed critical heights, preserving all total moments, hence the law on a compact range. Theorem 2 permits the heights themselves to vary.

**A close precursor.** Yao and Zlatoš [8] and Elgindi and Zlatoš [9] normalise the periods of square-cell flows. As shown in Section 13, the latter construction already yields an isolated Hölder-gradient saddle with constant local area density. The issue here is retaining an arbitrary prescribed modulus with $`I_\omega<\infty`$, smoothness off the saddle and a quadratic outer collar, so that the saddle can replace one in a larger surface.

Sections 3–4 prove the obstruction and its sharp order. Sections 5–8 construct the local model. Sections 9–12 realise a prescribed tree and transport its area.

## 3. A level on every small circle

**Circle lemma.** If $`s=b_f(P,Q)`$ is an interior pass of $`f\in C^1(D)`$, there is an interior point $`x_*`$ with $`f(x_*)=s`$ and $`\nabla f(x_*)=0`$ such that every sufficiently small circle about $`x_*`$ contains a point of level $`s`$.

*Proof.* For $`j\ge1`$ let $`K_j`$ be the component of $`\{f\ge s-1/j\}`$ containing $`P`$. The definition of $`s`$ puts $`Q`$ in each $`K_j`$. The sets $`K_j`$ are compact, connected and nested, hence $`K=\bigcap_j K_j`$ is compact and connected, contains both endpoints, and lies in $`\{f\ge s\}`$.

Let $`\mathcal{U}`$ be the component of $`\{f>s\}`$ containing $`P`$. This relatively open superlevel set is locally path connected, so $`\mathcal{U}`$ is relatively open and path connected. We have $`Q\notin\overline{\mathcal{U}}`$. Otherwise a small relative neighbourhood of $`Q`$ in $`\{f>s\}`$ would place $`Q`$ in $`\mathcal{U}`$, and a compact path in $`\mathcal{U}`$ would improve $`s`$.

For each $`j`$ take a finite chain in $`K`$ from $`P`$ to $`Q`$ with steps shorter than $`1/j`$. The points reachable by such chains form a relatively open and closed subset of $`K`$. Mark the last node in $`\overline{\mathcal{U}}`$ and its successor. Along a subsequence both converge to one $`x_*\in\overline{\mathcal{U}}\setminus \mathcal{U}`$. Then $`f(x_*)=s`$ and $`x_*`$ is interior by the boundary assumption.

If $`x_*`$ were regular, a coordinate box there would have a connected positive side meeting $`\mathcal{U}`$. In a smaller box the entire closed positive side would therefore belong to $`\overline{\mathcal{U}}`$, contradicting the successors in $`K\setminus\overline{\mathcal{U}}`$.

Choose $`R`$ smaller than the distances from $`x_*`$ to $`P,Q,\partial D`$. For $`0<r<R`$, connectedness implies that $`\mathcal{U}`$ meets the circle of radius $`r`$. The chain tails from the successors to $`Q`$ stay outside $`\overline{\mathcal{U}}`$. Their first nodes at distance at least $`r`$ have a limit point on the circle outside $`\mathcal{U}`$, since the mesh tends to zero. If the circle avoided level $`s`$, connectedness would put it entirely in $`\mathcal{U}`$. □

### Proof of Theorem 1

Write $`U(r)=\int_0^r\omega(v)\,\mathrm{d} v`$ and $`r_h=U^{-1}(h)`$ for $`0\le h\le U(1)`$. Use $`M\ge1`$ in the gradient estimate and $`R<1`$ as in the lemma. On each circle of radius $`r<R`$ the gradient has norm at most $`M\omega(r)`$. From a point of level $`s`$ travel either way along the circle a distance up to $`\min(\pi r,\varepsilon/(M\omega(r)))`$. Apart from endpoints the arcs stay in the band. Polar integration gives

```math
B_f(s,\varepsilon)\ \ge\ \frac1\pi\int_0^R\min\!\left(\frac{\pi r}{\varepsilon},\frac{1}{M\omega(r)}\right)\,\mathrm{d} r
 \ \ge\ \frac1{\pi M}\int_{r_\varepsilon}^{R}\frac{\,\mathrm{d} r}{\omega(r)} .          \tag{2}
```

Indeed $`r\omega(r)\ge U(r)\ge\varepsilon`$ for $`r\ge r_\varepsilon`$, and we take $`r_\varepsilon<R`$. The last integral tends to infinity when $`I_\omega=\infty`$.

A finite Borel measure on the line has finite symmetric density almost everywhere by Lebesgue differentiation. Hence all possible interior passes at that law lie in a single null set. Taking path minima and then suprema gives $`|b_f(P,Q)-b_g(P,Q)|\le\|f-g\|_\infty`$. A connected subset of a null set in the line is a singleton if nonempty. □

## 4. Order of the area bound

**Proposition.** When $`I_\omega=\infty`$, the order in (2) is optimal even for a single saddle joining two strict peaks. Constants can depend on the function. Specifically there is such a function with

```math
B_f(s,\varepsilon)\ \lesssim\ 1+
                       \int_{r_\varepsilon}^{1}\frac{\,\mathrm{d} r}{\omega(r)}.       \tag{3}
```

Here $`A\lesssim B`$ means $`A\le cB`$ with a constant independent of the small scale under discussion.

*Proof.* First use the local saddle $`V(r,\phi)=U(r)\cos(2\phi)`$ in polar coordinates, putting $`V(0)=0`$. Concavity gives $`r\omega(r)/2\le U(r)\le r\omega(r)`$ and $`\omega(r)\ge r`$. On the punctured disc $`V`$ is locally $`C^{1,1}`$, since a concave function is locally Lipschitz in the interior of its interval. The gradient is $`O(\omega(r))`$, and the Hessian is $`O(\omega(r)/r)`$ almost everywhere by $`0\le r\omega'(r)\le\omega(r)`$. In the region of radius at least $`d>0`$ these estimates bound the gradient variation along a segment there by $`C\omega(d)/d`$ times its length. One may use local mollification of the gradient and pass to the limit on the segment. The two cases in Section 8 now give $`C^{1,\omega}`$ at and across zero.

For $`r\le r_\varepsilon`$ the full inner disc costs $`O(r_\varepsilon^2/\varepsilon)=O(1)`$ in the band average. Above that radius the angular length with $`|V|<\varepsilon`$ is $`4\arcsin(\varepsilon/U(r))\le2\pi\varepsilon/U(r)`$. The remaining contribution is bounded by a constant times $`\int_{r_\varepsilon}^1 r\,\mathrm{d} r/U(r)`$, proving the required order locally.

### Realising an interior pass

Use Section 9's two-peak model before its saddle replacement. In a small quadratic disc, in rescaled coordinates, replace $`r^2\cos(2\phi)`$ by a positive constant times $`V`$ near zero. Use the interpolation in (10) with $`W=U(r)`$ and $`K=4/\rho`$. Its radial coefficient remains strictly increasing. The resulting saddle has the same connections and the same critical height. Away from the centre, finitely many regular height charts cover the rest of this level, contributing a bounded band average. The two peaks and the boundary are separated from the pass in height.

Fixed changes of scale only replace $`\varepsilon`$ by $`a\varepsilon`$ for some $`a>0`$ in the lower integration limit and multiply the bound by constants. Since $`U(r)/r`$ is nondecreasing, $`r_{a\varepsilon}\ge\min(1,a)r_\varepsilon`$. The possible excess is bounded by $`|\log a|`$, using $`\omega(r)\ge r`$. □

For a Lipschitz gradient the sharp order is $`\log(1/\varepsilon)`$. For $`\omega(r)=r(1+\log(1/r))`$ it is $`\log\log(1/\varepsilon)`$. In both examples $`r^2/2\le U(r)\le r`$ suffices to compare the logarithms.

## 5. A saddle of constant value density

**Local lemma.** If $`I_\omega<\infty`$, there is a $`C^{1,\omega}`$ function $`F_*`$ on the unit disc, smooth off zero, equal to $`x^2-y^2`$ near the boundary and equivalent to it by a homeomorphism fixed near the boundary. The function is even in each coordinate. Zero is the only critical point. On every sufficiently small concentric disc the image of planar area under $`F_*`$ has constant positive density near zero. Each horizontal lobe supplies exactly half of the positive-level density. The analogous assertion holds for the vertical lobes at negative levels.

**Radial scale.** We may make $`\omega`$ smooth for $`r>0`$. Average $`\omega(ur)`$ against a smooth probability density compactly supported in $`1/2<u<1`$, then normalise at 1. This gives smoothness by a change of variable. Concavity and monotonicity persist, and the original and new moduli differ by at most a factor of two. Write

```math
U(r)=\int_0^r\omega(u)\,\mathrm{d} u,\quad J(r)=\int_0^r\frac{u}{U(u)}\,\mathrm{d} u,\qquad
 r_h=U^{-1}(h),\quad A(h)=r_h^2.
```

We have $`r\omega(r)/2\le U(r)\le r\omega(r)`$, so $`J(1)<\infty`$.

![Saddle levels for the square root modulus and a plot of the squared radius ratio with mean 21.](sector.png)

Actual level curves in the small disc for $`\omega(r)=\sqrt r`$, before the outer interpolation. Horizontal lobes are positive. Each plotted level has magnitude $`0.006,0.019,0.037`$ or $`0.060`$ times $`U(\rho)`$. The graph shows $`Q/A`$ from Section 6. Its mean determines the area.

**Angular design.** Work in polar coordinates. Use the sign of $`\cos(2\phi)`$, with zero on the diagonals. In each of the four lobes reserve a sector of width $`\ell=\pi/16`$ centred on its axis. Each remaining flank has length $`L=\pi/4-\ell/2=7\pi/32`$ in angle. On a flank put the absolute height equal to $`U(r)d/L`$, where $`d`$ is angular distance from the adjacent diagonal.

On an axial sector let $`v\in[0,1]`$ be its affine angular coordinate. Prescribe the squared radius at absolute height $`h`$ by $`r^2=Q(h,v)`$. We need increasing radii and agreement with the flank formula at the two seams. First we determine the required mean of $`Q`$.

## 6. The exact area balance

Take $`\rho=1/64`$ and work before any rescaling of height. In the disc $`r<\rho`$ the area of the four positive flanks between heights zero and a small $`h>0`$ is

```math
4L\left(\tfrac12 A(h)+h\int_{r_h}^{\rho}\frac{r}{U(r)}\,\mathrm{d} r\right).
```

Indeed each flank is included in full up to $`r_h`$ and in the fraction $`h/U(r)`$ beyond it. The two positive axial sectors add $`\ell\langle Q\rangle`$, where $`\langle Q\rangle=\int_0^1 Q(h,v)\,\mathrm{d} v`$. Thus the exact target $`4LJ(\rho)h`$ calls for

```math
\langle Q\rangle=B(h):=\frac{4L}{\ell}\big(hJ(r_h)-A(h)/2\big).            \tag{4}
```

The same formula works below zero. Since $`U(r)/r`$ is increasing, $`r/U(r)\ge r_h/h`$ on $`(0,r_h]`$, so $`hJ(r_h)\ge A`$. Differentiating (4), the endpoint terms cancel. For $`0<h\le1/8`$,

```math
B\ge7A,\quad hB'=B+7A,\quad
 1\le\frac{hA'}A=\frac{2h}{r_h\omega(r_h)}\le2,\quad
 1\le\frac{hB'}B\le2.                                           \tag{5}
```

Also $`|h^2A''|\lesssim A`$ by $`0\le r\omega'(r)\le\omega(r)`$, and $`|h^2B''|\lesssim B`$. For instance, $`A'=2r_h/\omega(r_h)`$ and $`h B''=7A'`$. Both $`A`$ and $`B`$ tend to zero. Implicit constants below are independent of $`h,v`$.

### Matching the flanks without losing the mean

Put $`e=\min(v,1-v)`$. Use a smooth $`\tau\in[1,2]`$ equal to $`1+\ell e/L`$ for $`e\le1/8`$. Let $`\lambda`$ be the fourth power of a smooth cutoff in $`[0,1]`$, equal to one for $`e\le1/16`$ and zero for $`e\ge1/8`$. Choose a smooth $`0\le\beta\le2`$ supported in $`e\ge1/8`$ with mean one, by normalising a cutoff equal to one for $`e\ge1/4`$. Use reflection-symmetric choices. Set

```math
A_\tau=A(h/\tau(v)),\quad
 Q_0=\left(\frac{\lambda}{A_\tau}+\frac{1-\lambda}{B}\right)^{-1},
 \qquad E=B-\langle Q_0\rangle,\quad Q=Q_0+\beta E.                         \tag{6}
```

Then $`A_\tau\le Q_0\le B`$, $`0\le E\le B/4`$ and (4) holds. Near the seams $`Q=A_\tau`$ exactly, so the height continues the linear angular rule $`U(r)(1+\ell e/L)`$.

Differentiate the reciprocal in (6). With $`p=\lambda Q_0/A_\tau\in[0,1]`$, this gives

```math
\frac{h(Q_0)_h}{Q_0}=p\frac{h\partial_h A_\tau}{A_\tau}+(1-p)\frac{hB'}B\ \in[1,2].
```

 Consequently $`0\le (Q_0)_h\le2B'`$, and $`|E'|\le B'/4`$ because $`Q_0=B`$ away from the outer quarter of the sector. On the support of $`\beta`$, $`B\le Q\le3B/2`$ and $`B'/2\le Q_h\le3B'/2`$. Everywhere,

```math
1/3\le hQ_h/Q\le3.                            \tag{7}
```

## 7. The gradient through the centre

The squared radii in (6) tend uniformly to zero. At $`h=1/8`$, $`Q\ge A(h/2)\ge(1/16)^2`$ since $`U(r)\le r`$. For $`0<r\le2\rho`$, (7) therefore defines a unique smooth height $`h=H(r,v)`$ by $`Q(h,v)=r^2`$. For small enough $`h`$ all sector radii are below $`\rho`$, as required in (4). Let $`S`$ denote the signed function on $`r\le2\rho`$, including the flanks.

**The issue at a narrow transition.** The ratio $`B/A`$ may be unbounded, so estimates for a fixed power of $`r`$ would not suffice. Write $`\partial_a=h\partial_h`$, $`N=1/Q`$ and $`\xi=(Q/A)^{1/4}`$. Since $`A(h)/4\le A(h/2)\le Q`$, $`\xi`$ is bounded below. We claim

```math
\begin{aligned}
 |\partial_a N|+|\partial_a^2N|&\lesssim N,\\
 |N_v|+|\partial_a N_v|&\lesssim N\xi,\qquad
 |N_{vv}|\lesssim N\xi^2.
\end{aligned}\tag{8}
```

For $`e<1/8`$, $`N=\lambda/A_\tau+(1-\lambda)/B`$. By (5) and the second derivative bounds, every derivative of $`1/A_\tau`$ of order at most two in $`a,v`$ is $`O(1/A)`$, since $`A_\tau`$ lies between $`A/4`$ and $`A`$. The fourth power gives $`|\lambda'|\lesssim\lambda^{3/4}`$, $`|\lambda''|\lesssim\lambda^{1/2}`$. Use $`N\ge\lambda/A`$ to bound the first angular terms by $`O(A^{-1/4}N^{3/4})`$ and the second by $`O(A^{-1/2}N^{1/2})`$. This proves (8) there. The same radial calculation for $`1/Q_0`$ gives $`|\partial_a^j Q_0|\lesssim Q_0`$, $`j\le2`$, so $`|\partial_a^j E|\lesssim B`$. Where $`e\ge1/8`$, apply these bounds directly to $`Q=B+\beta E`$. All the left sides of (8) are then $`O(N)`$.

### Inverting the radius

With $`a=\log h,\ b=\log r`$, write $`P(a,v)=\log Q(\exp a,v)`$. By (7)–(8), $`P_a\ge1/3`$, $`|P_{aa}|\lesssim1`$, $`|P_v|+|P_{av}|\lesssim\xi`$, $`|P_{vv}|\lesssim\xi^2`$. Twice differentiating $`P(a(b,v),v)=2b`$ gives

```math
|a_b|+|a_{bb}|\lesssim1,\qquad
 |a_v|+|a_{bv}|\lesssim\xi,\qquad |a_{vv}|\lesssim\xi^2 .
```

For example $`a_v=-P_v/P_a`$, $`a_b=2/P_a`$ and

```math
a_{vv}=-\frac{P_{vv}+2P_{av}a_v+P_{aa}a_v^2}{P_a},
 \qquad a_{bv}=-\frac{(P_{av}+P_{aa}a_v)a_b}{P_a}.
```

Since $`H=\exp a`$ and $`v`$ is affine in angle, the polar derivatives of $`H`$ of log-radius and angular orders $`i,j`$ with $`1\le i+j\le2`$ are bounded by a constant times $`h\xi^j`$. The operators $`r\partial_x,r\partial_y`$ are bounded smooth angular combinations of $`\partial_b,\partial_v`$. Applying them once and twice yields

```math
r|\nabla H|+r^2|D^2H|\lesssim h(1+\xi^2)
 \lesssim h r/r_h\lesssim r\omega(r).                                \tag{9}
```

Here $`\xi^2=r/r_h`$, $`r_h\le2r`$, and $`\omega(2r)\le2\omega(r)`$. This estimate is uniform even if $`Q/A`$ grows without bound.

## 8. Fitting the saddle into a disc

**Completing the local lemma.** On the flanks, (9) follows directly from $`U'=\omega`$ and $`r\omega'\le\omega`$. The signed angular formula is linear through each diagonal, and the seam formulas agree on neighbourhoods. Also $`|S|\le2U(r)`$, since $`Q\ge A_\tau`$. Thus $`S(0)=0`$ gives a differentiable extension with zero gradient, continuous by (9).

For points a distance $`d`$ apart, if the smaller radius is at most $`2d`$, the gradient size bound gives a difference $`O(\omega(d))`$. Otherwise the segment stays at radius at least $`d`$. The Hessian bound and monotonicity of $`\omega(r)/r`$ give the same conclusion by integration along the segment. Hence $`S\in C^{1,\omega}`$.

### A radial change preserving every level

Put $`W=S/\cos(2\phi)`$. The ratio extends smoothly through the diagonals at $`r>0`$, with value $`U(r)/(2L)`$. It is positive and strictly increasing in $`r`$, with $`W_r>0`$, by (7) and the flank formula. It satisfies $`W\le4U(r)`$. Indeed, on a flank $`\sin(2d)\ge4d/\pi`$, and in an axial sector $`|\cos(2\phi)|\ge\cos\ell>1/2`$.

Take $`K=4/\rho`$, and a smooth increasing cutoff $`\chi(r)`$ from zero on $`r\le\rho`$ to one on $`r\ge2\rho`$. Put

```math
W_*=(1-\chi)W/K+\chi r^2,\qquad
   F_*(r,\phi)=W_*(r,\phi)\cos(2\phi),                            \tag{10}
```

using just $`W_*=r^2`$ outside $`2\rho`$. On the transition annulus $`W/K\le r^2`$, so $`(W_*)_r>0`$. Off the diagonals the radial derivative of $`F_*`$ is nonzero. On the diagonals away from zero the angular derivative is nonzero.

The map $`(r,\phi)\mapsto(\sqrt{W_*},\phi)`$ extends continuously at the centre, is strictly increasing onto each radius and is fixed near the outer boundary. It is a homeomorphism by compactness. Pulling back $`x^2-y^2`$ by it gives exactly $`F_*`$. Thus no new components or critical points have been introduced.

For each $`0<R\le\rho`$, repeat (4) with outer radius $`R`$, taking $`h`$ small enough that every sector radius is below $`R`$. By (10) the resulting density of ordinary area near zero is $`4LKJ(R)`$. Symmetry assigns half to each lobe of the relevant sign. □

**Cutoffs for later use.** For a smooth radial cutoff equal to one near zero, take out the full disc of radius $`R`$ inside that region. On the remaining compact annulus the zero rays satisfy $`|\partial_\phi F_*|=2W_*>0`$. For all small signed heights $`z`$ there are four smooth angle functions $`\phi_j(r,z)`$ and no other solutions, by compactness. Integrate the cutoff times $`r/|\partial_\phi F_*(r,\phi_j)|`$ in $`r`$ and sum over $`j`$. This adds a smooth density through zero. Half the total smoothly extends the contribution of either positive lobe from above, by half-turn symmetry.

## 9. A model of any prescribed tree

**Proof of Theorem 2.** Order the two children at every vertex temporarily. Place the $`n`$ peaks in the resulting leaf order on $`y=0,\ |x|<1/4`$, leaving one mark in each gap. An internal vertex corresponds to the gap separating its two successive leaf blocks. Write $`a_j`$ for the gap marks and $`s_j`$ for their prescribed heights. The lowest intervening gap between two leaves represents their lowest common ancestor.

Let $`c>0`$ be less than one eighth of every successive difference among the ordered heights, including 0 and 1. Choose a smooth $`g(x)`$ with exactly the indicated extrema on the diameter and local forms given by

```math
1-c(x-b_i)^2\quad\text{at peak } b_i,\qquad
 s_j+c(x-a_j)^2\quad\text{at gap }a_j.
```

Use $`g=c(1-x^2)`$ when $`|x|\ge1/2`$ and $`g\ge c(1-x^2)`$ throughout. To construct $`g`$ between consecutive marks integrate a positive speed with the appropriate sign. Near the ends prescribe $`2c`$ times distance to the end, blend into a small positive speed, and add a nonnegative interior bump to achieve the exact height change. The bound on $`c`$ leaves room for the bump. On each outer flank, interpolate from the last peak parabola to $`c(1-x^2)`$ by a monotone cutoff from $`|x|=1/4`$ to $`1/2`$. Both functions decrease outwards there and the lower one is the target.

For a smooth even cutoff $`\psi`$, decreasing weakly from one near zero to zero for $`|y|\ge1/2`$, put

```math
F_0(x,y)=c(1-x^2-y^2)+\psi(y)\big(g(x)-c(1-x^2)\big).
```

It equals $`c(1-x^2-y^2)`$ near the boundary. Its height strictly decreases away from the diameter on each vertical fibre. Its only critical points are the indicated marks, and each superlevel retracts vertically to its part of the diameter. This proves the tree assertion for $`F_0`$, including its merger heights.

### Replacing all the saddles

Choose disjoint discs of fixed small radius $`\sigma`$ about the gap marks where $`F_0=s_j+c(X^2-Y^2)`$ in centred coordinates. Inside the $`j`$-th disc replace this by

```math
s_j+c\sigma^2 F_*(X/\sigma,Y/\sigma).      \tag{11}
```

Call the result $`F`$. The local homeomorphisms in Section 8 glue to a homeomorphism equal to the identity off these discs and fixing the marks. Thus the tree is unchanged. The function $`F`$ is smooth except at the saddles and belongs to $`C^{1,\omega}`$. The only remaining task is to give each branch the required share of area.

## 10. Prescribing the area on each branch

At a regular height $`z`$ a superlevel component carries a block $`B`$ of leaves. Call the density of area in its thin level slices the *branch density*. On intervals free of mergers the slices are unambiguously assigned by this block. We will construct a smooth positive weight $`w`$ so that the branch density of $`w\,m`$ is $`p_B(z)=\sum_{i\in B}p_i(z)`$ at every regular height. Summing the descendant densities above any cut gives (1), since their blocks partition $`B`$. All individual levels have zero area by regular charts and finiteness of the critical set.

### Behaviour of the initial densities

At a regular point take smooth coordinates $`(z,u)`$, $`z=F`$, in which $`m=J_0(z,u)\,\mathrm{d} z\,\mathrm{d} u`$ with $`J_0>0`$. Integrating smooth compactly supported cutoffs in $`u`$ gives smooth densities. A finite partition of unity gives the same conclusion in a compact regular band.

Near a merger at $`s`$, take a smooth radial cutoff equal to one near its saddle and supported inside (11). Its contribution is smooth across $`s`$ in total and smooth up to $`s`$ separately on the two upper branches by Section 8. For the rest, take regular boxes meeting the critical level, with a partition on the support away from the centre. In each such box the upper side belongs to a single branch. Its slice density extends through $`s`$ by the same box. Consequently the two upper densities $`d_1,d_2`$ extend smoothly across $`s`$ with sum equal to the lower density there. For the radial part use half its total on each side by symmetry. Unrelated branches continue smoothly.

### Adding the required densities

Start with small constant weight $`\delta>0`$ near a merger band. On the two upper branches let $`r_j=p_{B_j}-\delta d_j`$, using the extensions just given. These functions are strictly positive on a smaller band for sufficiently small $`\delta`$. Their sum below $`s`$ is exactly the residual for the joined branch. For each choose a regular box crossing height $`s`$ whose upper side is on that branch. Such boxes lie along the regular arcs out of the saddle, away from its centre. Add to $`w`$ in that box the smooth function

```math
r_j(z)\,\frac{\eta_j(u)}{J_0(z,u)},   \tag{12}
```

where $`\eta_j\ge0`$ is smooth, supported inside the transverse interval and has integral one. Choose the boxes disjoint and restrict the band to their common height range. This adds exactly the desired density above the merger and their sum below, without changing $`w=\delta`$ near the saddle.

Use one box per unrelated branch across this level, and one per branch in a sufficiently small regular band. Compactness allows finitely many bands away from the endpoints and a single sufficiently small $`\delta`$ on all of them.

## 11. From a weight to an ordinary terrain

Near zero the only slices are in the boundary collar, of density $`1/c`$, so set $`w=c`$. Near 1 the $`i`$-th cap $`1-c|x-b_i|^2`$ also has density $`1/c`$, so set $`w=c\,p_i(F)`$ on that cap. Here $`b_i`$ denotes the planar peak site. Combine the local weights using a smooth partition of unity in height pulled back by $`F`$. Choose just the merger weight on a smaller neighbourhood of each merger level. This keeps $`w`$ smooth even at a saddle and equal to $`\delta`$ there. The density requirement is linear in $`w`$, so it holds everywhere on regular slices and $`\int_D w\,\mathrm{d} m=1`$.

### A transport with fixed local behaviour

We give a version of the volume-form argument of Moser [10]. Let $`u=1-w`$, $`J_1(\phi)=\int_0^1r u(r,\phi)\,\mathrm{d} r`$. Its angular mean vanishes, so let $`B_1`$ be a periodic primitive of $`J_1`$. For a cutoff $`\zeta(r)`$ from zero near zero to one near the boundary, define the orthonormal polar components

```math
V_r=\frac{1}{r}\left(\int_0^r s u(s,\phi)\,\mathrm{d} s-\zeta(r)J_1(\phi)\right),
 \qquad V_\phi=\zeta'(r)B_1(\phi).
```

Then $`\operatorname{div}\,V=u`$. Near zero the field is $`x\int_0^1 t u(tx)\,\mathrm{d} t`$, hence smooth. Near the boundary it is radial with $`V_r=-(1-c)(1-r^2)/(2r)`$, vanishing at the boundary.

Near each interior mark $`a`$ replace $`V`$ by the radial local solution $`(x-a)\int_0^1 t u(a+t(x-a))\,\mathrm{d} t`$. The difference has zero divergence on a small disc and is a rotated gradient there, by integrating its closed dual one-form. Cut off the scalar potential in that disc and add its rotated gradient. This implements the replacement on a smaller disc, preserving divergence everywhere.

Let $`T_t`$ be the flow from the identity of $`V/w_t`$, $`w_t=1+t(w-1)`$. The identity $`\partial_t w_t+\operatorname{div}\,V=0`$ gives $`w_t(T_t)\det DT_t=1`$ by differentiation. Thus $`T=T_1`$ fixes all marks and $`T_*m=w\,m`$. At the model sites use $`F\circ T`$. Near a point where $`w\equiv d>0`$ and the radial replacement was made, $`T`$ acts by the factor $`d^{-1/2}`$ about that point. In the boundary collar $`T`$ is radial, with $`1-|x|^2=c(1-|T(x)|^2)`$ by the transported area of outer annuli.

Move the marks to the prescribed sites by an area-preserving diffeomorphism $`S`$ supported in the interior [11]. Move one point along a polygonal path avoiding the others, using spare sites to avoid collisions. A constant translation is the rotated gradient of a linear function. Cutting off this potential around each short segment gives the translation near the point. The composition is a translation near each mark. Thus $`f=F\circ T\circ S^{-1}`$ has (1), the required sites and the stated boundary formula.

## 12. Fixed sites and moving heights

**The local formulas.** With constant $`p_i`$, the height near peak $`P_i`$ is $`1-|x-P_i|^2/p_i`$ by Section 11. Near a saddle at site $`a`$ of height $`s`$ it is

```math
s+c\sigma^2 F_*\left(\frac{x-a}{\sigma\sqrt\delta}\right). \tag{13}
```

The discs on which these formulas hold may shrink as merger heights approach each other or the endpoints.

### Continuous variation in Theorem 2

Fix the tree, the order of merger heights, the weights and the prescribed sites. The allowable heights form an open simplex. The construction can be made on this entire simplex. To see this, take $`c`$ equal to $`1/16`$ times the product of successive gaps including the end gaps. Use fixed model sites, fixed small quadratic neighbourhoods and fixed transition cutoffs. In Section 9 choose the background speeds proportional to $`c`$ and the remaining integrals as coefficients of fixed bumps. Then (11) depends smoothly on the parameters as a $`C^1`$ function, with uniform $`C^{1,\omega}`$ bounds on compact parameter sets.

The weight construction works on a neighbourhood of each parameter. The submersion charts can include the parameters as extra coordinates, and the core contributions vary smoothly by the explicit rescaling (11). The height intervals and boxes persist after shrinking this neighbourhood. Keep the same $`\delta`$ locally and use smoothly varying level cutoffs. A locally finite smooth partition of unity in the parameters now combines these positive weights. For each parameter, every summand with nonzero coefficient solves the same linear density constraints.

The transport field and flow depend smoothly on the parameters, using fixed disjoint discs for the divergence corrections and potentials obtained by integration on segments from the marks. The final positioning map can be fixed. Composition gives $`C^1`$ continuity and the stated local gradient bounds, since $`\omega(Lr)\le L\omega(r)`$ for $`L\ge1`$ and small $`r`$. This proves Theorem 2. □

**Equivalently, prescribe branch densities.** Suppose positive smooth densities are given on closed edges, including the stem below the first split, summing to one on every regular slice. On each side of a merger the other branches continue smoothly, so all derivatives of the parent density match those of the sum of its children. Continue each branch upwards by the sum of all its live descendants. At each split the ratio of one continued child to the continued parent is smooth, strictly between zero and one, and extends smoothly below the split with values in $`(0,1)`$. Starting with one at the root, use these ratios and their complements recursively. The resulting leaf functions $`p_i`$ realise the prescribed densities in (1).

## 13. What the square construction already gives

**An implication of earlier estimates.** A constant density at an isolated saddle is already implicit in work on incompressible mixing. Following Yao and Zlatoš [8], Elgindi and Zlatoš [9] use a change of height to equalise circulation times. We spell out the implication for the present problem. The reflection argument below is our deduction from their formulas.

On $`(0,1)^2`$, for $`0<\alpha<1`$, put

```math
\psi(x,y)=\frac{2^\alpha\sin(\pi x)\sin(\pi y)}
 {(\sin(\pi x)+\sin(\pi y))^\alpha},\qquad
 T(s)=\int_{\{\psi=s\}}\frac{\,\mathrm{d} l}{|\nabla\psi|},\qquad
 G=\int_0^\psi T(s)\,\mathrm{d} s .
```

The centre is the only interior critical point. By coarea on regular bands, $`T`$ is the density of the height law of $`\psi`$. The centre and boundary have area zero. Thus $`G`$ maps area to the uniform law on $`[0,1]`$, and symmetry assigns one quarter of that law to the corner square $`(0,1/2)^2`$.

Reflect this restriction oddly across each coordinate axis to $`(-1/2,1/2)^2`$. Set the value to zero on the axes. The resulting signed function has density $`1/2`$ on $`(-1,1)`$. Its level zero crosses at the origin with alternating signs, and absolute height increases strictly on each ray inside an open quadrant.

### Regularity at the crossing

By Lemma 3.1 of [9], near the corner $`|D^k\psi|\lesssim r^{2-\alpha-k}`$ for $`k=1,2`$, and near $`s=0`$

```math
T(s)=O(1),\qquad |T'(s)|\lesssim s^{\alpha/(2-\alpha)-1}.
```

The latter estimate gives a Hölder extension at zero of exponent $`\alpha/(2-\alpha)`$. Its limiting value is positive, since a compact regular segment of a side contributes a positive lower bound in nearby levels. Thus the axes away from the origin are regular. As in Section 8, the derivative estimates make $`\nabla\psi`$ Hölder of exponent $`1-\alpha`$ up to the corner. Multiplying by $`T(\psi)`$ gives exponent

```math
\min\{1-\alpha,\alpha/(2-\alpha)\}
                  =\sqrt{2}-1\quad\text{when }\alpha=2-\sqrt{2}.
```

Tangential derivatives vanish on the sides and normal derivatives match after reflection. Splitting a line segment at the axes gives the same Hölder bound across them. The gradient vanishes only at the crossing in the open reflected square.

Theorem 2 goes further by allowing every concave modulus with finite $`I_\omega`$. The angular construction gives exact local density while leaving the function smooth off the centre and quadratic on an outer collar. These features allow the prescribed global mergers. No claim of priority is made for the reflected example or for the general result.

## References and verification

**[1]** N. Ghoussoub and D. Preiss (1989). [A general mountain pass principle for locating and classifying critical points](https://www.numdam.org/item/AIHPC_1989__6_5_321_0/). *Annales de l'Institut Henri Poincaré C, Analyse non linéaire* **6**, 321–330.

**[2]** L. Van Hove (1953). [The occurrence of singularities in the elastic frequency distribution of a crystal](https://doi.org/10.1103/PhysRev.89.1189). *Physical Review* **89**, 1189.

**[3]** S. López de Medrano and S. Pérez Esteva (1991). [An inverse problem, area, and Morse theory](https://doi.org/10.1016/0022-247X(91)90102-6). *Journal of Mathematical Analysis and Applications* **157**, 495–505, especially pp. 502–503.

**[4]** S. Vũ Ngọc. [Symplectic inverse spectral theory for pseudodifferential operators](https://arxiv.org/pdf/0808.2862#page=8). arXiv:0808.2862, Proposition 3.2.

**[5]** A. Izosimov, B. Khesin and M. Mousavi. [Coadjoint orbits of symplectic diffeomorphisms of surfaces and ideal hydrodynamics](https://doi.org/10.5802/aif.3066). [arXiv:1504.05629](https://arxiv.org/pdf/1504.05629#page=9), Proposition 3.4 and Theorem 3.11.

**[6]** I. Kirillov. [Classification of coadjoint orbits for symplectomorphism groups of surfaces](https://arxiv.org/pdf/2011.11845#page=14). arXiv:2011.11845, Theorem 3.13.

**[7]** A. Izosimov and B. Khesin. [Classification of Casimirs in 2D hydrodynamics](https://arxiv.org/pdf/1702.01843#page=12). arXiv:1702.01843, Remark 4.4.

**[8]** Y. Yao and A. Zlatoš. [Mixing and un-mixing by incompressible flows](https://arxiv.org/pdf/1407.4163#page=13). arXiv:1407.4163, Proposition 3.2.

**[9]** T. M. Elgindi and A. Zlatoš. [Universal mixers in all dimensions](https://arxiv.org/pdf/1809.09614#page=13). arXiv:1809.09614, Section 3.1, Lemmas 3.1 and 3.3, equation (3.2).

**[10]** J. Moser (1965). [On the volume elements on a manifold](https://doi.org/10.1090/S0002-9947-1965-0182927-5). *Transactions of the American Mathematical Society* **120**, 286–294.

**[11]** P. W. Michor and C. Vizman (1994). [$`n`$-transitivity of certain diffeomorphism groups](https://www.mat.univie.ac.at/~michor/n-trans.pdf). *Acta Mathematica Universitatis Comenianae* **63**, 221–225, case (3).

### Checks and scope

For nine moduli and eleven heights per modulus, numerical integration by rays checked the sector mean and the area balance in Section 6. The maximum relative area discrepancy was below $`6.1\times10^{-12}`$. The inverse recovered 990 sampled heights. A separate test of the transport in Section 11 used a non-radial weight and 64 points. Its maximum error in $`w(T)\det DT=1`$ was below $`2.7\times10^{-9}`$. These examples test formulas. The proofs supply the estimates at every scale and the global realisation.

The [accompanying files](https://github.com/lawrencerowland/papers/tree/main/mountain-passes) include the source, numerical checks and verification record. This is an unreviewed draft. The comparison with the literature is selective and does not establish priority.
