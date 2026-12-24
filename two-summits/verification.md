# Checking Two summits, one skyline

[PDF](paper.pdf) · [Reading copy](paper.md) · [Lean project](lean/) · [Collected statement](lean/Paired.lean) · [Calculations](calculations.txt)

## What exactly have we established?

**Do the outline, the summits and all areas above each height fix the least descent?** The [two smooth hills](paper.md#4-give-the-observer-all-the-areas) agree on those observations. A 100 m descent budget gets you between the summits on A and fails on B. Both summits are at 800 m, so the net change on either walk is zero.

The [Lean check](lean/Claim.lean) tests selected parts of [`Paired.two_records`](lean/Paired.lean#L10), including [`exact_budgets`](lean/Paired/Walking.lean#L86). Counting every downhill stretch gives minimum losses of 90 m and 440 m. The later construction of a whole set of possible pass heights remains a proof on paper.

## Scope of the proof

The examples are smooth height functions on the square $[-2,2]^2$. The area is Lebesgue measure on the horizontal square. There are no terrain data, camera photographs or path samples in the Lean proofs.

| PDF | Assertion | Evidence |
| --- | --- | --- |
| 1–4 | Effect of a hidden cut on the side outline, the two summits, all walks, the least descent and finite cameras | [TwoSummits](lean/TwoSummits.lean), including `example_pair` |
| 5–6 | Smoothness, boundary, interior, only two summits, outline and camera for the equal-law pair | [Geometry](lean/Paired/Geometry.lean), [Camera](lean/Paired/Camera.lean) |
| 6 | Sharp lower bound for every continuous walk, with an attaining walk | [Walking](lean/Paired/Walking.lean) |
| 7 | Equal column, joint position and height, and total height distributions | [Law](lean/Paired/Law.lean) |
| 8 | Straight interpolation, preserved mean, loss of second moment and changed distribution at every interior setting | [Moments](lean/Paired/Moments.lean), [Bridge](lean/Paired/Bridge.lean) |
| 9–14 | Upper box dimension, third hill, exact realisation of compact sets, uncountable example | Conventional proofs in the paper, awaiting independent review |
| Throughout | Rounded values in the figures and explorations | [Python](terrain.py) and the [interactive model](https://science.experimentsin.ai/skyline/summits.js) |

The first family permits arbitrarily deep cuts and does not preserve the law. Pages 5–8 use a new pair, with a zero rim and positive interior, and the same numerical descent costs. Its measured side outline differs from the first one at the outer edges. For A and B, centred eyes at distances 3 to 4 km from the centre, no higher than the summits, give identical occupied pixels and first hit depths. This is a geometric statement. It does not include light or shading. We make no such camera claim for the third hill C.

## Replaying Lean

```sh
cd lean
lake exe cache get
lake build
python3 verify.py
```

See [lean/README.md](lean/README.md) for the pinned environment. The entry point `Paired.two_records` combines the claims for A and B. The files `TwoSummits` and `Paired` form the two default library targets. The latter imports the first for common definitions.

- `Walk` is quantified over continuous coordinate maps on the time interval from −1 to 1. It includes the endpoint and square constraints.
- `Within` bounds the sum of positive successive drops over every finite ordered sample with the prescribed endpoints. Repeated times may contribute zero. No rectifiability, finite total variation or existence of a best walk is assumed.
- `mass` is one-dimensional measure on the depth coordinate. The two-dimensional laws use measure pushforwards. The column identity holds for every position and every Borel test set.
- A ray hits a solid below the height graph. The front is specified as the least hitting depth. `first_contact` establishes attainment for occupied pixels. `visible_peaks` is the summit-level eye case.

The verifier audits 182 theorems and 37 definitions with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It rejects placeholders and additions to the declaration list that have not been reviewed. The eleven negative controls change the original equation, walking bounds, camera inequalities or parameters, claimed outline, length of a ramp, sign of the moment change and blend coefficient. They are rejected with proof errors. The [verification script](lean/verify.py) specifies each exact change. These tests do not substitute for reviewing whether the formal definitions model the question.

## Some extra detail on the third hill

The third solution needs no horizontal change of coordinate. At fixed $x$ its depth map is

$$
Y(y)=y+\chi(x)G(g(x,y)/q(x)),\quad q(x)=1-x^2/80,\quad \chi(x)=T(1-4(x-1)^2).
$$

In its support $1/2<x<3/2$ the outer taper is one. Up to the first peak, with $v=T(y+2)$, the height is $800v(1-(x+v)^2/80)$, increasing in $v$. On the three shoulders $R=720+80|p|$. The excess over $720q$ is

$$
(80-(x-p)^2)|p|+9(2xp-p^2)\ge(71-36)|p|\ge 0.
$$

The strip down to 710 m then has $p=0$. The shift is constant along all those depths. On the final two ramps the ratio of the change of shift to the length of the ramp is $0.4/0.5=0.1/0.125=0.8$. For the code we take $D$ to be the normalised integral of $T(50(v-0.06))T(50(0.94-v))$. Its integral before normalising is 0.86. Consequently $Y_y\ge 1-0.8/0.86>0$. The map is smooth through each join because $G$ is constant near the knot levels. The original height vanishes at the two ends of each column, so they are fixed.

For continuous $a$, put $A(t)=\int_0^t a(r)\chi(x)G'(r/q)/q\,\mathrm{d}r$. The substitution in the proof has excess integrand $(A\circ g)'$. Its integral vanishes. Continuous tests determine the finite Borel measure on the bounded height range. Equivalently, both ends of every dry interval at a given level move by the same amount. This gives the third column law, which is stronger than equality of total areas. The new summit is at $Y(1/2)=1$ in the column $x=1$.

## External results used only in the conventional argument

The argument for a fixed law uses [Theorem 1 of the mountain passes paper](../mountain-passes/) after the cutoff on page 9. Its independent Lean development is a separate project. We use the critical-value bound in [Burguet, Theorem 1.1](https://doi.org/10.1016/j.crma.2011.01.019) with a scalar target, two variables and rank zero. The converse chooses a law for each prescribed nonempty compact set of upper box dimension zero. It makes no assertion about a specified arbitrary measure admitting a terrain. Neither the moving-pass construction of that earlier paper nor a theorem about anonymous lists of separate island areas is required.

## Reproducing the figures

Run in the directory of this guide. Python 3 with NumPy and SciPy suffices for the numerical checks.

```sh
python3 -BWerror terrain.py
```

The program integrates row widths with adaptive quadrature, compares two orders of product quadrature for the moments, and checks the inverse map at 20,000 seeded locations. It also compares lengths on all three hills, checks the outline at a mesh of positions and reports the four band readings used in the earlier exploration. The row-width calculation for C uses its unshifted profile and the column-law identity. The length check applies the shift directly to the ends of the dry intervals. These finite checks illustrate the continuous proof.

To rebuild the vector figures install ReportLab and contourpy, with IBM Plex Sans Regular and Bold visible to fontconfig. Use XeLaTeX with Lora, IBM Plex Sans, Latin Modern Mono and Latin Modern Math for the typeset paper. Poppler produces the web illustrations.

```sh
python3 -B figures.py
xelatex -halt-on-error paper.tex
xelatex -halt-on-error paper.tex
for f in figures/*.pdf
do
  pdftoppm -r 216 -png -singlefile "$f" "${f%.pdf}"
done
```

The distributed paper already contains its vector figures. File hashes in the repository identify the released files. A local rebuild can differ in typography or PDF metadata.
