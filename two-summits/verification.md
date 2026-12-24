# Checking Two summits, one skyline

[PDF](paper.pdf) · [Reading copy](paper.md) · [Lean project](lean/) · [Collected statement](lean/Paired.lean) · [Calculations](calculations.txt)

## What exactly have we established?

**Do the outline, the summits and all areas above each height fix the least descent?** The [two smooth hills](paper.md#4-give-the-observer-all-the-areas) agree on those observations. A 100 m descent budget gets you between the summits on A and fails on B. Both summits are at 800 m, so the net change on either walk is zero.

The [Lean check](lean/Claim.lean) tests selected parts of [`Paired.two_records`](lean/Paired.lean#L10), including [`exact_budgets`](lean/Paired/Walking.lean#L86). Counting every downhill stretch gives minimum losses of 90 m and 440 m. A walk visiting 800, 600, 750, 600 and 800 m drops 200 m below the starting height and accumulates at least 350 m of descent. The replay checks that distinction.

**Which pass heights could fit a fixed survey?** [Theorem in §8](paper.md#8-how-many-answers-can-one-law-hide) ranges over *all* admissible terrains with a given area law. The answer has upper box dimension zero. Conversely each nonempty compact set of that dimension inside $(0,800)$ occurs exactly, for a law chosen for the set. The selected examples share the columns, side outline and specified depth images. Other terrains with the same law need not share those extra observations.

This was a retrospective AI comparison. One reader proposed the descent test from the question. Another reconstructed the claims from the statements and definitions. The construction gives no continuous selection of terrains. [A connected family](lean/Paired/Surveys.lean) continuous in the uniform norm with one law has a constant pass. Independent human review remains open.

## Scope of the proof

The examples are smooth height functions on $[-2,2]^2$. The law uses ordinary area on this square, of total mass 16.

| PDF | Assertion | Evidence |
| --- | --- | --- |
| 1–4 | Effect of a hidden cut on the side outline, the two summits, all walks, the least descent and finite cameras | [TwoSummits](lean/TwoSummits.lean), including `example_pair` |
| 5–6 | Smoothness, boundary, interior, only two summits, outline and camera for the equal-law pair | [Geometry](lean/Paired/Geometry.lean), [Camera](lean/Paired/Camera.lean) |
| 6 | Sharp lower bound for every continuous walk, with an attaining walk | [Walking](lean/Paired/Walking.lean) |
| 7 | Equal column, joint position and height, and total height distributions | [Law](lean/Paired/Law.lean) |
| 8 | Straight interpolation, preserved mean, loss of second moment and changed distribution at every interior setting | [Moments](lean/Paired/Moments.lean), [Bridge](lean/Paired/Bridge.lean) |
| 9 | Smoothness on a neighbourhood, divergent band density, dimension bound and fixed families | [Conventions](lean/Paired/Conventions.lean), [PassLaw](lean/Paired/PassLaw.lean), [Surveys](lean/Paired/Surveys.lean) |
| 10 | Exactly 360, 710 and 720 m for the law of A, even with each column and the outline fixed | [Three](lean/Paired/Three.lean), [Superlevel](lean/Paired/Superlevel.lean) |
| 11–14 | Converse for every nonempty compact set as stated, including the uncountable digit example | [InverseClaim](lean/Paired/InverseClaim.lean), [Inverse](lean/Paired/Inverse.lean), [DigitCover](lean/Paired/DigitCover.lean) |
| Throughout | Rounded values in the figures and explorations | [Python](terrain.py) and the [interactive model](https://science.experimentsin.ai/skyline/summits.js) |

The first family permits arbitrarily deep cuts and does not preserve the law. Pages 5–8 use a new pair, with a zero rim and positive interior, and the same numerical descent costs. Its measured side outline differs from the first one at the outer edges. For A and B, centred eyes at distances 3 to 4 km from the centre, no higher than the summits, give identical occupied pixels and first hit depths. This is a geometric statement. It does not include light or shading. We make no such camera claim for the third hill C.

## Replaying Lean

```sh
cd lean
lake exe cache get
lake build
python3 verify.py
```

Keep the sibling [mountain passes project](../mountain-passes/lean/) in the same checkout. See [lean/README.md](lean/README.md) for the pinned environment. The entry point `Paired` imports both the examples and the general proof.

- `Walk` is quantified over continuous coordinate maps on the time interval from −1 to 1. It includes the endpoint and square constraints.
- `Within` bounds the sum of positive successive drops over every finite ordered sample with the prescribed endpoints. Repeated times may contribute zero. No rectifiability, finite total variation or existence of a best walk is assumed.
- `mass` is one-dimensional measure on the depth coordinate. The two-dimensional laws use measure pushforwards. The column identity holds for every position and every Borel test set.
- A ray hits a solid below the height graph. The front is specified as the least hitting depth. `first_contact` establishes attainment for occupied pixels. `visible_peaks` is the summit-level eye case.

The verifier audits 671 theorems and 164 other declarations with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It checks the source for placeholders. The [20 negative controls](lean/verify.py) include removing 720 m from the answer, changing the compensation factor from three to two, shifting the summit to the wrong place, expanding the camera range and making the digit set countable. These tests do not substitute for reviewing whether the formal definitions model the question.

## How the formal proof differs

In §9 [the depth shift](lean/Paired/Shear.lean) depends on the height in each column. It moves both ends of each dry interval by exactly the same distance. Lean proves this for the whole superlevel set at once. The numerical script uses a cutoff with normalising integral $0.86$. [Lean](lean/Paired/Cutoff.lean) uses $T(25v-1)T(25(1-v)-1)$ with integral at least $21/25$. Both give the required speed bound $D'<5/4$. The rear summit moves from $y=1/2$ to $y=1$.

The obstruction imports [Theorem 1](../mountain-passes/lean/) after a smooth cutoff and rescaling. [Conventions](lean/Paired/Conventions.lean) proves that using a smooth representative on the whole plane gives the same choices as smoothness on a neighbourhood. For the estimate cited from [Burguet](https://doi.org/10.1016/j.crma.2011.01.019), Lean proves the [smooth scalar case on the square](lean/Paired/CriticalCover.lean) directly using Taylor polynomials, a grid and a count of vertical tangencies. It needs no general quantitative Morse–Sard theorem.

For the converse, [Climb](lean/Paired/Climb.lean) gives each gap a length proportional to the inverse square of its rank. [Profile](lean/Paired/Profile.lean) uses three copies of the climb above the chosen pass and one copy at triple length below it. Both feet of the far hill shift by the same amount at each level, preserving [width](lean/Paired/Flanks.lean). The [column identity](lean/Paired/Columns.lean) and the [camera check](lean/Paired/Inverse.lean) then hold simultaneously. This proves the stated existence result independently of the particular rear climb drawn in §§10–12. The proof neither uses Theorem 2 of the disc paper nor counts anonymous island areas.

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
