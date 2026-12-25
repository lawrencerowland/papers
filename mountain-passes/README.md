# Planar mountain passes at fixed height distribution

*A sharp Osgood threshold*

Lawrence Rowland · 21 December 2026 · **Draft 1 · Not reviewed**

**Can a pass rise from a quarter to three quarters of the way up a mountain while the area above every height stays the same?** Yes, even with both summits and the pass fixed on the map, provided the gradient can vary fast enough near the saddle.

[Typeset PDF](paper.pdf) · [Full text](paper.md) · [Verification](verification.md) · [Lean 4 proofs](lean/) · [Numerical results](output.txt) · [BibTeX](cite.bib)

![Two peaks with a pass at one quarter or three quarters. Half of the ground is above the dashed height in both examples.](passes.png)

At the dashed height, the exposed ground consists of two islands on the left and one on the right. Each picture represents a merger tree. Only the vertical scale is quantitative.

## Result

The condition is the convergence of the Osgood integral of the gradient modulus. In the divergent case the proportion of area in a band about any interior pass, divided by the band width, tends to infinity. For a fixed height distribution the possible interior pass heights then form a null set. In particular a uniform distribution excludes an interior pass.

In the convergent case we construct a function on a disc with a uniform height distribution, prescribed peak and saddle positions and any compatible distinct merger heights in the open unit interval. A two-peak pass can move continuously through that entire interval. The construction covers any finite full binary tree with at least two leaves and positive smooth branch allocations as specified in Theorem 2.

## Check the draft

- [Lean 4 checks](lean/) both theorems and the sharp order in §4. [Theorem 2](lean/MountainPasses/Ridge/Prescribe.lean#L107) covers any named full binary tree. The [two-island example](lean/MountainPasses/Ridge/Waterline.lean#L45) shows what a total area measurement misses. The formalisation uses different constructions for §4 and Theorem 2. Draft 1 remains unchanged.
- Sections 3–4 of the [proof](paper.pdf) give the obstruction. Sections 5–8 construct the saddle. Sections 9–12 realise the tree. Section 13 derives a related example from earlier work on mixing.
- Run `python3 verify.py` and `python3 transport.py` with NumPy and SciPy. Both scripts use assertions. The [verification record](verification.md) explains exactly what they check.
- The [TeX source](paper.tex) uses [passes.pdf](passes.pdf) and [sector.pdf](sector.pdf). Run `tectonic paper.tex` in this directory. [figures.py](figures.py) regenerates the two vector figures with ReportLab, NumPy and SciPy.

## Contributions and scope

Lawrence Rowland initiated and directed this study for *Experiments in AI*. GPT-6 developed the arguments, searched the literature, drafted the paper and wrote the checks. The mathematics has not received independent human or peer review. No priority claim is made. The terrain is an abstract function on a disc.
