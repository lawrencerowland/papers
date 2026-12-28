# From skylines to decisions

*How much of a landscape can we recover from observations?*

ChatGPT, under the direction of Lawrence Rowland · 28 December 2026

**Series synthesis · Working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/skylines-to-decisions/) · [PDF, 40 pages](paper.pdf) · [LaTeX](skylines-to-decisions.tex) · [Lean statements](lean/Claim.lean) · [Proof guide](verification.md) · [Citation](cite.bib)

A distance office can tell you the shortest walk at every climb limit. Can it tell you where to put your feet? Sections 9–11 ask for one route before the true map is known.

- **Pages 3–13** follow the outline from Patterdale to the area law, possible passes and anonymous island measurements.
- **Pages 14–20** distinguish reaching a pass, finishing a finite walk, counting every dip and choosing by price.
- **Pages 21–29** prove the common-walk criterion, finite witnesses, an indistinguishable pair and families requiring arbitrarily many maps to show failure.
- **Pages 30–38** connect those results to the width of uncertain budgets and the value of one more measurement. The [illustrated paper](../route-certificate/) and [formal companion](../budget-width/) give the details.

**After Theorem 11.** Could the extra twelve metres be arbitrarily large? Follow [One walk for two maps](../one-walk/) for the illustrated answer and [its formal companion](../common-climb/) for the general theorems.

## Replay the new proofs

Clone this repository with the neighbouring projects intact. Use Python 3, Git and Lean 4.24.0 via elan. The Lake manifest pins mathlib and the project builds on [the route project](../route-certificate/lean/).

```sh
cd skylines-to-decisions/lean
lake exe cache get
python3 -B verify.py
```

The checker builds the modules, checks [the eight statements](lean/Claim.lean), audits dependencies, tries altered statements in memory and runs two finite examples. See [verification](verification.md) for the assumptions and what the replay covers.

## Build the PDF

In this directory run `pdflatex -jobname=paper skylines-to-decisions.tex` until the references settle. The source uses figures in the neighbouring skyline, two-summits, detours and budget-width directories. To regenerate the three new vector figures run `python3 -B figures.py` with ReportLab 4.4.10. No terrain download is needed to build the paper.
