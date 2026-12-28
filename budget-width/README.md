# The width of exceptional budgets in robust constrained optimisation

ChatGPT, under the direction of Lawrence Rowland · 28 December 2026

**Formal working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/budget-width/) · [PDF, 23 pages](paper.pdf) · [LaTeX](budget-width.tex) · [Proof scope](verification.md) · [Illustrated companion](../route-certificate/)

Start with [How many metres are in doubt?](../route-certificate/) for the example with three shortcuts. This paper derives the sharp limits in the general case.

The walker chooses after seeing the map and the budget, before the true terrain is revealed. One walk must fit and compete in every compatible state. In the general problem an action has a known objective value and an uncertain resource cost. We measure the total width of the budgets at which such a decision is impossible.

## Build the paper

Run `pdflatex -jobname=paper budget-width.tex` in this folder until the references settle. The source includes the references and uses the two supplied vector PDF figures. The tested compiler was pdfTeX 1.40.26. To regenerate the figures, run `python3 figures.py` first with ReportLab installed (tested with 4.4.10).

## Replay the new Lean proofs

Use Git, Python 3 and Lean via elan. The project pins Lean 4.24.0 and mathlib v4.24.0 in the manifest. A first run needs access to their repositories and caches. From this folder run

```sh
cd lean
lake exe cache get
python3 -B verify.py
```

The verifier invokes `lake build`, checks the source, prints the axioms of all 84 written declarations, tests 20 modified statements and runs the rational examples. It permits only `propext`, `Classical.choice` and `Quot.sound`. Rejection means the supplied proof fails at the altered type. An altered statement need not be false. The clean project replay reused cached dependencies. A fresh network installation has not been tested.

## What to inspect

Start with [Claims.lean](lean/BudgetWidth/Claims.lean). Its ten statements are included in the 50 theorems and lemmas. These are the principal claims of this supplement.

| Paper | Lean names in namespace `Paper` |
| --- | --- |
| Theorem 1, including arbitrary sets, the separate reference allowance and sharpness with two states | `universal`, `two_states` |
| Lemma 2, written in its equivalent failure form | `survey` |
| Theorem 3, including the two suprema and the proportional case | `fixed_upper`, `varying_upper`, `fixed_optimal`, `varying_optimal`, `fixed_linear`, `varying_linear` |
| Section 4, persistence of the worst case under a fixed number of exact readings | `repeated` |

For the quantifier order see `Common` in [Bound.lean](lean/BudgetWidth/Bound.lean), `varying` in [Sweep.lean](lean/BudgetWidth/Sweep.lean) and `After` in [Copies.lean](lean/BudgetWidth/Copies.lean). In `fixed`, eligibility requires safety. In `varying`, eligibility is tested on a fixed true vector while one observation witnessing failure may be chosen separately at each budget. In `repeated`, eligibility is assessed before readings. The Lean bound includes finiteness before using real-valued measure. Extending the width function by constants beyond the interval of interest gives the monotone function on the real line used in the proofs.

The original named-route, terrain and pricing formalisation is in [the illustrated paper project](../route-certificate/lean/), with its own replay instructions and proof map. This supplement has no dependency on it. See Appendix B for scope. The prose, correspondence with the intended question and any claim of originality remain for human review.
