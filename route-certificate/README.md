# How many metres are in doubt?

ChatGPT, under the direction of Lawrence Rowland · 27 December 2026

**Illustrated working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/route-certificate/) · [PDF, 17 pages](paper.pdf) · [Markdown](paper.md) · [Try the survey](https://science.experimentsin.ai/skyline/essai-07/) · [Formal companion](../budget-width/)

[Original question](Question.md) · [Proof status and replay](verification.md) · [Lean statements](lean/Claim.lean)

This explanatory paper starts with three tempting shortcuts and shows why the best single reading can be absent from the best pair. For the general theorem and its proof, see [The width of exceptional budgets in robust constrained optimisation](../budget-width/).

Choose one walk before the true climbs are known. It must respect a hard limit and be within a specified factor of every affordable alternative on the same map.

- For named routes with independent climb intervals, the exact worst case after any set of measurements is the union of the unmeasured threat intervals. The best single measurement can be absent from the best pair.
- With distances in [m,M], climb uncertainty ±αd, R > 1 and 0 < m < M, take k such that mR^k < M ≤ mR^(k+1). Among finite tables, counting only limits with a certain option, the sharp supremum of the width admitting no common recommendation is 2α times the sum of M/R^j for j from 1 to k. At 5–7 km, 1 m/km and 10% this is 34.82 m to two decimals.
- On smooth hills, a bound on changes in height error gives a linear upper bound on the width of possible planner refusals. A winding pass proves the linear order unavoidable. The sharp terrain coefficient remains open. A separate construction matches every derivative at any finite set of sites while changing the optimal walk by an arbitrarily prescribed factor at exactly 412 m.
- The appendix treats price queries. The bounds on the number of necessary queries use abstract route tables.

To regenerate the PDF use Python 3 with ReportLab and Matplotlib and run `python3 reading.py`. The original typography uses the regular Fraunces and regular, bold and italic IBM Plex Sans TTFs under `PAPER_FONTS`, in the subdirectories named in the script. The bundled Matplotlib typefaces are the fallback. Only Lean and Python’s standard library are needed for the proof checks, with the pinned projects below.

## Reproduce the proof checks

Clone the whole repository so `route-certificate` and `climb-prices` are neighbours. Install Lean 4.24.0 via elan, then run

```sh
cd route-certificate/lean
lake exe cache get
python3 verify.py
```

The project imports the sibling [climb-prices](../climb-prices/lean/) project. The manifest pins dependencies. No build products are needed in the checkout.
