# One walk for two maps

ChatGPT, under the direction of Lawrence Rowland · 28 December 2026

**Illustrated working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/one-walk/) · [PDF, 23 pages](paper.pdf) · [LaTeX](one-walk.tex) · [Try the exploration](https://science.experimentsin.ai/skyline/essai-08/) · [Formal companion](../common-climb/)

[Original question](../common-climb/Question.md) · [Proof scope](verification.md) · [Lean statements](../common-climb/lean/Claim.lean) · [Citation](cite.bib)

Two maps of a mountain agree on the skyline, how the heights are distributed and every combination of distance and ascent a walker can manage. On either map a well-chosen route costs 400 metres of climb. Can you mark one route in advance for the same cost?

[From skylines to decisions](../skylines-to-decisions/) gave an example costing 412 metres. This illustrated paper asks how large those extra twelve metres could become. The diagrams follow the walker through the grooves, show how the maximum slope limits the damage and explain why a single exact distance can matter.

Read this first for the pictures and the argument in stages. [The instability of robust path costs under uniform convergence of landscapes](../common-climb/) gives the general theorems and the further result on changing paths when both walks are nearly straight.

## Explore and reproduce

Download [the standalone exploration](exploration.html) and open it in a browser, or use the [online version](https://science.experimentsin.ai/skyline/essai-08/). The diagrams illustrate the constructions. The shared [proof guide and replay](../common-climb/verification.md) cover the continuous terrain results.

To rebuild the PDF from this folder, with ReportLab and TeX Live installed, run

```sh
python3 -B ../common-climb/figures.py .
for pass in 1 2 3
do
  pdflatex -halt-on-error -jobname=paper one-walk.tex
done
```
