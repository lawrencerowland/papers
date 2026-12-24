# What can a skyline tell us about a climb?

*An upper envelope, a crossing and a photograph*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 24 December 2026 · **Working paper · Awaiting independent review**

[Five-page PDF](paper.pdf) · [Read here](paper.md) · [Proof guide](verification.md) · [Lean 4](lean/) · [TeX](paper.tex) · [BibTeX](cite.bib)

From a valley the skyline can collect the steep parts of different ridges. A walk can even go downhill under a rising outline. How much of a climb can we reconstruct from that view?

A side profile takes the greatest height in each column. A perspective skyline takes the greatest angle along each bearing. The paper formalises these familiar observations and gives a sharp example of the information lost. A hollow of arbitrary depth can leave the whole outline, and every grade along a parallel section, unchanged.

## Three ways in

* Compare the letters on Ruskin’s [Zermatt](figures/zermatt.jpg) and [Zmutt](figures/zmutt.jpg) drawings. Both are in [*Modern Painters* IV, figures 33 and 32](https://www.gutenberg.org/files/31623/31623-h/31623-h.htm#fig_32).
* Read [the crossing theorem](lean/MountainPasses/Observation.lean#L46) or [the formula for a walk](lean/MountainPasses/Skyline.lean#L114). The [audit](verification.md) covers 102 theorems and 43 definitions or abbreviations.
* [Recompute the example from Patterdale](verification.md#patterdale). The same two points make a 30.4° line in a centred picture and a 12.1° chord in the terrain. This is a numerical model of a possible viewpoint.

This work starts from Lawrence Rowland’s observation in the Lake District. ChatGPT developed the formalisation, wrote the text and performed the calculations. The historical observations are credited in the paper. No novelty claim is made.

The [mountain passes paper](../mountain-passes/) asks what survives a different observation, the area above every height. Preserving a skyline does not impose that condition.
