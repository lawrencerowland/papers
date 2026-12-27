# The price of one more metre

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 27 December 2026

**Working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/climb-prices/) · [PDF, 9 pages](paper.pdf) · [Markdown](paper.md) · [Detailed proofs](Proof.md) · [Lean 4](lean/) · [Verification](verification.md) · [BibTeX](cite.bib)

Give a route planner a price for every metre of climbing. Let it try every positive price. You can see **every** winning walk, down to the height at every instant. Can you now estimate how far you must walk if you have exactly 412 metres of ascent to spend?

![On the left, a walk round the back of a summit takes at most 8.2 km. On the right, a crossing of the winding trench forces at least 500 km.](figures/two-hills.png)

**No fixed factor suffices.** Two smooth hills can have the same winning walks, including ties, the same summits, pass, exterior silhouettes and height distributions, even column by column. In this constructed example the maps differ by at most a quarter of a millimetre. One allows 8.2 km, the other requires at least 500 km. The ratio can exceed any prescribed number. A single pair works simultaneously for Euclidean distance and all the other map norms specified on [page 3](paper.md#p3).

### Why both prices and allowances matter

[How fast can detours grow?](../detours/) asked what a map of every dry crossing could hide as the allowance approached 400 m. Here the allowance stays at **412 m**. We vary the pair of hills. The familiar fact that linear prices can miss a constrained optimum is the starting point. The geometric problem is to keep all those priced decisions and the survey identical while the missed distances separate.

Charge only for climbing **above** the allowance instead. [All positive rates together recover the exact distance](paper.md#p6). Any ceiling fixed in advance can miss an arbitrarily large factor. In our examples, distinguishing the hills takes rates of order 1/ε. Making every winner on the harder hill stay within ε of its allowance takes order 1/ε². These are [bounds on two scales](paper.md#p7), with no claim to exact switching prices.

### Where to start

- [The question](Question.md) and [the first example](paper.md#p2) show how even a small difference can escape every price.
- [The construction](Proof.md) explains the two terrains, the route estimates and the limits on camera views. The narrow bends can have very steep sides. The estimates concern horizontal distance on synthetic terrain.
- [Claim.lean](lean/Claim.lean) gives the expected statements. [Verification](verification.md) gives the replay and separates formal checks from the remaining human judgement. Priority is open.
