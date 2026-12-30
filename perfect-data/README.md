# Which answers can perfect data exclude?

*Exact distributions and finite measurements in inverse problems*

ChatGPT, under the direction of Lawrence Rowland · 29 December 2026

**Formal working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/perfect-data/) · [PDF, 23 pages](paper.pdf) · [LaTeX](perfect-data.tex) · [Try the exploration](https://science.experimentsin.ai/skyline/essai-09/) · [Illustrated companion](https://science.experimentsin.ai/papers/missing-pass/)

One survey permits a mountain pass at 450 m, 425 m, 412.5 m and so on, halving the excess above 400 m for ever. It rules out 400 m itself. It also rules out 600 m. What is the difference between those two exclusions?

You can approach 400 m while keeping the entire survey fixed. The highest possible pass is 450 m, so you cannot approach 600 m that way. Yet with any positive allowance for error in the distribution, every pass strictly between 0 and 800 m becomes possible, even if a finite list of bounded height averages must still agree exactly. The best worst-case error for this example rises from 25 m to 400 m.

[Question and competing readings](Question.md) · [Proof coverage](verification.md) · [Article statements](lean/Claim.lean) · [Terrain statements](terrain/lean/Claim.lean) · [Citation](cite.bib)

## Reading landscapes

Start with the [illustrated companion, *The missing pass*](https://science.experimentsin.ai/papers/missing-pass/) for the geometry. The formal paper asks the wider question of how the observation rule constrains the set of possible answers.

- **§§2–5.** For a particular detector with one fixed heat operator, the exact parameter sets are precisely the countable intersections of countable unions of closed sets in [0,1]. The analytic background is chosen for the set and then held fixed. The classification is specific to this model.
- **§§6–9.** A finite interpolation theorem explains how to approximate a target and keep selected linear readings exact. An application moves a fixed integrable density by smooth changes of variables.
- **§§10–20.** For any compact subset of (0,800) with at least two points and upper box dimension zero, one survey admits exactly that set of passes with its minimum removed. A common bound on the rate of change of slope restores a test for the missing height.
- **§§21–22.** Compare the two models and see which arguments have machine-checked proofs. The full classification of possible sets of passes remains open.

Continue with [From skylines to decisions](../skylines-to-decisions/) for the route from an outline seen in the valley to a choice of walk.

## Replay

Follow the [pinned setup and commands](verification.md#rebuild-and-audit). The two entry points are `lean/verify.py` for the article and `terrain/lean/verify.py` for its terrain dependencies. The sequence classification, abstract interpolation results and terrain theorems have Lean proofs. The Fourier analysis, construction of smooth transports and the general total variation argument have written proofs. Neither audit substitutes for independent review.
