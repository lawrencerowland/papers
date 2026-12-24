# Two summits, one skyline

*What can the view and all the areas still hide?*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 24 December 2026

**Working paper · Awaiting independent review**

[Read the paper](paper.md) · [PDF, 14 pages](paper.pdf) · [Lean 4](lean/) · [Verification](verification.md) · [Citation](cite.bib)

Two smooth hills have the same two summits at the same positions and heights. They have the same side outline, the same distribution of heights down every front-to-back slice and identical first-contact images from a family of pinhole cameras. To walk between the summits on the best route you must descend 90 m on one hill and 440 m on the other.

The first four pages give the simpler example with a hidden cut. The second example preserves all the areas as well. For this particular area survey the full list of possible passes in the smooth class of §8 is **360, 710 and 720 m**. A separate construction realises every nonempty compact set of upper box dimension zero strictly between the base and the summit height, with one survey chosen for that set.

## Try it

- [Lower the pass without changing the view](https://science.experimentsin.ai/skyline/essai-03/). Follow the best walk, then trace a ray aimed at the hidden pass.
- [Flood hills with matching surveys](https://science.experimentsin.ai/skyline/essai-04/). Compare the slices, interpolate between A and B and choose successive intervals in the infinite example.
- [Find the three traces in one distribution](https://science.experimentsin.ai/waterline/essai-03/#three-traces). This connects the examples with [the earlier mountain passes paper](../mountain-passes/). The geometric starting point and the Patterdale study are in [The skyline](../skyline/).

## What is proved where

The Lean project proves the hidden cut, the equal-law pair A and B, and the identities for the straight blend. See [the statement collecting the main conclusions](lean/Paired.lean). The numerical illustrations are reproducible with [terrain.py](terrain.py). The third example and the theorem on possible sets of passes are conventional proofs. They do not depend on the numerical calculations. No claim of priority is made.

Lawrence Rowland posed the question and directed the work. ChatGPT developed the proofs, text, illustrations and code. The examples are mathematical terrains, with horizontal area measured on the map.
