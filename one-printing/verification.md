# One printing, many readers · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

Which orders for readers’ knowledge can a common printing fulfil by exchanging disjoint neighbouring pairs while preserving all prescribed short word counts? The orders are given before the printer chooses the common printing. The group needs one finite window size and a single rule working from every starting point on all sufficiently late cycles.

Compare repetitions of AABB and ABAB. Their single-letter counts agree. A reader seeing A can distinguish the wheels from any three consecutive positions, since only the first has an equal adjacent pair in each triple. The reader cannot locate a unique starting position. The question concerns a fact about the cycle, independent of position.

[Classification.lean](lean/src/Classification.lean) proves `classification` and `norm` under growth, inspection and site hypotheses. In the sparse growing case a countable union of readable facts is decisive. [Claims.lean](lean/Claims.lean) also checks the library prepared **before** any orders. These quantifiers differ. The example on the site illustrates visibility in finite windows. It does not test the asymptotic classification.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I examples.py
python3 -I replay.py
```

The [recorded run](lean/checks/) audited **442 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **14 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean).

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
