# The last intersection · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

[Glasscock and Le, Question 7.6, p. 162](https://doi.org/10.1017/etds.2026.10331) asks for the inclusion dcPS ⊆ dcPS + dcPS. Addition of families tests the set of good shifts. It does not ask for an ordinary sum of two sets or for equality of families.

Take the even positive integers together with 1. This set belongs to dcPS, since the evens are returns in the two-cycle and we can take all days as blue. No sum of two sets of positive integers contains 1. The good even cuts already suffice for the required conclusion.

[Idempotence.lean](lean/src/Idempotence.lean) proves §1’s inclusion as `shifts` from the dynamical definitions. The proof of the bounded-gap criterion is also included. The application of the source’s Lemma 2.11 on page 4 is a written deduction. Check the distinction between this inclusion and the stronger question about the blue family alone.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I check.py
python3 -I replay.py
```

The [recorded run](lean/checks/) audited **65 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **16 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean).

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
