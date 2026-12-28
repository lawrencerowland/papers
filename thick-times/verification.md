# A dynamically thick set with no countable representation · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

[Glasscock and Le, Question 7.3](https://doi.org/10.1017/etds.2026.10331) asks for a countable robustly syndetic family in Theorem D. The family must be fixed in advance. The member witnessing bounded gaps can depend on the test. A single return test may start outside the chosen open set.

For example, retain only even days on one long interval, only odd days on the next, and alternate with lengths tending to infinity. The two parity calendars work separately on the corresponding thick stretches, using the parity example in §4.1 of the source. A single calendar covering both parity tests with bounded gaps would need frequent days of both parities throughout any long stretch. The displayed pattern prevents that.

[Statement.lean](lean/src/Statement.lean) formulates `answer` on the positive integers. The internal coordinate i records day i + 1. The witness in `shared_counter` is one point chosen **after** the countable family. The cardinal observation in §5 is a written deduction. [The supplement](lean/deadlines/) gives a separate characterization for compact descriptions. It asserts no converse from dynamic thickness alone.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I finite.py
python3 -I replay.py
```

The [recorded run](lean/checks/) audited **103 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **10 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean).

For the [calendar supplement](lean/deadlines/), run `cd deadlines` and `python3 -I replay.py ..` from `lean/`. Its 33 additional named results and eight altered tests are separate from the totals above.

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
