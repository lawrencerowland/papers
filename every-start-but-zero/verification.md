# Every start but zero · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

[Glasscock and Le, Question 6.5](https://arxiv.org/pdf/2408.12785v3#page=38) asks whether dcS equals dcS + dcS. For a set A the sum tests whether the positive n for which A − n is in dcS themselves form a member of dcS. The stronger antecedent just below the question asks for **every** positive shift.

Even days separate these tests. All even shifts work using a two-cycle. An odd shift gives the odd days, which cannot contain all returns to a neighbourhood of the starting point. Two successive return gaps can be arranged to have their sum a return, excluding a set consisting only of odd numbers. Thus the family test passes while the all-shifts test fails.

[ShiftProblem.lean](lean/src/ShiftProblem.lean) gives `extreme`, `answer` and `dual_answer` for positive times. [Boundary.lean](lean/src/Boundary.lean) excludes any infinite finite-sums witness. Different starts may use different points or neighbourhoods. The zero coordinate of the construction is outside the quantified positive shifts.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I check.py
python3 -I replay.py
```

The [recorded run](lean/checks/) audited **81 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **14 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean).

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
