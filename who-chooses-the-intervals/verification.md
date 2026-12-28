# Who chooses the intervals? · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

[Blahodatna, Detmold, Glasscock and Le, Question 6.3](https://arxiv.org/pdf/2610.10416v1#page=38) quantifies over semigroups. Intersect with each thick set H. Does the existence of finite-sums lists of every finite length inside that intersection force an infinite list there?

The sequence can depend on H. The whole positive line passes the infinite test separately on every thick H. One can choose the next term by translating the previous finite set of sums, including zero, into H. A single sequence working across all H would already fail for the thick tails, which have empty intersection.

[ManyWindows](lean/src/ManyWindows.lean) and [NoInfinite](lean/src/NoInfinite.lean) give the construction and obstruction. The Lean example uses addition on the nonnegative integers, which suffices for the semigroup question. All chosen terms are positive, and the paper gives the positive-integer reading. [Theorem 3.1(2) of Bucci et al.](https://arxiv.org/pdf/1301.5118#page=7) supplies the older example and binary argument. The extra quantifier over prescribed thick sets is central here.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I check.py
python3 -I replay.py
```

The [recorded run](lean/checks/) audited **33 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **12 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean).

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
