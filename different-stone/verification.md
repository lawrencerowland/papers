# A different stone for each question · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

How small can the support of a nonnegative distribution be if all common q-mark readers give the same observations as a different finite distribution? Each reader applies one map to all occurrences. For ordered responses the target is the raw word. When only totals are recorded the target is the raw count vector.

Take the uniform distributions on {RG, GB, BR} and {GR, BG, RB}. Every binary reader merges two colours, and exchanging those two takes one tray into the other. If we can ask “red?” at the first position and “green?” at the second, yes–yes occurs with probability 1/3 on the first tray and zero on the second. If we retain only totals, RG and GR already represent the same bag.

[Claims.lean](lean/Claims.lean) checks the half-factorial threshold and selected extremal statements. [InstallationClaims.lean](lean/InstallationClaims.lean) compares recoded and raw profiles with the earlier possession clause. The polynomial classification and philosophical interpretation have separate limits, set out in the [section guide](lean/#guide-to-the-paper).

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I examples.py
python3 -I replay.py --papers ../..
```

The [recorded run](lean/checks/) audited **353 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **23 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean) · [Installation statements](lean/InstallationClaims.lean).

## Lamp checks

The total comprises 318 named results for the trays and 35 for the [lamp note](six-lamps/verification.md). Follow the [lamp instructions](lean/#the-lamp-supplement) to reproduce the witnesses and 84 integer certificates. The 14 imported modules from [the first paper](../whose-necessity/) are checked against their pinned hashes.

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
