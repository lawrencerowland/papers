# Verification record

[A finite-support countermodel to Theorem IV of Gödel’s ontological argument](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

Lean 4.8.0 on Linux checked sixteen modules at trust level 0. The final audit includes `Punctured.Binary.countermodel`, `External.interpretation` and `External.no_iv`. The log reports dependencies on `propext`, `Classical.choice` and `Quot.sound`. No warnings, errors or `sorryAx` appeared.

The separate derivability test with Lean 4.33.1 and the full K18 source in the published ZIP was outside this replay. The scope is the formal statements and the specified general semantics. The check cannot select the intended metaphysics of essence, establish the same result under full semantics or determine priority.

## How to repeat the check

[Read the construction](lean/Binary.lean) · [Interpretation](lean/CheckL.lean) · [Axiom audit](lean/Audit.lean) · [Complete published ZIP](https://experimentsin.ai/wider-interest/formal-philosophy/formal-philosophy-lean.zip)

With Lean 4.8.0 on the path, run `sh lean/check.sh` in this directory. The checker compiles all sixteen modules in order in a fresh directory. It uses the Lean distribution alone. The subset here contains the checker, its module list and exactly the source modules it calls.

## Published inputs

- [Paper](https://experimentsin.ai/library/research-notes/finite-support/)
- [PDF](https://experimentsin.ai/library/research-notes/finite-support/finite-support.pdf)
- [Lean archive](https://experimentsin.ai/wider-interest/formal-philosophy/formal-philosophy-lean.zip)

The [checksums](../SHA256SUMS) cover the files in this edition.
