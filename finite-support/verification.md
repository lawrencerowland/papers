# Verification record

[A finite-support countermodel to Theorem IV of Gödel’s ontological argument](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

## What exactly have we established?

**Can one individual pass every finite selection of positive tests yet never pass them all?** In the [binary stream model](paper.md#positive-properties-point-to-a-missing-world), ask for zeros in the first hundred positions. A one in the next position is allowed. Requiring zeros everywhere would leave only the excluded stream.

The [Lean check](lean/Claim.lean) covers the [binary conjunction rule](lean/Cylinders.lean#L33), the missing joint witness in [`Cylinders.noG`](lean/Cylinders.lean#L72) and the typed [`countermodel`](lean/Binary.lean#L127). The restriction to finite-prefix properties matters. A rule closing positivity under arbitrary collections would change the problem.

## Recorded replay

Lean 4.8.0 on Linux checked sixteen modules at trust level 0. The final audit includes `Punctured.Binary.countermodel`, `External.interpretation` and `External.no_iv`. The log reports dependencies on `propext`, `Classical.choice` and `Quot.sound`. No warnings, errors or `sorryAx` appeared.

The extra check below connects the model to the calculus. The scope is the formal statements and the specified general semantics. The check cannot select the intended metaphysics of essence, establish the same result under full semantics or determine priority.

## How to repeat the check

[Read the construction](lean/Binary.lean) · [Interpretation](lean/CheckL.lean) · [Axiom audit](lean/Audit.lean) · [Replay script](lean/check.sh)

With Lean 4.8.0 on the path, run `sh lean/check.sh` in this directory. The checker compiles all sixteen modules in order in a fresh directory. It uses the Lean distribution alone. The subset here contains the checker, its module list and exactly the source modules it calls.

## Derivability in the calculus

The [extra proof](lean/full/NoProof.lean) uses the same model with Lindheim’s **complete K18**. Download the [original ZIP from Zenodo, record 23795768](https://zenodo.org/records/23795768/files/ontological-lgeneral-semantics.zip?download=1). Keep the ZIP intact. With Python 3.9 or later and **Lean 4.33.1**, run this from the repository root.

```sh
python3 finite-support/lean/full/check.py /path/to/ontological-lgeneral-semantics.zip
```

The [runner](lean/full/check.py) checks both SHA-256 digests. It reads only `checks/K18-FMAll.lean` from the archive, replaces the interface import in a temporary copy and compiles at trust level zero. The originals stay untouched.

On 23 December 2026 the model replay agreed with the earlier record apart from the platform line. The second run ended with `Full derivability check passed.` Warnings concerned unused arguments, names and a deprecated spelling. Check these four conclusions in the output.

| Premise | Lean declaration | Result |
|---|---|---|
| Binary conjunction | `External.not_derivable` | No derivation of Theorem IV |
| Binary conjunction | `External.no_collapse_derivation` | No derivation of modal collapse |
| The stronger rule for collections | `External.two_members` | The countermodel violates the new premise |
| The stronger rule for collections | `External.derivable_with_two` | The calculus derives both conclusions |

## Files in this edition

- [Paper](paper.md)
- [Original PDF](paper.pdf)
- [Lean sources and module list](lean/)

The [checksums](../SHA256SUMS) cover the files in this edition.
