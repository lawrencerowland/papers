# What survives a sparse deletion?

Working paper, research with Lawrence Rowland, 27 December 2026. Read the argument in [the TeX source](../paper.tex) or in [the PDF](../paper.pdf). For Glasscock and Le's two questions, it is enough to read pages 2–8. Pages 9–12 are a separate extension. No claim of independent expert review or priority.

## Where to begin a critical reading

1. For the order bound, compare the index in `src/Seed.lean` with page 2. The order r of the test in Lean gives r+1 generators. `one_set` only says that D minus C is null. It makes no assertion about C minus D.
2. Challenge the use of Haar measure on the smaller submanifold on page 4. Then check `Gate`, `FiniteFactor`, `Seminorm` and `Control` against the written argument. Positive weights in many separate intervals would be insufficient. The common finite word in `CommonDay` matters.
3. Compare [Idempotence](../../last-intersection/lean/src/Idempotence.lean) and `src/Applications.lean` with the two papers' definitions. The central-extension argument on page 8 has to supply `compatible`. The original proof that a dynamically central piecewise syndetic set is piecewise syndetic appears in Glasscock and Le, Theorem F. This package incorporates the separate proof from *The last intersection*.
4. The final seven modules are in `closure/`. Check `PolynomialInput.lean` and the precise quantifier order of `PolynomialData` in `ChooseRows.lean`. The proof requires a fixed smaller test and a common rank before the rows or old parameters are seen. `Closure.lean` finishes the implication. It never substitutes a sum of individual polynomial values for the polynomial of a sum.

## Dependencies of the claims

| Result | Checked inference | Required written mathematics |
| --- | --- | --- |
| Positive tuple density at a fixed order | `finite_sums`, `many_distinct`, `one_set` | `Tower` on actual nilsystem neighbourhoods, pages 3–6 |
| All orders, deletion and dual tests | `all_orders`, `modulo_eq`, `survives_iff` | Same, plus finite-rank nilsystem recurrence for the reverse inclusion |
| The proposed answers to Questions 7.5 and 6.7 | `question_7_5`, `question_6_7`, `almost_preserves` | `Tower` and compatibility of the true return tests, page 8 |
| Polynomial closure | `many_offsets`, `closure`, `scalar_closure` | Model estimate, uniform row choice, scalar theory and the interpretation of polynomial constructors, pages 9–12 |
| The open half-turn obstruction | `no_cube` | No nilsystem input. This alone gives no lower bound on the required nilpotency step. |

The names above are in namespace `FiniteSums`. The human argument for the analytic inputs is open to review. There is no end-to-end Lean construction of the nilsystem model.

## Shared sources

The first thirteen modules come from [The last intersection](../../last-intersection/lean/src/). Keep both folders in the same repository checkout. The replay checks every shared file against its expected SHA-256 digest, then compiles it from source. The other forty modules are here in [src](src/), [grid](grid/) and [closure](closure/). The theorem statements are in [Claims.lean](Claims.lean) and [Additional.lean](Additional.lean).

## Reproduce the checks

Use Python 3.10 or later and a prepared Lean 4.8.0 and Mathlib v4.8.0 installation. The scripts use only Python's standard library and the local Lean installation. They perform no downloads. With Lean on PATH, Mathlib and its compiled dependencies on LEAN_PATH, run from this directory

```sh
python3 -I small.py
python3 -I verify_all.py
```

Alternatively run `lake env python3 -I /absolute/path/to/verify_all.py` from the prepared Mathlib checkout. The Lean build is in a fresh temporary directory and can take several minutes.

Compare with `checks/small.log` and `checks/full.log`. The first 46 modules have 65 + 168 + 22 named results. The seven closure modules add 30, giving 285 named results in 53 modules. The build audits the printed axiom dependencies for every named theorem against propext, Classical.choice and Quot.sound. The second pass through the same Lean kernel checks 382 theorem constants, including generated ones. It skips 164 unsafe or partial auxiliary declarations and refuses to skip any theorem. This is a consistency check of the build using the same kernel.

The 21 earlier controls are run together at the original stage. At the final stage all 35 controls (those same 21 and 14 more) are run with one change per test file. Every changed proof must fail with a single type error at the expected example. Failure of a proof term cannot establish the falsity of a modified statement. The finite arithmetic checks separately target signed offsets, sums before polynomial evaluation, repetitions, simultaneous row choice, strict endpoints and an exact integration check on a torus. For the last check the shear (x,y) ↦ (x,y+x) is a niltranslation on the quotient of ℝ² ⋊ ℤ by ℤ² ⋊ ℤ for this shear action. The first commutator subgroup lies on the vertical axis and is central. The fundamental torus has Haar area one. None of the finite tests checks an infinite limit.
