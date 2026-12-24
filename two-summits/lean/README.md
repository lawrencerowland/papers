# Lean 4 proofs for Two summits, one skyline

Lean 4.24.0 and mathlib v4.24.0. The manifest pins mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Replay

Clone the papers repository and keep [mountain-passes/lean](../../mountain-passes/lean/) alongside this project. Lake imports its Theorem 1 through a relative path. With elan, Git and Python 3 available, run these commands here.

```sh
lake exe cache get
lake build
python3 verify.py
```

The verifier calls `lake build` again, imports the project, checks `#print axioms` for all named declarations in this project, and runs twenty deliberately broken copies through Lean on standard input. It checks that each fails with a proof error. It leaves the sources unchanged. A successful run ends with

```text
Checked 671 theorems and 164 other declarations.
Passed 835 dependency checks and 20 negative controls.
```

For a quick look at the statements after building, run

```sh
printf '%s\n' 'import Paired' '#print Paired.two_records' '#print axioms Paired.two_records' '#check Paired.possible_heights' '#check Paired.exact_three' '#check Paired.uncountable_choices' | lake env lean --stdin
```

## Reading order

- [TwoSummits](TwoSummits.lean) contains the first construction and the common walking definitions. `example_pair` uses kilometres for all three coordinates. The general result is in arbitrary consistent units.
- [Basic](Paired/Basic.lean), [Pieces](Paired/Pieces.lean) and [Arms](Paired/Arms.lean) construct the smooth hills in kilometres horizontally and metres vertically. `false` designates A and `true` designates B.
- [Geometry](Paired/Geometry.lean), [Walking](Paired/Walking.lean) and [Camera](Paired/Camera.lean) prove the statements about the terrain, all continuous walks, and rays in the solid below the graph.
- [Law](Paired/Law.lean) uses Lebesgue measure, measurable sets and pushforwards. [Moments](Paired/Moments.lean) and [Bridge](Paired/Bridge.lean) handle the straight interpolation.
- [Paired](Paired.lean) imports the whole project. [Claim](Claim.lean) checks the intended statements separately.
- [Choices](Paired/Choices.lean) defines admissibility and all possible passes for a given law. [PassLaw](Paired/PassLaw.lean) links these to critical values of any one representative. [CriticalCover](Paired/CriticalCover.lean) proves the needed smooth planar covering result.
- [InverseClaim](Paired/InverseClaim.lean) states the general theorem with real exponents. [Inverse](Paired/Inverse.lean) supplies the simultaneous witnesses and [DigitCover](Paired/DigitCover.lean) checks the set in §13.
- [Three](Paired/Three.lean) gives both answers for §9, with and without the extra observations. See [verification](../verification.md) for which cameras are covered.
