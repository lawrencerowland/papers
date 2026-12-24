# Lean 4 proofs for Two summits, one skyline

Lean 4.24.0 and mathlib v4.24.0. The manifest pins mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Replay

With elan, Git and Python 3 available, run these commands in this directory.

```sh
lake exe cache get
lake build
python3 verify.py
```

The verifier calls `lake build` again, imports the project, checks `#print axioms` for every project theorem and definition, and runs eleven deliberately broken copies through Lean on standard input. It checks that each fails with a proof error. It leaves the sources unchanged. A successful run ends with

```text
Checked 182 theorems and 37 definitions.
Passed 219 dependency checks and 11 negative controls.
```

For a quick look at the statements after building, run

```sh
printf '%s\n' 'import Paired' '#print Paired.two_records' '#print axioms Paired.two_records' '#check Paired.changed_law' '#check TwoSummits.example_pair' | lake env lean --stdin
```

## Reading order

- [TwoSummits](TwoSummits.lean) contains the first construction and the common walking definitions. `example_pair` uses kilometres for all three coordinates. The general result is in arbitrary consistent units.
- [Basic](Paired/Basic.lean), [Pieces](Paired/Pieces.lean) and [Arms](Paired/Arms.lean) construct the smooth hills in kilometres horizontally and metres vertically. `false` designates A and `true` designates B.
- [Geometry](Paired/Geometry.lean), [Walking](Paired/Walking.lean) and [Camera](Paired/Camera.lean) prove the statements about the terrain, all continuous walks, and rays in the solid below the graph.
- [Law](Paired/Law.lean) uses Lebesgue measure, measurable sets and pushforwards. [Moments](Paired/Moments.lean) and [Bridge](Paired/Bridge.lean) handle the straight interpolation.
- [Paired](Paired.lean) collects the joint assertion in `Paired.two_records`. See [the verification guide](../verification.md) for the scope of the conventional arguments.

The project contains no formalisation of the general inverse theorem, the relocated third hill or the external critical-value theorems.
