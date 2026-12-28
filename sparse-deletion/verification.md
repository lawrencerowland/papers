# What survives a sparse deletion? · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](lean/)

## What exactly have we established?

[Glasscock and Le, Question 7.5](https://doi.org/10.1017/etds.2026.10331) asks for all nonempty subsums of lists of every finite length in each dynamically central piecewise syndetic set. The list may change with the length. [Question 6.7 in their companion paper](https://arxiv.org/pdf/2408.12785v3#page=39) asks about sets meeting every IP₀ set. Equivalently, for some fixed length they hit a nonempty subsum of every list. The proposed conclusion is dynamically **central** syndeticity.

The set of positive integers from 4 onwards hits a subsum of every four positive integers, by taking all four. The pair (1, 2) has no subsum there. The rank is chosen once, and need not be every rank. [Who chooses the intervals?](../who-chooses-the-intervals/) gives the separate contrast between arbitrarily long finite lists and one infinite list.

In [Applications.lean](lean/src/Applications.lean), `question_7_5` and `question_6_7` both assume `Tower G` and `compatible G`. The paper must provide these for the intended return tests. The proof on page 4 and the argument on page 8 merit independent scrutiny. [Page 14](paper.md#p14) credits the prior stronger return statement in the Farhangi submission, Proposition 3. The alternative verification uses Leibman.

The extension on pages 9–12 additionally requires a uniform choice before the rows are seen. For p(t) = t² and two copies of (1,1), summing the two shifted outputs gives 4. Applying the polynomial after the sum gives 6. [Closure.lean](lean/closure/Closure.lean) uses the latter operation. It assumes the specified polynomial data.

## Replay

Use Python 3.10 or later, Lean 4.8.0 and a prepared Mathlib v4.8.0 checkout. Put the compiler on `PATH` and the compiled libraries and their dependencies on `LEAN_PATH`. The [proof guide](lean/) also describes the library setup. Run from this paper’s directory in a checkout of the repository.

```sh
cd lean
python3 -I small.py
python3 -I verify_all.py
```

The [recorded run](lean/checks/) audited **285 named results** including lemmas, repeated the kernel check in the same Lean implementation and rejected **35 altered statements** with the supplied proofs. Rejection tests the sensitivity of a proof to its statement. A changed statement could have a different proof. [Selected statements](lean/Claims.lean) · [Extension statements](lean/Additional.lean).

The 285 include the 65 results of [The last intersection](../last-intersection/). The verifier checks their source digests before compiling them. [The dependency table](lean/#dependencies-of-the-claims) lists the mathematical inputs still needed.

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
