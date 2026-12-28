# The last intersection

Working paper, 27 December 2026. Research with Lawrence Rowland. Proposed answer to [Glasscock and Le, Question 7.6, p. 162](https://doi.org/10.1017/etds.2026.10331). No claim of priority or independent review.

## Start here

Read `src/Idempotence.lean` for the theorem `shifts` using the positive integers. The result is the inclusion dcPS ⊆ dcPS + dcPS. We do not establish the converse, the stronger suggestion following the question, or an answer to Question 7.5 here. Compare the paper at pp. 122–123, 127–129, 131–136 and 162.

* `dcS` consists of supersets of positive return sets to neighbourhoods of a point in a compact metrizable minimal system. The variable x supplies nonemptiness. The formalization takes spaces in Lean’s first type universe. It is enough to consider such spaces for metric compacta. A countable dense sequence gives a distance-coordinate embedding into a countable product of real lines.
* `dcT` tests pointwise recurrence directly by quantifying over systems, points and open neighbourhoods. Minimality means that every positive orbit is dense. There is no invertibility assumption.
* `dcPS` requires an exact intersection of one set from each of those families. Its dual consists exactly of sets whose intersection with every dcS set remains dcS.
* The characterization in `InBothDirections` belongs to Glasscock and Le. See also [their companion paper, Theorem B](https://arxiv.org/pdf/2408.12785v3) and [Li and Yang, Theorem A and §3](https://arxiv.org/abs/2610.30554) for a group version. The interval argument is included to make the formalization independent of an omitted mathematical lemma.

## What to scrutinise

1. The word “idempotent” is used in the sense specified in Question 7.6. Passing to duals reverses inclusion and preserves the order of the factors. Check `dual_plus`, `transfer` and `preserves_double`.
2. In `maintain`, the unshifted factor is inserted last. The finite testing set can be empty. No assertion says that dcS is a filter or that two arbitrary dcS sets intersect.
3. Supports constrain only the ones of a word. At every stage the new word has two end copies. In a gap the longest available word is chosen first. The test window in `covers` can protrude beyond the gap containing the proposed placement. The copy recovered by `overlap` lies inside both the window and the word it uses.
4. The word begins at time zero. Only positive iterates are used to define visits. `language` includes sequences all of whose prefixes occur with bounded gaps in the reference sequence. The proof directly checks compactness, metrizability, continuity and minimality for this system.
5. The additional proof of arbitrarily long stretches of bounded gaps is in `LongIntervals`. Passing from that conclusion to dynamically piecewise syndetic sets in the last page of the note uses Glasscock and Le's Lemma 2.11 outside the formal proof.

## Reproduction

Use Python 3.10 or newer, Lean 4.8.0 and Mathlib v4.8.0 with dependencies already built. The scripts make no downloads. In this directory run

```sh
python3 -I check.py
```

With Lean on PATH and the library dependencies on LEAN_PATH run `python3 -I replay.py`. Alternatively in that prepared Mathlib checkout run

```sh
lake env python3 -I /path/to/papers/last-intersection/lean/replay.py
```

Library paths are resolved before changing directories. Make sure the compiler is available in the temporary directory in which the proof is built. The logs in `checks` use the first method.

## What was checked

* The 13 modules build from source. The 65 named declarations include lemmas. Each has a `#print axioms` check. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Compiler warnings and missing audits are treated as failures.
* `Replay.lean` replays with the same kernel and only library dependencies preloaded. Lean classifies 34 of the 205 constants as unsafe or partial auxiliaries. No theorem is skipped. The 94 theorem constants include generated results.
* `Claims.lean` is compiled as written and with the 16 changes in `replay.py`. Altered obligations must each produce a type mismatch in their own region. A changed statement might be provable by other means.
* `check.py` independently tests literal words on 16,384 support masks and 64 periodic supports. It also exhibits a finite failure if one fills the gap shortest first. This concerns the stated window bound, without asserting that every other construction fails.
* The checks do not settle the adequacy of the mathematical translation, the prose argument or priority.

## Guide to the modules

| Module | Subject |
| --- | --- |
| `FamiliesOfSets` | Family sums, complements and the dual of the intersection family. |
| `Interior` | The finite-intersection property, inheritance, bounded gaps and adjoining finitely many shifts. |
| `FamilyConclusion` | Main algebraic implication on an additive semigroup, with no commutativity assumption. |
| `NaturalTime` | Syndeticity on positive integers, words and the bound for a fitting placement. |
| `Blocks` | Matching and overlap inside a test window. |
| `Greedy` | The longest available block and termination by induction on gap length. |
| `Growth` | Extension between two copies of the preceding word. |
| `History` | The nested sequence and stability of each coordinate. |
| `LimitsOfBlocks` | Bounded gaps for every prefix of the limit. |
| `Dynamics` | Compact minimal system, dense positive orbits. |
| `InBothDirections` | The dynamical definition and both implications of the known criterion. |
| `Idempotence` | Direct definitions of pointwise recurrence and dcPS, the proposed answer and its dual. |
| `LongIntervals` | Additional consequence concerning piecewise syndeticity. |
