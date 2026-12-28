# A dynamically thick set with no countable representation

Working paper, 27 December 2026. Research with Lawrence Rowland. Proposed answer to [Glasscock and Le, Question 7.3](https://doi.org/10.1017/etds.2026.10331), journal pp. 160–161. See also [the preprint](https://arxiv.org/pdf/2602.11426#page=43). The paper PDF accompanies this archive. No claim of priority or independent review is made.

## First checks

Compare the definitions from `Time` through `form` in `src/Statement.lean` with Glasscock and Le, §§1.2.2, 2.2.1, 4.4 and 7.1. The theorem `ThickTimes.Positive.answer` asserts existence of a dynamically thick set with no such form. It uses the actual positive integers as a subtype. The metric and compactness hypotheses are explicit. The chosen point and nonempty open set make a separate nonemptiness hypothesis redundant. The quantification uses Lean's first universe of types. The mathematical proof applies to every compact metric system.

In the core modules, membership at coordinate i means membership at time i + 1. Displacements of words are zero-based. Check the two offsets in `bridge`, the order of the quantifiers in `many_delays`, and the predecessor in `shared_counter`. The single point is chosen after the proposed countable family.

## Reproduction

The proof files have no dependency on other papers. Run these commands in this directory.

```sh
python3 -I finite.py
```

Use Python 3.10 or newer, Lean 4.8.0 and a prepared Mathlib v4.8.0 with its dependencies. The scripts use the Python standard library and make no downloads. With these Lean binaries on PATH and the built Mathlib and dependency libraries on LEAN_PATH, run `python3 -I replay.py`. Alternatively, in that Mathlib checkout run

```sh
lake env python3 -I /path/to/papers/thick-times/lean/replay.py
```

Library paths are resolved before changing directories. The toolchain must be available to subprocesses in a temporary directory. The logs in `checks/` used the first method.

## Scope of the evidence

* All six source modules are compiled from scratch. The replay rejects warnings, missing audits and unapproved axioms. All 103 named theorems, including auxiliary lemmas, are audited using `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
* `Replay.lean` feeds the declarations back into Lean's kernel with only the external imports preloaded. This is a second pass using the same checker. Of 267 constants, 72 unsafe or partial auxiliary declarations were skipped. No theorem was skipped. The 124 theorem constants include generated declarations.
* `Claims.lean` is compiled as written and again with the ten changes in `replay.py`. Each changed statement must give a type mismatch in the designated region. This only shows that the supplied proof fails at the altered type.
* `finite.py` builds four words as literal strings. It checks signed copies, joins, residues, sliding windows and delays, and detects a reversal of the offsets. These examples do not establish the general claims.
* The cardinal observation in §5 and the match to the published question involve judgements outside the formal proof. This example admits a compact family with continuous choice. It leaves the general weakening after Lemma 7.4 and both general splitting questions undecided.

## Guide to the files in src

| File | Claims |
| --- | --- |
| `Words.lean` | The recurrence for the words, occurrences with both signs, `long_piece`, `aligned`. |
| `TimeSet.lean` | The distinct word used to define the set. `opposite`, `wraps`, `eventually_in_language`, `repeats_hit`. |
| `Delays.lean` | A common delay and its syndetic translates, followed by the choice of continuation. |
| `DynamicalSystems.lean` | The compact shift, minimality, two recurrence properties of visits, `thick_parts`, dense open gap conditions. |
| `Counterexample.lean` | The Baire intersection, a return starting inside the open set, `question_7_3`, `covered`, `compact_description`. |
| `Statement.lean` | Positive times and comparison with the core indexing. Consequences include `outside`, `hereditary`, `parts`, `separation`. |
