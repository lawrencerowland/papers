# One printing, many readers

Working paper, 27 December 2026. Research with Lawrence Rowland. Prescribing relative fixed algebras of a disjoint union of coloured cycles. No claim of priority or independent scrutiny.

## What to try to break

* Does sharing an unchanged stretch twice transfer one table to another on a recognisable set of indices? See `Families.lean`, especially `local_needed`.
* In §9, the accessible inactive tasks need not be constant across two wheels. Why can a single wheel with a large enough budget within the class remove the discrepancy? Compare `necessary_match` and `account` in `Classification.lean`.
* Compare the conditions on an arbitrary printing, on the chosen realisations and on all possible swap subsets. Only chosen realisations must preserve counts. Compare `offered` with `families`. Theorem 4 permits different entries in the same library to have different counts.
* Check the two orders of quantification. A known countable family can be served with a growing budget even when the editable fraction tends to zero. Then a library prepared for all orders needs continuum many entries.

## Reproduction

Use Python 3.10 or newer, Lean 4.8.0 and a prepared Mathlib v4.8.0 with its dependencies. There is no dependency on another paper. The scripts use the Python standard library and make no downloads. In this directory run

```sh
python3 -I examples.py
```

With the Lean binaries on PATH and the built libraries on LEAN_PATH run `python3 -I replay.py`. Alternatively from the prepared Mathlib directory run

```sh
lake env python3 -I /path/to/papers/one-printing/lean/replay.py
```

Library paths are resolved before changing directories. The compiler must be available to subprocesses running in a temporary directory. The supplied logs use the first method.

## Scope

* The proof builds all 17 modules from source. Each named theorem is checked with `#print axioms` against the permitted set of `propext`, `Classical.choice` and `Quot.sound`. The 442 declarations include routine lemmas. Compiler warnings and missing audits are rejected.
* `Replay.lean` rechecks the declarations via Lean's kernel with only the external imports preloaded. Of 1,430 constants, 430 unsafe or partial auxiliaries are skipped, with no theorem skipped. The 614 theorem constants include generated declarations. This second pass uses the same kernel.
* `Claims.lean` is compiled first as written and then with each of 14 changes. A failure must be a type mismatch in the designated region. Such a test shows that the original proof fails at the altered type. It does not refute the new proposition.
* `examples.py` checks finite examples and two deliberate defects independently of Lean. Its 793-place test varies seven tile values and checks every unordered pair of distinct outcomes. No finite example establishes a limiting assertion.
* The prose proof uses initial positions for readings, while Lean uses centres. A shift of the starting point converts an odd-length window in one convention to the other. The Lean representation of an order on actual sets includes all finite modifications. The quotient, lift and fixed-set statements are also checked. Reindex the opening example by setting n = i + 1.
* `Appendix.md` describes the scope of the additional tests of the inspector and restrictions on permitted edits. The interpretation of a test as evidence or an informational entitlement remains a separate matter.

## Guide to src

| Source | Subject |
| --- | --- |
| `Schedules`, `Readings` | Repeating labels and ranks, finite views, Boolean tables, admissible orders. |
| `CircularWords`, `Decoding`, `Limits`, `Rotations` | Earlier direct construction, growth of lengths and the limits on word inspection. |
| `InvariantSets` | Actual quotient by finite differences, the lift, `fixed_iff`, `intersection`, `relative_eq`. |
| `Counting`, `Variables` | Inspection by counting logic, the number of variables, traces and eventual agreement. |
| `Adjacency`, `LibrarySize`, `Stability` | Edits, the cardinal obstruction, arbitrary changes on prescribed sets. |
| `TwoHalves`, `Deciphering` | Paired tiles, local exchanges, exact counts, recognition, common readings. |
| `PermittedSites` | A list of legal swaps fixed before an order arrives. Theorem 4 is `exact`. |
| `Families` | Necessity of the two tests, allocating requests and counting usable positions. |
| `Classification` | Theorem 1 is `classification` and `norm`. See `absolute`, `two_to_many`, `any_list` and `sparse_result` for the corollaries. |
