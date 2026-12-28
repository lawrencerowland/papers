# A different stone for each question · Lean and finite checks

One set of proof files serves the [paper](../paper.md) and [the lamp note](../six-lamps/). Read the [verification guide](../verification.md) for the distinct questions.

## Where to start

* Read the first two pages of the paper, then §§14–18 for the question about changing language. The small table on page 2 concerns the number of different responses on a tray. The tables in [the lamp note](../six-lamps/paper.md) count labelled worlds in two installations.
* Run `python3 -I examples.py` for the short concrete checks. They use Python integers and exact fractions. They check the constructions for two through five marks, the final grid calculation in §12 and all 256 pairs of questions on the §13 example. No finite sample proves a general bound.
* `Claims.lean` and `InstallationClaims.lean` give selected statements in one place. Read each hypothesis before interpreting the result.
* [Recorded runs](checks/) include the output of each procedure. Use the [repository manifest](../../SHA256SUMS) to check the files.

## Replay the proofs

Use Python 3.10 or newer, Lean **4.8.0** and a built **Mathlib v4.8.0** with its dependencies. The Python checkers use the standard library. The supplied scripts do no downloads. The full run also needs the fourteen sources unchanged in this repository since [revision 9e308f5](https://github.com/lawrencerowland/papers/tree/9e308f5df50306c56990253c366fbf9bccff43fa). Only `lean/IVBase.lean` and the thirteen listed files under `lean/whose-necessity/` are read. The script verifies their exact bytes against the digests in `replay.py`. These earlier sources are not duplicated here.

In a prepared Mathlib v4.8.0 checkout, set the paths in the following commands to this folder and, for the full replay, the root of this repository. Use the Lean toolchain of this Mathlib release for both runs. Keep its binaries on PATH in subprocesses, since compilation is done in a clean temporary directory.

```sh
cd /path/to/mathlib4
lake env python3 -I /path/to/papers/different-stone/lean/replay.py --core
lake env python3 -I /path/to/papers/different-stone/lean/replay.py --papers /path/to/papers
```

Equivalently, put the Lean release binaries on PATH and the built Mathlib and dependency libraries on LEAN_PATH, then invoke Python directly. That is how the recorded runs were made. The short run requires no earlier papers. It covers 24 modules, including two for the lamp note. The full run builds 49 modules from source, 14 from the pinned revision and 35 here.

### What was checked

The full run checks **318 newly named theorems** for the reader paper and **35** for the Ada and lamp analysis. These figures include auxiliary lemmas. The script audits each new theorem with `#print axioms`. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. It rejects warnings and missing checks. Mathlib and its dependencies are the trusted external imports.

`Replay.lean` invokes Lean's own `Environment.replay` on the modules in the run, beginning with their external imports. This is a second pass through the same kernel. In the full run 1,681 constants were collected, 670 unsafe or partial declarations were skipped and 613 theorem constants were checked, including old and generated declarations. The script fails if a theorem would be skipped. The full check accepted 23 selected statements and rejected the same proofs against 23 altered statements with type mismatches. These controls test sensitivity to the statement. Rejection by this procedure does not prove an altered proposition false.

### Guide to the paper

Section numbers refer to the 21-page version. Filenames below are relative to `src/`, omitting the `.lean` extension.

| Sections | Main proofs | Boundary |
| --- | --- | --- |
| 1–3 | `Isolation` has `factorial_bound`, `cover_bound` and `worlds_bound`. See `Parity`, `Tally`, `Bins`, `Mass`, `Ranks` for examples, counting and recovery. | Word positions and raw letters may be infinite. The formal totals use integer entries and a finite alphabet. Finite subfamilies give the arbitrary-tray deduction for bags. The adaptive interpretation is a deduction. |
| 4–6 | `Solo`, `Costs`, `Three`, `Square`, `Attain` for words. `Merge`, `TwoBins`, `Shift`, `Ranks` for totals. | The constructions and lower bounds distinguish one omission, two incomparable trays and complete loss of common records. |
| 7–9 | `Slices`, `Palette`, `Donors`, `Legs`, `Rigidity`, `Three`, `Minimum`, `Steps`, `Tally`. In particular `classification`, `possible`, `Shape.flips`, `Shape.connected`, `sharp_form`. | Lean gives the common alphabet, blocks, flips, connectivity, size and weights. Describing the result as permutation parity and taking the group consequence are deductions. |
| 10–12 | `Mass.terms` gives the lower bound on support at the coefficient level. | The polynomial interpretation, equality classification, lifting through an identification, affine-plane reduction and minimum-side argument are mathematical proofs. |
| 13 | `examples.py` tests the explicit example. | The nine-direction and sweeping arguments are mathematical proofs. |
| 14–15 | `Instruments`, `Rotors`, `Dial`, `Worlds`. See `modal_bound`, `cyclic`, `worlds`. | The formal finite construction provides every power of a generator as a button. A single generator traverses that cycle. The lower bound allows arbitrary buttons. |
| 16–17 | `Instruments`, `FiniteReaders`, `Button`, `Finitary`, `Tape`. See `closing`, `criterion`, `one_button`, `matched`, `cross`, `coherent`, `example_full`. | The model uses the original restricted possession clause, the same gold individual, everyone present and universal access. The unbounded collection of finite readers is closed under finite Boolean operations. The earlier example with a uniform cap on marks uses a different pool. |
| 18 | `Comparison.isolates`, `Comparison.comparison`, `Comparison.prior`, `Tape.breaker`. | The test can inspect every pair, including the diagonal. The general construction can use the target range. A fixed test suffices for surjective responses. |

The checks make no determination about which properties are intrinsic or which tests a jeweller ought to allow. They do not assume full higher-order comprehension.

## The lamp supplement

Read [the lamp note](../six-lamps/paper.md) for definitions, the reduction to a finite search, the general argument and the scope of the machine checks. `AdaDisplay` separates the present signal, the complete record of that signal, an identifying badge and a report shared by the gold reference. `Weight`, `MenuPrice`, `Faces` and `Contacts` give the other checked lemmas. The combinatorial reductions and the asymptotic construction include mathematical arguments outside Lean.

From this directory run the following commands without optimization. None needs an optimization solver.

```sh
cd lamps
python3 -I frontier.py
python3 -I certificates.py
python3 -I lamps.py
```

The first tests fifteen installations. The second constructs the integer constraints and verifies 84 certificates. Modes 0, 1 and 2 mean menus, counts and uniform frequencies. The last program tests the larger construction at every even size from four to twelve and every allowed number of inspections there.
