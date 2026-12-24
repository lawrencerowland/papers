# Matching binary records and the limits of Gromov–Hausdorff distance

## What exactly have we established?

**Which promise?** In [§1](../paper.md#1-the-offer) the jeweller may choose a coupling after learning a finite list of rows. Zero Weyl discrepancy permits different bits. A single flash in a row of zeros changes the record but has discrepancy zero. Even the best coupling for the full array can have positive cost, although each finite list admits a coupling at zero cost on that list.

**What if each test demanded equality of a reading taken separately from each record?** For countably many Borel readings in standard Borel spaces the answer changes. Perfect matches on all finite lists give identical finite-dimensional distributions, hence identical laws for the sequence of readings. Conditioning each stock on that common sequence gives a coupling matching all readings at once. This is a written comparison. It shows why the meaning of a test matters.

**Which claims were checked?** The [transport theorem](probability/Weak_Continuity.thy#L86) allows the translation to depend on the two parameters and the finite list. The [geometric theorem](probability/Continuous_Tables.thy#L7) gives continuity of the individual table entries and uniform convergence of the distances between spaces. Neither theorem supplies a Borel rule for choosing optimal matches. Both use Cantor parameters. For [Kurka’s question](https://arxiv.org/pdf/2204.08375#page=10), [the comparison proof](formal/Equivariant_Readings.thy#L11) assumes the category properties used in §6.

**How was the comparison made?** Two AI readings were retrospective. One reader saw the question and sources, the other the formal statements and definitions without the manuscript. The mathematical sources and session files are unchanged from the 24 December proof archive. Independent human review remains open, including the written steps in [§11](../paper.md#11-what-was-checked) and the judgement of naturalness in [Problems 39](https://arxiv.org/pdf/1804.11164#page=31) and [42](https://arxiv.org/pdf/1804.11164#page=32).

## Replay

Change into this directory, `matching-binary-records/isabelle`, which contains `ROOTS`. Use stock [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/) with its executable on the path.

```sh
isabelle version
isabelle build -j1 -o threads=2 -o parallel_proofs=0 -D .
```

An exit status of zero indicates success. The distribution supplies HOL-Library, HOL-Analysis and HOL-Probability. The first build of these libraries can require substantial memory and time. There is no AFP dependency. For a smaller check of the deterministic arguments and examples alone, run

```sh
isabelle build -j1 -o threads=2 -o parallel_proofs=0 -D formal -D geometry -D audit
```

For a clean check of all four project sessions with saved heaps, the command used here was equivalent to

```sh
isabelle build -c -b -j1 -o threads=2 -o parallel_proofs=0 -D .
```

The clean run finished all four sessions with the distribution libraries already built. The flag `-c` clears previous build products of selected sessions. You can verify the source files on systems with GNU coreutils by running `sha256sum -c SHA256SUMS` here.

## Two entry points

Both start with a function d on Cantor space (binary streams indexed by natural numbers). `unit_pseudometric` requires a pseudometric valued in [0,1]. `analytic_input` in [Analytic_Input.thy](probability/Analytic_Input.thy) requires that every positive strict sublevel be the projection of a closed set with a Baire-space witness. Its lemma `simultaneous_trees` derives the required prefix tests.

1. **Theorem 1, §§1–5.** [Weak_Continuity.thy](probability/Weak_Continuity.thy), `matching_binary_records`. A single injective measurable family of probability laws has zero singleton masses and sequentially continuous integrals against bounded continuous tests. Its transport distances equal d. There is an optimal translation of constant pointwise cost that can also give zero Weyl discrepancy on any prescribed finite set of rows. [Transport_Laws.thy](probability/Transport_Laws.thy) defines the infimum over all probability couplings with the required marginals on the product measurable space and proves the lower bound for arbitrary couplings.
2. **Theorem 7, §8.** [Continuous_Tables.thy](probability/Continuous_Tables.thy), `metric_approximation`. A single construction gives continuous entries, the exact off-diagonal floor max(1/k, d), uniform error at most 1/k and convergence. See [Uniform_GH.thy](geometry/Uniform_GH.thy) for `countable_table`, `genuine_metrics`, `exact_floor` and `finite_dependence`. The nonzero distances are between 28 and 50.

## Guide to the sources

| Session | Folder | What to inspect |
| --- | --- | --- |
| Weyl_Transport | formal | Closed branches, parity and finite paths, pricing, binary records, deterministic bounds, translations and the conditional argument for §6 |
| Weyl_Geometry | geometry | Countable metric tables, rigidity of the anchors, recovery from one branch, upper and lower bounds on distortion |
| Weyl_Examples | audit | Attempts to omit hypotheses, an adaptive inspection bound and the metric part of Proposition 7a |
| Weyl_Laws | probability | Analytic input, continuous tables and records, measurability, fair products, probability couplings, weak tests and the dependency audit |

For a small worked example start with `three_prices` in [Dense_Classes.thy](probability/Dense_Classes.thy) and `two_transport_prices` in [Matching_Laws.thy](probability/Matching_Laws.thy). Eventual equality has price zero and everything else costs one third. A single flash differs from the all-zero stream but has transport distance zero from it. Their geometric distance at k = 5 is one fifth. Comparing all zeros with all ones gives one half at k = 2 and one third at k = 5.

As a separate control, the replay checked the last comparison in `three_prices` under the same tree hypothesis. In a disposable copy, replacing 1/5 by 0 left the proof with a false goal. This tests the positive floor for distinct inputs at pseudometric distance zero.

## Specific tests and boundaries

- In §4, [No_Common_Bound.thy](audit/No_Common_Bound.thy) gives a counterexample with unboundedly many changes. [Maximum_Is_Too_Small.thy](audit/Maximum_Is_Too_Small.thy) treats the two-edge undercharge.
- In §5, [Inspection_Budget.thy](audit/Inspection_Budget.thy) checks the sum bound of 2^b − 1 for binary answer histories under a per-question budget. Its probabilistic application and the posterior calculation for receipts are written arguments.
- In §6, [Equivariant_Readings.thy](formal/Equivariant_Readings.thy) checks the distance and orbit comparisons in a locale. Inspect the hypotheses of `reading_action`, including invariance and the category property of the comparison sets. The Borel argument, topological realisation and application of Kurka's theorems are in the paper.
- In §8, [Isolated_Levels.thy](audit/Isolated_Levels.thy), [Moved_Sequence.thy](audit/Moved_Sequence.thy) and [Recovery_At_Limits.thy](audit/Recovery_At_Limits.thy) check the ultrametric and the recovery of eventual equality at limits under the stated assumptions. The selection and nonreducibility arguments require the written proof and the cited results.

The formal Weyl bound uses the infimum of the worst window averages in [Weyl_Windows.thy](formal/Weyl_Windows.thy). The usual limit follows by subadditivity as explained in §1. The geometric value in [Correspondence_Value.thy](geometry/Correspondence_Value.thy) uses the correspondence formula, with half the distortion. Section 8 explains the identification with the embedding definition. The passage to arbitrary standard Borel domains, the further examples and variants, §§7, 9 and 10 and the literature comparisons require mathematical review.

## Trust and scope

The four sessions contain 59 mathematical theory files and one read-only dependency audit. The 376 named proof declarations include auxiliary lemmas and corollaries. This is a source count. [Proof_Dependencies.thy](probability/Proof_Dependencies.thy) requires all 59 project ancestor theories to be present and checks the oracle dependencies of the static facts they introduce, including concealed facts. The build fails on any such dependency. The delivered sources use no admitted proofs or added axioms. Replay checks the formal statements against Isabelle/HOL. Independent review is still needed to compare those statements with the mathematics, check the remaining arguments and assess priority.
