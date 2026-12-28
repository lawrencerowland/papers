# What exactly have we established?

**Question.** A report leaves a [family of possible maps](Question.md). At a known climb budget can one mark a route now that is affordable and within a factor R of the best on each map? We hold both the path and its timing fixed. The comparison route can depend on the terrain. The family is specified and need not contain every terrain compatible with the observations.

**Separating cases.** With two corridors of duration 2, whose climbs 1 and 2 exchange places on two maps, the optimum is 2 on either map at budget 1. No common option fits. A third corridor of duration 3 costing 1 on both restores a common walk at factor 3/2. With three maps each omitting a different crossing, pairs can succeed while the triple fails. [The finite checks](lean/cases.py) cover both examples. The hill proofs allow arbitrary shortcuts on the square.

**Which proofs?** The [statement file](lean/Claim.lean) checks the following results. The [replay command](README.md#replay-the-new-proofs) runs them together.

| Paper | Statement in `Paper` | Scope |
| --- | --- | --- |
| §9 | `climb` | Converts the descent account to ascent summed over all finite partitions for admissible hills, using equal endpoint heights. |
| Theorem 8 | `minimum_shared`, `guarantee` | For nonempty families of continuous maps, shared feasibility implies attainment. A common walk works exactly when feasible together and the shared minimum is at most R times the infimum of all individually feasible durations. |
| Theorem 9 | `finite_selection` | Every failed test has a nonempty finite witness. No common gradient bound or compactness of the terrain family is assumed. |
| Lemma 10 | `valley` | The formula is admissible for every smooth middle profile in the prescribed range. For each ruler and crossing position from −1.6 to 1.6, inclusive, a single timed walk works for all profiles and its climb is exact. |
| Theorem 11 | `two_maps` | One smooth pair agrees in column maxima, height law and all feasible pairs for all allowed norms. Individual feasibility starts at 400 m and common optimality at 412 m. |
| Theorem 12 | `any_size` | For every n ≥ 2, n distinct smooth hills share one skyline and the coordinate-norm optimum record. Every proper subset has a common optimum from 400 m. All together require 412 m. With other rulers every proper subset has a factor R guarantee for R ≥ 1 and R N(1,1) ≥ 2. |
| Corollary 13 | `no_bound` | For any proposed bound k, all subfamilies up to size k can succeed at budget 400 and factor 1 even when the full family fails. |

The larger families need not share a height law. The pair preserves numerical records. It does not identify the winning paths.

**Checks and review.** The new build used Lean 4.24.0 and pinned mathlib. All 157 written declarations, including 133 theorems or lemmas, passed the axiom audit with only `propext`, `Classical.choice` and `Quot.sound` allowed. Lean rejected 24 altered statements by type mismatch. The exact finite tests checked both corridor examples and 5,060 gate menus. Rejection tests challenge the supplied proof terms. They do not establish falsity by themselves.

Separate AI readers proposed the separating examples from the questions. A fresh AI reader independently reconstructed both quantifier orders, endpoints and the norm distinction from declarations and definitions alone. The report agreed with the intended question. Independent human assessment of the definitions, arguments and literature is open.

## Earlier evidence

The new replay covers Sections 9–11. Each earlier paper has its own record. The opening studies concern [profiles and the Patterdale calculation](../skyline/verification.md), [pass spectra](../two-summits/verification.md), [gradient regularity](../mountain-passes/verification.md) and [anonymous mergers](../anonymous-merge-trees/verification.md). The last uses written proofs and separate computations. Continue with [exact crossings](../which-hill/verification.md), [detours and the two sight lines](../detours/verification.md), [climb prices](../climb-prices/verification.md), [route surveys](../route-certificate/verification.md) and [sharp width](../budget-width/verification.md). The field values use modelled bare earth and are separate from the formal theorems.
