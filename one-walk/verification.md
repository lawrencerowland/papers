# Verification

## What exactly have we established?

[How large can the extra climb become?](../common-climb/Question.md) In the example with just two routes, each route costs 400 m on one map and 412 m on the other. Learning the map first costs 400 m. Committing to a route first costs 412 m. Scaling the heights changes the problem. Here both summits stay at 800 m, the pass stays at 400 m and the square stays four kilometres wide.

The [paper](paper.pdf) considers every rectifiable ground path on smooth hills, including the boundary. Total ascent counts every rise. The shared Lean project checks all five theorems and the finite-list consequence. Its [statements](../common-climb/lean/Claim.lean) include the following results.

| Illustrated paper | Lean declarations |
| --- | --- |
| Theorem 1 and the numerical examples | `common_price`, `many_small_dips`, `one_centimetre` |
| Theorem 2 and the growth estimate | `definite_route`, `under_cap`, `linear_growth` |
| Theorem 3 | `feasible_cap`, `exact_supremum`, `all_rulers`, `not_attained` |
| Theorem 4 | `record_test`, `flat_records`, `fixed_euclidean` |
| Theorem 5 and its consequence | `vanishing_cuts`, `missing_record` |

The figures and exploration are explanatory models. The terrain constructions and bounds are proved separately. The [formal paper's verification guide](../common-climb/verification.md) describes the definitions, separate AI readings, written deductions and what still needs human review. [Replay the shared project](../common-climb/README.md#replay).
