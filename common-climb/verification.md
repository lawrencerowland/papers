# Verification

## What exactly have we established?

[Can the extra twelve metres be arbitrarily large?](Question.md) Yes. The endpoints, 800 m summits, 400 m pass, individual minimum of 400 m and four-kilometre square stay fixed. Doubling all heights would change the question. The walk may use the boundary and take any finite length. Every rise counts.

**Which choice comes first?** Imagine two equal-length routes costing (400, 412) and (412, 400) metres on the two maps. Seeing the map first costs 400 m. Marking one route first costs 412 m. The theorems concern smooth surfaces. They bound *every* possible common path, including alternatives missing from this two-route example. No minimising common path is assumed.

**What matches?** Within each pair the column height distributions and ranges, area law, pass and complete distance and climb records coincide for every allowed ground norm. The heights are uniformly close on the plane. The slope bound, where used, is Euclidean on the square. Theorem A allows records to vary across pairs. Theorem C asks for one ruler's entire record to stay fixed across pairs.

### From statements to proofs

The [30 statements](lean/Claim.lean) use the [existing landscape model](https://github.com/lawrencerowland/papers/tree/126315900a1ae296ba8344f2c583941c3cdf3194/skylines-to-decisions/lean). All the existence claims below are proved in Lean, including the smooth constructions.

| Formal paper | What Lean checks |
|---|---|
| Theorem A and §3 | `controlled` fixes one hill and one constant before the target sequence. Apply `whole_record` to the same examples for Hausdorff, distance and objective bounds. `instability` combines these for targets n. `slope_budget` controls the cost by the slope of the difference. |
| Theorem B | `feasible_cap`, `definite_route`, `under_cap`, `not_attained`, `exact_supremum` and `all_rulers` give the threshold, the boundary walk, strictness and arbitrarily close examples. [Complete](lean/Grooves/Complete.lean) supplies the geometry for [Sharp](lean/Grooves/Sharp.lean) using [Realise](lean/Grooves/Realise.lean). |
| Theorem C and Corollary 7 | `record_test` and `flat_records` give the diagonal criterion. `vanishing_cuts` and `missing_record` distinguish stabilising answers from a limiting record realised by a terrain. |
| Proposition 8 and Corollary 9 | `switch_paths` gives an order, a common cut time and a connecting leg for any supplied qualifying walks. `single_switch` gives both budgets. `switch_limit` checks the eventual bound for every strictly larger threshold. `one_metre` gives a price below 945 m at L = 1,000 m/km. The extra metre is allowed on each individual walk. The common walk can be longer. |

The illustrated companion's Theorems 1–5 are covered by `common_price`, the cap results, the diagonal test and `vanishing_cuts`. Its numerical examples use `many_small_dips` and `one_centimetre`. The common cost at the limit is evaluated with the reference hill paired with itself. The distinctness condition applies to the approximating pairs.

**Written deductions.** The paper explains the arclength and variation descriptions of the formal walks and accounts. Lean uses finite differences for slopes. Corollary 15 on changing units, the interpretation of the finite estimates as convergence, and illustrative arithmetic beyond the listed statements are written deductions. The exact maximum persistent gap under simultaneous convergence and a fixed cap remains open here.

**Review.** ChatGPT developed the proofs and manuscripts under Lawrence Rowland's direction. A separate AI reader considered rival readings from the questions. [Question.md](Question.md) records their timing and predictions. Another AI reader reconstructed the claims from the statements and definitions, including the choice order and which distances carry the allowance. Independent human review is open.

## Replay

Follow the [replay instructions](README.md#replay). The [verifier](lean/verify.py) checks the build and statement types and scans for proof shortcuts. Lean's axiom collector covers 1,129 written declarations including 937 theorems. Each paper statement also gets a separate `#print axioms` check. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

All 50 in-memory changes to statement types must fail with type mismatches. They test whether the proof notices a changed claim. A rejected change can itself be a true statement. The [rational examples](lean/cases.py) test choice order, scaling, dips, estimates and the one-metre arithmetic. The continuous-path proofs are in Lean.
