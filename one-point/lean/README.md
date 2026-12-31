# One point would do · Lean 4

[Paper](../paper.md) · [Proof companion](../proofs.md) · [Statement index](../proof-index.md) · [Scope](../verification.md) · [Recorded output](verification.txt)

## Replay

Use Python 3.10 or later and Lean 4.8.0 (`df668f00e6c0`). Use a built [Mathlib v4.8.0](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with the library versions in [its manifest](https://github.com/leanprover-community/mathlib4/blob/b5eba595428809e96f3ed113bc7ba776c5f801ac/lake-manifest.json). Make sure the build includes `Mathlib.Topology.MetricSpace.Closeds`. From that Mathlib checkout run

```sh
lake env python3 -I /absolute/path/to/papers/one-point/lean/replay.py
```

Alternatively put the compiler on `PATH` and the compiled library directories on `LEAN_PATH` and run `python3 -I replay.py` from this directory. The compiler must work from a newly created temporary directory. If using elan, select `leanprover/lean4:v4.8.0` for the process, including its child processes. A Lean executable selected by the Mathlib project itself also works under `lake env`.

The script creates a fresh temporary build, makes no network requests and needs no other paper or archive. Allow tens of minutes and several GB of RAM. The six-state example is the largest individual calculation. The last line should read `All checks passed.`

## What runs

[`replay.py`](replay.py) lists every imported local module in dependency order. The source files in [`src/`](src/) are unchanged from the earlier proof runs.

| Group | Modules | Named theorems | Theorem constants replayed |
| --- | ---: | ---: | ---: |
| Basic dynamics and words | 16 | 154 | 213 |
| Joint returns | 10 | 57 | 74 |
| Carrying and open targets | 6 | 29 | 32 |
| Strong centrality | 8 | 43 | 45 |
| This paper | 441 | 2,054 | 2,410 |

- The axiom audit covers every named theorem, including supporting lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The runner rejects warnings, errors and proof placeholders.
- [`Replay.lean`](Replay.lean) uses the same Lean kernel with each group’s external imports. The counts include generated theorem constants. The paper group skips 1,219 unsafe or partial auxiliary constants. The runner fails if a theorem is skipped. Mathlib and its dependencies are existing libraries.
- [`Claims.lean`](Claims.lean) contains 520 statement tests. Each supplied proof must work first and then give a type mismatch in its own region after one specified change. Rejection tests that particular proof.
- The separate [`Claim.lean`](Claim.lean) expands the open and clopen cases of Theorem 3a and checks a distinguishing example. These three additional statements receive the same axiom audit and kernel replay. One further change fixes the witness at the given start. It must fail at the application of `near_open`. The separating example proves why this matters.

## Where to start

| Question in the paper | Source and statement |
| --- | --- |
| When does the diary pass? | [`MovingCore.lean`](src/MovingCore.lean) · `near_open`, [`ShapeTest.lean`](src/ShapeTest.lean) · `shape_clopen` |
| Which sets of marks are indispensable? | [`UniversalImages.lean`](src/UniversalImages.lean) · `universal_images`, [`PairCriterion.lean`](src/PairCriterion.lean) · `finite_pair_test` |
| How far can finite inspections fall short? | [`InspectTheRow.lean`](src/InspectTheRow.lean) · `one_less`, [`SmallRecord.lean`](src/SmallRecord.lean) · `small_record` |
| Can an adviser name a useful region of colours? | [`FreeRoot.lean`](src/FreeRoot.lean) · `report_copy` |
| What changes for open targets? | [`ProfileLaw.lean`](src/ProfileLaw.lean) · `universal_regular`, [`AllDialCosts.lean`](src/AllDialCosts.lean) · `full_dial` |
| When do the diary and entry agree? | [`AvoidListed.lean`](src/AvoidListed.lean) · `listed_boundary`, [`FirstDoor.lean`](src/FirstDoor.lean) · `first_door`, [`PanelInterior.lean`](src/PanelInterior.lean) · `panel_regular` |
| Can very few holes matter? | [`NoSmallChange.lean`](src/NoSmallChange.lean) · `same_minimal`, [`OneMatch.lean`](src/OneMatch.lean) · `one_match` |
| What can extra observations recover? | [`OneDayTransfer.lean`](src/OneDayTransfer.lean) · `joint_answers`, [`AllSettingsSurvey.lean`](src/AllSettingsSurvey.lean) · `whole_family`, [`EventualRecovery.lean`](src/EventualRecovery.lean) · `arbitrarily_sparse` |
| When does a finite computation work? | [`TablePlans.lean`](src/TablePlans.lean) · `table_plans`, [`HalfSharp.lean`](src/HalfSharp.lean) · `every_half` |
| How few states separate Strong and Returns? | [`SixNeeded.lean`](src/SixNeeded.lean) · `gap_states`, [`Binary5.lean`](src/Binary5.lean) · `Bits5.example_five`, [`Binary6.lean`](src/Binary6.lean) · `Bits6.example_six` |

Look in `src/` for these files. Most of the new names are in `Lens`. In these sources `Blue.central` means sets containing neighbourhood returns in a minimal system. This is called Returns in part K. The finite price indexed by n in the formal tables usually allows n + 1 marks. Dates in the diary are positive. An observation that includes time zero is specified separately.

## Small, runnable calculation

`automatic.py` illustrates §9 and part L using the standard library. The mathematics of the finite calculation is formalised. The Python implementation has separate tests and has no formal correctness certificate.

```sh
python3 -I automatic.py --self-test
python3 -I automatic.py --example five --prefix 12
python3 -I automatic.py --example six --prefix 12
python3 -I automatic.py --example gap --prefix 12
python3 -I automatic.py --example price --k 3
python3 -I automatic.py --example group --machine | python3 -I automatic.py --prefix 16
```

For a custom machine give JSON on standard input, for example

```json
{"start":0,"outputs":[0,1,0],"digits":[[0,2,1],[1,1,1]]}
```

State numbers start at zero. There is one output bit per state. Each row of `digits` gives the destinations under one digit in state order. The number of rows is the base. Read the most significant digit first. Digit zero must fix the initial state.

The program groups digits until the zero block is idempotent. To read a representative tape, pad the input number with leading zeros to a multiple of `group` digits, using the output of the representative state at time zero. Equal tapes share one representative. `minimal_plans` lists the inclusion-minimal sets of tapes, `lit_plans` retains the entirely lit ones and `price` is their minimum size, or null if there are none. `strong`, `right` and `dates` refer to the three tests in K1. The last two agree on these records. Transformation tables may be large even for small machines.

The binary examples `five` and `six` use the exact transitions in the Lean files. They separate Strong from Returns. The five-state word is the complement on positive days of [Bergelson, Hindman and Strauss, Theorem 2.17](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=10). The six-state word is uniformly recurrent. See L6 for the lower bounds and the elementary parity comparison.

In the six-state matrix example `gap` the minimal plans are [0], [2, 3] and [4, 5]. None is entirely lit. Strong passes and the other two tests fail. In the price example with k = 3 the only entirely lit minimal plan is [3, 4, 5].
