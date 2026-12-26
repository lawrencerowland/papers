# What exactly have we established?

**Question.** If I know the two summits, the best pass, all exterior silhouettes and the area above every height, can I tell whether I can walk across at the exact pass height? The [question record](Question.md#can-i-actually-get-across-on-foot) gives the successive versions and the alternative readings. The motivating [field study](https://science.experimentsin.ai/skyline/patterdale/) is separate.

**The distinction that changes the answer.** A line can join the tops continuously by zigzagging ever closer to a point. If the unavoidable lengths are proportional to 1, 1/2, 1/3, …, the line has infinite length. A dry crossing then exists in the continuous sense and fails in the finite-distance sense. The [six cases](paper.md#p2) realise all the logically possible answers to four questions on smooth hills under a single observation record.

**What counts.** On the 4 km square the ground is smooth, zero on the boundary and positive inside. Its only local maxima are the two marked 800 m summits. The walker can roam anywhere on the square. The pass is the supremum of the lowest heights along continuous routes. It may be unattained. The waterline itself is allowed. A fall from 100 to 70, a rise to 80 and a fall to 60 costs 50 in total. The low point is only 40 below the start. Map length uses a partition definition. The sum and maximum of coordinate changes used in the estimates give the same test of finiteness as Euclidean map length.

**Scope.** For every hill in this class the infimum of total descent equals 800 m minus the pass height. That infimum can fail to be achieved. The six cases, a particular distance rate and the small measurement counts concern constructed families. The visibility proof treats a solid seen from outside the square. All silhouettes agree. For eye heights from 0 to 800 m the first contacts agree too. On each column the amount of ground in each measurable height range agrees, while the order can change.

## Which result answers which question?

The names below are the separately stated [claims](lean/WaterClaim.lean). Each points to a proof in [Water](lean/Water/).

| Pages | Result | Claims to inspect |
|---|---|---|
| [9–21](paper.md#p9) | Total descent, the exact waterline, length bounds and a sufficient condition for reaching the pass | `downhill`, `reachable`, `turning`, `route_bound`, `exact_if` |
| [22–34](paper.md#p22) | Complete six-case example and a finite route that cannot save every dip | `choose_answers`, `dial_reading`, `checked_cut`, `two_different_routes` |
| [35–41](paper.md#p35) | Approximation on the same hill at the same floor, and the distance cost for one example | `strict_budget`, `distance_test`, `sharp_distance`, `physical_change` |
| [42–54](paper.md#p42) | No uniform finite survey budget before finding a change. A known route or a whole profile can reveal more | `fixed_movie`, `all_survive`, `spot_search`, `one_profile`, `along_the_walk` |
| [55–62](paper.md#p55) | Two exact heights after a change, the failure of the sum alone and the role of measurement error | `two_more`, `one_more_insufficient`, `just_add`, `same_total`, `full_map_with_error`, `marked_with_error` |
| [63–74](paper.md#p63) | Choosing the third spot, the five fixed marks and a limit of the two-cut test | `three_steps`, `two_can_miss`, `five_spots`, `three_can_miss`, `crossing_pair_misses_length` |
| [75–78](paper.md#p75) | Possible passes with a shared all-round view, finitely many surveyed directions and exact recovery | `possible_passes`, `finite_views`, `recover`, `estimate`, `order` |
| [79–82](paper.md#p79) | Unit disc, sharp leading coefficient, movement bounds and adaptive area readings | `disc_downhill`, `best_trace`, `movement`, `fixed_area`, `interrogate`, `missed` |

### What the measurements mean

The [table on page 63](paper.md#p63) assumes one **known** film and a hidden frame. You are told only the position of one actual change from the initial hill. Count further exact spot heights. For the prescribed continuous-crossing test, both fractions must be positive and their sum at least one. A reading of 100% paired with zero can occur on a blocked hill.

| Question | Choose as you go | Mark all at once |
|---|---:|---:|
| Continuous dry crossing | 2 | 2 |
| All four walking answers | 2 | 2 or 3 |
| Exact dial setting | 3 | 4 or 5 |

Ranges bound an unknown minimum. With the changed height itself supplied as well, the last entry becomes 3 to 5. A dial need not identify the whole hill or its time. These are mathematical existence results, including decoders that may use choice. Any positive error, even over the whole map through any fixed finite derivative order, can hide a change of answer near the threshold.

[Pages 73–74](paper.md#p73) treat the **particular** pairs in the rule on page 57. One changed position can be supplied arbitrarily near the join. Whichever permitted pair you then choose, two frames can agree in every height across both cuts. Both allow continuous passage and only one allows finite dry length. The frames can depend on the pair. This leaves other fixed pairs open.

### What is outside the formal proofs?

The [disc supplement](supplement.tex) assembles four written arguments. The Lean upper bound for adaptive waterline readings assumes a contrast estimate. Its derivation, the matching constructions for movement and the further smooth estimates in [construction](construction.tex), [fixed](fixed.tex), [smooth](smooth.tex) and [probe](probe.tex) require independent mathematical review. The table above is independent of that estimate. Rendering, numerical rounding and the illustrated strip sums are separate from the formal proofs.

## Replay

Clone the [Papers repository](https://github.com/lawrencerowland/papers) and keep the earlier papers alongside this one. This project imports [Two summits](../two-summits/lean/) and through it [Mountain passes](../mountain-passes/lean/). With elan, Git and Python 3, start at the root of the checkout.

~~~sh
cd which-hill/lean
lake exe cache get
lake build
python3 check_water.py
~~~

Lean 4.24.0 and mathlib v4.24.0 are pinned. The verifier checks 50 independently stated types, runs 75 deliberately altered readings in memory and audits the dependencies of 2,771 declarations with `#print axioms`. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Rejection shows the proof does not establish the changed statement. It says nothing about whether some other proof could. To split the public audit between workers set `WATER_AUDIT_JOBS` to 2, 3 or 4. The default is one.

**Release check.** The build and verifier passed with the three-worker audit. The extension has 260 modules. The count of 2,150 public theorem and lemma names includes the 50 claims. The 48 imported proof files match the sources checked in the original self-contained project.

## Figures, examples and typesetting

From this paper’s directory run `python3 stress.py` with mpmath. The release passed 7,206 squared-distance checks and the interval test of the illustrated pair on page 73. The browser experiment rounds its readings and draws numerical views. A real instrument cannot resolve some of these examples.

Run `python3 figures.py` with NumPy and Matplotlib, then `xelatex paper.tex` twice. The text uses Lora, IBM Plex Sans and Latin Modern. The printed figures are generated in `fig/`. The PNG reading copies in [figures](figures/) are rendered from them at 1,440 pixels wide. To read the further disc calculations run `xelatex supplement.tex` until references settle.

## Review record

Lawrence Rowland directed the investigation. ChatGPT wrote the text, proofs, examples and software. Separate AI readers challenged the questions and reconstructed the claims from definitions and declarations. Their readings prompted explicit checks on which coordinate is positive, whether a supplied height agrees across candidate hills, which sites can depend on earlier replies and whether the same walk achieves both conditions. The earliest motivation was recorded retrospectively. The [question record](Question.md) preserves later tests and changes of scope.

The mathematics, the choice of definitions and their match to the original question await independent human review. No claim of priority is made.
