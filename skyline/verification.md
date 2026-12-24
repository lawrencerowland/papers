# Checking the skyline paper

[Paper](paper.md) · [Typeset edition](paper.pdf) · [Lean entry point](lean/MountainPasses.lean) · [Audit](lean/verify.py)

## What exactly have we established?

**How far below the visible edge must a walker go?** Take [the strip in Theorem 3](paper.md) with both rims level at 100 m. With no hollow, a crossing can stay at 100 m. With a 30 m hollow, every crossing reaches 70 m. The outline and every grade parallel to the rims stay the same.

[`Observation.crossing`](lean/MountainPasses/Observation.lean#L46) and the [Lean check](lean/Claim.lean) concern the greatest gap below the outline at the walker’s position. On a varying outline this gap need not equal total descent. The Patterdale calculation uses sampled data.

The geometry and the example on the strip are statements about real functions. The field study is a numerical calculation on sampled terrain. Neither the data nor a picture generated from them is used in a Lean proof.

## Replay

From a checkout with Git, Python 3.9 or later and Lean via elan, start at the repository root. The first run needs network access for the compiler, packages and mathlib cache.

```sh
cd skyline/lean
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' MountainPasses/*.lean | sort -u)
python3 -B verify.py
```

The project pins Lean 4.24.0 and [mathlib 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) with a [manifest](lean/lake-manifest.json). The cache command only reduces build time. The proof files import mathlib and one another. The enclosing namespace is `MountainPasses.Skyline`. No other project on mountain passes is required.

On 24 December 2026, `lake build` passed, including the root import. The script scanned the six modules and the entry point for proof holes and exceptional proof mechanisms, checked its declaration inventory and ran `#print axioms` for each named declaration. All 102 theorems and 43 definitions or abbreviations reported exactly `propext`, `Classical.choice` and `Quot.sound`. The audit checks the reported dependencies. It does not establish that the formal definitions express every physical detail of the motivating question.

The seven controls submit changed copies on standard input. Each must fail for its expected reason. They reverse the sign of the fill term, demand excessive lateral movement, reverse the effect of an added depression, alter a rise from 58 to 57, reverse the curvature correction, replace the highest floor by the height above the rim, and reverse the sign of the image grade of a level chord.

The successful run ends with this line.

```text
Passed 145 axiom checks and 7 negative controls.
```

## What is proved

| Paper | Entry points | Scope |
| --- | --- | --- |
| §2, upper boundary | [top](lean/MountainPasses/Skyline.lean#L33), [projection](lean/MountainPasses/Skyline.lean#L43) | A nonempty compact depth set and continuity on that set in each column suffice. |
| §2, slopes | [secant_bounds](lean/MountainPasses/Skyline.lean#L59), [active_derivative](lean/MountainPasses/Skyline.lean#L84) | Endpoint winners bound the secant. The derivative assertion assumes differentiability and local dominance at the active profile. |
| §2, walk | [finite_fill](lean/MountainPasses/Skyline.lean#L73), [route_derivative](lean/MountainPasses/Skyline.lean#L103), [differential_fill](lean/MountainPasses/Skyline.lean#L114) | The finite identity holds for any positive length. Taking it as a rectifiable walk’s plan length is the intended application. The local statement uses Fréchet differentiation and the chain rule. |
| §3, strip | [parallel](lean/MountainPasses/Observation.lean#L23), [same_outline](lean/MountainPasses/Observation.lean#L34), [crossing](lean/MountainPasses/Observation.lean#L46), [highest_floor](lean/MountainPasses/Observation.lean#L66) | Any prescribed outline. Continuity of the crossing’s depth alone forces the gap. With constant rim height the optimum floor is attained. |
| §3, angular outline | [perspective](lean/MountainPasses/Skyline.lean#L140), [bearing](lean/MountainPasses/Skyline.lean#L154), [fan_angle](lean/MountainPasses/Observation.lean#L85), [fan_midpoint](lean/MountainPasses/Observation.lean#L108) | Horizontal ranges are positive. The fan construction specifies heights in bearing and range coordinates on a sector. |
| §4, image and map | [chord](lean/MountainPasses/Camera.lean#L27), [run_sq](lean/MountainPasses/Camera.lean#L50), [perspective_grade](lean/MountainPasses/Camera.lean#L63), [same_range](lean/MountainPasses/Camera.lean#L73), [correction](lean/MountainPasses/Camera.lean#L84), [level_chord](lean/MountainPasses/Observation.lean#L118) | Centred rectilinear image, positive sine and cosine of the offset, equal axis scales. The curvature term is an identity for a prescribed quadratic drop. |
| §5, three climbs | [ground_smooth](lean/MountainPasses/Ridge.lean#L89), [skyline](lean/MountainPasses/Ridge.lean#L97), [one_pitch](lean/MountainPasses/Ridge.lean#L199), [switching_all](lean/MountainPasses/Ridge.lean#L260) | Each fixed depth gains at least 50 m on at most one span. A smooth route changing depth in the gaps meets all three 58 m gains. |
| §5 and the longer field study | [lateral_angle](lean/MountainPasses/Traverse.lean#L96), [unavoidable_gap](lean/MountainPasses/Traverse.lean#L229), [exact_gap](lean/MountainPasses/SkylinePass.lean#L148), [same_view_different_cost](lean/MountainPasses/SkylinePass.lean#L155) | Distinguish free end depths from fixed opposite corners, as below. |

A continuous walk within the depth band, starting at or before 490 m and ending at or beyond 805 m, must fall at least 100/27 m below the unmodified outline somewhere, even if it backtracks. With endpoints (130, −1) and (805, 1) in the rectangle, the least possible maximum shortfall on the modified hill is exactly 100/27 + d metres. The modification uses a smooth depression on the far half of the strip. The universal construction of §3 is a different, simpler example. Neither result asserts equality of height distributions.

## Patterdale

Run the separate numerical study from a **new data directory**. It needs curl, Python, NumPy, SciPy and Rasterio. The tested versions were Python 3.12, NumPy 2.3.5, SciPy 1.17.0 and Rasterio 1.5.2. Allow about 1 GB for downloads and grids. Run these commands from the repository root.

```sh
src="$PWD/skyline"
mkdir -p ../patterdale-grids
cd ../patterdale-grids
python3 -B "$src/patterdale.py" --download --csv
python3 -B "$src/field_data.py"
```

[The calculation](patterdale.py) checks the SHA-256 of the assembled 1 m grid and the OS archive. It stops if those inputs change. The providers may update the files or change their services. Recheck any new revision independently. The grids are not vendored here. The [small display dataset](field_data.py) uses a 40 m mesh for drawing and cell-refined angular maxima every 0.05° for the linked readouts. The main survey uses a finer bearing sweep every 0.01°.

At the mapped [southbound stop](https://www.openstreetmap.org/node/486595240), use British National Grid E339853 N515639, a 1.70 m eye height, bilinear interpolation and the quadratic drop in §4. Each ray cuts the cells of the 1 m model. In each cell the height relative to the eye, divided by range, has the form *ar + b + c/r*. Evaluate both boundaries and any interior maximum. The coarser 8.5–30 km check is sampled. It cannot exclude a narrow unseen feature between samples.

| Grid bearings 175° and 176° | Map run | Rise | Image angle | Chord angle |
| --- | ---: | ---: | ---: | ---: |
| Southbound stop | 135.347 m | 29.033 m | 30.389° | 12.107° |
| Opposite stop | 147.038 m | 29.407 m | 29.470° | 11.310° |

Near 174.920° the skyline switches between ranges of 7.470 km and 1.956 km. The [road](https://www.openstreetmap.org/way/522560004) reference point at E340148 N508219 lies behind nearer terrain from this stop. This does not establish the observer’s precise location or what they could see at another point. Trees, buildings, refraction and perceptual effects are outside the calculation. No path or safety assessment follows.

[Environment Agency 1 m composite DTM](https://environment.data.gov.uk/dataset/13787b9a-26a4-4775-8523-806d13af58fc) © Environment Agency copyright and/or database right 2022. All rights reserved. Contains [OS Terrain 50](https://www.ordnancesurvey.co.uk/products/os-terrain-50) data © Crown copyright and database right 2026. Both under the [Open Government Licence v3](https://www.nationalarchives.gov.uk/doc/open-government-licence/version/3/). Location data [© OpenStreetMap contributors](https://www.openstreetmap.org/copyright), ODbL.

## Text and figures

Run XeLaTeX twice on [paper.tex](paper.tex) in this folder with Lora, IBM Plex Sans and Latin Modern Math installed. The public-domain drawings are John Ruskin’s [figures 32 and 33](https://www.gutenberg.org/files/31623/31623-h/31623-h.htm#fig_32) in *Modern Painters*, volume IV. The two angle diagrams use the values above. The paper is a formalisation and application, with no claim of historical priority or independent review.
