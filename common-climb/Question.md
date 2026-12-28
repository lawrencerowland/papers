# How much extra climb must we allow?

Lawrence Rowland, 28 December 2026, on the difference between 400 and 412 metres in [Theorem 11](../skylines-to-decisions/skylines-to-decisions.tex).

> Is there anything special about the 12 metres or can we make that difference arbitrarily large?

A person must mark one walk before learning which of two terrains is correct. Compare its least safe ascent budget with the least budget for each map known separately. Charge every ascent, even after a short descent. There is no time limit. Each journey must take finite time. Use the same definition of a journey, ground rulers, smooth hills and height records as in Sections 9 and 10 of the synthesis. Test all paths in the square, including the boundary.

Fix the four kilometre square, the two given summits with heights 800 m, zero boundary, 400 m pass, and 400 m individual budgets. Require the skyline, height distribution and full feasible distance and climb record to agree within each pair, for every ruler. The records can vary from pair to pair. Ask also what a common bound on Euclidean slope would imply. Compare with bounding the height difference alone.

The first sketch of a repeated-trench construction predates this note. A separate question-only AI reader suggested a rival interpretation. If all elevations are doubled, the 1,600 m summits, 800 m pass and common budget of 824 m give a gap of 24 m. This succeeds under rescaling and fails the fixed-height test. The reader predicted unboundedness at fixed scale plausible, a finite bound under a fixed slope cap. This comparison is retrospective for the sketch, prospective for the proofs and slope study.

## What if the whole record converges?

Fix one smooth reference hill. As both possible maps converge uniformly to it, suppose each map’s feasible distance and climb budgets also converge to its complete record, uniformly across the allowed ground rulers. Must the best common ascent budget converge?

A separate question-only AI reader distinguished choosing a route after identifying the map from choosing it first. With just two equal-length walks whose costs are (400, 412) and (412, 400) metres on the two maps, the former choice costs 400 m and the latter 412 m. The reader predicted that the gap could grow without bound even with uniformly close maps, and emphasised the need to exclude every escape route. This check is retrospective for the geometric constructions and the idea of a horizontal record estimate. It precedes the new Lean proofs of the record and objective bounds.

## Does a common slope ceiling restore convergence?

For the same reference and budget convergence, impose a single finite bound on slopes throughout the sequence. Must the price then return to the reference price?

The question-only reader distinguished a common ceiling from the stronger demand that the slopes themselves converge uniformly. The reader predicted that a fixed extra climb could survive a common ceiling, while agreement of slopes would remove it. For this extension the angle and amplitude argument and first code had already been sketched when this comparison was made. The check precedes the completed verification.

## How does near-straight travel affect the ceiling?

Keep the common cap L. If each map allows 400 metres of ascent at distances approaching the Euclidean minimum, can the shared cost still approach L?

A question-only AI reader distinguished an exactly straight walk, common to both, from two walks bowing to opposite sides. The reader predicted a strict saving by switching, suggesting (L+400)/2. This numerical guess is not assumed. The actual diagonal length is 2√2 km, which must enter the estimate. This check followed the initial switching calculation and preceded its Lean proof.
