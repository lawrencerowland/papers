# What exactly have we established?

[Original questions and readings](Question.md) · [Pinned Papers revision](https://github.com/lawrencerowland/papers/tree/c16ed5da55b4c6ff6003a1f139bcd80c8ad72e89) · Working paper, 26 December 2026 · Awaiting independent review

**How much further must you walk to save a little height?** Fix a smooth terrain on a 4 km square. Only its two 800 m summits are local maxima. Touching the water counts as dry. Length adds absolute changes of the two map coordinates. The diagonal from (−1,−1) to (1,1) and the two edges via (−1,1) both measure 4 km. With a Euclidean ruler they measure 2√2 and 4 km. A continuous path may have infinite length.

**Distance and surveys.** See page 79 for the 47 separately stated claims in [Claim.lean](lean/Claim.lean). The shortest distance grows more slowly than every inverse power of the height left below the pass. Any proposed bound this slow is exceeded by some hill. Two fixed hills with matching surveys can take turns giving the longer walk by arbitrarily large factors. For the alternating marks on pages 21–25 the total extra doublings requested over N bands must be o(N), and this suffices. Eight at each square works. Asking for j at j² fails.

One survey chosen after a countable list of eligible curves can match each within fixed factors using different hills. Even countably many area laws chosen beforehand can miss a continuous distance curve.

**At exactly 400 m.** For the specified reference with a known distance budget, every matching hill admits a finite walk at the pass if and only if at least one test holds.

* Dry maps approach 400 m from either side or equal it, with the area allowed to disagree tending to zero along the same readings. Count each patch dry on just one map. Equal totals alone do not suffice.
* The same budget is tested at 400 m or arbitrarily close from below.

If both fail, a match can lack even a continuous path there despite exact readings on any prescribed finite set of north–south lines and arbitrarily close derivatives through any fixed finite order. Even adaptively choosing lines and off-pass maps cannot give a probability of success above half on every hill. A fair coin attains half. Only correct finite returns count. Fix the hill before the random seed and assume measurable verdicts for probabilities.

**Every dip.** A walk from 800 down to 499.5 and back up costs 300.5 m. Via 600, 610 and 500 it costs 310 m despite staying higher. Lean checks both profiles. Count all descent, equivalent to ascent for equal endpoints. With any positive extra allowance above 800 minus the pass height, a shortest trip exists and obeys the same growth restriction.

* `same_walks` fixes a reference hill before the rate. A comparison can agree on every dry distance yet require arbitrarily long walks to approach 400 m of total ascent.
* `all_dry` allows both hills to depend on the proposed rate, then holds them fixed. Their heights clipped at 400 agree everywhere. The available summit routes coincide at every floor. On one hill a fixed finite walk spends exactly 400 m. On the other no continuous route does, and as the extra allowance δ falls to zero, the shortest distance divided by 1 + |R(δ)| tends to infinity. Choose R with δᵖ R(δ) → 0 for all p > 0. Even whole dry maps at arbitrary levels, finitely many per successful run, leave the same worst-case probability limit. All maps above 400 supplied simultaneously would reveal the heights.
* `priced_pair` charges a positive price per metre climbed. As the price rises, all cheapest distances on one hill remain bounded. On the other they outgrow any rate named beforehand that grows more slowly than every positive power of the price. This covers ties and concerns the walking distance itself.

**Replay.** Clone the whole Papers repository. The sibling studies used in this proof match the pinned revision linked above. With Lean 4.24.0 run `cd detours/lean && python3 -B verify.py`. A clean build of 158 new modules with cached dependencies counted 861 theorem and lemma statements including Claim. All 115 altered claims failed by type mismatch. All 1,135 `#print axioms` checks allowed only propext, Quot.sound and Classical.choice. Separate AI readers compared questions with declarations. Independent human review and priority remain open.

**Outside Lean.** Page 79 identifies written deductions, including the one-sided area example at β = 1 and Euclidean comparisons. The network, [Sam Atkinson’s 2017 OMM splits](https://theomm.com/decisions-decisions/) and Patterdale are illustrations. The recorded times compare different teams. One-off tests covered 40,300 climb limits and track settings, 780,000 price and track settings, all 86 OMM choices and 1,001 positions on the smooth ridge. All 383 Patterdale samples were checked against the grids. In an empty data directory run the pinned `skyline/patterdale.py --download` then `detours/field.py --check` using Python 3, NumPy, SciPy, Rasterio, curl and absolute script paths.

Open [the field notebook](explore.html) offline. With NumPy, contourpy, ReportLab, fontconfig, Lora, IBM Plex Sans, Latin Modern Mono and Latin Modern Math installed, run `python3 -B figures.py` in `detours`, then `xelatex -no-shell-escape paper.tex` twice.
