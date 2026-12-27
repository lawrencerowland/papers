# What exactly have we established?

[The original question and rival readings](Question.md) · [Paper](paper.md) · [Detailed proofs](Proof.md) · [Statement file](lean/Claim.lean) · Working paper, 27 December 2026 · Awaiting independent review

**Can every priced decision still miss an arbitrarily large difference at one fixed allowance?** Yes. If the ratio were large only at allowances approaching 400 m while it stayed one at 412 m, a varying-allowance question would have a positive answer. The fixed-allowance question would remain open. The theorem fixes the allowance at **412 m** and allows the pair to vary with the requested factor.

In each pair, two smooth hills in a four-kilometre square have the same two 800 m summits and pass at 400 m. They agree on area by height even column by column, the entire map clipped at 400 m, every exterior silhouette and first contacts under the specified camera conditions, including exterior eyes from ground to summit height. At every positive price their winning timed walks agree, including all ties, budgets and the height along each winning walk. Climb counts every rise. The partition test sums drops, equivalent by equal endpoint heights. Pauses are allowed.

- **The original pair.** Throughout 411 to 414 m of climb the two minimum distances lie in (4.4,4.5] and (4.6,4.7] km. Each capped winning duration loses on either map by at least 1/15 km for every positive linear price. These intervals use the coordinate sum. See `first`, `second`, `margin` and [the price argument](lean/Climb/Price.lean).
- **The larger question.** At exactly 412 m the attained least distances can differ by an arbitrarily large factor, with one at most 8.2 km. One pair works simultaneously for every [axis-normalised norm with the symmetries of the square](lean/Climb/Ruler.lean), including Euclidean. For 0 < ε ≤ .001 one pair gives at least .05/ε km on the harder hill throughout [412,412+ε]. With ε extra climb, the worst possible order is 1/ε. See `simultaneous`, `intervalN`, `upperN`, `tradeoff` and [the construction](lean/Climb/Whole.lean).
- **Recovering a hard cap.** Charging only for excess ascent recovers the least distance as a supremum over all positive rates. An impossible cap gives unbounded scores. Any preassigned finite price ceiling, even at all waivers, still allows an arbitrary ratio. For the constructed family the prices needed to distinguish the hills grow like 1/ε. Keeping every winning walker on the harder hill within ε of the allowance takes order 1/ε². See `read_cap`, `finite`, `ceiling`, `family`, `hidden`, `visible`, `overspend`, `keep_within` and [the inequalities](lean/Climb/Scales.lean). The bounds bracket the transitions. They do not assert finite exact enforcement.
- **One fixed edit.** The difference is ε times one smooth function. Derivative differences through any prescribed finite order can be made arbitrarily small. Both landscapes can vary with ε. There is no common slope bound on the individual hills. See [the pattern](lean/Climb/Pattern.lean), `fixed_shape` and `jets`.

ChatGPT wrote the working paper and Lean code under the direction of Lawrence Rowland. The original example predates this check. Separate AI readers considered the questions and declarations. The declaration reader independently recovered the fixed cap, changing pair, quantifier order, camera conditions, tie and budget conventions and both price scales. A flat fee can leave a declared budget above the real climb. The overspending test excludes every trip of the winning duration. The proofs and these readings remain open to independent human review. No field measurement or priority claim is made.

The first-contacts test applies to rays with an origin horizontally outside the square. The [precise eye and ray conditions](../which-hill/lean/Water/Shield.lean) matter. First contact from an aircraft directly overhead is outside that assertion. A separate, unrestricted exterior-ray test asks only whether the ray meets the solid.

The diagrams, numerical substitutions, comments on prior work and interpretation of the observations are editorial. The estimates are for unrestricted mathematical walks. A reader can assess the conventions against the [earlier pricing question](../detours/paper.md#p67) and the [independent definitions](lean/Claim.lean). The two critical distinctions are keeping the allowance fixed and including every tie.

## Replaying the check

The project uses Lean 4.24.0 and the mathlib revision in [the manifest](lean/lake-manifest.json). From the root of this Papers checkout, with Git, Python 3 and elan available, run

```sh
cd climb-prices/lean
lake exe cache get
python3 verify.py
```

The local dependencies are the Lean directories in [mountain-passes](../mountain-passes/lean/), [two-summits](../two-summits/lean/), [which-hill](../which-hill/lean/) and [detours](../detours/lean/). At publication these match [the pinned parent revision](https://github.com/lawrencerowland/papers/tree/afa1407db349614e15718b46c3933d7ce3407ebc). Check out the complete edition when replaying.

The [replay](lean/verify.py) runs `lake build`, checks the expected types, rejects altered versions in memory and runs `#print axioms` on declarations in the new source. There are 67 proof modules, 588 theorem statements including Claim, 706 axiom reports and 60 negative controls. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. One alteration replaces the guaranteed allowance $412+\varepsilon$ by 412. Rejection means the supplied proof no longer proves that altered type. Some alterations, such as exchanging the two hills in an equality claim, may themselves be true.
