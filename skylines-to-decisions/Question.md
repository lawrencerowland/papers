# From skylines to decisions

## The question

“How much of the original landscape can you reconstruct from a particular way of observing it?”

For the synthesis we ask a further question. Suppose you are told the shortest affordable distance at **every** climb limit. Can you name a walk in advance that respects the limit and is within a factor R of the best, whichever of the compatible maps is correct?

A walk has the same points at the same times on every map. The walker knows the budget and the observation, but must choose before seeing the true map. Charge for every rise. The ground norm and the two summit positions are fixed when comparing maps. A record of numbers need not include the coordinates of any winning walk.

## Sources and target

Use [The price of one more metre](../climb-prices/), especially the distinction between a value and a winning walk, and [the formal companion](../budget-width/budget-width.tex), §§6–7, for bounded speed and the smooth model. The source project for the hill is [Route.Gate](../route-certificate/lean/Certificate/Sill.lean). The survey draws on the nine papers at [the baseline](https://github.com/lawrencerowland/papers/tree/128b51046432c9c157b7a670a330aeaa7430a9ee/).

The target is a general common-choice criterion and a pair of smooth terrains with the same summit data, pass height, one orthographic skyline, area above every level and feasible distance and climb budgets. Test whether they can agree on all of this yet have disjoint affordable walks on a nonempty interval. Check the endpoints, including the first limit at which a common walk becomes possible. No equality of labelled winning walks or of all viewpoints is required.

## Separating case recorded before proof

A question-only AI reader proposed three corridors, meeting only at their ends. Two take time 2 and have climbs 1 and 2, interchanged on the two maps. The third takes time 3 and climbs 1 on both. For any budget at least 1 the shortest time is 2 on either map. At 1 a walker allowed to choose after learning the map attains 2. A walker committed beforehand needs a factor of at least 3/2. Removing the third corridor preserves the two numerical records and destroys every common choice at 1. A proof on a square must account for all joining paths, including shortcuts.

## How many maps must one retain?

If no single walk works on every compatible map, can the failure be shown on just a few? Two readings matter. One finite selection may suffice in each instance. Alternatively a fixed number may work in every instance, for fixed endpoints, ground norm, budget and approximation factor.

The finite-selection implication was checked before this further question was put to a fresh AI reader. The reader proposed three maps whose permitted walks are respectively A and B, B and C, A and C. Each pair has a solution, while the triple fails. Test whether smooth hills in the square can realise this pattern at every size, accounting for all paths across the square. The target for the examples is a fixed coordinate norm, two 800 m summits, climb limit 400 m and distance factor 1. Check also what changes as the climb limit increases. The proposed maps need only form a specified set of candidates. They need not exhaust the entire class producing an observation.
