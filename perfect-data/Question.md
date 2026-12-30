# Can perfect information admit answers arbitrarily close to an answer which it rules out?

Lawrence Rowland · Reading landscapes · General question, recorded retrospectively for the formal paper

Fix an observation rule, the class of admissible objects and a quantity to recover. Keep the observed record exactly the same for every object. Can the possible values of the quantity approach a value for which there is no admissible object with that record?

A fresh AI reader received the question and its motivation before seeing the result. The reader distinguished an alternative in which the record can change by arbitrarily little. For the observed product uv = 1, ask whether u can be zero. Taking u = 1/n and v = n approaches zero with the record fixed. Setting u exactly to zero forces the product to zero, a whole unit from the observed product. The predictions differ. The third set in equation (1) of the [paper](paper.pdf) allows both the answer and the record to move. That is a third experiment.

The example settles existence. The research question is how far the sets can separate under fixed observation rules for smooth unknowns, and which exclusions survive finite tests. The detector and terrain models have different assumptions and conclusions.

## Original terrain question

Lawrence Rowland · Reading landscapes · inquiry of 28 December 2026

> Fix the two summits and the area above every height. Could those figures allow passes at 450, 425, 412.5 metres and so on, halving the excess forever, yet rule out 400 m? We are varying the hill here. Reaching the pass on a single hill is a separate problem.

Use the [existing model in §8](https://github.com/lawrencerowland/papers/blob/6aeb2476869abf64424bec73fd1bc0f1e735bf15/two-summits/paper.md). The square is [-2,2]². Its boundary has height zero. Its interior is positive. A terrain is smooth on a neighbourhood. Its only local maxima are (-1,-1) and (1,1), both 800. Its pass is the supremum over continuous walks joining them of the minimum height along the walk. The area survey is the distribution of height under horizontal area. There is no uniform bound on derivatives across the terrains. Does a single area survey have 400 + 50/2^n as a possible pass for each integer n ≥ 0 while 400 is impossible? Other possible heights are allowed by the question.

A separate AI reader, given the question and §8 statement alone, distinguished this from assuming that §8 characterises all pass sets as compact. For the halving sequence with its limit added, §8 guarantees existence. For the sequence alone the compact reading predicts impossibility. Both sets have upper box dimension zero, and the actual §8 result leaves the second case open. One construction omitting a height among its own examples does not exclude it among other terrains. This comparison precedes the new construction and follows the stationary-point observation.

[The illustrated argument](https://science.experimentsin.ai/papers/missing-pass/) · [Comparison with the Lean statements](verification.md#what-exactly-have-we-established)
