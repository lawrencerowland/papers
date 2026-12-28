# Additional checks on the model

These results test the choice of inspector and distinguish two questions about locations. They are secondary to the classification in the paper.

## What if the inspector uses logic?

Take two colourings of a wheel of the same fixed positive length. Use equality, a unary predicate for each individual colour, the directed successor relation, Boolean operations and quantifiers counting exactly how many choices of one variable work. Variables can be reused. At positive quantifier depth m, agreement on **all closed tests of depth at most m** is equivalent to equal circular counts of all words of length given below.

| Variable names available | Length |
| --- | --- |
| One | 1 |
| Two | 2m − 1 |
| Three or unrestricted | 2^m − 1 |

In `Counting.lean`, inspect `Test`, `equivalent`, `three_iff`, `unrestricted_iff`. In `Variables.lean`, inspect `two_iff`, `one_iff`, `two_length`, `three_length` and `every_length`. Tests separate the two colourings on the same underlying cycle. The assertions concern expressiveness at a depth, not a lower bound on the number of symbols in a particular formula. A length may exceed the period. Positions then repeat.

One name cannot compare distinct positions. With two, one can step forward or backward, keeping just the current position while the other name is reused. With three, one can check the two halves of a long step using a midpoint. In each case an outer counting quantifier counts starts. The difficult direction bounds what arbitrary tests can distinguish. The proofs use compatible partial matches extended by bijections of the underlying finite set. See [Libkin, LICS 1998, Theorem 5.3](https://homepages.inf.ed.ac.uk/libkin/papers/lics98.pdf#page=4) on sharp general locality for counting logic, and [Krebs and Verbitsky, Lemmas 4.1 and 4.2](https://arxiv.org/pdf/1407.3175#page=16) on colour refinement and two-variable counting logic. The general estimates have substantial precedents.

If successor is a **function** with unbounded term length, even one existential quantifier can ask whether a specified word occurs, by naming each offset with an iterated term. On each wheel it suffices to ask for one entire turn of the first colouring. If the second has it, it is a rotation. In Lean, `all_walks` checks the implication from inclusion of finite traces to equality of readable facts. The observation about terms is a prose translation.

There is also a distinction between a common finite depth and eventually agreeing on each individual finite test. If each possible finite group reading occurs on the same late wheels for the two printings, with the cutoff allowed to vary with the reading, the readable facts agree. For each finite table take the maximum of the finitely many relevant cutoffs. See `covered` and `all_observers`. This suffices even without equality of counts.

## When can arbitrary recolouring never matter?

Here the permitted sets are **sites**, periodically extended on each wheel. There is no swap condition and no inspection constraint. For every radius r require some w such that, on all sufficiently late wheels, from each position a shift of at most w in either direction reaches the centre of a radius r interval disjoint from the permitted sites. Call this the gap condition for fixed positions.

By `Stability.lean`, `stability_iff`, this condition holds exactly when all changes confined to the permitted sites preserve the readable facts of every group in every printing. In one direction, with two long views to compare, first find a large unchanged interval on one and then a smaller one at a common offset on both. In the other direction, on a sparse subsequence of wheels there are arbitrarily long stretches with a permitted site within a fixed distance r of each position. Make colour 0 occur on these wheels at every permitted position and every position with no permitted site within r. Use colour 1 elsewhere. A reader detects those wheels within radius r. Remove the permitted 0s. Now there are arbitrarily long stretches identical to those on the other wheels. The intended fact is lost.

The lack of this gap condition gives **one failure of invariance**. It does not assert the ability to realise a prescribed family by count-preserving swaps. The bounded gaps in Theorems 1 and 4 concern the permitted left endpoints themselves.

## The smallest example used in the script

On nine positions, the gaps between successive ones have sizes 2, 3, 4 in one cyclic order and 2, 4, 3 in the other. The counts agree through length five and differ at length six. The underlying family appears in the proof of Theorem 6 of [Narayanan and Ren, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.18/LIPIcs.ITCS.2021.18.pdf) in connection with random deletions. The computation here counts consecutive circular words directly.
