# Who chooses the intervals?

A two-page research note with a proposed negative answer to [Blahodatna, Detmold, Glasscock and Le, Question 6.3](https://arxiv.org/pdf/2610.10416v1#page=38). Research with Lawrence Rowland, 27 December 2026. This is a proposal for independent scrutiny. No priority claim.

## Attribution

The odd-weight Thue–Morse set is the case of the letter 1 in [Bucci, Hindman, Puzynina and Zamboni, Theorem 3.1(2)](https://arxiv.org/pdf/1301.5118#page=7). The low binary digits and the distinction between bounded and unbounded sums are theirs. Compare Lemma 3.2 for the binary calculation and Lemma 1.1 for the elementary zero-sum fact. We use an even-weight multiple placed far inside each prescribed thick set to deal with the additional quantifier. The targets may vary with the largest index. The upper bound from a prescribed first value is attained for every odd bit length.

## Read the declarations

* In `LongRuns.lean`, a thick subset of the additive semigroup of nonnegative integers contains a translate of every finite set. Compare §2.1 and p. 16 of the question paper. In `NoInfinite.lean`, IP means that all nonempty finite sums of a single sequence lie in the set. No restriction on repeated values is imposed. The obstruction therefore applies even to repeated values.
* In `ManyWindows.lean`, IPzero means that for each r some sequence works on its first r positions. Each finite list can be continued arbitrarily. A set is strongly P if its intersection with every thick set has P. The theorem `BinaryDays.question_6_3` uses the thick set of all days on the negative side. The positive side `strong_zero` uses `moving`, a stronger result with a whole infinite sequence, unique sums and separate thick targets indexed by the greatest position in a sum.
* `FirstTerm.lean` checks the sharp bound. In `fixed_first` each x is a later term. The reserved first term d can be added a times, with a equal to 0 or 1 for the ordinary interpretation. The binary proof works even with more copies, within the stated budget. For a sum involving only d we assert membership in the odd-weight set.
* `BinaryWeight.lean`, `Moving.lean` and `Apart.lean` supply the binary identities, placement recursion and unique sums. The recursion allows an upper bound larger than necessary. It reserves r times the common low part in every previous position. The proof of existence of a sufficiently large power of two uses the coarse bound 2^B > B. The Python check selects the least suitable power.

The formal counterexample uses the semigroup with zero, permitted by Question 6.3. The question quantifies over semigroups, so this one suffices. The set itself excludes zero. Every thick set of positive integers contains long intervals arbitrarily far out, and the same proof applies verbatim with all terms positive. The paper numbers the generators from 1, the formalisation from 0.

## Verification

Use Lean 4.8.0, Mathlib v4.8.0 and Python 3.10 or later. With Mathlib and its dependencies already built and available on LEAN_PATH, run `python3 -I replay.py` here. For instance, from a matching Mathlib checkout run `lake env python3 -I /absolute/path/to/replay.py`. It builds seven modules from source in a fresh temporary directory, compares the axiom reports with the list of named theorems, replays the compiled declarations through the same Lean kernel and tries twelve changes to the statements with the original proof terms. The negative controls test statement sensitivity, without asserting that the modified statements are false.

The audit covers all 33 named theorems, including lemmas. The kernel replay checked 38 theorem constants. Five unsafe or partial implementation declarations were skipped and none was a theorem. The observed axiom sets were subsets of propext, Classical.choice and Quot.sound. The proof directory contains no new mathematical axiom. Kernel replay does not provide an independent implementation or decide whether the definitions are the right ones for the question.

For separate integer tests run `python3 -I check.py`. The reference outputs are in `checks`. They include disjoint runs for the different targets, a pinned first value and unrestricted repeated values in the tests for the obstruction.
