# How much choice does an iteration need?

## What exactly have we established?

**What must be kept?** [Bromham and Karagila, Questions 5.3–5.5](https://arxiv.org/pdf/2608.26230v2#page=12) concern preservation and uniform choices. In [§2](https://science.experimentsin.ai/papers/choice-iteration/#two-steps) distinct rows are incompatible. Replies in one row are mutually compatible. A predense subfamily of the labelled replies must still hit every row. An enumeration lets us read off one original reply per row. Replacing all replies in a row by a single unlabelled condition loses precisely that information.

**How strong is a uniform rule?** On a set where all conditions are mutually compatible, each nonempty subset contains a predense singleton. A rule supplying an enumerated predense subfamily for every nonempty subset would give a choice function on all those subsets, hence a well-order. This distinction matters in [§4](https://science.experimentsin.ai/papers/choice-iteration/#limits).

**What did Isabelle check?** [The product test](Iteration/ZF_Two_Steps.thy#L213) ranges over every label set Y. The empty subset of Y is a legal strongest condition. [Selection after finding bounds](Iteration/ZF_Intervals.thy#L109) uses countable choice. [The interval theorem](Iteration/ZF_Intervals.thy#L191) assumes the stage witnesses and the compatibility rule. The [note](https://science.experimentsin.ai/papers/choice-iteration/) supplies the arguments connecting these results to forcing names and arbitrary ordinal lengths. The model in §5 is separate from the proposed equivalence.

**How was this checked?** The comparison was retrospective. One AI reader saw the questions and sources. A second reconstructed selected claims from declarations and definitions alone. The Isabelle/ZF sources and session definition are unchanged from the 25 December 2026 archive. The mathematical arguments and priority await independent human review.

## Replay

Use Isabelle2025-2 including its bundled ZF session. No AFP entry is needed. Set ISABELLE to the full path of the isabelle executable if it is outside PATH. Run from this directory.

    python3 replay.py --inventory
    python3 replay.py
    python3 replay.py --controls

The second command runs a clean build. The third repeats that build and adds eight deliberate alterations in temporary copies. On a small machine it can be useful to build the parent ZF session first. The session alone can be checked with

    isabelle build -c -o threads=2 -o parallel_proofs=0 -D Iteration

## What is proved

The import is Isabelle/ZF, without AC. In ZF_Two_Steps, choices quantifies over any set A for which every natural-number application A applied to n is nonempty. It asks for a function on the natural numbers selecting from those values. Restricting A to sequences gives ordinary countable choice. Conversely any such A yields the sequence by Replacement. The notation labels simply abbreviates subset inclusion. In particular the empty set is a legitimate condition of the second order. The fork is the successor of the ordinal omega, ordered with distinct naturals incompatible and omega greatest.

- fork_order, label_order, fork_third and label_third check both individual orders and the predensity property.
- row_test and least_decision_in are the key reductions. The formula exact_test says that all the displayed direct products, allowing every set of labels Y, satisfy CCC3 if and only if countable choice holds.
- ZF_Intervals.counted_union uses countable choice to number a countable union of countable sets. In the locale stages, step asserts that there is a higher ordinal and some acceptable set E at each earlier stage. The recursion takes the least possible ordinal. select_after_bounds obtains the entire sequence of witnesses only afterwards. gap is the finite support argument. interval_third yields a countable predense subset assuming the interval compatibility rule, countability of acceptable E and the stated stage hypotheses.

The file inventory.tsv lists all 22 named lemma and theorem declarations. The final theory verifies their presence and checks the project theories for proof oracles and open hypotheses. It checks new axioms against a list of the project definitions and checks the theory ancestry against ZF. The script also compares source locations to the inventory.

## Scope

These are results about direct products and an abstract limit argument. The relation works and the support function in the latter are parameters. The existence of the bounded witnesses and the gluing rule for actual iterations are justified in the note. The forcing theorem, the passage between names and products, the successor argument, the uniformity example and the symmetric model are outside this formalisation.

## Controls

Four alterations require an error inside the target proof. They delete the top alternative in the row test, remove the content of injectivity, replace the arbitrary label set by a singleton, and interchange a missed interval with a met one. Four further tests introduce a proof gap, an axiom, a renamed result or an extra theory. The script checks for the corresponding rejection by the audit. These are diagnostics of sensitivity, not claims of unprovability. replay.txt records the run. SHA256SUMS covers the distributed files except itself.
