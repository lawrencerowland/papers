# Six colours on the cubic grid

## What exactly have we established?

**Whose growth?** [Juschenko, Matte Bon, Monod and de la Salle, Question 1.11](https://arxiv.org/pdf/1503.04977#page=6) asks about the number of sites a word can reach. For example, let the free group on two generators act on the integer line by sending both generators to translation by one. There are exponentially many reduced words of length n, yet the ball of reachable sites has only 2n + 1 points. This meets the graph reading. It would fail a polynomial bound on the group. [Cubic_Growth](Cubic/Cubic_Growth.thy) gives both bounds on the number of sites in the cubic example uniformly in the centre. [Same_Grid](Six/Same_Grid.thy) gives the exact nearest-neighbour graph for both actions.

**Which invariance?** [Garban, Conjecture 5.1](https://arxiv.org/pdf/1804.01981v4#page=22) asks about the full bounded-displacement action with every fixed finite set included almost surely. Without the inclusion condition the point mass at the empty set would always work. [Plain_Statement](Cubic/Plain_Statement.thy) explicitly includes this condition. The displacement bound may depend on the permutation. The obstruction uses one fixed finite list, so it does not require an infinite random mixture. [Higher_Lattices](Cubic/Higher_Lattices.thy) treats every finite dimension at least three.

**Which starting point?** [Chaudkhari, Juschenko and Schneider, Question 6.7](https://arxiv.org/pdf/2212.00348v3#page=33) asks about numerical rates. On the second board the first rate is less than one at each fixed point, yet can come arbitrarily close to one as the point varies. Thus knowing whether the rate is one misses the distinction. For the small-orbit rate, §8 compares starting points at the same sufficiently small positive threshold. These deductions use the same six-button walk throughout. They are written arguments.

**Review.** This comparison is retrospective. One AI reader was given the three questions and their sources. Another reconstructed the claims from the declarations and definitions without the manuscript. The preliminary example allowing all 27 unit-box translations remains in the development. The stronger example uses just six involutions. [Copy_Columns](Six/Copy_Columns.thy) gives one word per ticket working on every copy at once. Independent control of the copies is unnecessary. The mathematical interpretation of the definitions, §8 and the application to conversations await independent human scrutiny. No priority is claimed.

## Replay

Use the standard Isabelle2025-2 distribution. From this directory containing ROOTS run

    isabelle version
    isabelle build -c -v -j1 -o threads=2 -o parallel_proofs=0 -D .

The two sessions include every supplied theory. Cubic_Samples uses HOL and HOL-Library. Six_Colours builds on Cubic_Samples. No Archive of Formal Proofs installation is required. Both ROOT files set quick_and_dirty to false. The two final theories check oracle dependencies, open hypotheses and premise counts. These are internal dependency checks, with Isabelle/HOL and its normal foundations trusted.

Optional negative controls require Python 3.9 or later. After a successful build run

    python3 controls.py

Set the environment variable ISABELLE to the absolute path to the executable if needed. Each trial mutates a temporary copy and builds a separately named session. The script requires a proof failure in the indicated theory and rejects common syntax, type and infrastructure failures. Each control row of [verification.txt](verification.txt) records one observed failure. These controls test sensitivity at selected proof steps. They do not establish that a definition expresses the intended research question.

## Where to start

- Read Cubic/Plain_Statement.thy first. Its no_cubic_mean theorem uses only ordinary HOL types and expanded conditions. The probability is defined on events in the finite-subset space. The extension to values outside that space is immaterial. A coordinate bound on displacement is equivalent in fixed finite dimension to bounded grid distance.
- Six/Same_Grid.thy gives same_grid. Expand board, neighbours, oct, word_group and extensively_amenable. The buttons form a three-element axis type times a Boolean. At every site evaluation of these buttons is a bijection onto the six neighbours. Both actions are transitive. The two layouts agree at every site outside the closed nonnegative octant. Exactly one admits an invariant extensive mean.
- Six/Copy_Columns.thy gives copy_columns. Each ticket has one representing word that works for all natural-number replicas simultaneously. The proof requires the designated words to preserve the array of copies. The individual buttons need not preserve it.

## Map to the manuscript

| Material | Selected theories and results |
| --- | --- |
| §2, direction used in the obstruction | Extensive_Mean, Mean_To_Samples.mean_supplies_samples and the restriction lemmas |
| §§3–4, moving down a line and cancelling off-diagonal terms | Rail_Steps, Edge_Codes, Ticket_Toggle, Off_Diagonal, Tree_Flow |
| §5, common sample and prefix cost | Reflection, Prefix_Bound, Path_Comparison, Read_Backwards, Path_Cover, Tree_Obstruction.tree_obstruction |
| §6, injection and bounded displacement | Many_Copies, Height_Tags, Lattice_Injection, Bounded_Motion, Lattice_Moves |
| Theorem 2 and the first growth example | Mean_To_Samples.finite_lattice_moves, Plain_Statement.no_cubic_mean, Higher_Lattices.higher_lattices, Cubic_Growth.cubic_counterexample |
| §7, interleaving, routing and colour encoding | Route_Obstruction, Code_Book, Code_Switch, Code_Simulation, Exact_Grid.simple_grid |
| §7, periodic example and comparison | Regular_Transport, Marginal_Limit, Regular_End.regular_good, Same_Grid.same_grid |
| Simultaneous copies used for the filing application | Copy_Columns.copy_columns |

The higher-dimensional result has one premise, a finite coordinate type of cardinality at least three within the stated type class. The general bound on word balls counts sites. In the six-button theorem the exact one-step neighbour set implies the usual lattice balls. Uniform independent button choices give the ordinary simple walk as an elementary consequence.

This is an existence argument using classical choice. Arbitrary auxiliary tags left idle by every ticket have no effect. The files do not provide an executable enumeration of all the colours. The mathematical deductions on inverted orbits in §8 and the protocol, probability estimates and interpretation in the companion note are outside the Isabelle sessions. No claim of priority or independent human review is made.
