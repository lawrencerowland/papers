# Two kinds of positivity

## What exactly have we established?

**Every row or infinitely many?** [Fellhauer, Theorem 3.3.12](https://math.hawaii.edu/home/jla/258-968-1-PB.pdf#page=18) asks for a choice on every row under a fixed finite bound. Suppose a sequence of pairs has no choice function. Interleave it with singletons. Choosing on the singleton rows solves the partial task. Solving every row would choose from the original pairs. This example illustrates the difference for one sequence. The claim that uniform boundedness can coexist with such a sequence needs the model in [§§4–6](https://science.experimentsin.ai/papers/two-kinds-of-positivity/#columns).

**Which positivity?** Swapping two coordinates preserves the nonnegative cone but sends (1, −1) to its negative. The map (x, y) ↦ (x − y, y − x) has quadratic form (x − y)² but takes (1, 0) outside the cone. The proposed equivalence with the two continuity assertions together is a written argument in [§§2–3](https://science.experimentsin.ai/papers/two-kinds-of-positivity/#shortlists). These finite examples distinguish the definitions. Both maps are continuous.

**What did Isabelle check?** [The matrix bound](HOL/Threshold_Scores.thy#L123) uses both sign estimates for a supplied unit vector. [The width lemma](ZF/ZF_Choice.thy#L64) bounds the number of supplied tuples at each length, a stronger hypothesis than a bound on each factor. [Common support](HOL/Support_Refinement.thy#L70) allows a different cutoff for each request. The calculations below include auxiliary lemmas. The passage to a single internal sequence of finite orbits, the construction of the symmetric models and the resulting separations remain open to independent scrutiny.

**How was this checked?** The comparison was retrospective. One AI reader saw the questions and sources. A second reconstructed selected claims from declarations and definitions alone. The proof files and session definitions are unchanged from the 25 December 2026 archive. The [paper](../paper.md), [supporting proofs](../forcing.md) and their claims of mathematical relevance await independent human review. Priority is unestablished.

## Replaying the checks

Use Isabelle2025-2 with its HOL, HOL-Library, HOL-Combinatorics and ZF sources, and Python 3.9 or later. Standard Python libraries suffice. Run the commands in this directory. With Isabelle on the path use

```sh
python3 replay.py
python3 replay.py --controls
```

The second command includes the first clean build. To name the executable explicitly, set the environment variable `ISABELLE` to its full path. Other useful commands are

```sh
python3 replay.py --inventory
python3 replay.py --one square_cannot_fit
sha256sum -c SHA256SUMS
```

To build both sessions without Python use

```sh
isabelle build -c -j1 -o threads=3 -o parallel_proofs=1 -D HOL -D ZF
```

The source uses Isabelle's standard ASCII symbol encoding. In Isabelle/jEdit open one of the theories with the corresponding session directory included. The session names are `Shortlists` and `Shortlists_ZF`. Clean builds replace local Isabelle build results for the named sessions. A first installation may need to build the parent sessions before running the checks.

## How to read the evidence

`inventory.tsv` gives the file, starting line, kind and full declaration name. The source scan checks the list of 182 named lemma and theorem declarations. The two audit theories check for the listed names in Isabelle, check the list of imported project theories and test their static facts for oracle dependencies and open hypotheses. A theorem under premises or in a locale is still conditional. Read its statement and the assumptions of its context.

**HOL** contains 143 named declarations across 24 mathematical theories. Isabelle/HOL includes choice. The intended use here is for calculations in the ground universe and for particular algebraic and combinatorial steps. The prose supplies the justification when the argument is used in ZF. A HOL proof alone gives no choiceless conclusion.

**ZF** contains 39 named declarations across eight mathematical theories. These proofs start from the theory ZF. The ZF audit also compares the ancestor list beyond that theory and the complete list of added raw axioms against the expected definition and locale entries. There is no import of the axiom of choice into these proofs. The source files give the definitions of the order, dense requests, directed meetings and countability used here.

## Where to look in the main manuscript

| Argument | Isabelle source | Boundary |
|---|---|---|
| §§2–3, the two loss factors | `Threshold_Scores.matrix_bound` | Derives the squared finite matrix inequality from bounds on all the indicated lists. The reduction from analysis to these hypotheses is on paper. |
| §3, a fixed fraction | `ZF_Choice.bounded_width_choice`, `ZF_Width` | In ZF, finite factors with a uniformly bounded number of simultaneous tuples at arbitrarily long lengths admit a choice function. |
| §4, building a column | `Build_Column.construct_column`, `Long_Chains`, `Countable_Diagrams` | Given the well-ordered lists of countable demands and fresh vertices, constructs an incidence relation. The cardinal arithmetic producing those inputs is on paper. |
| §4, extending isomorphisms | `Back_And_Forth`, `Compatible_Images` | Extends prescribed countable diagrams. The compatible extension theorem treats a coherent bit assignment at the last level. The use of the forcing relation is external. |
| §4, Lemma 4 | `Column_Actions`, especially `column.enlarge_action` | Builds the copies and proves the one-level bound for a countable group. The additive group notation does not require commutativity here. |
| §4, records and supports | `Increasing_Records`, `Support_Refinement`, `Common_Refinement`, `Orbit_Bounds` | Abstract stage recursion, eventual agreement, common supports under refinement hypotheses, and cardinal bounds for finite readouts. The data must satisfy the displayed hypotheses. |
| §5, Lemma 8 | `Finite_Planes`, `Plane_Groups`, `Retaining_Directions`, `Two_Restrictions` | Incidence and orbit sums, a maximal nonzero subgroup meeting the indicated planes, and the infinite thinning with at most two restrictions per position. The assembly in the symmetric model is on paper. |
| §7, Lemma 9 | `Small_Base.half_base` | Only the half-size base bound for a group containing no three-cycle. The representation and product arguments remain on paper. |
| §7, Lemma 10 | `Square_Actions`, `Young_Sums` | Identity coefficient, signed and unsigned cancellations and vanishing for the fixed functional under the stated image hypothesis. |
| §8, Lemma 13 | `Word_Colours`, `Coset_Relations`, `Coset_Elimination`, `Large_Fixed_Group` | The finite word argument gives a nonzero vector fixed on a large subset under the specified action and nonvanishing scalar functional. The passage to a finite orbit span, the action convention and conjugation to the first letters are explained in the manuscript. |
| §8, Proposition 15 | `Cohen_Grid` | The square grid of distinct supports cannot be independent in the indicated span. The symmetric model and simultaneous compatibility of the translated conditions are on paper. |

## Where to look in the supporting calculations

| Argument | Source and scope |
|---|---|
| Claim 1 | `ZF_Omitted` deduces an antichain and failure of the countable chain condition under explicit decision and support hypotheses. The calculation that supplies the orbits is on paper. |
| Claim 2 | `Marked_Vertices` proves an orbit extension and its invariance under explicit compatibility assumptions. The last-mark argument treats finite sets in several entries with a common motion. The assignment of the successive factors is external. |
| Claim 3 | `ZF_Disjoint_Choices` turns separated decisions and the countable chain condition into a choice function. The Boolean algebra argument providing these data is external. |
| Claim 4 | `ZF_Branches`, `ZF_Label_Order`, `ZF_Sparse`, `ZF_Multiple` prove the labelled order argument in ZF, including the implication from the stated countable Martin axiom and a failure of countable choice for finite sets to countable multiple choice. |

## Attempts to break the proofs

`replay.py --controls` edits disposable copies. For a mathematical control it changes one part of the named statement, keeps that proof and stops the source at its end. The harness requires a proof failure at the target, rejecting timeouts and syntax errors. These are tests of the submitted proofs. A failed test proof says nothing by itself about whether the new statement has some other proof.

An exploratory change to the conclusion of the column enlargement lemma timed out. That run is excluded. The reproducible control weakens the strict depth inequality in the hypothesis and is tested for a local proof failure like every other mathematical alteration.

Four additional runs introduce an unreferenced proof gap, an extra axiom, a renamed declaration and an extra theory, respectively. They must trigger the specified ZF audit error. The first run enables the Isabelle option for accepting a skipped proof so that the dependency check itself is exercised. Both ordinary sessions explicitly disable that option.

`replay.txt` records the verification run. No proof of priority, model correctness or fidelity of the translation from the manuscripts follows from the counts or the mutation tests.
