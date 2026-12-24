# Two steps to a countable family

Isabelle2025-2 · 23 December 2026 · Digital Humanities
Working paper on countable antichains under dependent choice

## What exactly have we established?

**Can a countable selection reach every test directly, or only through a middle offer?** In the [six cases](../paper.md#2-a-choice-of-middle-term), two incompatible pairs can each fit a third pair. A vertex with both edges but the wrong bit fails because the middle pair must itself be on offer.

[`single_algebra`](ZF/Clique_Algebra.thy#L75) separates the two guarantees assuming dependent choice and the stated graph property. [`dense_bridge`](HOL/Dense_Bridge.thy#L73) checks a separate copying step. The construction of the model and the connection between the two proofs remain arguments on paper.

## Read the two statements first

Open [Dense_Bridge.thy](HOL/Dense_Bridge.thy) at **dense_bridge** and
[Clique_Algebra.thy](ZF/Clique_Algebra.thy) at **single_algebra**.
These are separate results. The relative consistency proof is on paper.

* In the ground calculation Isabelle/HOL has choice. **valid_patch S R L**
  means a countable simple graph with a countable partial column of bits
  at each vertex. Only restrictions to S matter. In **refines** the new
  graph keeps old nonedges as well as edges. F S R L p stands for a
  patch forcing the named clique p into the family. Assume monotonicity
  and equivariance under permutations fixing E. From **any** such patch
  containing E and p, **dense_bridge** constructs a stronger patch and a
  finite member r with the same trace, forming a clique together with
  each old clique of that trace. The bit coordinates stay fixed.
* [Trace_Bridge.thy](ZF/Trace_Bridge.thy) states the internal premises.
  **flexible** allows any prescribed neighbours on a countable set.
  **bridges** only asks for one member compatible separately with a given
  pair. **trace_graph** quantifies over every family of finite cliques.
  The support can depend on the family. See the paper for the forcing
  argument that yields this property in a model of ZF with DC.
* [Count_Regions.thy](ZF/Count_Regions.thy) proves **completed_ccc**
  without DC. Here **positives** are nonempty double-perpendicular sets,
  ordered by inclusion. **req_ccc** is countability of all antichains.
  [Region_Tools.thy](ZF/Region_Tools.thy) spells out the algebra laws,
  including arbitrary joins and distributivity, in **region_algebra**.
* [Two_Steps.thy](ZF/Two_Steps.thy) uses **dependent_steps**, the serial
  relation form of DC, to select representatives. The test b need not
  be an offer. In [Clique_Algebra.thy](ZF/Clique_Algebra.thy) **strong_ccc**
  requires countable predense subfamilies. **local_miss** chooses the row
  **before** receiving the countable collection. **single_algebra**
  combines the positive and negative results for the same algebra.
* [Clique_Review.thy](ZF/Clique_Review.thy) treats the finite cliques
  before completion. In **review_clique_order**, every nonempty subset
  has a member with no strictly weaker member in that subset. Under
  **dependent_steps** and **trace_graph** the order has countable
  antichains but fails **strong_ccc**. The proof of **review_no_thinning**
  uses the dense set of nonempty cliques. [Section 10](../paper.md#10-what-completion-changes)
  explains the conflict with Proposition 5.8 of Karagila and Schweber.
* [Name_Test.thy](ZF/Name_Test.thy) proves **name_test** for regular
  open algebras with countable antichains. A table of disjoint possible
  answers, each confined to its allowed region and together covering b,
  exists exactly when countably many allowed regions cover b by their
  join. In the reverse direction the least compatible index supplies
  the disjoint refinement. This argument uses no DC.
* [Possible_Values.thy](ZF/Possible_Values.thy) proves **ground_cover**
  for arbitrary tables with disjoint values in each row. Theorem
  **no_boolean_injection** in [No_Injection.thy](ZF/No_Injection.thy)
  excludes even a proposed Boolean table for an injection below a
  nonzero condition. [Vertex_Names.thy](ZF/Vertex_Names.thy) specifies
  the four requirements on that table.

## Replay

Install [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/).
Put its bin directory on PATH. From the repository root, change into
`two-steps/isabelle` and run one of the following commands.

    isabelle build -D .
    python3 check.py
    python3 check.py --controls

The first command builds the two sessions. The second also checks the
source inventory and requests a clean build. The third additionally
uses temporary copies to remove a proof, insert an axiom and reverse a
conclusion in each of six places. All eighteen changes must be rejected.
These tests check the sensitivity of the replay. They cannot certify that
the definitions capture the intended mathematics.

The two audit theories compare imports and primitive axioms against
the stated Isabelle libraries, accounting for all local definitions.
They check 9 HOL and 118 ZF named results for skipped proofs, proof
oracles and open hypotheses. Running python3 check.py --inventory alone
only compares their lists with the sources. Python 3.12 uses the standard
library. A first build may also compile the standard ZF library.

On 23 December 2026 a clean replay built both sessions, checked all 127
named results and rejected all 18 alterations. The tests changed the
copy, the two-step cover, the combined theorem, the clique order, the
name test and the obstruction to an injection. See [the paper](../paper.md#6-copying-a-condition)
for the part most in need of review.

## Limits

The symmetry lemma, the symmetric submodel theorem, preservation of DC,
passage to a generic filter, the interpretation of names as Boolean
tables, the elementary submodel and both genericity tests are justified
in the paper. Isabelle does not construct that model, check those
translations or settle priority. In particular the HOL and ZF sessions
use different logics. There is no automatic transfer between them.
