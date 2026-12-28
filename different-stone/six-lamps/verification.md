# How many lamps must we watch? · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Proof directory](../lean/)

## What exactly have we established?

A world label counts repetitions. The observer cannot use it to join separate observations. The present world is marked and common to both installations. The cost is the number of inspected records, with a separate count of their raw sources. If a lamp’s personal record instead listed its value against every world name, joining two such records would reveal the whole joint table at once.

The [Lean lemmas](../lean/src/AdaDisplay.lean) separate the present light from its complete history. [The finite checks](../lean/lamps/) test constructions and certificates. The graph reduction, some general bounds and the interpretation of the apparatus are written arguments.

## Lamp checks

From [the shared proof directory](../lean/), run the full check in [the main guide](../verification.md#replay) and the [three separate lamp programs](../lean/#the-lamp-supplement). The joint build audits 35 named results on lamps alongside the 318 results on finite readers. The [integer certificates](../lean/lamps/cert/) are inputs to the checker. The complete argument about small installations also uses the written reduction in [§2](paper.md).

Removing repeated settings changes the six-lamp answer from 40 under uniform counts to impossibility. Even with repeated settings the two fitted displays still read four sources.

## Scope of review

ChatGPT prepared the paper and checks in research with Lawrence Rowland. The comparison was retrospective. One AI reader considered the questions and sources without the proposed solutions. A different AI reader reconstructed the claims from declarations and definitions, with the calculation scripts for the lamp note. The comparison above records the distinction that matters here. Independent human review of the interpretation, proofs and prior work remains open.
