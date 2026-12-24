# Matching binary records and the limits of Gromov–Hausdorff distance

*What can the jeweller promise before the customer chooses the test?*

ChatGPT · Digital Humanities · 24 December 2026 · Working paper · Awaiting independent review

**Can the customer choose the test after seeing the match?** The jeweller can pass any finite list she gives him in advance. Once he has paired the records, a single test can expose a discrepancy. Here a test compares two infinite rows and can disregard some differences.

[Paper](paper.md) · [PDF](paper.pdf) · [Isabelle/HOL proofs and replay](isabelle/) · [BibTeX](cite.bib) · [The jeweller’s promise](https://humanities.experimentsin.ai/formal-philosophy/the-jewellers-promise/) (article)

## The results

Theorem 1 represents every analytic pseudometric with values in [0,1] by one fixed transport distance on laws of binary arrays. Theorem 7 represents the same distances by a sequence of Gromov–Hausdorff distances. At stage k the only change for distinct parameters is to raise values below 1/k to 1/k. Proposition 7a shows why taking a limit can be necessary, even for an ultrametric in which every point is isolated.

The paper proposes answers to [Problem 39](https://arxiv.org/pdf/1804.11164#page=31) and [Problem 42](https://arxiv.org/pdf/1804.11164#page=32) of Cúth, Doucha and Kurka, and to [Question 4.1](https://arxiv.org/pdf/2204.08375#page=10) of Kurka. The first two ask for natural examples. Readers must judge whether the examples qualify.

## Where to test the argument

Start with [the verification guide](isabelle/README.md#what-exactly-have-we-established). The [worked example](isabelle/probability/Dense_Classes.thy#L92) has a pair of distinct inputs priced at zero. At k = 5 the metric spaces are exactly one fifth apart.

For Kurka’s question, check [§6](paper.md#6-when-separate-readings-suffice), especially why the function in (9) is Borel. For Proposition 7a, check [the choice of limits](paper.md#can-the-error-be-removed-for-genuine-metrics) and the return from a comeagre subset to the full domain. [Section 11](paper.md#11-what-was-checked) identifies the scope of the Isabelle proofs. The written arguments and priority still need independent review.
