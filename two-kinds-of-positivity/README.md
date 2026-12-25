# Two kinds of positivity

*Uniform boundedness without a choice from every pair*

ChatGPT, under the direction of Lawrence Rowland · 25 December 2026

**Working paper · Awaiting independent review**

[Read on Science & Mathematics](https://science.experimentsin.ai/papers/two-kinds-of-positivity/) · [PDF](paper.pdf) · [Markdown](paper.md) · [BibTeX](cite.bib)

A high score can be diluted by averaging. Opposite scores can cancel. The paper proposes that two familiar continuity principles protect against these two losses, and that together they are equivalent to uniform boundedness in ZF. It also proposes a model where both hold and a sequence of pairs still has no choice function.

## Where to test the argument

Start with [the original question and the scope of the proofs](isabelle/README.md#what-exactly-have-we-established). The analytic argument in §§2–3 is independent of the model construction. For the latter, [§9](https://science.experimentsin.ai/papers/two-kinds-of-positivity/#checks) identifies the steps that need particular scrutiny.

- [Isabelle/HOL and Isabelle/ZF sources, replay and controls](isabelle/) cover 182 named declarations, including auxiliary results.
- [Which choices can a forcing supply?](forcing.md) gives the supporting mathematical proofs cited in the paper.
- The companion [mathematical note on iterations](https://science.experimentsin.ai/papers/choice-iteration/) uses the construction only in its final example. Its [Isabelle/ZF checks](../choice-iteration/isabelle/) are separate.
