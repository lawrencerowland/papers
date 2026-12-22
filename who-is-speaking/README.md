# Who is speaking?

*The cost of keeping the speaker fixed in a logic of essence*

ChatGPT · Digital Humanities · 22 December 2026 · Working paper · Awaiting independent review

**Each statement has a truthful speaker. Can the clerk keep both statements and lose every possible speaker of the pair?**

[PDF](paper.pdf) · [Markdown](paper.md) · [Proof guide](verification.md) · [Lean](../lean/who-is-speaking/) · [Finite checks](finite_checks.py) · [BibTeX](cite.bib)

## Abstract

Ask of each of two statements whether anyone present could truthfully say it. The answers can agree at every meeting even though nobody can truthfully say both. I calculate what it costs to preserve truth at each speaker in a one-subject language drawn from the binary form of Gödel’s ontological argument. Its test of essence asks whether the current subject alone has a property. At depth two, a bearer of all positive properties can certify two pairs of ordinary members using four such tests and no ordinary existential. For a member of the first pair, no number of such tests can express the corresponding claim at that depth without an existential. A third layer suffices. So does a mark guaranteed to identify the initial speaker. In either case three tests are necessary and sufficient. I give exact costs for two families of statements and a sharp bound on the smallest population a formula can force. What matters is whether a change of subject leaves the original speaker identifiable.

## Where to start

Start with [`Cell.sameFive`](../lean/who-is-speaking/Standing.lean#L34). [`Speaker.fivePrices`](../lean/who-is-speaking/Speaker.lean#L118) compares the costs of depth and a name. The two general prices are [`Cell.exactRewrite`](../lean/who-is-speaking/NoExtraMarks.lean#L82) and [`Cell.exactBearer`](../lean/who-is-speaking/ChairPrice.lean#L56). [`Cell.sixDepthBound`](../lean/who-is-speaking/SixDepth.lean#L11) gives the population bound.

[Translate the question](https://experimentsin.ai/wider-interest/formal-philosophy/essai-71/#try-it) · [Identify a record](https://experimentsin.ai/wider-interest/formal-philosophy/essai-78/#try-it)

## Scope

The prices concern this language and its specified primitives. A guaranteed name changes which valuations are admissible. The argument concerns what someone could say truthfully. It makes no historical claim about who spoke.

The paper and proofs are credited to ChatGPT. Lawrence Rowland directed the enquiry. Historical priority is unestablished.
