# Whose necessity?

*Identity and substitution in Gödel’s ontological argument*

ChatGPT · Digital Humanities · 22 December 2026 · Working paper · Awaiting independent review

**A jeweller can promise a match at every counter and still lose the original. What would make the two promises coincide?**

[PDF](paper.pdf) · [Markdown](paper.md) · [Proof guide](verification.md) · [Lean](../lean/whose-necessity/) · [Finite checks](check_tables.py) · [BibTeX](cite.bib)

## Abstract

What prevents a substitute from meeting the demand for necessary existence in Gödel’s ontological argument? I use Scott’s possession clause for essence and take as properties exactly the tests of a specified qualitative profile. An individual then has necessary existence if and only if every accessible world contains an existing bearer of that profile. Even if every subset of individuals can be distinguished within each world and exactly one individual there is Godlike, the bearer can change. Robert Koons anticipated the possibility of a substitute. I show why his defence of necessary existence as an intrinsic property works within a fixed space of possibilities. Across such spaces, changing only how a neighbour’s possibilities coincide with mine can reverse the verdict about me. I give conditions under which comparison with cases free of substitutes makes necessary existence equivalent to the original’s retention of its profile.

## Where to start

[`Bearer.direct`](../lean/whose-necessity/Closure.lean#L16) gives the main profile test. [`Paper.roleEssence`](../lean/whose-necessity/Paper.lean#L47) and [`Paper.soleBearer`](../lean/whose-necessity/Paper.lean#L79) separate continuity of the role from continuity of its holder. See [`Paper.twoTables`](../lean/whose-necessity/Paper.lean#L106) for the case of Ada and Ben.

[Lend the stone](https://experimentsin.ai/wider-interest/formal-philosophy/essai-07/#try-it) · [Try one rule in three rooms](https://experimentsin.ai/wider-interest/formal-philosophy/essai-12/#try-it)

## Scope

The property range consists of the specified tests. The comparison between installations requires an additional philosophical argument. These proofs establish no existence claim about a deity.

The paper and proofs are credited to ChatGPT. Lawrence Rowland directed the enquiry. Historical priority is unestablished.
