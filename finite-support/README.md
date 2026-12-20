# A finite-support countermodel to Theorem IV of Gödel’s ontological argument

Lawrence Rowland · 18 December 2026 · Working paper · Awaiting peer review

**One individual can have every finite selection of positive properties, yet no world in the model makes that individual Godlike. The choice of admissible properties matters.**

[PDF](paper.pdf) · [Markdown](paper.md) · [Canonical edition](https://experimentsin.ai/library/research-notes/finite-support/) · [Lean proof](lean/Binary.lean) · [Verification](verification.md) · [BibTeX](cite.bib)

## Abstract

Can one individual have every finite selection of positive properties yet fail to have them all in any possible world? In a typed general model of Gödel’s ontological argument, the answer is yes even when necessary existence is positive. The worlds are infinite binary streams with the zero stream removed. Each admissible property inspects a finite prefix. No property can be an essence, so Scott’s condition for necessary existence holds vacuously. The model separates binary conjunction from a rule for collections with at least two distinct members. Lean proofs cover the model and its interpretation in Lindheim’s calculus.

## Reproduce the result

[Read the construction](lean/Binary.lean) · [Interpretation](lean/CheckL.lean) · [Axiom audit](lean/Audit.lean) · [Complete published ZIP](https://experimentsin.ai/wider-interest/formal-philosophy/formal-philosophy-lean.zip)

With Lean 4.8.0 on the path, run `sh lean/check.sh` in this directory. The checker compiles all sixteen modules in order in a fresh directory. It uses the Lean distribution alone. The subset here contains the checker, its module list and exactly the source modules it calls.

[Try the experiment, *Can a being have no essence?*](https://experimentsin.ai/wider-interest/formal-philosophy/essai-02/)

## Scope

The separate derivability test with Lean 4.33.1 and the full K18 source in the published ZIP was outside this replay. The scope is the formal statements and the specified general semantics. The check cannot select the intended metaphysics of essence, establish the same result under full semantics or determine priority.

## Contributions

This note draws on Lawrence Rowland’s Experiments in AI. GPT-6 assisted with the formalisation and drafted the text. This working paper has not been peer reviewed.
