# A finite-support countermodel to Theorem IV of Gödel’s ontological argument

Lawrence Rowland

18 December 2026 · Working paper · Written with GPT-6

## Abstract

Can one individual have every finite selection of positive properties yet fail to have them all in any possible world? In a typed general model of Gödel’s ontological argument, the answer is yes even when necessary existence is positive. The worlds are infinite binary streams with the zero stream removed. Each admissible property inspects a finite prefix. No property can be an essence, so Scott’s condition for necessary existence holds vacuously. The model separates binary conjunction from a rule for collections with at least two distinct members. Lean proofs cover the model and its interpretation in Lindheim’s calculus.

## The question and the premises

An individual is Godlike if it has every positive property. Theorem IV says that an existing Godlike individual is possible. Benzmüller asks whether a finite population suffices for Theorem IV when the number of worlds is unrestricted [1, §4.1, n. 25]. Meydanoğlu’s Isabelle/HOL analysis shows why the answer depends on whether the premises include positivity of necessary existence [2]. Here that premise stays in place. The question is what happens when the range of the property quantifier changes.

Use a symmetric accessibility relation and one individual, a, existing at every world. A property X necessarily entails Y at a world if, at every accessible world, every existing instance of X is an instance of Y. At a world w, an essence of a is a property that a has at w and that necessarily entails every property a has at w. Following Scott’s definition, a has necessary existence (NE) if every essence of a here has an existing instance at every accessible world.

The five positivity axioms are binary closure under conjunction (Ax1), positivity of exactly one of each property and its complement (Ax2a), persistence of positivity at accessible worlds (Ax2b), positivity of NE (Ax3) and preservation of positivity under necessary entailment (Ax4). All hold at every world in the following model.

## A finite test

Consider the demands that bits 1, 2 and 3 all be zero. The world 000100… meets them. Ask for a zero at position 4 as well and this witness fails, but 000010… succeeds. A list of any finite length can be met in the same way. The only stream meeting every demand would be 000000…, which the model omits. The work is to show that the remaining streams support the positivity axioms, even when the language quantifies over properties.

## Positive properties point to a missing world

Take every infinite binary stream containing at least one 1. Each world accesses every world, including itself. Identify a property of a with its truth set. Admit a set when some finite prefix length n suffices to decide membership uniformly over all worlds. The length can vary from property to property. Call a property positive if it holds at every world beginning with n zeros for some n.

Every such prefix extends to an allowed world. At a length sufficient to decide the property, the all-zero prefix therefore decides exactly one side of the complementary pair. Taking the larger of two lengths proves binary closure. The definition is independent of the evaluation world, and necessary entailment amounts to set inclusion. This verifies Ax2a, Ax1, Ax2b and Ax4.

For every position i, the test ‘bit i is zero’ is positive. Any finite list of positive properties holds together at a world with a sufficiently late first 1. Yet every world fails a zero test at its first 1. Theorem IV fails everywhere. Modal collapse, the claim that every true admissible proposition is necessary, also fails. The bit that is 1 here can be 0 elsewhere.

## Why necessary existence survives

Take any property X true at a world w. Keep a 1 of w fixed and flip a different bit beyond the prefix deciding X. The new world still satisfies X. The property of having the original value at the flipped position holds at w and fails at the new world. Thus X fails to entail a property possessed here. No X is an essence.

The universal condition defining NE now has no counterexample. NE holds everywhere and is positive, giving Ax3. In the full property domain, the property of being a at w alone is an essence at w. Its extension is empty at every other world. On this frame NE would then fail everywhere. This explains the compatibility of the countermodel with the full-domain result [2].

## Why higher-order quantifiers preserve the restriction

The construction adapts the stream model in [3, Example 21] and the treatment of higher types in [4, K18]. Use permutations of the worlds that are uniformly continuous in both directions for prefix agreement and extend in both directions to fix the missing zero stream. A finite support of length n means invariance under every such permutation preserving the first n bits of every stream.

Any two streams agreeing through that prefix can be carried to their bitwise union. For each stream, choose a 1 as a control and flip the positions where this stream has 0 and the union has 1, conditional on that control being on. Each transformation is its own inverse and preserves the prefix. Reversing the second transformation connects the two streams. Thus finite support for propositions is exactly finite-prefix dependence.

Admit finitely supported functions at each higher type, with permutations acting on inputs and outputs. Quantifiers range over whole admitted domains, which the permutations preserve. Positivity is invariant because the permutations preserve convergence to zero. Induction on terms gives a common finite support from the finitely many parameters. The object language has no world parameters or choice operator. Lean uses classical choice in the metatheory.

## The stronger rule and the proof files

Ax1GenTwo makes the joint possession of a collection of positive properties positive whenever the collection has at least two distinct members. The collection of all positives qualifies. It includes the universal property and the first zero test. Its conjunction is Godlikeness, which is empty here and hence cannot be positive. The difference between two conjuncts and at least two members is decisive.

To replay the model, unpack the proof archive and run sh check.sh with Lean 4.8.0. Binary.lean verifies the formulas and CheckL.lean interprets Lindheim’s language [4]. The separate replay of full/NoProof.lean uses the original K18 source [4] and Lean 4.33.1. Soundness rules out derivations of Theorem IV and modal collapse from the stated theory. Adding Ax1GenTwo makes both derivable by Lindheim’s validity result and completeness.

## Scope of the result

The countermodel tests a choice of property domain. It does not challenge the proof under full semantics or settle which properties a metaphysical account of essence should recognise. Requiring at least one essence as part of necessary existence would already exclude this example, because that strengthened property would be empty and could not be positive. The interpretation of the premises and the priority of this extension remain open.

## Explore the evidence

- [Change the property domain in Can a being have no essence?](https://experimentsin.ai/wider-interest/formal-philosophy/essai-02/)
- [Download the Lean proof files and replay instructions (ZIP)](https://experimentsin.ai/wider-interest/formal-philosophy/formal-philosophy-lean.zip)
- [Compare the full-domain argument in Where does the witness go?](https://experimentsin.ai/wider-interest/formal-philosophy/essai-01/#two-lists)

This note draws on Lawrence Rowland’s Experiments in AI. GPT-6 assisted with the formalisation and drafted the text. This working paper has not been peer reviewed.

## References

1. [Benzmüller, Christoph (2026). Demodalising Gödel’s God? Ultrafilters, Rigidity and Modal Collapse Revisited. arXiv:2608.07578v4.](https://arxiv.org/abs/2608.07578v4)
2. [Meydanoğlu, Emin (2026). Mixed Cardinalities in Gödel’s Theorem IV: Isabelle/HOL formalization and note. Version 0.2. Zenodo. doi:10.5281/zenodo.25065103.](https://doi.org/10.5281/zenodo.25065103)
3. [Benzmüller, Christoph (2026). Proofs Without Nominals: Gödel’s Ontological Argument, its Shallow Embedding, and the Open Questions of the Monatshefte Notes. arXiv:2609.36279v5.](https://arxiv.org/abs/2609.36279v5)
4. [Lindheim, Björn (2026). A complete calculus for the ℒ-general models of the ontological argument. Zenodo. doi:10.5281/zenodo.23795768.](https://doi.org/10.5281/zenodo.23795768)

[Canonical edition](https://experimentsin.ai/library/research-notes/finite-support/) · [PDF](paper.pdf) · [Evidence and scope](README.md)
