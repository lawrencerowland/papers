# What exactly have we established?

**The question.** [Howard and Tachtsis, question (h)](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=26) asks for a global implication. Assume that each infinite-dimensional real Banach space has some linearly orderable Hamel basis. Must each have a well-orderable one? [Definitions 1.1–1.4](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=1) specify finite linear combinations, finite generation and completeness for sequences. Their [Theorem 4.1](https://luisto.fi/courses/MATS220/documents/AC-Banach.pdf#page=9) already takes the well-orderable version to full choice.

**Which implication?** Our answer to the global question is yes. The corresponding pointwise assertion can fail. In the basic Cohen model, for an infinite Dedekind-finite set of reals $D$, the unit vectors of $\ell^2(D)$ are a linearly orderable Hamel basis. A well-orderable basis of this one space would well-order $D$. The argument is in [§8](paper.md#8-what-the-theorem-says). It is important that the basis assumption range over other spaces too.

**What the proof covers.** [Banach_equivalence](isabelle/Equivalence.thy) proves a stronger result. Basis existence without any order requirement, for every real Banach space with no finite spanning set, is equivalent to full AC. [Howard_Tachtsis_spanning](isabelle/Equivalence.thy) is the requested implication, even including finite-dimensional spaces in the conclusion. The [concrete version](model/Eudoxus_Banach.thy) supplies the real field. The comparison with one space, the model argument for question (i), and the [original experiment](experiment.md) are written arguments outside this formalisation.

**What changed.** The earlier reduction gave representatives at ordinal addresses with real letters. It needed representatives at addresses in the power set of an ordinal. Sections 2–4 now use arbitrary sets of letters, including finite files of named rows. This removes the remaining change of address set. The independent readings below were retrospective. Human verification of the proof, its meaning and any claim to priority remains open.

## Read the proof in the order the choices are made

For a given target set, form the transitive set and Hartogs bounds of §7. Fix the family of blocks coding all possible next entries of the partial lists. Then take the following three bases, in order.

1. **The zero-sum space.** Take one basis of the Banach space $N$ for this whole family. Its vectors can be encoded by subsets of a well-orderable set. Their names become the addresses of words.
2. **The test columns.** For that address set $X$ and real letters, take one basis $B$ of the bounded functions on $X\times\mathbb R$. It works for every word and every test, including all isolating tests.
3. **The slots.** Form the alphabet of finite subsets of $B\times\mathbb R^T$ with $T$ the test set. Compute the two bounds of §2 using that alphabet. Only then take the basis for the slot space. It supplies a single selector for all records.

Reading back in reverse order gives a selector on basis names and then a point in every block. No step requires making a choice of basis for each word, stage or block. Repeated instantiation of an existential assertion a fixed finite number of times is allowed in ZF. The proof of the converse is the only direction that takes AC as an assumption.

## Reconstructing the intended statement

A reader given the question and published sources alone identified the global reading, supplied the pointwise rival and described the Cohen-model test. A different reader saw only anonymous formal declarations with their definitions. This reader recovered one implication from unordered bases to choice, and a second from linearly orderable bases to well-orderable ones. The agreed interpretation allows a different basis for each space, with no rule selecting all the bases.

The declaration reading raised four checks.

- **What counts as finite-dimensional?** Definition 1.2 uses finite generation. The early declarations used existence of a finite basis. [Ordered_Span](isabelle/Ordered_Span.thy) takes a basis from a well-ordered spanning family. [Finite_Spanning](isabelle/Finite_Spanning.thy) proves the equivalence with finite generation without AC. Both formulations are now present. An empty basis works in the zero space. Under AC the ordinary well-order argument gives the premise, and bounded functions on the naturals have independent unit vectors, so there are infinite-dimensional examples.
- **What is being summed?** In [Linear_Space](isabelle/Linear_Space.thy) a coefficient function is total on the basis and zero outside a finite support. The raw witness in [Finite_Tally](isabelle/Finite_Tally.thy) is constrained by its values on the subsets of that support. It has no separate graph-typing premise. The lemmas `tok_exists` and `tok_equal` establish existence and agreement of those values for commuting insertions. [Linear_Combinations](isabelle/Linear_Combinations.thy) proves the zero and insertion laws, closure and the finite sum identities. Unique description refers to the value of the sum.
- **Orders and limits.** Isabelle/ZF uses strict orders in `tot_ord` and `well_ord`. The scalar comparison is non-strict. [Banach_Premise](isabelle/Banach_Premise.thy) bounds every sufficiently late distance by $\varepsilon$ for every positive $\varepsilon$. Starting with half the tolerance gives the usual strict inequality. Sequences are functions on all of the naturals.
- **Which reals?** The main result is uniform in a nontrivial complete ordered field. Its order is a relation on the field. The supremum axiom concerns nonempty sets bounded above. The concrete run below supplies all these hypotheses within ZF.

A third AI reading compared the preliminary reduction with the later manuscript. It challenged the order of the Hartogs bounds, moving a row arbitrarily far, cancellation, simultaneous defaults and restriction to active terms. Sections 2, 4 and 6 make those dependencies explicit. This was a separate AI critique of the mathematical argument. None of these readings was human peer review.

The formal construction allows any well-order of the tests and of the signed thresholds. The manuscript gives concrete orders. In the last recursion the script allows candidate index sets from the whole Hartogs ordinal. Their images use only indices already in the domain of the partial list, so restricting them first, as in the paper, has the same effect on existence of an extension.

## Proof map

| Claim in the manuscript | Start with |
|---|---|
| §1. Finite charges suffice | [Finite_Centres](isabelle/Finite_Centres.thy), [Consensus](isabelle/Consensus.thy), [Minimum_Words](isabelle/Minimum_Words.thy) |
| §§2–3. Equal readings and finite correction | [Equal_Slots](isabelle/Equal_Slots.thy), [Few_Slots](isabelle/Few_Slots.thy), [Ordinal_Select](isabelle/Ordinal_Select.thy) |
| §4. Rank, files and transfer | [Test_Matrices](isabelle/Test_Matrices.thy), [Row_Files](isabelle/Row_Files.thy), [Row_Transfer](isabelle/Row_Transfer.thy) |
| §5. Complete spaces and coding | [Bounded_Space](isabelle/Bounded_Space.thy), [Balanced_Kernel](isabelle/Balanced_Kernel.thy), [Signed_Levels](isabelle/Signed_Levels.thy) |
| §6. Choice on each block | [Block_Points](isabelle/Block_Points.thy), [Block_Readings](isabelle/Block_Readings.thy), [Space_Reduction](isabelle/Space_Reduction.thy) |
| §7. Partial listings, Foundation, both directions | [Enumeration](isabelle/Enumeration.thy), [Function_Choice](isabelle/Function_Choice.thy), [Banach_Choice](isabelle/Banach_Choice.thy), [Equivalence](isabelle/Equivalence.thy) |

## Replay from the unpacked directory

[Selected console output](evidence.txt) records the checks on the sources in this directory. Use the scripts to repeat them independently.

Use Python 3.10 or later with [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/) on PATH. The tested platform was Linux. For a separate installation, append `--isabelle /path/to/Isabelle2025-2/bin/isabelle` to a build command. No package manager is needed for the Python checks.

```sh
python3 -B replay.py --strict
python3 -B controls.py
```

The first command checks [the manifest](MANIFEST.sha256), runs the [small examples](tests/finite_checks.py) and builds from Pure with FOL and the required ZF ancestors in a temporary home. It omits AC, Zorn, Cardinal_AC, InfDatatype and ZFC. The copy renames the standard ZF umbrella to BareZF to avoid a session-name conflict, updates imports and the base reference, and adds [an ML proof check](tests/recheck.ML) to the audit. For a standard build with the installed ZF parent use `python3 -B replay.py`. The audit checks actual dependencies even in that mode.

[Audit_Banach](isabelle/Audit_Banach.thy) checks imports, the exact list of definitional axioms since ZF, 52 named results and all exported static facts for oracle dependencies and local hypotheses. The two [expanded claims](isabelle/Explicit_Choice.thy) are compared to fixed propositions using only constants from Isabelle/ZF. The equivalence has just the field laws and the least-upper-bound assumption as premises. AC there is the right-hand side of the equivalence. A family is represented by a set of nonempty sets. From a choice function on the range of an indexed family, composition gives the indexed form.

The strict run records full proof terms. Isabelle’s Proof_Checker checks the reconstructed proof of each static fact against its proposition. Named dependencies can be looked up in the running theory. This second pass uses the same Isabelle kernel. The inventory was **62 mathematical theories, 1,097 static facts including generated facts, 52 required results and 177 definitional equations**. The audit runs inside Isabelle. Installing `zstd` allows the script to display its stored messages. A successful replay ends with `Replay passed.`

## Instantiating the real numbers

For the additional run, use a local copy of [IsarMathLib v1.35.0](https://github.com/SKolodynski/IsarMathLib/tree/93e522ee5d7a58eded6d987b6ede46e13f0317bd) at commit `93e522ee5d7a58eded6d987b6ede46e13f0317bd`. These commands put the checkout alongside the proof package. If the checkout already exists, use the directory containing the `IsarMathLib` subdirectory as the model path. Replay itself makes no download.

```sh
git clone --depth=1 --branch v1.35.0 https://github.com/SKolodynski/IsarMathLib.git ../real-library
git -C ../real-library rev-parse HEAD
python3 -B replay.py --strict --model ../real-library
```

The [dependency list](model/sources.sha256) fixes 44 theory files by digest. In the temporary tree, the qualifier `ZF.` on imports is removed to use the local ZF ancestors. Isabelle builds the external theories from source. The [bridge](model/Eudoxus_Banach.thy) takes [the Eudoxus real-field theorem](https://github.com/SKolodynski/IsarMathLib/blob/93e522ee5d7a58eded6d987b6ede46e13f0317bd/IsarMathLib/Real_ZF_1.thy#L2063) to the field laws used here. It proves `real_Banach_equivalence` with **no remaining assumptions** and `real_Howard_Tachtsis_h` with just the global ordered-bases premise.

[Audit_Eudoxus](model/Audit_Eudoxus.thy) fixes the additional theory names and 164 definitional equations, checks 3,002 further static facts for oracles and local hypotheses and checks that the closed equivalence matches the specified concrete proposition. The additional proof-term pass reconstructs six facts, the final theorem of the real-number construction and the five exported facts of the bridge. Two exploratory builds exceeded the available memory before the heap limits were set. An attempt to reconstruct every third-party fact then hit the 30-minute time limit. The recorded scope for the library is its source build, the full dependency and oracle checks, and the replay of its concluding theorem. This is the resource-intensive option. The successful run on a 16 GiB Linux worker took about eight minutes.

## Attempts to break the proof

[The controls](controls.py) create separate disposable sessions. Each test requires failure at the expected theory and check. A timeout or exhausted memory does not count. **All 18 were rejected at the intended checks**. Use `python3 -B controls.py --logs DIR` to keep the diagnostics.

| Target | Changes tested |
|---|---|
| Logical boundary | Import AC, add an axiom, add a premise, admit a proof, substitute a tautology |
| Slots | Erase the observed view, reuse one slot, assign a term at repeated stages |
| Transfer | Use the same first column for every row, count only input names, allow collisions in address codes |
| Blocks | Omit active terms, omit subtraction of a common word, reverse the sign, require just one larger finite set in the sum test |
| Other quantifiers | Lose a trailing empty row, accept one vote as consensus, require spanning only one vector |

The [finite tests](tests/finite_checks.py) checked 625 slot inputs, 766 nonempty samples for the centre argument and 3,240 word pairs under three common outputs. Of those pairs, 1,000 had cancellation. They caused 12,324 changes of filing location across individual rows. In §4 counting only input names charges one for two edits. In 256 basis and block cases the masked difference disagreed outside the block. All 2,976 tested marker pairs agreed on the block, with sum one there. These are checks of specified finite instances. For the original allowance experiment, all 4,095 nonempty subsets of a three-by-four grid were tested against the sharp bound at four budgets. None of these calculations can establish the general implication.

## Literature and scope

The starting points were [Howard and Tachtsis (2017)](https://doi.org/10.1002/malq.201600027), [Guo’s fixed-field result](https://arxiv.org/abs/2612.11596), and the unpublished reduction of 25 December 2026 described in [§8](paper.md#where-the-proof-changed). Guo’s theorem takes bases on all vector spaces over the fixed field. It does not by itself make a given algebraic space a Banach space. The proof here supplies complete spaces at every use of the premise. The final transitive-set argument is Rubin’s, as credited in Guo’s proof of Theorem 1.1. It uses Foundation and sets without atoms.

Searches on 26 December 2026 covered the two named questions, the ordered and unordered Banach basis assertions, subsequent work on fixed fields and selectors under finite changes. I found no earlier proof of this precise implication in the sources checked. Search coverage and priority are uncertain. The result for question (i) also occurs separately in [Two kinds of positivity, Proposition 15](https://github.com/lawrencerowland/papers/blob/323d56d2b77d03af68f4ce97ca4537f3aef3fcf0/two-kinds-of-positivity/paper.md#a-basis-and-a-linear-order). No priority claim is made for it or for the main result.

ChatGPT using Codex prepared the mathematical argument, Isabelle development and tests under Lawrence Rowland’s direction. The mathematical review, the correspondence between the informal problem and the formal definitions, and the historical assessment are distinct judgements.
