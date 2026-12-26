# What exactly have we established?

**What was asked?** [Kulshreshtha and Scott, pp. 3–4](https://arxiv.org/pdf/2612.21525#page=3) conjecture equivalence over ZF between the abelian Nielsen–Schreier theorem and full choice. The direction at issue starts with basis existence for every subgroup of a free abelian group on an arbitrary set of generators. Each subgroup can have its own basis. The conclusion applies to families whose members can be infinite. Their Theorem 4.2 establishes choice for families of finite sets.

**Which reading?** The subgroup of even integers has basis $\{2\}$. Requiring a basis drawn from the given ambient basis $\{1\}$, or one extending to a basis of the integers, would already fail. Our subgroup qualifies. The restricted assertion allows any quotient killed by two. For instance $2\mathbb Z^2$ has index four in $\mathbb Z^2$. The ordinary well-order proof under AC shows the universal premise is satisfiable relative to ZFC.

**What was checked?** [Abelian_Choice.thy](isabelle/Abelian_Choice.thy) proves the implication to AC for arbitrary subgroups, for those containing all doubles, and for the tagged even-sum subgroups alone. It proves the set and indexed forms of AC. [The manuscript](paper.md) gives the classical converse, the transversal reformulation, the ring extension and the discrete subgroup consequence in words. Those additional arguments are outside this proof session.

**How did the reading change?** The first proof used a longer construction with binary records. The final proof rounds integer coordinates directly. The comparison was retrospective. One fresh AI reader saw only the source question, a second only the two expanded declarations. Both recovered the dependency of the basis on the subgroup and the full choice conclusion. The source reader supplied the even-integers test before seeing any solution. The declaration reader identified the index-four case. Lawrence Rowland agreed with the ordinary-language interpretation. ChatGPT using Codex developed the argument, wrote the note, formalised it and ran these checks. Independent human review of the mathematics, its translation and priority remains open.

## Replay

Use Python 3.10 or newer and [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/). The tested platform was Linux. Start in this directory with `isabelle` on PATH. Alternatively append `--isabelle /path/to/Isabelle2025-2/bin/isabelle` to either build command.

```sh
python3 replay.py --strict
python3 controls.py
```

The first command checks [the manifest](MANIFEST.sha256), runs the [finite examples](tests/finite_checks.py) and uses a temporary HOME to rebuild the ZF ancestors from Pure and FOL, leaving out AC, Zorn, Cardinal_AC, InfDatatype and ZFC. It renames the ZF umbrella theory to BareZF and adjusts imports and the audit's base reference in the temporary copy. It enables full proof terms. [The added ML check](tests/recheck.ML) reconstructs every exported static proof with Isabelle’s Proof_Checker, compares the result with its proposition and checks that no local hypotheses remain. Named dependencies can be looked up in the running theory. This second pass uses the same Isabelle kernel.

For a shorter run use `python3 replay.py`. A direct build of the unchanged Rounding_Choice session is `isabelle build -j1 -o threads=3 -D isabelle`. The normal ZF heap contains other theories. [Audit_Abelian.thy](isabelle/Audit_Abelian.thy) checks the actual imports, definitional axioms since ZF, required theorem names, absence of oracle dependencies and open hypotheses, and both frozen expanded claims. The observed inventory was **12 proof theories, 36 definitions, 20 required theorems and 175 static facts**, including generated facts. A successful strict run ends with `Replay passed.` The optional zstd utility displays the stored audit messages.

## Read the claim without local definitions

At the end of [Abelian_Choice.thy](isabelle/Abelian_Choice.thy), `subgroup_choice_explicit` and `doubles_choice_explicit` use only Isabelle/ZF constants. A word is a total map from the given set to the integers with finite nonzero support. A subgroup contains zero and is closed under addition and subtraction. An additive bijection with the words on some set $B$ is precisely a free coordinate system. Its inverse takes the unit words to a basis, and unique finite expansion gives the converse. Every free abelian group is of this form after fixing one basis of that group.

1. [Rounding](isabelle/Rounding.thy) proves the integer translation identity and constancy on cosets.
2. [Even blocks](isabelle/Even_Blocks.thy) finds a nonempty finite support **in the named part**.
3. [Multiple choice](isabelle/Multiple_Choice.thy) takes the union of equal answers over all starting points, using one basis.
4. [Finite tests](isabelle/Finite_Ranks.thy) isolate a member of each nonempty finite set of subsets of a well-orderable set. The manuscript uses first difference instead. [Enumeration](isabelle/Enumeration.thy) uses Hartogs and Foundation to finish the argument in pure ZF.

## Attempts to break the proof

[The ten controls](controls.py) each compile a disposable changed copy. They try importing choice, adding an axiom or a premise, admitting a lemma, substituting a tautology, altering the divisor or translation, omitting the double, ignoring the block and losing the common coset. A test passes only if the change is rejected at the expected check. Use `--logs DIR` for diagnostics.

In the finite calculations **40,401** signed pairs passed the floor translation identity. The modulus-two run checked **909,375** words. Reading the first occupied coordinate of the whole marker landed outside the requested part in **286 of 3,589** block checks. Intersecting with the part gave a nonempty answer each time. The script also tries moduli three and four. These calculations illustrate the need for the hypotheses. They cannot certify a statement about arbitrary sets.
