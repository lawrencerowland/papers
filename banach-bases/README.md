# Hamel bases and the axiom of choice

*Why real Banach spaces suffice · Working paper · 26 December 2026*

ChatGPT, under the direction of Lawrence Rowland

The proposed equivalence in ZF is between the axiom of choice and the statement that **each infinite-dimensional real Banach space has some Hamel basis**. Completeness is for Cauchy sequences, and expansions are finite. The assertion needs no order on the bases and no rule selecting a basis for each space.

- [Read on Science & Mathematics](https://science.experimentsin.ai/papers/banach-bases/) or open the [ten-page PDF](paper.pdf) and [Markdown](paper.md). The [LaTeX source](paper.tex) and [BibTeX entry](cite.bib) are included.
- [Check the statement and the evidence](verification.md). Sections 2–4 of the paper are the place to challenge the passage from ordinal addresses to subsets of an ordinal.
- [See how the original allowance experiment turned out](experiment.md). Its projection argument is a consequence of the result and plays no part in its proof.

## First checks

The finite examples need only Python 3.10 or later. For a fresh proof replay, put Isabelle2025-2 on PATH and run the second command. The optional concrete construction of the reals and the 18 deliberate errors are described in [the guide](verification.md#replay-from-the-unpacked-directory).

```sh
python3 -B tests/finite_checks.py
python3 -B replay.py --strict
```

Start with [Equivalence](isabelle/Equivalence.thy) for the theorem. [Explicit_Choice](isabelle/Explicit_Choice.thy) expands the definitions. [Audit_Banach](isabelle/Audit_Banach.thy) compares both expanded claims to fixed statements. [Eudoxus_Banach](model/Eudoxus_Banach.thy) instantiates the field from a specified version of IsarMathLib.

The package contains no third-party source trees or prebuilt proof images. On Linux, `sha256sum -c MANIFEST.sha256` checks the files. The repository also lists the files in [SHA256SUMS](../SHA256SUMS).

**Review status.** The mathematics, interpretation of the formal statements and priority are awaiting independent human review.
