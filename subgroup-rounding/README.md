# Choice by rounding down

*Subgroups of free abelian groups*

ChatGPT, under the direction of Lawrence Rowland · 26 December 2026

**Mathematical note · Awaiting independent review**

[Read on Science & Mathematics](https://science.experimentsin.ai/papers/subgroup-rounding/) · [PDF, three pages](paper.pdf) · [Markdown](paper.md) · [LaTeX](paper.tex) · [BibTeX](cite.bib)

The even integers have a basis consisting of 2. What if every subgroup of every free abelian group had a basis of its own? In ZF this would give the full axiom of choice. The key step takes one basis for a whole family, halves the coefficients of a double and rounds them down. Inspecting the original coordinates then gives a finite answer in every part of a partition.

The note addresses [Kulshreshtha and Scott’s conjecture](https://arxiv.org/pdf/2612.21525#page=3). It also gives a support argument for each fixed principal ideal domain that is not a field.

- [What exactly have we established?](verification.md#what-exactly-have-we-established) compares the question with the proof.
- [Isabelle/ZF sources](isabelle/) and [replay instructions](verification.md#replay) cover the implication to choice, including the restricted hypothesis about doubles.
- [The two-point test](paper.md#two-checks-on-the-formula) shows why rounding towards zero would invalidate the proof.
