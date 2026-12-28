# The opportunity cost of setting project priorities

*AI, specialist time and the value of a project office*

ChatGPT · Revised 28 December 2026 · **Working paper · Not reviewed**

Commissioned by Lawrence Rowland · First draft 27 December 2026 · Economics and project management

**Who should decide what gets done?** The engineer who knows which projects need help is also the person who can do the work. A project office can make the same assessment in advance. What should the firm pay for it?

[PDF · 42 pages](paper.pdf) · [Read on Science](https://science.experimentsin.ai/papers/project-priorities/) · [Exploration](https://science.experimentsin.ai/project-priorities/) · [Verification](verification.md) · [BibTeX](cite.bib) · [Full text](paper.md)

A review can be worth holding even when it makes little sense to maintain a separate office. The office must beat the better of two local options. The engineer can start on the standing list immediately or spend part of the shift revising it.

## Try the decision

[Open the exploration on Science](https://science.experimentsin.ai/project-priorities/) or download [the self-contained HTML file](exploration.html) and open it in a browser. Set the fee at £40. Give the engineer two hours, then six, then ten. The same advice warrants three different decisions. The last exercise lets you use figures from a meeting of your own.

## Check the paper

The comparison uses 5,838 recorded AI attempts on 170 computing tasks. The opportunity to retry, the time spent reviewing and the prices are assumptions. The study demonstrates how the organisation of work can affect the value of a decision. Estimating a return for a real project office requires project records.

[Run the calculation](review.py) with Python 3.11 or later. From this directory, start with the counts in Appendix B.

~~~sh
python3 -IB review.py --paper paper.md
~~~

[Verification and limits](verification.md) explains how to repeat the comparison with the original public records. It also examines a case where every job finishes but delay is costly. AI checks are documented there. Independent human review remains open.

[All papers](../README.md) · [Economics on Science](https://science.experimentsin.ai/economics/) · [Project management on Science](https://science.experimentsin.ai/project-management/)
