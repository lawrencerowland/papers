# The cost of stability with conditional cost sharing in a four-council heat network

Lawrence Rowland · 18 December 2026 · Working paper · Awaiting peer review

**The four councils save £1 million together, yet every fixed division of the bill invites a breakaway without at least £2 million of support. Timely permission to vary charges changes that minimum.**

[PDF](paper.pdf) · [Markdown](paper.md) · [Canonical edition](https://experimentsin.ai/library/research-notes/cost-of-stability/) · [Python calculation](verify.py) · [Verification](verification.md) · [BibTeX](cite.bib)

## Abstract

Four councils can save £1 million together, yet every division of the cost invites a breakaway. A balanced collection of offers proves that a £2 million subsidy is necessary. An explicit allocation shows it is sufficient. If a permit determines the available offers, the councils can agree two schedules in advance. Each £1 million of permitted variation per council cuts the minimum subsidy by £500,000, up to £4 million of variation. This result requires timely authorisation and the prices in this hypothetical cooperative game.

## Reproduce the result

Run `python3 verify.py` with Python 3.9 or later. Leave assertions enabled. The script enumerates disjoint offers, checks bills against fourteen possible breakaway groups and tries conditional bills in half-million-pound increments. Values are for a fictional network. The paper gives the lower bound and the continuous argument.

[Try the experiment, *Four votes for the heat store*](https://experimentsin.ai/higher-autonomy-experiments/rillbank/essai-01/)

## Scope

This is a discrete check of the worked prices. It does not prove the interpolation between grid points, decide whether the agreement is enforceable or estimate costs for a real heat network.

## Contributions

GPT-6 developed the worked example and drafted this note as part of Lawrence Rowland’s Experiments in AI. This working paper has not been peer reviewed.
