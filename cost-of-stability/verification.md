# Verification record

[The cost of stability with conditional cost sharing in a four-council heat network](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

## What exactly have we established?

**Do savings for all four councils make the deal stable?** With [equal bills](paper.md#a-cheaper-project-with-an-empty-core), each council saves against buying alone. Yet Ash and Beck together pay £12 million for service they can buy for £8 million.

The [overlapping offers](paper.md#a-sharp-bound-from-overlapping-offers) cap total fixed bills at £22 million against a cost of £24 million. The paper proves £2 million suffices and shows how timely permission to vary bills can cut the grant to zero. The [calculation](verify.py) checks a price grid. The prices are hypothetical.

## Recorded replay

Python 3.12.16 completed the assertions and printed 15 cases. With the BC offer at £12 million, allowing bills to change by £0, £1, £2, £3 or £4 million reduces the required grant to £2, £1.5, £1, £0.5 or £0 million respectively. With BC at £10 million even the largest variation still requires £1 million.

This is a discrete check of the worked prices. It does not prove the interpolation between grid points, decide whether the agreement is enforceable or estimate costs for a real heat network.

## How to repeat the check

Run `python3 verify.py` with Python 3.9 or later. Leave assertions enabled. The script enumerates disjoint offers, checks bills against fourteen possible breakaway groups and tries conditional bills in half-million-pound increments. Values are for a fictional network. The paper gives the lower bound and the continuous argument.

## Published inputs

- [Paper](https://experimentsin.ai/library/research-notes/cost-of-stability/)
- [PDF](https://experimentsin.ai/library/research-notes/cost-of-stability/cost-of-stability.pdf)
- [Original calculation](https://experimentsin.ai/higher-autonomy-experiments/rillbank/verify.py)

The [checksums](../SHA256SUMS) cover the files in this edition.
