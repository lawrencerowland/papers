# Verification record

[The cost of stability with conditional cost sharing in a four-council heat network](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

Python 3.12.16 completed the assertions and printed 15 cases. With the BC offer at £12 million, allowing bills to change by £0, £1, £2, £3 or £4 million reduces the required grant to £2, £1.5, £1, £0.5 or £0 million respectively. With BC at £10 million even the largest variation still requires £1 million.

This is a discrete check of the worked prices. It does not prove the interpolation between grid points, decide whether the agreement is enforceable or estimate costs for a real heat network.

## How to repeat the check

Run `python3 verify.py` with Python 3.9 or later. Leave assertions enabled. The script enumerates disjoint offers, checks bills against fourteen possible breakaway groups and tries conditional bills in half-million-pound increments. Values are for a fictional network. The paper gives the lower bound and the continuous argument.

## Published inputs

- [Paper](https://experimentsin.ai/library/research-notes/cost-of-stability/)
- [PDF](https://experimentsin.ai/library/research-notes/cost-of-stability/cost-of-stability.pdf)
- [Original calculation](https://experimentsin.ai/higher-autonomy-experiments/rillbank/verify.py)

The [checksums](../SHA256SUMS) cover the files in this edition.
