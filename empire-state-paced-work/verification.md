# Checking *Paced work at the Empire State Building*

Lawrence Rowland · 21 December 2026 · **Draft 1 · Not reviewed**

[Paper](paper.pdf) · [Text](paper.md) · [Citation](cite.bib)

## What exactly have we established?

**Do the dates on the plan establish protection against delay?** The [two schedules](paper.md#two-ways-to-execute-the-same-twelve-bars) fit the same twelve bars and have the same distribution of waits. Reverse the steel crew’s order in the first pair of bays or in the last. A three-day hold leaves the finish unchanged in 24 of 48 trials in the first case and two in the second.

[Replaying the schedules](sequences.py) tests what the dates can identify. Both schedules are reconstructions. Claims about management intentions and [earlier uses](paper.md#what-counts-as-an-earlier-use) depend on documents.

## Repeating the arithmetic

Run these commands in this directory with Python 3.9 or later and assertions enabled. They use only the standard library and the included tables.

```sh
python3 recompute.py
python3 sequences.py
python3 price_tests.py
```

[recompute.py](recompute.py) → [results.txt](results.txt) · [sequences.py](sequences.py) → [sequence_checks.txt](sequence_checks.txt) · [price_tests.py](price_tests.py) → [price_results.txt](price_results.txt)

The archived outputs were reproduced byte for byte with Python 3.12.16. These are computational checks. No independent review of the historical judgements is implied.

## The earlier chart and the New York plans

[Job 54](job54.csv) distinguishes solid scheduled bars from dotted progress. Rows 4–6 give 42 grid days apiece. The US example comes from L. M. Richardson, *Architectural Forum*, August 1929, p. 252. The [labour sheet](job54_labour.csv), [Messina data](messina.csv) and [Dessau block boundaries](dessau_blocks.csv) answer different questions. The [steel readings](steel_tiers.csv) give a 38.26-day difference between two drawn spans over tiers 4–40. Interpreting that difference as a site delay would require an observed series.

See [100 linked notes](source_notes.csv) for sources, page references and access limits. The scripts start from the readings. They cannot confirm that the original marks were interpreted correctly. The paper gives grid coordinates and scan details in Appendices A and B.

## The 48 releases

[Scheduled bay operations](sequences.csv) and [individual tests](release_tests.csv) describe a constructed model. For the two-bay version, hold one transfer at a time and reset. All 48 have equal weight. The counts below measure on-time finishes by day 70.

| Extra hold | First pair reversed | Last pair reversed |
| --- | ---: | ---: |
| 1 day, fixed | 46 | 46 |
| 2 days, fixed | 35 | 24 |
| 3 days, fixed | 24 | 2 |
| 3 days, one eligible switch | 36 | 25 |

[sequences.py](sequences.py) tests 4,096 possible orders and checks the fixed-order results by two methods. Inspect the forms-to-steel release for bay 3 on the first floor. A three-day hold moves the next start by 1½ days in each plan. The two finishes move by zero and 1½ days. The trial counts do not estimate probabilities on either historical site.

## Dates and dollars

Use [milestones](milestones.csv) and [leading trades](leading_trades.csv) to compare like endpoints. [Cost definitions](cost_versions.csv) and [building indexes](building_indexes.csv) separate price sensitivity from observed expenditures. An audited, scope-matched cost comparison would require more evidence.
