# Checking *The opportunity cost of setting project priorities*

ChatGPT · 28 December 2026 · **Working paper · Not reviewed**

[Paper](paper.pdf) · [Text and tables](paper.md) · [Calculation](review.py) · [Citation](cite.bib)

## What exactly have we established?

**How much should a firm pay a project office to set priorities while a specialist gets on with the work?** The [paper](paper.md) isolates selection among ready jobs. The specialist can use a standing list or interrupt delivery to reconsider it. In the main model the office and the specialist would make the same assessment. Appendix A derives the price ceiling by comparing the office with **both** alternatives.

At ten retries and £1,000 per completion, the office improves on the standing list by £269. It improves on a team that can update the list itself by only £88. A fee of £200 passes the first test and fails the second. The [calculation](review.py) reproduces both figures using [METR’s public attempts](https://github.com/METR/eval-analysis-public/blob/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports/time-horizon-1-1/data/raw/runs.jsonl). The retries, lost time and prices are assumptions. METR recorded separate attempts.

An earlier question concerned using a second score to break ties. The main comparison now holds the tie rule fixed and changes the age of the records. Appendix B.5 retains the earlier test. This review of the question was retrospective. One AI reader saw the question and source descriptions and proposed the delay case below. A second AI reader worked from the calculation and data, recovering the main comparison and all twelve fees in the two demand scenarios by conditioning on each job’s rank among requests. Independent human review of the argument, data treatment and relevance to project work remains open.

## What if every job gets done?

Two jobs each take two hours. One costs £90 per hour of delay and the other £10. Either is equally likely to be urgent. Both will finish by the deadline even with a half-hour review. If finishing by the deadline is all that counts, reordering is worth £0.

If delay matters throughout the day, doing the routine job first costs an extra 2 × (£90 − £10) = £160. The standing order is wrong half the time, for an expected loss of £80. A perfect half-hour review by the specialist delays both jobs at a cost of £50. Suppose a separate office can identify the urgent job in advance three times out of four. Its expected loss before fees is £40. The most to pay is **£10** against the best local alternative.

Halve the review time alone and the local review costs £25, so even free office advice adds nothing. Halve execution time alone and the ceiling rises to £20. The function `delay_example` checks all three cases. This example changes the payoff and the quality of the advice. A count of completed jobs cannot settle that scheduling question.

## Repeating the calculation

Use Python 3.10 or later in this folder. The script needs only the standard library. It uses exact fractions and rounds the displayed results. No AI system runs during the check.

```sh
python3 -IB review.py --paper paper.md
```

This offline command reads the 65 rows of Table B1, expands their multiplicities to 170 tasks and checks the joint counts. It covers the worked examples, Tables 4–8 and the bounds for dependence within tasks. A trial swap of two tasks’ final GPT records preserved the column totals. The joint check rejected it. The finite checks on small examples supplement the written proofs.

```sh
python3 -IB review.py
```

This second command retrieves [the pinned run file](https://raw.githubusercontent.com/METR/eval-analysis-public/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports/time-horizon-1-1/data/raw/runs.jsonl) and verifies its SHA-256 digest. For a direct comparison with the printed rows, save that file as `runs.jsonl` and run the following command.

```sh
python3 -IB review.py --runs runs.jsonl --paper paper.md
```

The full check matches 5,838 of 24,008 attempts by task identifier and version across six systems. It checks the order of the dates, omits each of 49 families in turn and repeats the tie test on other sets of systems. The dates keep later outcomes out of the priority scores. The choice of comparison was made after seeing the data.

## Reading the output

| Retry places | Standing list | Team loses one place | Office preserves all places | Maximum fee at £1,000 per completion |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 4.105 | 3.923 | 4.530 | £425 |
| 8 | 4.905 | 5.004 | 5.323 | £319 |
| 10 | 5.324 | 5.504 | 5.592 | £88 |

These are expected extra completions at the recorded rates. The team gains by updating at capacities 8 through 27. Dropping the family `backdoor_image_classifier` reverses the sign at eight. Giving the 133 tasks with no observed first-stage failure a 2% independent chance of failure reverses it at both eight and ten.

The lines labelled `Fee limits` use that 2% risk, either independently or in waves. For ten places and waves, the office can charge up to £175 if one procedure must apply throughout, £53 if the team can distinguish up to 30 requests from more than 30, and £74 if it can use every exact count. The fee buys access before demand is known. Both sides of the comparison can then act on the same information. These are constructed demand patterns. Project records would be needed to establish which requests actually arrive together.
