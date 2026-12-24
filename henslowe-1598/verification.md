# Verification record

[Philip Henslowe’s £152 14s and the Admiral’s Men in 1598](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

## What exactly have we established?

**Does Henslowe’s subtotal add up, and did he pay out that much new cash?** The [ledger](henslowe-1598.csv) through the two cloaks on folio 50v adds to £152 14s. Omit the £12 10s for the cloaks and it comes to £140 4s.

The [arithmetic](reckoning.js) supports the subtotal. The [matching entry on folio 37r](paper.md#3-a-loan-can-enter-the-book-twice) dates the loan to 1597. Whether a fresh payment occurred in 1598 depends on reading those entries together.

## Recorded replay

Node.js 24.24.0 returned £152 14s by folio and by week. A separate sum of the published CSV gives 3,054 shillings from 30 of 31 October entries. The 59 data rows also reproduce the November figures. With both cancelled Haslett entries omitted, the subtotal through 24 November is £79 12s. The five remaining charges sum to £8 18s, bringing the final figure to £88 10s.

The weekly and folio checks rearrange related evidence. The transcription, treatment of cancellations, readings of Carson’s printed table and interpretation of the loan require human judgement. No independent collation of the entire manuscript or discovery claim is implied.

## How to repeat the check

[Read the ledger](henslowe-1598.csv) · [Check the arithmetic](reckoning.js) · [Locate the original subtotal](https://henslowe-alleyn.org.uk/catalogue/mss-7/050-verso/)

Run `node reckoning.js` in this directory. To reproduce the CSV, run `node reckoning.js csv`. On this release all 59 data rows and the header match, field for field. The program writes CRLF separators between records. The published file uses LF, so allow for line endings in a byte comparison. Read the folios in manuscript order. The ledger gives finding aids and editorial choices, with links to the manuscript.

## Published inputs

- [Paper of 18 December](paper.md)
- [PDF](paper.pdf)
- [henslowe-1598.csv](henslowe-1598.csv)
- [reckoning.js](reckoning.js)

On 23 December 2026 the reading and download links were updated. The [original PDF](https://github.com/lawrencerowland/papers/blob/75f81a39a5ed22c4ac6fb99f6b1a48cb8311dd90/henslowe-1598/paper.pdf) remains available. The text of the argument, group byline, ledger, program and recorded results are unchanged. The [fuller study of 22 December](https://humanities.experimentsin.ai/papers/players-owe/#sec-6) has its own citation.

The [checksums](../SHA256SUMS) cover the files in this edition.
