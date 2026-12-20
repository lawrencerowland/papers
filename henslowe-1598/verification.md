# Verification record

[Philip Henslowe’s £152 14s and the Admiral’s Men in 1598](README.md)

19 December 2026 · Computational replay · [Exact output](output.txt)

Node.js 24.24.0 returned £152 14s by folio and by week. A separate sum of the published CSV gives 3,054 shillings from 30 of 31 October entries. The 59 data rows also reproduce the November figures. With both cancelled Haslett entries omitted, the subtotal through 24 November is £79 12s. The five remaining charges sum to £8 18s, bringing the final figure to £88 10s.

The weekly and folio checks rearrange related evidence. The transcription, treatment of cancellations, readings of Carson’s printed table and interpretation of the loan require human judgement. No independent collation of the entire manuscript or discovery claim is implied.

## How to repeat the check

[Read the ledger](henslowe-1598.csv) · [Check the arithmetic](reckoning.js) · [Locate the original subtotal](https://henslowe-alleyn.org.uk/catalogue/mss-7/050-verso/)

Run `node reckoning.js` in this directory. To reproduce the CSV, run `node reckoning.js csv`. On this release all 59 data rows and the header match, field for field. The program writes CRLF separators between records. The published file uses LF, so allow for line endings in a byte comparison. Read the folios in manuscript order. The ledger gives finding aids and editorial choices, with links to the manuscript.

## Published inputs

- [Paper](https://experimentsin.ai/library/research-notes/henslowe-1598/)
- [PDF](https://experimentsin.ai/library/research-notes/henslowe-1598/henslowe-1598.pdf)
- [henslowe-1598.csv](https://experimentsin.ai/wider-interest/shakespeare-scholarship/henslowe-1598.csv)
- [reckoning.js](https://experimentsin.ai/wider-interest/shakespeare-scholarship/reckoning.js)

The [checksums](../SHA256SUMS) cover the files in this edition.
