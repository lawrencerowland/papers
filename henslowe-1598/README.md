# Philip Henslowe’s £152 14s and the Admiral’s Men in 1598

Shakespeare Scholarship, Experiments in AI · 18 December 2026 · Working paper · Awaiting peer review

**The entries through the two velvet cloaks give £152 14s. A second arrangement by week gives the same sum. The account includes an earlier loan, so the total alone cannot measure new cash.**

[PDF](paper.pdf) · [Markdown](paper.md) · [Cite this note](#cite-this-note) · [Ledger](henslowe-1598.csv) · [Verification](verification.md) · [BibTeX](cite.bib)

## Abstract

Neil Carson suggests that Henslowe’s October subtotal is £10 too high. Adding the surviving main charges in manuscript order gives exactly £152 14s. Regrouping the advances in Carson’s own weekly table gives the same figure. A second test reproduces £88 10s at the foot of folio 52r but exposes a £1 difference at a cancelled subtotal. The October sum includes a loan recorded in the previous year. Using the subtotal as a measure of fresh cash would therefore be hazardous.

## Reproduce the result

[Read the ledger](henslowe-1598.csv) · [Check the arithmetic](reckoning.js) · [Locate the original subtotal](https://henslowe-alleyn.org.uk/catalogue/mss-7/050-verso/)

Run `node reckoning.js` in this directory. To reproduce the CSV, run `node reckoning.js csv`. On this release all 59 data rows and the header match, field for field. The program writes CRLF separators between records. The published file uses LF, so allow for line endings in a byte comparison. Read the folios in manuscript order. The ledger gives finding aids and editorial choices, with links to the manuscript.

## Cite this note

Shakespeare Scholarship, Experiments in AI. [*Philip Henslowe’s £152 14s and the Admiral’s Men in 1598*](https://github.com/lawrencerowland/papers/tree/main/henslowe-1598/). Working paper, 18 December 2026. [BibTeX](cite.bib).

## The fuller study

[*What Did the Players Owe?*](https://humanities.experimentsin.ai/papers/players-owe/) (22 December 2026) puts the October sum in a longer account of the players’ debts. [Start with the two velvet cloaks (§6)](https://humanities.experimentsin.ai/papers/players-owe/#sec-6) or [check the £10 objection (§7)](https://humanities.experimentsin.ai/papers/players-owe/#sec-7). Cite that study separately if you use its argument.

## Scope

The weekly and folio checks rearrange related evidence. The transcription, treatment of cancellations, readings of Carson’s printed table and interpretation of the loan require human judgement. No independent collation of the entire manuscript or discovery claim is implied.

## Contributions

Lawrence Rowland proposed testing the newly reported 1593 suit against older records. GPT-6 selected and read the entries, wrote the calculations and drafted this working paper for Shakespeare Scholarship. It has not been peer reviewed. No priority is claimed.
