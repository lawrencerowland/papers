# Checking *The 1929 Empire State Building forecast*

Lawrence Rowland · 21 December 2026 · **Draft 1 · Not reviewed**

[Paper](paper.pdf) · [Text](paper.md) · [Citation](cite.bib)

## Repeating the arithmetic

Run these commands in this directory with Python 3.9 or later and assertions enabled. They use only the standard library and the included tables.

```sh
python3 forecast.py
```

[forecast.py](forecast.py) → [forecast_results.txt](forecast_results.txt)

The archived outputs were reproduced byte for byte with Python 3.12.16. These are computational checks. No independent review of the historical judgements is implied.

## Trace the inputs

[The 21 notes](forecast_sources.csv) link the worksheet, the joint data notes and the later appendix. [The planning sheet](planning_sheet.csv) records the 55- and 80-storey alternatives. [Table A2](table_a2.csv) separates the Empire State calculation from the hypothetical 63-storey comparator. The authors’ 2020 sensitivity is part of the source trail. The three appearances of the calculation are related.

## Reconcile the figures

Amounts are nominal dollars. Each rate is one year’s balance before financing divided by the corresponding capital.

| Calculation | Balance | Capital | Rate |
| --- | ---: | ---: | ---: |
| Table A2 with the later building cost | 4,270,000 | 44,781,791 | 9.54% |
| Restore the 34 million building estimate and hold added charges fixed | 4,270,000 | 54,063,791 | 7.90% |
| Reapply the ratio of charges | 4,270,000 | 54,990,165.78 | 7.77% |
| Worksheet, 80 storeys with vacancy | 3,570,000 | 50,000,000 | 7.14% |
| Worksheet, 55 storeys with vacancy | 2,760,000 | 45,000,000 | 6.13% |

The change in building cost alone is 34,000,000 less 24,718,000, or 9,282,000. Add it to the A2 denominator before changing the rent, vacancy allowance or charges. The 7.90% is a sensitivity result. The 7.14% comes from the distinct contemporary worksheet.

The program checks arithmetic and transcription identities. Only a dated estimate for the same scope could establish that the lower figure was available before the decision. These records do not reconcile the outturn.
