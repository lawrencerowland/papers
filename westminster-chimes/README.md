# The weather before the news

*Estimating London air temperature from the Westminster chimes*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 23 December 2026 · **Working paper · Awaiting independent review**

**How much of the weather survives in a radio recording?** As the bronze warms, the pitch of the Westminster chimes falls. On 190 usable broadcasts withheld from calibration, the mean absolute error against a six-hour average at St James’s Park was **0.65°C**. The evening and midnight errors were 0.42°C and 0.86°C respectively.

[Typeset PDF · 8 pages](paper.pdf) · [Full text](paper.md) · [Verification](verification.md) · [BibTeX](cite.bib)

Only 190 of the 448 pre-repair test recordings met the sound and weather requirements. On 180 common cases, the estimates beat yesterday’s temperature and a seasonal median. Those comparisons concern selected recordings and the six hours ending at broadcast time.

- [Rebuild the estimates](verification.md) from the [603 opening records](broadcasts.csv). Try the [5 December 2016 example](paper.pdf#page=2) against the archived sound.
- [Follow a repeated passage](paper.pdf#page=4) from one recording into another. A correctly dated sequence can still contain earlier sound.
- [Examine the later tests](paper.pdf#page=5). Only seven of 30 London fortnights qualified, one short of the required eight. The Turin walks and historical transfers show limits to using the method elsewhere.

## Contributions

Lawrence Rowland initiated the inquiry and directed its development. ChatGPT measured the recordings, compared them with weather observations, developed the checks and wrote the paper. The PDF preserves the completed 23 December edition. The paper and evidence await independent review.
