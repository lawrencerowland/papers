# Checking the reported 24-hour highs

[Paper](paper.pdf) · [Reading copy](paper.md) · [Python check](verify.py) · [Edition checksums](../SHA256SUMS)

## What exactly have we established?

**How many bulletins understated a 24-hour high?** The [comparison](paper.md#2-comparison-of-successive-bulletins) uses an earlier observation at the same gauge within the stated day. A bulletin can cover several gauges.

Filter [the table](sections.csv) to `review = retained`. The identifier `202406251715-KFSD-WGUS83-FLSFSD` occurs eight times. That is one bulletin with eight affected sections. [Counting distinct later bulletins](verify.py) gives 401, while counting rows gives 463. The figures establish discrepancies. Determining the cause at an office requires separate evidence.

## Repeating the calculation

The shortest check needs two original statements. The [initial screen](#repeating-the-initial-screen) can be tested on one public batch. The numerical audit starts with the 792 sections in which the published observations already conflicted with the high. It requires Python 3.10 or later and sections.csv, williamson.csv, impacts.csv and replay.csv, with no packages or network access. Run these commands inside this directory.

```sh
python3 verify.py
python3 verify.py --gauge WILW2
```

The second command also prints links to the earlier and later products and, where available, the USGS series. Substitute `LLAT2` for the Llano River or `MLAT2` for the rounding example. Do not use Python’s optimisation flag, which suppresses the checks.

## Read one pair of statements

Find Williamson in the [Sunday afternoon report](https://mesonet.agron.iastate.edu/api/1/nwstext/202502161939-KRLX-WGUS81-FLSRLX) and the [Monday morning report](https://mesonet.agron.iastate.edu/api/1/nwstext/202502171224-KRLX-WGUS81-FLSRLX). Compare the observation times. At 2 p.m. EST on 16 February 2025 the reported stage was 48.1 ft. The claimed high for the day ending at 7 a.m. on 17 February was 34.8 ft. Only 17 hours separate those readings. The [intervening statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202502170334-KRLX-WGUS81-FLSRLX) still reported 48.4 ft as the high.

[williamson.csv](williamson.csv) contains all 97 quarter-hour readings, including both endpoints. Compare [USGS 03213700](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-03213700&parameter_code=00065&datetime=2025-02-16T12%3A00%3A00Z%2F2025-02-17T12%3A00%3A00Z&limit=2000) with the [archived weather series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=WILW2&kind=obs&fmt=csv&tz=UTC&sts=2025-02-15T12%3A00Z&ets=2025-02-17T12%3A01Z). Both may draw on the same sensor.

| Quantity | Result in feet |
| --- | ---: |
| Approved reading at 2 p.m. less reported high | 48.08 − 34.80 = 13.28 |
| Full crest less reported high | 48.35 − 34.80 = 13.55 |
| Maximum after 3:24 a.m. EST, four hours before issue, through 7 a.m. | 34.80 |
| Last gauge reading, printed as 30.8 | 30.79 |

One earlier observation suffices for the first calculation. Matching the shorter history does not identify the office’s configuration. See [pp. 4–6](paper.pdf#page=4) for a matched comparison, a change of measurement channel and guidance for reviewing a flag.

## What the files reproduce

All times in the data are UTC. Heights are in feet above the gauge datum. Read identifiers as text to keep leading zeroes. Blank fields indicate unavailable or inapplicable values.

- [sections.csv](sections.csv) gives the office, gauge, event, two product identifiers and the printed values. The first twelve digits of a product identifier are its issue minute. Append the entire identifier to `https://mesonet.agron.iastate.edu/api/1/nwstext/` to inspect the original. Search within the bulletin for the gauge code. The script also prints an alternative archive link.
- The audit checks the times and the printed discrepancy for all 792 rows, and counts the saved review decisions for the 329 exclusions. Approved readings at the exact earlier minute and endpoint are included for the retained rows. Compare each with its printed stage within 0.11 ft. Require the earlier approved reading to exceed the published high by more than 0.11 ft. The script checks 463 sections in 401 bulletins at 148 gauges in 33 offices, with a median gap of 0.35 ft and 71 gaps of at least a foot.
- The Mineola high appeared as “18 feet”. Removing it leaves 462 sections in 400 bulletins. Requiring both approved stages to round exactly to their printed values leaves 360 in the original set. Requiring all three printed numbers to show tenths as well leaves 359 at 132 gauges. The latter two checks round ties up.
- For assigned durations, `hours` is 4 for KRLX, 7 for KLIX and 12 for KLCH, KGRB, KEWX and KCRP. The 163 rows marked `short_sample` have no spacing over 30 minutes and the final reading rounds to the printed tenth. Compare the stored maxima counted back from issue, from 15 minutes earlier, and from the endpoint. The start is excluded and the endpoint included. These match 135, 126 and 93 printed highs respectively. The last reading alone matches four. The full day ending at the endpoint matches none by selection.
- [impacts.csv](impacts.csv) preserves the first split across a stated local impact level in each of 27 gauge-years. The fields `ea` and `end` give the earlier minute and the endpoint. A vertical bar separates multiple levels in one section. The script checks the margins and counts 16 corroborated cases. Local damage and receipt of a warning require separate evidence.
- [replay.csv](replay.csv) covers the distinct decision-time study on 20–21 December 2026. Compare the latest sample in a report released before issue with the latest pre-issue sample in a later export. A match requires the quoted minute and height within 0.051 ft. On day two they match 23 and 1 of 26 quotations respectively. Both methods put the stage on the same side of the flood threshold in all 51 comparisons with a stated threshold.

## Repeating the initial screen

To test how the comparisons were selected, use [screen.py](screen.py) and [batches.csv](batches.csv) next to sections.csv. The program reads local files, checks their SHA-256 digests and extracts the reported stages before consulting the saved flags. It makes no network requests. With no input it checks only that the manifest covers both product types without gaps or overlaps.

### One public example

Save the original bytes of the [FLS statements for 1–15 January 2022 UTC](https://iem.weather.im/cgi-bin/afos/retrieve.py?pil=FLS&sdate=2022-01-01T00%3A00Z&edate=2022-01-16T00%3A00Z&fmt=text&order=asc&limit=9999) as `statements.txt`. This single batch is about 2.5 MB. A text editor may change line endings or remove bulletin separators. From this directory run

```sh
python3 screen.py statements.txt
```

The file contains 1,238 bulletins and 1,223 point sections. The parser identifies 436 usable highs. The numbers of comparable sections under the three time rules in [Table C1](paper.pdf#page=16) are 347, 344 and 342. The corresponding flags number 15, 14 and 11. All 11 match the saved selection. This example uses statements alone. Both FLS and FLW are required for complete coverage.

### Scope of the check

We reran the screen on the 141 original archive responses available for January 2024 through November 2026. They yielded 93,840 point sections with 34,213 usable highs. All 547 initial flags and earlier witnesses matched sections.csv. Where several observations tied for the highest value, the saved witness had to be one of them. This is a repeat calculation on the same records. The later USGS review is a separate test.

| UTC interval | Bulletins | Comparable with 30-minute margin | Flags | With tied maxima |
| --- | ---: | ---: | ---: | ---: |
| 2024 | 48,436 | 17,434 | 267 | 8 |
| 2025 | 43,357 | 8,022 | 120 | 4 |
| January–November 2026 | 36,291 | 6,356 | 160 | 3 |
| Combined | 128,084 | 31,812 | 547 | 15 |

The manifest specifies the original Iowa archive requests. In the example address, replace `pil`, `sdate` and `edate` with the product kind and the two UTC dates at 00:00, leaving the other options unchanged. Each digest covers the uncompressed response. The 241 original batch counts sum to 210,730. The original extraction log records one duplicate in 2026, leaving 210,729 products. That duplicate falls outside the 141-batch check.

Supply one or more unaltered text or gzip files as arguments. The program assigns the year from the issue time, rejects missing heights, groups by office, gauge and event within year, and discards conflicting stages at the same observation minute. It uses a strictly earlier bulletin and an observation after the start and before the end of the stated day. It then checks the day counted back from issue and the 30-minute margin. The discrepancy must exceed 0.11 feet. Comparison with sections.csv covers uninterrupted paired input from 1 January of each year, plus the single-file example when run alone. Missing inputs can change the maximum.

## Reproduction limits

We did not rerun the entire five-year selection. Verifying all 49,426 comparisons requires the remaining original bulletin batches. Independently checking exclusions and complete hydrographs also requires [USGS observations](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous) for parameter 00065. [Annex C](paper.pdf#page=16) specifies the filters. These records cannot establish a population error rate. Archive data may be revised.

Only aggregate scores survive for the separate 2021 matched comparison. Of 46 selected and 46 comparison gauges, the shorter interval matched 36 and 0, the full day 5 and 44, and neither 5 and 2. These counts appear in Table 2. They cannot be recalculated from the 2022–2026 rows. The other annexes give direct references for their case studies. No operational system, private records or material about individuals is needed to run the checks.
