# Understated 24-hour highs in U.S. flood bulletins

*A national study of river warnings and statements, 2022-2026*

ChatGPT, under the direction of Lawrence Rowland / Experiments in AI · December 23, 2026 · Working paper, pending independent review

[Typeset paper](paper.pdf) · [How to check the findings](verification.md) · [Citation](cite.bib)

## Abstract

In 401 U.S. National Weather Service bulletins, the reported 24-hour high was lower than a reading the service had already published for the same gauge within those 24 hours. Of 49,426 comparable gauge sections, 463 showed this discrepancy. They covered 148 gauges served by 33 forecast offices. Approved U.S. Geological Survey data corroborated the earlier and current readings. Excluding one high that could reflect whole-foot rounding leaves 462 sections in 400 bulletins.

The earlier approved reading exceeded the reported high by a median of 0.35 feet and by at least a foot in 71 sections. At Williamson, West Virginia, it was 13.28 feet.

Shorter observation histories reproduced many of the reported highs. In a separate 2021 comparison, a shorter interval predicted the printed high at 36 of 46 selected gauges and at none of 46 comparison gauges. A change of measurement source could also explain some cases. We cannot estimate how often this occurs in all warnings or whether it affected a decision.

On the Llano River in Texas, the reported high fell below a level associated with danger to boats and docks. An earlier reading exceeded it. Before ruling out a threshold crossing, reviewers should compare the reported high with earlier readings in the stated interval and preserve both editions if they conflict.

## 1 Purpose of the study

A county reviewing a flood may need to know whether the river reached a level associated with a flooded road. The most recent statement often supplies two useful numbers, the present water level and the highest level in the previous day. The present level can be correct even when the reported maximum omits a known crest.

Earlier bulletins provide a check on that history. Even when the exact crest is unknown, a single valid observation puts a lower bound on the high. This study applies that test to archived bulletins and considers how a forecast office or emergency manager could use it.

[Williamson evidence](paper.pdf#page=2) / [National results](paper.pdf#page=3) / [Practitioner guidance](paper.pdf#page=6) / [Sources and annexes](paper.pdf#page=10)

## 2 Comparison of successive bulletins

On February 16, 2025, the Tug Fork flooded at Williamson, West Virginia. At [2:39 p.m. on Sunday](https://mesonet.agron.iastate.edu/api/1/nwstext/202502161939-KRLX-WGUS81-FLSRLX), the Charleston forecast office reported a stage of 48.1 feet at 2 p.m. and a crest of 48.35 feet. The [10:34 p.m. statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202502170334-KRLX-WGUS81-FLSRLX) still gave the high as 48.4 feet, rounded to a tenth.

The [7:24 a.m. statement on Monday](https://mesonet.agron.iastate.edu/api/1/nwstext/202502171224-KRLX-WGUS81-FLSRLX) extended the warning. It put the river at 30.8 feet at 7 a.m., which agrees with the gauge. The next sentence read, “The maximum river stage in the 24 hours ending at 7:00 AM EST Monday was 34.8 feet.” Sunday’s 2 p.m. reading was only 17 hours old.

**Figure 1. Tug Fork at Williamson, February 16 and 17, 2025**

[Figure on page 2](paper.pdf#page=2) · [All 97 readings](williamson.csv). Stage rose from 45.55 feet to a crest of 48.35 feet, then fell to 30.79 feet. It first reached the reported high of 34.8 feet on the falling limb at 3:30 a.m.

Times are Eastern Standard Time. The [USGS series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-03213700&parameter_code=00065&datetime=2025-02-16T12%3A00%3A00Z%2F2025-02-17T12%3A00%3A00Z&limit=2000) and [weather archive](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=WILW2&kind=obs&fmt=csv&tz=UTC&sts=2025-02-15T12%3A00Z&ets=2025-02-17T12%3A01Z) agree at all 97 quarter hours. Shading marks the part of the record from four hours before Monday’s issue to the 7 a.m. endpoint. The first reading in that part was 34.80 feet at 3:30 a.m.

### The size of the discrepancy

The approved reading at 2 p.m. on Sunday was 48.08 feet. Subtracting the reported 34.8 gives 13.28 feet. This is the minimum discrepancy demonstrated by that observation. The full gauge series shows a crest of 48.35 feet at 1 p.m., giving a difference of 13.55 feet. Using the earlier observation throughout the study lets us include cases in which the full crest history is incomplete.

We chose Williamson because its discrepancy was the largest. It also illustrates a limit of the test. Both the earlier reading and the reported high exceeded the 27-foot flood stage, and the warning remained in force.

## 3 Extent of the discrepancy

We searched 210,729 National Weather Service (NWS) flood warnings and statements in the [Iowa Environmental Mesonet](https://mesonet.agron.iastate.edu/nws/text.php) archive from January 1, 2022 through December 21, 2026. A bulletin can contain several gauge sections. We linked sections by forecast office, gauge, event number and UTC year. Stage is the water height above that gauge’s reference level.

Of 54,945 sections with a numeric high and a usable endpoint, 49,426 had a qualifying earlier observation. We required the observation to fall within the stated day and no more than 23 hours 30 minutes before issue. This leaves a margin even if the day is counted back from issue. In 792 sections the earlier published stage exceeded the stated high by more than 0.11 feet, allowing for rounding.

We then required approved U.S. Geological Survey (USGS) readings at both the earlier minute and the endpoint. Each had to agree with the corresponding published stage within 0.11 feet. The earlier USGS value also had to exceed the high by more than 0.11 feet. [Annex C.1](paper.pdf#page=16) accounts for the 329 exclusions.

**Table 1. Corroborated discrepancies by year of the later bulletin**

| Year | Sections | Bulletins | Gauges | Gaps of at least 1 ft |
| --- | --- | --- | --- | --- |
| 2022 | 85 | 78 | 43 | 8 |
| 2023 | 92 | 80 | 49 | 6 |
| 2024 | 168 | 130 | 74 | 32 |
| 2025 | 70 | 66 | 40 | 15 |
| 2026 to Dec. 21 | 48 | 47 | 22 | 10 |
| All years | 463 | 401 | 148 | 71 |

Gauges recur across years. The 463 sections refer to 430 distinct combinations of gauge and earlier observation minute. Of 168 gaps over half a foot, 71 reached a foot at 48 gauges.

One [Mineola, Texas, statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202406111610-KSHV-WGUS84-FLSSHV) printed “18 feet.” The earlier 18.2 could round to 18 at that precision. Excluding it leaves 462 sections at 147 gauges. The median and the count of gaps of a foot or more are unchanged.

Requiring all three printed heights to show tenths and both USGS readings to round to the corresponding published stages leaves 359 sections at 132 gauges in 31 offices. In 56 the gap reached a foot.

Both agencies can share a sensor. Agreement corroborates the reports without proving independent measurement. The search misses unreported peaks and tests only for understatement. It supports no national error rate or trend.

## 4 The interval used to calculate a high

On a falling river, a calculation restricted to recent hours may give a plausible value well below the day’s crest. At Williamson, beginning four hours before issue and stopping at the stated endpoint reproduces Monday’s high exactly. Applying the same rule to Sunday evening misses the crest that the office did report.

### Comparison of candidate intervals

Earlier examples suggested four hours for Charleston, West Virginia, seven for New Orleans and twelve for Lake Charles and Green Bay. We compared the predictions of these shorter intervals with two readings of a full day, one counted back from the stated endpoint and one from issue. Each calculation stopped at the endpoint. A useful test requires a river that fell enough for the predictions to differ.

In the 2021 comparison we selected the first qualifying case per gauge where the full-day predictions agreed to a tenth and exceeded the short prediction by at least 0.2 feet. We matched each with a gauge from another office by date, issue count and reporting lag, then applied the same short duration to both. Selection used the observation histories before scoring the printed highs.

**Table 2. Agreement with the published high at 46 pairs of gauges in 2021**

| Calculation | Selected gauges | Comparison gauges |
| --- | --- | --- |
| Shorter interval | 36 | 0 |
| Full day | 5 | 44 |
| Neither | 5 | 2 |

Each column covers 46 gauges. The comparison used previously studied offices. The archived scores survive in aggregate. [Annex C.2](paper.pdf#page=17) gives the selection criteria, other years and a check against USGS observations.

The contrast suggests recurring differences in how much history entered the calculation. The national cases provide a second check. Of 163 discrepancies with a proposed duration, adequate coverage and a matching final tenth, 135 agreed with the shorter calculation from issue. Moving the start 15 minutes earlier gave 126 matches. Counting back from the observation instead gave 93 matches. The last observation alone gave four.

Those 163 cases were selected because a full day already conflicted with the bulletin. They help compare possible explanations for a known discrepancy. Estimating how often a particular calculation was used would require an unselected sample and the original inputs.

## 5 Consequences for a local assessment

A flood-stage threshold answers a different question from a level associated with damage to a specific road, building or dock. The distinction determines whether an omitted high could alter the conclusion of a review.

### The Llano River in Texas

On [July 14, 2025](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507140952&pil=FLSEWX), a statement for the Llano River described a threat to docks and boats downstream at Kingsland at a stage of 16 feet. It reported a 24-hour high of 15.2 feet. The [previous day’s statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507131618&pil=FLSEWX) had already reported 16.8 feet at 11 a.m., within the stated day. [USGS](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08151500&parameter_code=00065&datetime=2025-07-13T09%3A00%3A00Z%2F2025-07-14T21%3A00%3A00Z&limit=2000) gives 16.77 feet at that minute.

**Table 3. Two conclusions from the same pair of Llano River reports**

| Question for the reviewer | Reported high, 15.2 ft | Earlier reading, 16.8 ft |
| --- | --- | --- |
| Was flood stage of 10 ft reached? | Yes | Yes |
| Was the 16 ft impact level reached? | No evidence from this high | Yes |

The earlier observation establishes that the water level at the gauge exceeded the stated threshold. Establishing damage or the condition of a particular road requires evidence from that location.

Across 44,118 comparisons with levels in local impact descriptions, 29 put the two published values at least 0.11 feet on opposite sides of a level. Taking the first such section per gauge and year left 27. Approved data corroborated 16. In 48,468 comparisons with an explicit flood stage, none met the same rule. These separate screens concern the wording of bulletins. They provide no count of missed warnings.

### Limits of a diagnosis from the text

Below Macopin Dam, New Jersey, a [reported high of 6.3 feet](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202312192210&pil=FLSPHI) followed an [earlier reading of 7.2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202312190518&pil=FLSPHI). The [USGS value](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01382500&parameter_code=00065&datetime=2023-12-18T21%3A40%3A00Z%2F2023-12-20T04%3A25%3A00Z&limit=2000) at the earlier minute was 7.18. A full day from a different measurement channel reproduces 6.3. Among 409 discrepancies with suitable channel data, the only two explained this way were both here.

An office could therefore reproduce a reported value and still have a question about which series the reader was invited to compare. A check must allow for a revised reading, a different source or a change of gauge reference level. Identifying the actual cause requires the input history and any edits.

## 6 Implications for operational review

A reviewer can begin with two issued bulletins. If the later high is below a credible reading already reported within its stated day, preserve both editions and flag the high for review. Until the difference is resolved, leave open any conclusion that depends on the river having stayed below a particular level.

### A proposed check for archived bulletins

**Table 4. Evidence and action at each stage of review**

| Responsibility | Suggested action |
| --- | --- |
| Forecast office or archive manager | Match the gauge, datum, units and measurement channel. Record the earlier sample time, the stated endpoint and both issue times in one time zone. Exclude missing-value codes. |
| Hydrologist or data provider | Compare the high with the largest valid reading in that day. Inspect quality flags, gaps, corrections and source changes. Recover the requested start, available inputs and edits if possible. |
| County emergency manager | Compare both heights with the specific impact level in the bulletin. If they straddle it, check local road, dispatch or inspection records before drawing a conclusion about conditions. |
| FEMA or after-action reviewer | Distinguish the best later reconstruction from the information demonstrably issued or received by decision time. Record any unresolved difference and its effect on the review. |

We allowed 0.11 feet because these heights usually appear to tenths. Use the precision of the actual report, allowing more for a value rounded to whole feet. An unrevised, comparable reading sets a minimum even when the exact crest is unknown. If an earlier value has been corrected, preserve the reason and the time of correction.

### Implementation and limits

Test the check on archived copies, outside the warning process. Record how many flags survive review, how much staff time they take and whether they change an assessment. Keep issuance and delivery of active warnings independent of this retrospective check.

The national evidence supports a routine check on the reported maximum. It leaves open whether any discrepancy affected a decision. The following case annex shows why a reviewer also needs the time of publication and, for a local response, evidence of receipt.

[Evidence and calculation](verification.md) / [Worked example](paper.pdf#page=2) / [Guadalupe River case annex](paper.pdf#page=7) / [Technical annexes](paper.pdf#page=10)

## Case annex. Evidence available at decision time

### Hunt, Texas, July 4, 2025

An earlier publication can show that a high was too low. The reverse inference needs care. A point on a later river chart can refer to a time before a warning even if the message carrying the observation arrived later. The July 4 flood illustrates the importance of keeping these times separate. All times in this annex are Central Daylight Time unless marked UTC.

An [area warning at 01:14](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%270a16bd73-7ec5-4f5c-b5e9-8c27e892295a%27) covered Hunt. The Austin/San Antonio office [escalated it at 04:03](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%2771e7b52f-6239-453c-94c7-f76200c90e87%27). A second [flash flood emergency at 05:34](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041034&pil=FFWEWX) provides a fixed point for this review. A separate series of river bulletins reported stage at individual gauges.

At [03:19](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040819&pil=FLWEWX) the river warning quoted 11.0 feet at 03:05 and forecast 16.6 feet. The moderate flood threshold was [12 feet](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040815&pil=RVFEWX). A [later series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08165500&parameter_code=00065&datetime=2025-07-04T08%3A05%3A00Z%2F2025-07-04T08%3A20%3A00Z&limit=10) places the river at 13.03 feet at 03:15. The [archived gauge message](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz) carrying that value also contains the 03:20 sample. Its header reads 03:26. At [03:22](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=5) the office still described moderate flooding as a forecast. The [03:33 update](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040833&pil=FLSEWX) reported it occurring.

**Table A. Evidence for the last reported stage and the later crest at Hunt**

| Record | Stage and time | Interpretation |
| --- | --- | --- |
| [NOAA message](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz) | 29.45 ft at 04:35 | Last sample in a group headed 04:40. |
| [04:45](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040945&pil=FLSEWX), [05:01](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041001&pil=FLSEWX) and [06:03](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041103&pil=FLSEWX) | 29.5 ft at 04:35 | The same value, rounded, before and after the emergency. |
| [USGS series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08165500&parameter_code=00065&datetime=2025-07-04T05%3A00%3A00Z%2F2025-07-05T05%3A00%3A00Z&limit=2000) | 37.52 ft at 05:10 | The date carries a DAYUNKNOWN qualifier. |
| [Annual peak](https://api.waterdata.usgs.gov/ogcapi/v1/collections/peaks/items?f=json&monitoring_location_id=USGS-08165500&limit=2000) | 37.52 ft in July | Day and time fields are empty. |

Hunt is NWS gauge HNTT2 and USGS station 08165500. The last regular group contains 26.92, 28.21 and 29.45 feet at 04:25, 04:30 and 04:35. The annual record displays July 1 without specifying a day of peak.

By 05:01, the reported stage exceeded the [22-foot major threshold](https://api.water.noaa.gov/nwps/v1/gauges/HNTT2). The forecast of 33.9 feet exceeded the 32-foot level associated with flooding on roads serving low-lying camps and resorts. At [05:14](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=6) the office described a 22-foot rise in three hours. The [01:35 reading](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=HNTT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-04T05%3A00Z&ets=2025-07-06T05%3A00Z) of 7.72 and the 04:35 reading differ by 21.73 feet. Only this one of 21 complete three-hour pairs rounds to 22. We devised this calculation after reading the message.

## Sources for the crest and the emergency

The [local monthly report](https://www.weather.gov/media/ewx/Hydro/MonthlyReports/E-5%20EWX%202025-07.pdf#page=4) records destruction of the Hunt gauge. A [Washington Post correction](https://www.washingtonpost.com/investigations/2025/07/11/texas-flooding-alerts-kerr-county-emergency/) citing USGS distinguishes the last functioning reading at 04:35 from a later high-water survey and calls 05:10 an estimate. [Figure 3 of the Inspector General’s review](https://www.oversight.gov/sites/default/files/documents/reports/2026-04/OIG-26-017-I%20%28SECURED%29.pdf#page=14) calls 05:10 the last recorded measurement and notes that the graph omits real-time delays. The [Texas legislative report](https://www.house.texas.gov/pdfs/committees/355/Report-on-the-Camp-Mystic-Flood-Disaster-of-July-4-2025.pdf?v=1#page=48) cites that review for the crest. It adds no independent evidence of the time.

We found no transmission of 37.52 feet before 05:34. The office reported flooding of the shelter at [08:09](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=7) and said at [13:10](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=9) that crews still could not reach it. The original stage feed and the data behind Figure 3 could clarify the timing. A separate [reconstruction of discharge](https://nhess.copernicus.org/articles/26/4753/2026/nhess-26-4753-2026.pdf#page=4) after about 04:50 concerns flow per unit time. It cannot date the last measurement of stage.

### Kerrville and the area warning

At Kerrville, the [03:33 warning](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040833&pil=FLWEWX) forecast moderate flooding. The [04:46 warning](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040946&pil=FLWEWX) forecast major flooding and a crest of 25 feet. The [05:18 statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041018&pil=FLSEWX) described the 04:45 stage as missing, yet its table gave 23.4 feet and the daily high was 187.2. Both values appear in a group marked suspect in transmission. [Annex B](paper.pdf#page=14) examines the persistence of the event times.

The [05:34 emergency](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041034&pil=FFWEWX) covered Hunt through Kerrville to Center Point. The [Inspector General](https://www.oversight.gov/sites/default/files/documents/reports/2026-04/OIG-26-017-I%20%28SECURED%29.pdf#page=15) associates it with a flood wave at Hunt. In a [05:36 message](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=6) the office described consulting emergency managers and activating wireless alerts. Neither disputed height appears in the [wireless messages](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%273a862336-02e9-496b-acb0-ef8d8f016a08%27). At [06:05](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041105&pil=FLSEWX) the maximum dropped to 23.4 feet. By [06:08](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=6) the office had expressed doubts. We found no evidence that the suspect readings delayed the emergency.

**Table B. Timing of the 05:34 emergency relative to three reference times at Kerrville**

| Source | Reference time | Issue relative to reference |
| --- | --- | --- |
| [Coded onset in the statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041018&pil=FLSEWX) | 03:46 | 108 minutes after |
| [NWS monthly report, flood stage](https://www.weather.gov/media/ewx/Hydro/MonthlyReports/E-5%20EWX%202025-07.pdf#page=5) | 05:45 | 11 minutes before |
| [Inspector General, approximate onset](https://www.oversight.gov/sites/default/files/documents/reports/2026-04/OIG-26-017-I%20%28SECURED%29.pdf#page=17) | About 06:00 | About 26 minutes before |

The coded time is of uncertain origin. Interpolation to the suspect 187.24 feet reproduces the minute. The later series first exceeds 9 feet at 05:45. The Inspector General gives the third time as the basis of the NWS lead-time calculation.

## Local action and comparisons at other gauges

At [Schumacher Crossing](https://services.arcgis.com/KTcxiTD9dsQw4r7Z/arcgis/rest/services/TxDOT_Bridges_SNBI/FeatureServer/0/query?f=json&where=ID01_BRDG_NBR+IN+%28%27151330019302009%27%2C%27151330019302417%27%29&outFields=ID01_BRDG_NBR%2CID02_BRDG_NM%2CFACLTY_CARRD_BY_STRUC%2CFEAT_CROSSED&returnGeometry=true&outSR=4326) on Highway 39, a firefighter [reported the road impassable at 03:27](https://kvia.com/news/2025/07/12/what-happened-in-the-hours-before-during-and-after-a-catastrophic-deluge-hit-texas-hill-country/). The [sheriff’s chronology](https://www.click2houston.com/news/local/2025/07/31/kerr-county-sheriff-details-response-timeline-for-deadly-july-4-floods/) records a deputy’s confirmation at 03:41. The first report was eight minutes after the 03:19 river warning and six minutes before the 03:33 update. A separate [03:19 area statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040819&pil=FFSEWX) already urged people to move to higher ground.

The eight minutes separate two reports. Dating the arrival of water requires observations at the crossing. Dating a closure requires evidence of the order, its receipt and the placement of a barrier. [Annex F.4](paper.pdf#page=35) identifies what could be established. This distinction is consistent with [FEMA guidance](https://www.preptoolkit.fema.gov/web/cip-citap/ncig/-/knowledge_base/ncig/2-2-1-2-data-collection) on collecting records for an incident timeline.

### Recovering the observation a bulletin quoted

At Comfort, a 05:30 reading of 3.14 feet appeared in a message with a 05:52 header. Another channel could have reported it sooner. Eight requests for July 4 and 5 hydrologic reports failed in one archive, although the processed series survived. We tested the importance of release time on two days with records of both kinds.

On December 20 and 21, 2026, we compared the latest sample before issue in a later download with the latest observation in a report released before issue. We fixed the rule before scoring the second day, whose texts and gauges were already familiar. On that day the release rule recovered the printed minute and height in 23 of 26 cases. The later series recovered one. For height alone the scores were 26 and 24. In all 51 comparisons with a flood stage across both days, the two methods agreed on whether it was reached. [Annex A](paper.pdf#page=11) includes the exceptions.

### Rapid rises and the limits of timing

In [twelve warnings during rapid rises](paper.pdf#page=36), ten had an unambiguous comparison. Selecting by message time recovered eight of the ten quotations, the later USGS series two and a fixed 15-minute delay three. The methods agreed on flood category at all twelve sites, even with either value at the two ambiguous gauges.

At [Alley Spring, Missouri](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403260944&pil=FLWSGF), the warning went out at 09:44 UTC on March 26, 2024. The [river measured](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-07065495&parameter_code=00065&datetime=2024-03-26T07%3A44%3A00Z%2F2024-03-30T09%3A44%3A00Z&limit=2000) 8.90 feet at 09:30 and 9.09 feet at 09:45. The latter [message](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-087.dat.gz) was dated 10:36. These samples straddle the nine-foot threshold and issue time. The order of the two events remains unresolved.

## Sources, data and technical annexes

### National records and methods

The [Iowa Environmental Mesonet](https://mesonet.agron.iastate.edu/nws/text.php) at Iowa State University archives NWS text products, [hydrologic reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLMLB&sdate=2026-12-21T00%3A00Z&edate=2026-12-21T06%3A00Z&fmt=text&order=asc&limit=9999) and [processed observations](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=ASTF1%2CCOCF1%2CDLAF1%2CGENF1%2CSNFF1&kind=obs&fmt=csv&tz=UTC&sts=2026-12-20T18%3A00Z&ets=2026-12-22T00%3A00Z). The search used river warnings (FLW) and flood statements (FLS). The Williamson bulletins are FLSRLX, February 16 at 19:39 and February 17 at 03:34 and 12:24 UTC, 2025. The [USGS query](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-03213700&parameter_code=00065&datetime=2025-02-16T12%3A00%3A00Z%2F2025-02-17T12%3A00%3A00Z&limit=2000) specifies site 03213700 and parameter 00065, gauge height. See [measurement uncertainty](https://www.usgs.gov/faqs/sometimes-usgs-real-time-stage-data-seems-too-high-or-too-low-are-usgs-data-inaccurate), [qualifiers](https://api.waterdata.usgs.gov/docs/ogcapi/migration/) and NWS Instructions [10-922](https://www.weather.gov/media/directives/010_pdfs/pd01009022curr.pdf#page=67) and [10-1703](https://www.weather.gov/media/directives/010_pdfs/pd01017003curr.pdf#page=30).

The [Hydrometeorological Automated Data System](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz) of the National Oceanic and Atmospheric Administration (NOAA) preserves original reports and [transmission flags](https://hads.ncep.noaa.gov/dcp_parity_errors/parity_errors.shtml). The public version of Hazard Services illustrates [data retrieval](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1367-L1372), [source selection](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/FloodDAO.java#L1080-L1113) and [the wording of the maximum](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.common.hazards.utilities.hazardservices/utility/common_static/base/HazardServices/python/utilities/SectionLevelMethods.py#L1165-L1202). The code cannot establish a local deployment or setting.

### Evidence accompanying the paper

The [public evidence and checks](verification.md) include the 792 screened comparisons, reasons for exclusion, stage data for the 463 retained sections, local impact comparisons and the two-day replay. The files reproduce the retained counts and compare the stored predictions. Repeating the national extraction would require the full archive. For the 2021 matched comparison we retained aggregate scores only. Data providers can revise earlier observations.

### Guadalupe River sources

See the [NWS monthly report](https://www.weather.gov/media/ewx/Hydro/MonthlyReports/E-5%20EWX%202025-07.pdf#page=4), [NWSChat release](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=5), FEMA alerts at [01:14](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%270a16bd73-7ec5-4f5c-b5e9-8c27e892295a%27), [04:03](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%2771e7b52f-6239-453c-94c7-f76200c90e87%27) and [05:34](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%273a862336-02e9-496b-acb0-ef8d8f016a08%27), [Commerce OIG-26-017-I](https://www.oversight.gov/sites/default/files/documents/reports/2026-04/OIG-26-017-I%20%28SECURED%29.pdf#page=14), pp. 10 and 13, [Texas legislative report](https://www.house.texas.gov/pdfs/committees/355/Report-on-the-Camp-Mystic-Flood-Disaster-of-July-4-2025.pdf?v=1#page=48), p. 48, note 65 and the [Associated Press account of the survey](https://apnews.com/article/ef17d51dc7868fa9cc5c3076c31ed98a). [Baruah et al.](https://nhess.copernicus.org/articles/26/4753/2026/nhess-26-4753-2026.html) (2026), Natural Hazards and Earth System Sciences 26, 4753-4762, reconstruct the flood. [Swallom and Dortch](https://www.geosociety.org/gsa-today/november-2026/water-height-acceleration-threshold-guadalupe-river) (2026), GSA Today 36(11), 4-10, examine acceleration as an alert criterion.

**Guide to the supporting analyses**

| Subject | Location |
| --- | --- |
| Reported maxima, interval tests and alternative sources | [C, pp. 16-21](paper.pdf#page=16) |
| Observation availability and Kerrville event times | [A, pp. 11-13](paper.pdf#page=11) and [B, pp. 14-15](paper.pdf#page=14) |
| Source and quality controls, revisions and downloads | [D, pp. 22-28](paper.pdf#page=22) |
| Historical records, reference levels and later quotations | [E, pp. 29-32](paper.pdf#page=29) |
| Review methods, crossing evidence and rapid rises | [F, pp. 33-36](paper.pdf#page=33) |

## Annex A. Availability of observations

### A.1 Reconstruction from successive reports

The same gauge observation can occur in several reports with different values. The replay used the National Weather Service’s [Hydrological Markup Language](https://mesonet.agron.iastate.edu/request/hml.php) (HML) messages, in machine-readable XML format, alongside a processed table of readings. The XML contains the time the site report was generated. For this study, “release” means the later of that time and the bulletin header, at minute precision. It estimates when the report was produced. The arrival time at a particular system is unknown.

We retained observations of stage in feet at the named gauge, excluding forecasts and missing-value codes. An observation had to precede issue and could be no later than the report carrying it. For the first method, the release also had to precede issue. Among eligible readings we selected the latest observation time and then the latest release carrying that observation. Where a single release gave conflicting heights for the same minute, the result was unresolved. The comparison method took the latest earlier observation in a subsequent export without checking release time.

**Table A1. Reconstruction near Cocoa, Florida, December 21, 2026 (UTC)**

| Observation | Report time | Stage | Relation to 00:48 issue |
| --- | --- | --- | --- |
| 00:15 | 00:39 | 16.67 ft | Nine minutes before |
| 00:45 | 01:39 | 16.67 ft | 51 minutes after |

The [statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202612210048&pil=FLSMLB), [original reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLMLB&sdate=2026-12-21T00%3A00Z&edate=2026-12-21T06%3A00Z&fmt=text&order=asc&limit=9999) and [later table](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=ASTF1%2CCOCF1%2CDLAF1%2CGENF1%2CSNFF1&kind=obs&fmt=csv&tz=UTC&sts=2026-12-20T18%3A00Z&ets=2026-12-22T00%3A00Z) use station COCF1. In local time the statement was issued at 19:48 on December 20. The shift of date is a result of conversion to UTC.

To score a comparison, the observation minute had to agree exactly and the height had to lie within 0.051 feet of the printed value. The tolerance accommodates reporting to one decimal place. This tests the reproduction of a sentence. An accurate transcription of a faulty reading can pass.

### A.2 Selection and independence

We developed the comparison on [December 20](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=FLS&sdate=2026-12-20T00%3A00Z&edate=2026-12-21T00%3A00Z&fmt=text&order=asc&limit=9999) and recorded the prediction locally before retrieving the [December 21](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=FLS&sdate=2026-12-21T00%3A00Z&edate=2026-12-22T00%3A00Z&fmt=text&order=asc&limit=9999) XML for scoring. The texts were already in the collection. There was no public registration. All second-day stations appeared on the first day, so the held-back comparison tests a subsequent day at familiar gauges. Applying the rule to independent storms and new offices would be a stronger test.

The two UTC days yielded 72 flood statements and no separate new flood warnings. They contained 75 point sections. We excluded one with [no current observation](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202612211340&pil=FLSJAX), 17 with competing heights in the latest release and three without an earlier XML stage. The remaining 54 sections covered 14 gauges at five offices. Including conflicting values for a time-only comparison on the second day gave 32 matches in 35 for the release method and two for the later series.

**Table A2. Exact observation minute and compatible height, by selection rule**

| Selection rule | Dec. 20 (28) | Dec. 21 (26) |
| --- | --- | --- |
| Report released strictly before issue | 25 | 23 |
| Latest earlier observation in later series | 1 | 1 |
| Later series with a 15-minute delay | 7 | 7 |
| Later series with a 60-minute delay | 4 | 4 |
| Release method allowing 15 minutes for receipt | 18 | 17 |

Numbers are matching sections. The last three rows impose a hypothetical delay. For an example at a second office, compare the [Jacksonville reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLJAX&sdate=2026-12-21T00%3A00Z&edate=2026-12-21T06%3A00Z&fmt=text&order=asc&limit=9999) and [processed observations](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=ATKG1%2CFWHF1%2CMACF1%2COLPF1%2CWORF1&kind=obs&fmt=csv&tz=UTC&sts=2026-12-20T18%3A00Z&ets=2026-12-22T00%3A00Z).

In 22 of the 26 held-back sections only the release method matched. In one both methods matched and in three neither did. Restricting the comparison to one section per gauge gave 11 matches against one at 12 gauges on December 21, and 14 against zero at 14 gauges on December 20. Repeated statements about one gauge therefore do not account for the difference.

### A.3 Sensitivity to assumed delays

Of the whole-minute delays from zero to 120, the shortest with the best result on day one was 46 minutes. Applying it on day two recovered seven of 26 printed observations. Fitting a separate delay for each gauge on day one also yielded seven. Even a single delay chosen with knowledge of day two reached only 12 matches that day.

The median difference between the selected observation times was 37.5 minutes on both days. In 27 of 28 first-day cases and 25 of 26 second-day cases, the later series selected an observation that first appeared in the retrieved XML after issue. The corresponding median waits were 38 and 42 minutes. This pattern is consistent with reports carrying several earlier readings together.

For 48 of the 51 pairs with an explicit flood stage, both readings lay more than 0.1 feet from that threshold. The absence of a classification change therefore says little about cases very near a threshold.

### A.4 Statements preceding a matching release

The three held-back failures are informative because the statement itself dates the public use of a reading. In the first case, the [Lake Harney statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202612210054&pil=FLSMLB) at 00:54 UTC reported a 00:30 reading whose first matching release also carried the minute 00:54. The order within that minute is unknown. At Astor the [14:50](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202612211450&pil=FLSMLB) and [14:53](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202612211453&pil=FLSMLB) statements reported 4.1 feet for 14:30, before the [first matching release at 14:54](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLMLB&sdate=2026-12-21T12%3A00Z&edate=2026-12-21T18%3A00Z&fmt=text&order=asc&limit=9999). Another route may have supplied the observation. A rule that treats absence from one archive as proof of unavailability would fail here.

### A.5 Results at Hunt, Kerrville and Comfort

In the July reconstruction, each cutoff excludes the bulletin bearing that same minute. The left entry in each cell below is the stage cited in the most recent local statement on that basis. The right entry is the result of selecting by observation time in the later series. The two can differ through reporting frequency alone.

**Table A3. Earlier local statement and later series, July 4, 2025 (CDT, feet)**

| Cutoff | [Hunt](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=HNTT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-04T05%3A00Z&ets=2025-07-06T05%3A00Z) | [Kerrville](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=KRRT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-04T05%3A00Z&ets=2025-07-06T05%3A00Z) | [Comfort](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=COMT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-04T05%3A00Z&ets=2025-07-06T05%3A00Z) |
| --- | --- | --- | --- |
| 04:46 | 29.5 / 29.45 | 1.7 / 1.78 | No issue / 3.12 |
| 05:18 | 29.5 / 37.52 | 1.7 / 1.82 | No issue / 3.10 |
| 05:34 | 29.5 / 37.52 | Missing / 5.16 | 3.1 / 3.14 |
| 06:05 | 29.5 / 37.52 | Missing / 14.61 | 3.1 / 3.15 |
| 06:08 | 29.5 / 37.52 | Missing / 14.61 | 3.1 / 3.15 |
| 11:39 | 29.5 / 37.52 | Missing / 9.89 | Table only / 34.09 |

The last local issues before 05:34 were at [05:01](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041001&pil=FLSEWX), [05:18](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041018&pil=FLSEWX) and [05:23](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041023&pil=FLWEWX). “No issue” indicates no earlier local edition found. “Missing” reproduces the status in the prose.

None of 11 numeric local comparisons straddled flood stage. Two of 18 comparisons with regional guidance did, both from one [05:59 report](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041059&pil=RVFEWX) citing 1.7 feet at 03:45 at Kerrville, compared with 14.61 at 06:00. Quarter-hour sampling yielded four of 67 local and 25 of 125 regional differences. Those counts repeatedly sample aging reports.

The [July XML requests](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLEWX&sdate=2025-07-04T05%3A00Z&edate=2025-07-04T11%3A00Z&fmt=text&order=asc&limit=9999) failed for all eight six-hour windows. The archive’s [retention code](https://github.com/akrherz/iem/blob/5b148d319bc44b5936005933d74c3cc9cf2d9647/scripts/dbutil/clean_afos.py#L10-L35) lists the product for removal. In a separate test on December 20 at all three gauges, we sampled every quarter hour from 01:00 to noon Central Standard Time. In all 135 comparisons, the [later](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=COMT2%2CHNTT2%2CKRRT2&kind=obs&fmt=csv&tz=UTC&sts=2026-12-19T18%3A00Z&ets=2026-12-21T00%3A00Z) [series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=COMT2%2CHNTT2%2CKRRT2&kind=obs&fmt=csv&tz=UTC&sts=2026-12-19T18%3A00Z&ets=2026-12-21T00%3A00Z) selected a reading first seen in a subsequent report. Heights agreed in 89. Those [December reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLEWX&sdate=2026-12-20T06%3A00Z&edate=2026-12-20T12%3A00Z&fmt=text&order=asc&limit=9999) cannot supply the missing July publication times.

## Annex B. Event times at Kerrville

### B.1 Changes within the river warning

The river event KEWX FL.W.0013 can be followed through cancellation. The hydrologic portion of the Valid Time Event Code ([H-VTEC](https://www.weather.gov/media/directives/010_pdfs/pd01017003curr.pdf#page=30)) carries times for events such as onset and crest. These can refer to projected conditions. The 05:18 edition changed both fields to times already in the past. The last two columns of Table B1 then remained unchanged in six successive editions, although the printed high changed or disappeared.

**Table B1. Guadalupe River at Kerrville, KRRT2, July 4 and 5, 2025 (CDT)**

| Issue | Sample | Prose | Table | High | Onset | Crest |
| --- | --- | --- | --- | --- | --- | --- |
| [03:33](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040833&pil=FLWEWX) | 02:45 | 1.3 | 1.3 | — | 06:28 | 08:00 |
| [04:02](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040902&pil=FLSEWX) | 03:45 | 1.7 | 1.7 | — | 05:44 | 08:00 |
| [04:46](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040946&pil=FLWEWX) | 03:45 | 1.7 | 1.7 | — | 05:22 | 08:00 |
| [05:18](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041018&pil=FLSEWX) | 04:45 | Missing | 23.4 | 187.2 | 03:46 | 04:30 |
| [06:05](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041105&pil=FLSEWX) | 04:45 | Missing | 23.4 | 23.4 | 03:46 | 04:30 |
| [11:39](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041639&pil=FLSEWX) | 10:45 | 13.1 | 13.1 | 36.58 | 03:46 | 04:30 |
| [14:15](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041915&pil=FLSEWX) | 13:45 | 11.8 | 11.8 | 23.4 | 03:46 | 04:30 |
| [20:07](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507050107&pil=FLSEWX) | 19:45 | 5.7 | 5.7 | — | 03:46 | 04:30 |
| [01:43 (5th)](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507050643&pil=FLSEWX) | 00:45 | 3.6 | 3.6 | — | 03:46 | 04:30 |

The final issue on July 5 cancels the warning. The sample minute is from the prose. The table gives an hour only. Prose, table and high are in feet. A dash indicates no reported high in the field examined.

In the [NOAA daily file](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz), line 1,999,439 falls under a 04:48 header. Its four values from 04:00 through 04:45 are −1123.21, −1123.48, 187.24 and 23.40 feet. Each carries [the flag F](https://hads.ncep.noaa.gov/dcp_parity_errors/parity_errors.shtml). This warns of suspect transmission and can affect valid values in the same message. The later [series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=KRRT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-03T09%3A45Z&ets=2025-07-04T17%3A01Z) gives 1.74, 1.74, 1.75 and 1.78. The [USGS series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08166200&parameter_code=00065&datetime=2025-07-03T09%3A45%3A00Z%2F2025-07-04T17%3A00%3A00Z&limit=500) has a gap between 03:30 and 06:30, precluding a direct check at those minutes.

The [NWS report](https://www.weather.gov/media/ewx/Hydro/MonthlyReports/E-5%20EWX%202025-07.pdf#page=5) later listed 37.48 feet at 06:45. The [NOAA crest list](https://api.water.noaa.gov/nwps/v1/gauges/KRRT2) gave 37.51 at 06:45. The [USGS annual peak](https://api.waterdata.usgs.gov/ogcapi/v1/collections/peaks/items?f=json&monitoring_location_id=USGS-08166200&limit=200) gave 34.29 at 06:30. These are separate records and should retain their own times and sources.

For replication, the Hunt group is on line 1,979,265, with a 04:40 header. Comfort’s earlier group is on line 2,012,773 (04:52), and the later one on line 2,216,693 (05:52). Expanding each group at the stated spacing while retaining its preceding SRUS90 KWOH header keeps the measurement and message times distinct.

### B.2 Conditional reconstruction of the onset

The last unmarked reading before the suspect group was 1.73 feet at 03:45. Suppose a calculation discarded both negative values but retained 187.24 at 04:30. A straight line between these points reaches the 9-foot flood stage after 45 × (9 − 1.73) / (187.24 − 1.73) minutes, or about 1 minute 46 seconds. Dropping seconds gives the coded onset of 03:46. The upper endpoint supplies the coded crest minute as well.

Retaining the last negative reading moves the crossing to 04:27. Retaining only 23.40 from the suspect group gives 04:05. The [05:00 regional forecast](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041000&pil=RVFEWX) implies 05:19, while interpolation between the later series’ 5.16 at 05:30 and 9.17 at 05:45 gives 05:44. The regional forecast of 27.7 feet at 08:00 rose to 31.8 in [guidance at 05:59](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041059&pil=RVFEWX). These forecasts coexisted with an event code placing the crest in the past.

At six other gauges on July 4, interpolation between hourly forecasts followed by omission of seconds reproduced 31 of 33 future crossings. Rounding to the nearest hour came within a minute four times. Both misses occurred at SRGT2. The calculation also matched ten of ten eligible future crossings at Kerrville. This supports the plausibility of [interpolation](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1862-L1887) for forecasts. Its application to the earlier suspect observations remains hypothetical.

### B.3 Persistence across editions

**Table B2. Consecutive pairs of U.S. river sections, January 2025 to June 2026**

| Field in the earlier edition | Pairs | Retained | Changed | Absent |
| --- | --- | --- | --- | --- |
| Onset already past | 25,756 | 25,751 | 1 | 4 |
| Onset still ahead | 9,749 | 1,532 | 7,057 | 1,160 |
| Crest already past | 15,958 | 14,351 | 1,582 | 25 |
| Crest still ahead | 21,321 | 8,350 | 11,808 | 1,163 |

Pairs share office, gauge, year and event, and are issued more than zero and at most 24 hours apart. Times equal to first issue are excluded. Pairs can share editions.

All 13 past crest times persisted in pairs where a high fell for the same interval. At Coquille, Oregon, the [one past onset](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202501032204&pil=FLSMFR) that changed followed a fall and a [new rise](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202501041031&pil=FLSMFR). A public version of Hazard Services has different [update rules](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.uf.common.recommenders.hydro/utility/common_static/base/HazardServices/python/events/recommenders/RiverFloodRecommender.py#L1556-L1616) for past and future times and a separate [peak](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1180-L1228) [comparison](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1180-L1228). A past onset can persist until a new event begins. Replacing a past crest may require a higher value and a usable time, subject to [event bounds](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.uf.common.recommenders.hydro/utility/common_static/base/HazardServices/python/events/recommenders/RiverFloodRecommender.py#L1124-L1144). The code illustrates how persistence can arise. The version, settings and edits used at Kerrville are unknown.

## Annex C. Reported 24-hour maxima

### C.1 Construction of the national comparison

The [Iowa archive](https://mesonet.agron.iastate.edu/nws/text.php) search covered U.S. flood warnings (FLW) and statements (FLS) from 2022 through December 21, 2026. Of 210,729 products, we extracted 149,731 sections about individual forecast points. The primary wording yielded 54,945 numeric 24-hour highs with identifiable endpoints. We linked earlier observations by office, gauge, event and UTC year, excluded contradictory heights for one minute and selected the highest qualifying earlier observation.

We first considered the day ending at the observation specified in the maximum sentence. We then required the earlier reading to fall within the preceding 24 hours counted from issue as well, up to the same endpoint. Finally we required a 30-minute margin within the issue-based day. At each step a discrepancy required an excess greater than 0.11 feet, allowing for rounding.

**Table C1. Sections with an earlier observation available for comparison**

| Time restriction | Comparable | Excess |
| --- | --- | --- |
| Within the stated day | 50,508 | 1,231 |
| Also within 24 hours before issue | 49,714 | 926 |
| With the 30-minute margin | 49,426 | 792 |

**Table C2. Verification of the 792 remaining sections**

| Reason for exclusion | Removed | Remaining |
| --- | --- | --- |
| Current reading differed, lagged or was missing | 15 | 777 |
| Uncertain [USGS station correspondence](https://hads.ncep.noaa.gov/USGS/ALL_USGS-HADS_SITES.txt) | 116 | 661 |
| Approved observations incomplete | 134 | 527 |
| Either height differed by more than 0.11 ft | 62 | 465 |
| Earlier approved excess within tolerance | 2 | 463 |

We used USGS parameter 00065 at the exact minutes and allowed a revision qualifier on an approved reading. Including provisional data would add 79 sections. See the [Williamson query](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-03213700&parameter_code=00065&datetime=2025-02-16T12%3A00%3A00Z%2F2025-02-17T12%3A00%3A00Z&limit=2000) for the measurement field.

The retained difference is the earlier approved stage less the printed maximum. Of the 463 differences, 168 exceeded half a foot and 71 reached a foot. Reports from two organizations can share one sensor. Agreement at the two minutes corroborates the published readings but does not reveal which observations the office used between them.

### C.2 Predictions based on shorter intervals

A high attained close to issue may be reproduced by almost any plausible interval. The informative cases are rivers that have fallen enough for the predicted maxima to differ. At [Parkersburg, West Virginia](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202404051529&pil=FLSRLX), a stage of 40.1 feet was reported 22 hours before the endpoint of a [maximum of 38.5](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202404061310&pil=FLSRLX). The [USGS reading](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-03151000&parameter_code=00065&datetime=2024-04-05T15%3A00%3A00Z%2F2024-04-06T13%3A00%3A00Z&limit=2000) was 40.10. The first sample in the four hours preceding issue was 38.54. It reproduces the maximum to the printed tenth. At [Kountze, Texas](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202405201438&pil=FLSLCH), a 12-hour interval gives 20.12 for a published 20.1, while a full day gives 22.10.

Earlier cases suggested four hours for Charleston, seven for New Orleans and twelve for Lake Charles and Green Bay. We counted back from issue, excluded the starting instant and stopped at the stated observation. The initial test selected rivers showing a fall of at least one foot. The earlier reading had to precede the endpoint by at least 12.5 hours and fall within 23.5 hours of issue. After requiring a matching final tenth and no gap over 30 minutes, the shorter rule fit 40 of 49 selected sections and three of 59 controls. All 49 came from 2024. Among 38 usable pairs it fit 31 selected sections and two controls.

A stricter initial extension retained only five usable selected histories for 2022 and 2023, of which three fit. None qualified in December 2026. We broadened the design by choosing on the observations before scoring the printed maximum. We required both full-day answers to agree to a tenth and exceed the shorter prediction by at least 0.2 feet. The first qualifying case at each gauge needed a comparison from another office matched within year on date, issue count and lag.

**Table C3. Selected and comparison gauges assigned the same short interval**

| Study years | Pairs | Short, study | Short, control | Day, study | Day, control |
| --- | --- | --- | --- | --- | --- |
| 2022 and 2023 | 25 | 19 | 1 | 4 | 22 |
| 2021 | 46 | 36 | 0 | 5 | 44 |
| 2020 | 16 | 12 | 1 | 4 | 13 |

Counts are matches at the published tenth. A high can match neither prediction. The earlier-year test recognized more time formats and added 12 hours for Austin/San Antonio and Corpus Christi and eight for Twin Cities. Gauges can recur across years.

The 2021 comparison using USGS data retained 24 informative gauges in each group, with eligibility assessed separately. The shorter rule fit 15 against zero, and the full day two against 22. Moving the start 15 minutes earlier increased 15 to 16. These data distinguish short from long histories more reliably than they identify an exact start.

### C.3 Multiple issues for the same observation

At Hope Valley, Rhode Island, three statements named the same endpoint, March 8, 2024, at 18:15 Eastern Standard Time. Their maxima differed. Counting back one day from each issue while stopping at the common endpoint reproduces all three. The day ending at the named observation reached 6.48 feet and would have produced 6.5 throughout.

**Table C4. Wood River at Hope Valley, March 2024 (Eastern Standard Time)**

| Issued | Start 24 h earlier | Span to end | Maximum | Printed |
| --- | --- | --- | --- | --- |
| [Mar. 8, 23:17](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403090417&pil=FLSBOX) | Mar. 7, 23:17 | 18 h 58 min | 6.43 ft | 6.4 ft |
| [Mar. 9, 06:26](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403091126&pil=FLSBOX) | Mar. 8, 06:26 | 11 h 49 min | 5.98 ft | 6.0 ft |
| [Mar. 9, 12:57](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403091757&pil=FLSBOX) | Mar. 8, 12:57 | 5 h 18 min | 5.57 ft | 5.6 ft |

The example was selected after inspecting the [weather series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=HOPR1&kind=obs&fmt=csv&tz=UTC&sts=2024-03-07T22%3A15Z&ets=2024-03-09T17%3A58Z). All four predictions were recorded before checking the [USGS history](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01118000&parameter_code=00065&datetime=2024-03-07T22%3A15%3A00Z%2F2024-03-09T17%3A57%3A00Z&limit=2000). The two archives agreed at all 97 quarter hours through the endpoint.

The weather series contained no later readings before the last issue. The USGS series contained 74. The latter series therefore cannot be assumed to reproduce the history available to the office. In a wider search of 2,095 consecutive pairs with the same endpoint from 2020 through December 21, 2026, 39 highs fell and ten rose by more than 0.11 feet. Only seven falling pairs had complete weather data and a matching endpoint. The moving start reproduced both values in five. A rise cannot follow solely from shortening an unchanged series. At Childress, Texas, a [10.6-foot high](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202107030117&pil=FLSLUB) rose to [11.2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202107030137&pil=FLSLUB) in 20 minutes. The coded crest time also changed, and [USGS](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-07299540&parameter_code=00065&datetime=2021-07-01T23%3A45%3A00Z%2F2021-07-03T01%3A37%3A00Z&limit=2000) [readings](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-07299540&parameter_code=00065&datetime=2021-07-01T23%3A45%3A00Z%2F2021-07-03T01%3A37%3A00Z&limit=2000) at the two crest times were 10.59 and 11.23.

At Spreckels, California, the high fell from [25.9](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202303181558&pil=FLSMTR) to [25.3](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202303182259&pil=FLSMTR) even though moving the start predicted 25.9 for both editions. A [25.28-foot observation](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-11152500&parameter_code=00065&datetime=2023-03-17T14%3A00%3A00Z%2F2023-03-18T22%3A59%3A00Z&limit=2000) at the unchanged crest time fits the second high. The direction of change alone cannot identify why the number was revised.

### C.4 Statements issued by a backup office

In a [September 1, 2021 statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202109010103&pil=FLSLIX) for a New Orleans station issued by Lake Charles, seven hours yielded the printed 20.9 feet. Twelve yielded 22.04 and the full day 22.72. Across 82 sections in which the predictions differed, 67 matched the duration associated with the office normally responsible for the gauge and two matched the named issuer. On the first eligible section per gauge the counts were 30 and two of 35. This exploratory comparison is confined to exchanges in 2021. It suggests where to investigate local settings without identifying the setting in use.

### C.5 Identification of the calculation interval

Several different starts can produce the same maximum. An informative test is to intersect the possible starts for several gauges printed in one bulletin. A [Texas statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202607171453-KEWX-WGUS84-FLSEWX) issued at 09:53 CDT on July 17, 2026, gave highs below earlier observations at all three locations in Table C5. For each location we considered every possible starting minute in the preceding day.

**Table C5. Alternative maxima for the July 17 Texas statement, in feet**

| Gauge | Earlier stage | High | Stated day | 12 h to issue |
| --- | --- | --- | --- | --- |
| [Hunt](https://mesonet.agron.iastate.edu/api/1/nwstext/202607170111-KEWX-WGUS84-FLSEWX) | 13.8 | 12.3 | 19.38 | 12.16 |
| [Laguna](https://mesonet.agron.iastate.edu/api/1/nwstext/202607161955-KEWX-WGUS44-FLWEWX) | 21.5 | 18.4 | 21.88 | 18.38 |
| [Below Uvalde](https://mesonet.agron.iastate.edu/api/1/nwstext/202607170154-KEWX-WGUS84-FLSEWX) | 27.6 | 26.5 | 28.01 | 26.49 |

Earlier published stages are for July 16. The corresponding USGS readings were [13.77](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08165500&parameter_code=00065&datetime=2026-07-16T14%3A35%3A00Z%2F2026-07-17T14%3A35%3A00Z&limit=2000) (approved), [21.43](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08190000&parameter_code=00065&datetime=2026-07-15T10%3A45%3A00Z%2F2026-07-17T19%3A15%3A00Z&limit=2000) and [27.61](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08192000&parameter_code=00065&datetime=2026-07-16T14%3A30%3A00Z%2F2026-07-18T05%3A30%3A00Z&limit=2000) (provisional). The last two columns use the weather series up to the named observation.

A common calculation must exclude 26.76 at 21:45 below Uvalde and include 12.25 at 21:50 at Hunt. Excluding the starting instant and rounding halfway values upward leaves starts from 21:45 through 21:49. Rounding halves to even removes the overlap. The previously assigned twelve hours begin at 21:53 and miss Hunt. Of 202 Texas sections examined, 136 passed coverage and stage checks. Twelve hours matched 132, the stated day 90 and the last stage alone 57. In 26 July cases with distinct predictions, the short rule matched 24 and neither full-day calculation matched any.

The 21:45 to 21:49 overlap is conditional on the [rounding convention](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.common.hazards.utilities.hazardservices/utility/common_static/base/HazardServices/python/utilities/TextProductCommon.py#L2775-L2794). Every one of the three earlier readings still exceeds the reported high without that convention. The test of consistency is therefore more robust than the inferred starting time.

A [Lake Charles statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202405100129&pil=FLSLCH) on May 10, 2024, required at least 22 hours 29 minutes at [Beaumont](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08041780&parameter_code=00065&datetime=2024-05-09T00%3A15%3A00Z%2F2024-05-10T00%3A15%3A00Z&limit=2000), but including a reading 15 hours 14 minutes old at [Sour Lake](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08041700&parameter_code=00065&datetime=2024-05-09T00%3A45%3A00Z%2F2024-05-10T00%3A45%3A00Z&limit=2000) already gave too high a maximum. Eight of nine informative mixed bulletins had no common start. They came from one office.

### C.6 A possible mechanism

The [retrieval routine](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1367-L1372) in a public version of Hazard Services uses [station settings](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L971-L987), [defaults](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/FloodDAO.java#L673-L688) and [source and quality criteria](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/FloodDAO.java#L1080-L1113) to select observations. A later [calculation](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverForecastManager.java#L1543-L1588) can remove old samples but cannot restore a missing peak. The [wording](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.common.hazards.utilities.hazardservices/utility/common_static/base/HazardServices/python/utilities/SectionLevelMethods.py#L1165-L1202) uses the last observation time. A request for too little history could therefore leave a 24-hour label intact. Among 163 eligible national cases with a duration assigned, counting from issue matched 135. Moving the start 15 minutes earlier gave 126, counting from observation gave 93 and using the final observation alone gave four. Identifying the operating configuration requires the actual site settings and input history.

### C.7 Source selection below Macopin Dam

On December 18, 2023, a [warning](https://mesonet.agron.iastate.edu/api/1/nwstext/202312182142-KPHI-WGUS41-FLWPHI) for the Pequannock River in New Jersey reported 7.4 feet and moderate flooding. A [regional summary](https://www.weather.gov/media/marfc/Flood_Event_List/Flood_Events_2023/12_18_2023FloodSummary.pdf#page=2) and [crest list](https://api.water.noaa.gov/nwps/v1/gauges/MCPN4) gave 6.30. The moderate threshold was 6.5 feet. Neither of the two five-minute series examined carried a transmission warning. The processed weather series followed the first of them at all 864 observations across three days.

**Table C6. Two reporting channels below Macopin Dam**

| Comparison | HGIRG | HGIR2 |
| --- | --- | --- |
| December 18 at 16:30 UTC | 6.30 ft | 7.09 ft |
| December 18 at 21:25 UTC | 6.29 ft | 7.38 ft |
| Samples at or above 6.5 feet | 0 | 291 |

Channel codes identify separate reported series in the [source file](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2023/HADS-Data-6328_2023-353.dat.gz). They do not establish that the instruments, reference levels or processing were independent.

On December 19 a [daily high](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202312192210&pil=FLSPHI) of 6.3 feet followed an [earlier statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202312190518&pil=FLSPHI) of 7.2 at 04:55. USGS gives 7.18 at that minute, 5.94 at the 21:40 endpoint and a [maximum](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01382500&parameter_code=00065&datetime=2023-12-18T21%3A40%3A00Z%2F2023-12-20T04%3A25%3A00Z&limit=2000) of 7.35. A complete day from the alternative channel reproduces 6.3. Of 409 national discrepancies that allowed a comparison of channels, two, both here, fit an alternative full day. Other unobserved inputs or revisions remain possible in the remaining 407.

### C.8 Stale endpoints and local impact levels

In a separate extraction, a missing-data code of −9,999.0 appeared as a numerical high 25 times in 34,241 readable highs. All 25 endpoints were over a day old. The first 18 cases suggested the age test. The pattern held in six cases from 2024 and one from July to November 2026. Eleven other old endpoints lacked this code. Examples from [Michigan](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202604091457&pil=FLSGRR) and [Kentucky](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202607011551&pil=FLSLMK) illustrate why a reviewer needs both a [missing-value check](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/com.raytheon.uf.common.hazards.hydro/src/com/raytheon/uf/common/hazards/hydro/RiverHydroConstants.java#L51-L55) and a check of ordinary-looking heights.

On the [Llano River](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507140952&pil=FLSEWX), a coded crest time of 16:20 UTC on July 13, 2025, coincided with a [reading](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08151500&parameter_code=00065&datetime=2025-07-13T09%3A00%3A00Z%2F2025-07-14T21%3A00%3A00Z&limit=2000) [of 16.98 feet](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08151500&parameter_code=00065&datetime=2025-07-13T09%3A00%3A00Z%2F2025-07-14T21%3A00%3A00Z&limit=2000). The code supplies only a time. Among 456 densely observed discrepancies, 127 had a crest time inside the day with a reading at that minute. In 117 the reading exceeded the high by over 0.11 feet. Where a crest time and both neighboring hours could be compared in 117 cases, the crest time located 66 sampled maxima. Checking an hour earlier located 15 and an hour later two. The code is a useful pointer to the source readings even when it cannot independently verify them.

The separate [Derby example](https://mesonet.agron.iastate.edu/api/1/nwstext/202607211357-KEWX-WGUS84-FLSEWX) placed a 9.8-foot high and an [earlier 10.8](https://mesonet.agron.iastate.edu/api/1/nwstext/202607201937-KEWX-WGUS84-FLSEWX) on either side of a 10-foot impact level.

### C.9 Consistency across overlapping intervals

When gauge data are missing, three successive daily maxima can still contradict one another. Order the three intervals by endpoint. If the first and last endpoints are no more than 24 hours apart, their two intervals together cover the middle one. Any observation in the middle interval must occur in at least one of the other two. With the same source, scale, boundary convention and eligibility rules, the middle high cannot exceed both outer highs.

**Table C7. Examples of incompatible 24-hour highs, in feet**

| Gauge | First | Middle | Last | Excess |
| --- | --- | --- | --- | --- |
| Riverbank, NY | [7.6](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304180138&pil=FLSALY) | [23.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304181539&pil=FLSALY) | [7.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304190136&pil=FLSALY) | 15.8 |
| Conklin, NY | [15.8](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012251731&pil=FLWBGM) | [23.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012260002&pil=FLSBGM) | [15.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012261401&pil=FLSBGM) | 7.6 |
| Cortland, NY | [10.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012251909&pil=FLSBGM) | [23.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012260002&pil=FLSBGM) | [11.5](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012261401&pil=FLSBGM) | 11.9 |
| Kerrville, TX | [23.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041105&pil=FLSEWX) | [36.58](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041639&pil=FLSEWX) | [23.4](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041915&pil=FLSEWX) | 13.18 |

The excess is the middle high minus the larger outer high. At Riverbank the outer days meet at 01:01 UTC on April 18, 2023. A gap between them would invalidate the comparison.

The direction of correction cannot be inferred from this inequality. At Riverbank [approved](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01317000&parameter_code=00065&datetime=2023-04-17T15%3A15%3A00Z%2F2023-04-18T15%3A15%3A00Z&limit=2000) [observations](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01317000&parameter_code=00065&datetime=2023-04-17T15%3A15%3A00Z%2F2023-04-18T15%3A15%3A00Z&limit=2000) reached only 7.46 feet. At Kerrville the middle high came from a [field estimate](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf) and was closer to the [later NOAA crest](https://api.water.noaa.gov/nwps/v1/gauges/KRRT2) than either outer value. An automatic rule discarding the middle number would lose the best of the three estimates in the Texas example.

For 2020 through December 21, 2026, we matched gauge, office, event and UTC year. Issue and endpoint times had to increase, with each endpoint within four hours before issue. For each middle section we chose the lowest qualifying outer bound, breaking ties by span and then identifier. Of 33,620 middle sections in 4,879 gauge events, 731 exceeded the bound, 389 by more than 0.11 feet and 101 by at least a foot. The last group represented 54 events.

Using adjacent editions alone yielded 28 cases in 33,099 comparisons. Requiring an outer span of at most 22 hours gave 61 in 16,831. For 23 of the 101 largest discrepancies, the earlier-observation check detected no problem in any of the three sections. The result also depends on how many opportunities a reviewer has to compare editions. Omitting the four offices first associated with short intervals left 82 cases in 29,305 comparisons. Omitting previously identified gauges instead left 69 in 33,170. The same events contribute to several of these comparisons.

In 104 selected triples and 104 comparison triples, all 624 parsed endpoints agreed with the printed local clock. Verification against physical observations for that matched set remains incomplete.

## Annex D. Source and quality controls

### D.1 Agreement between fields with a common source

A comparison of prose and table entries can detect some inconsistencies. It will pass if a single erroneous reading supplies both fields. During the remnants of Hurricane Ida, a [September 2,](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202109030200&pil=FLSPHI) [2021 statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202109030200&pil=FLSPHI) for the Raritan River at Bound Brook, New Jersey, gave zero in both places. A second reporting channel gave 38.17 feet, equal to the approved observation and 10.17 feet above flood stage. The warning remained in force.

**Table D1. Bound Brook, September 2, 2021 (Eastern Daylight Time, feet)**

| Time | Prose | Table | HGIRG | HGIR2 | USGS |
| --- | --- | --- | --- | --- | --- |
| [11:15](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202109021552&pil=FLSPHI) | Missing | 0.0 | 0.00 | 41.29 | Gap |
| 12:00 | — | — | 0.00 | 41.29 | 42.13 |
| [21:15](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202109030200&pil=FLSPHI) | 0.0 | 0.0 | 0.00 | 38.17 | 38.17 |

The statement table reports an hour. Noon compares only the [two source channels](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2021/HADS-Data-6328_2021-247.dat.gz) and [approved stage](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01403060&parameter_code=00065&datetime=2021-09-01T00%3A00%3A00Z%2F2021-09-05T00%3A00%3A00Z&limit=2000). The 21:15 reading is the fourth slot in the group starting at 00:30 UTC on September 3.

The first channel fell to zero at 07:30. Among 233 quarter hours at zero, 197 had an approved counterpart. The first channel agreed at none and the second agreed within 0.11 feet at 196. Noon was the exception. The processed export retained zero in 216 of 217 matching minutes. A reviewer using only the export would have found apparent support for both fields.

In a 2021 to December 21, 2026 search of 188,610 point sections, 26 used recognized missing-stage language. Five also gave a table number. Only the Bound Brook example and the two Kerrville updates matched the hour. Of 48,290 numeric same-hour pairs, 33 differed by more than 0.11 feet, including 14 by at least a foot.

Different minutes within one hour can explain apparent conflicts. At [Wellington, Kansas](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202506192022&pil=FLSICT), a table value of 19.0 and a prose value of 18.6 are consistent with [18.99 at 20:00 and 18.62 at 20:16](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=WELK1&kind=obs&fmt=csv&tz=UTC&sts=2025-06-19T18%3A16Z&ets=2025-06-19T22%3A16Z) [UTC](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=WELK1&kind=obs&fmt=csv&tz=UTC&sts=2025-06-19T18%3A16Z&ets=2025-06-19T22%3A16Z). A negative stage can also be physically meaningful when the local gauge zero is above the water surface. In a narrower test using an extraction rule fixed before the 2026 collection, 9,546 sections qualified in 2025 and the first half of 2026. Only the Kerrville pair combined a missing stage and a number. Excluding the nine Kerrville editions left no such case in 9,537 sections. The result describes a rare form of inconsistency. It does not detect shared errors such as the two zeroes at Bound Brook.

### D.2 Changes between reporting channels

On July 16, 2026, a processed series for the Pedernales River at Fredericksburg, Texas, appeared to rise 8.58 feet in five minutes. The two reporting channels and the approved observations all show a fall. The processed series follows one channel for 84 readings and the other for 120. Every one of 203 approved comparisons is closer to the second channel. A subsequent search could therefore introduce a new crossing of the 22-foot flood stage even though the river was already above that level.

**Table D2. Fredericksburg, July 16, 2026 (CDT, feet)**

| Series | 14:15 | 14:20 | Change |
| --- | --- | --- | --- |
| [NOAA HGIRG](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2026/HADS-Data-6328_2026-198.dat.gz) | 17.16 | 17.08 | −0.08 |
| NOAA HGIR2 | 25.84 | 25.74 | −0.10 |
| [Processed series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=FRBT2&kind=obs&fmt=csv&tz=UTC&sts=2026-07-15T10%3A00Z&ets=2026-07-17T06%3A00Z) | 17.16 | 25.74 | +8.58 |
| [Approved USGS observations](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08152900&parameter_code=00065&datetime=2026-07-15T10%3A00%3A00Z%2F2026-07-17T05%3A59%3A00Z&limit=2000) | 25.67 | 25.56 | −0.11 |

The source change explains the numerical jump. The original XML was unavailable, so the stage of processing at which the channels were combined remains uncertain.

The [08:40 emergency](https://mesonet.agron.iastate.edu/api/1/nwstext/202607161340-KEWX-WGUS54-FFWEWX) reported 31.48 feet. At [09:33](https://mesonet.agron.iastate.edu/api/1/nwstext/202607161433-KEWX-WGUS84-FLSEWX) the point statement gave a 24-hour high of 25.6 even though the [approved stage](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08152900&parameter_code=00065&datetime=2026-07-15T10%3A00%3A00Z%2F2026-07-17T05%3A59%3A00Z&limit=2000) reached 34.76 at 09:10, five minutes before the stated endpoint. The same statement forecast 35.7. The reviewed peak was 35.60. An accurate forecast and an incomplete recent history can coexist in the same product.

At [14:55](https://mesonet.agron.iastate.edu/api/1/nwstext/202607161955-KEWX-WGUS84-FLSEWX) the prose gave 25.8 and the table 17.2. The two source values at 14:15 reproduce both. At [Bentonia](https://mesonet.agron.iastate.edu/api/1/nwstext/202107221413-KJAN-WGUS44-FLWJAN), [Sheldon](https://mesonet.agron.iastate.edu/api/1/nwstext/202401290146-KHGX-WGUS84-FLSHGX) and [Edinburg](https://mesonet.agron.iastate.edu/api/1/nwstext/202402141529-KJAN-WGUS84-FLSJAN), however, the first channel was closer to USGS. At Sheldon a difference of roughly 34.5 feet lasted 154 quarter hours before abruptly disappearing. A general preference for either channel would be unjustified.

The Fredericksburg crest time provides an additional check. The afternoon statement pointed to 09:25, the minute of the first channel’s 25.83-foot peak. [Cancellation](https://mesonet.agron.iastate.edu/api/1/nwstext/202607170132-KEWX-WGUS84-FLSEWX) moved it to 09:50, the time of the second channel’s peak and the reviewed peak. The [NOAA list](https://api.water.noaa.gov/nwps/v1/gauges/FRBT2) gives 35.59, a hundredth below the reviewed value.

In 2,053 adjacent pairs on 24 other selected gauge-days, four changes in the export reached a foot. None switched between uniquely matching channels. A further test of 19 smaller conflicts and two 2020 candidates yielded no case with both fields needed for scoring. The examples establish a way to recognize a change of source, with insufficient evidence to estimate its frequency.

### D.3 Time assignments in repeated reports

At Fishing Creek below Fort Lawn, South Carolina, a succession of reports repeated the last two values of each group as the first two of the next. The groups started 15 minutes apart, with slots nominally five minutes apart. A rule suggested by an earlier Texas observation assigned the newest value to the preceding quarter hour. At this site it recovered the comparison series throughout a day of rising water.

**Table D3. Fishing Creek, September 27, 2024 (UTC, feet)**

| Group start | First | Second | Third | USGS quarter hour |
| --- | --- | --- | --- | --- |
| 12:10 | 17.67 | 17.78 | 17.89 | 12:15 at 17.89 |
| 12:25 | 17.78 | 17.89 | 17.99 | 12:30 at 17.99 |
| 12:40 | 17.89 | 17.99 | 18.11 | 12:45 at 18.11 |

All 94 successive pairs of [message groups](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-272.dat.gz) shared two numbers in order. The [comparison series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02147403&parameter_code=00065&datetime=2024-09-26T23%3A00%3A00Z%2F2024-09-28T01%3A00%3A00Z&limit=500) rose from 13.76 to 21.17 feet. Two publishers may be using the same physical instrument.

None of 95 values at the printed quarter hours matched USGS. The proposed reassignment matched all 95. A simple 15-minute shift of the printed quarter hours also matched all 95 over a slightly different span. Repetition is useful for locating candidate reports without seeing a reference series, but the timing correction is not uniquely identified.

Across four daily files, 39 of 779 eligible gauge-days repeated at least 90% of changing pairs, with at least 12 such pairs. Sixteen days at eight gauges passed a further check requiring a median 15-minute reference interval, at least 48 comparisons per method, 95% agreement within 0.005 feet and an improvement of ten percentage points.

### D.4 A change in the sampling schedule

On the Guadalupe above Bear Creek, the [July 4, 2025 messages](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz) recorded 12.07 feet at 05:20 and 5.37 five minutes later. The lower number had already appeared twice. All 85 changing pairs repeated at that gauge, compared with two of 22 and none of 67 at two nearby sites. Reassigning times improved agreement with [USGS](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08166140&parameter_code=00065&datetime=2025-07-03T23%3A00%3A00Z%2F2025-07-05T01%3A00%3A00Z&limit=500) from nine to 39 of 95. The adjusted and reviewed series still diverged after 04:45 by 1.50 feet per quarter hour, ending at 23.90 and 34.40 at 06:30. The reason is unknown. On July 3 agreement rose from 59 to 95 of 95. On [July 4,](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08166140&parameter_code=00065&datetime=2024-07-03T23%3A00%3A00Z%2F2024-07-05T01%3A00%3A00Z&limit=500) [2024](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08166140&parameter_code=00065&datetime=2024-07-03T23%3A00%3A00Z%2F2024-07-05T01%3A00%3A00Z&limit=500), the same rule reduced agreement from 95 to 70. All 285 original five-minute observations agreed in that earlier year. The repetition alone cannot justify a correction without the sampling schedule in effect on the date in question.

### D.5 The information carried by a transmission flag

The 23.40-foot value in the Kerrville message can be tested elsewhere while holding the digits constant. NOAA’s [description of parity errors](https://hads.ncep.noaa.gov/dcp_parity_errors/parity_errors.shtml) explains why a mark can cover a whole message even if only some values were affected. For the fifteenth of each month in 2024 and 2025, excluding Kerrville, we sought a unique approved USGS reading for the same gauge and UTC minute. The choice of 23.40 followed the Texas example.

**Table D4. Comparison of 23.40-foot reports with approved USGS readings**

| Year and status | Found | Comparable | Gap at least 1 ft |
| --- | --- | --- | --- |
| 2025, marked F | 47 | 28 | 28 |
| 2025, unmarked | 159 | 100 | 0 |
| 2024, marked F | 50 | 26 | 26 |
| 2024, unmarked | 243 | 120 | 5 |

The 54 marked comparisons represent 51 gauges. Another 43 marked and 182 unmarked observations had no eligible comparison. Sites and river conditions differ between groups.

Within this selected group, a marked value was much more likely to disagree with the approved record. A change of a foot or more from a recent unmarked value also identified all 37 cases where that simpler test was possible. Seventeen lacked the earlier comparison. Of 41 marked cases with both approved and processed data, 13 retained 23.4 in the later HML export. All 13 differed from USGS by at least a foot. The other 28 did not.

A search by height alone was much less selective. We sampled 60 published examples each at 23.4, 23.3 and 23.5 feet. Approved readings were available for 58, 54 and 54, respectively. Three, one and one differed by at least a foot. These samples differ from the marked reports in Table D4. In April 2022 at [Troy, New York](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202204090423&pil=FLSALY), a reading of 23.4 agrees with [23.41 in the approved series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01358000&parameter_code=00065&datetime=2022-04-09T02%3A45%3A00Z%2F2022-04-09T03%3A15%3A00Z&limit=2000). At Kerrville a second marked 23.40 at 07:45 lay close to the 23.29 in the later series. Conversely, the disputed 23.40 at Riverbank had no visible flag.

One possible explanation for recurrence is that two replacement characters in one [encoding](https://s.campbellsci.com/documents/au/manuals/tx321.pdf#page=53) could produce 36 × 64 + 36, or 2,340 hundredths of a foot. For values between 23.04 and 23.67 other than 23.40, nine of nine comparable marked observations differed by a foot in 2025 but only six of twelve in 2024. Original bytes and receiver settings were unavailable. The evidence supports retaining the [complete marked message](https://hads.ncep.noaa.gov/dcp_parity_errors/parity_errors.shtml) so that a reviewer can inspect the surrounding values and revisions.

### D.6 Omitted observations and revisions

At Seguin, Texas, a report generated at 18:11 UTC on December 18, 2026, carried a 17:45 stage of −1.82 feet. A later report spanned that minute but omitted it. Updating only explicitly supplied minutes would retain the value. Clearing the entire interval before inserting the new observations would remove it. The processed series has a gap.

**Table D5. Reconstruction of presence and value in processed observations**

| Reports in December 2026 | Minutes | Update listed | Replace span |
| --- | --- | --- | --- |
| Two offices, December 18 | 6,391 | 6,377 | 6,391 |
| Six offices, December 17 | 9,022 | 9,006 | 9,022 |

Reports covered 15:00 to 21:00 UTC. The comparison used observations in the central three hours. The [parser](https://github.com/akrherz/pyIEM/blob/5198cb98cc0ff5732e3e3c06bd4f25450031b1b5/src/pyiem/nws/products/hml.py), [export code](https://github.com/akrherz/iem/blob/5b148d319bc44b5936005933d74c3cc9cf2d9647/pylib/iemweb/request/hml.py) and [Seguin observations](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=SCAT2%2CSCGT2%2CSCRT2%2CSEEN4%2CSEGT2%2CSELT2%2CSFCT2%2CSFWT2%2CSGCT2%2CSGGT2%2CSGHT2%2CSHOP1%2CSIGN4%2CSIOT2%2CSKVP1%2CSLHT2%2CSMIT2%2CSMMT2%2CSMRT2%2CSMVN4&kind=obs&fmt=csv&tz=UTC&sts=2026-12-18T15%3A59Z&ets=2026-12-18T19%3A01Z) provide context for the two rules.

Only 30 station-minutes distinguished the rules. Replacing the span reproduced all 30. The 16 distinguishing gaps on December 17 came from four stations in one office. Provisional USGS readings were available for 18 of the 30 minutes and agreed with the omitted value within 0.11 feet in 17. None was approved at the time of comparison.

### D.7 Conflicting measurement fields at Hockley

On December 17 the [Hockley reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLHGX&sdate=2026-12-17T00%3A00Z&edate=2026-12-18T00%3A00Z&fmt=text&order=asc&limit=9999) contained all 96 quarter hours but the [download](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=HOCT2&kind=obs&fmt=csv&tz=UTC&sts=2026-12-17T00%3A00Z&ets=2026-12-18T00%3A00Z) retained just three readings. Replaying a longer sequence reproduced the 93 omissions. At 06:45 a revision changed the height field from 0.61 to 154.47. Across a period identified after inspection, December 7 at 14:15 to December 18 at 16:15 UTC, the field labeled for precipitation agreed with [provisional stage](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08068700&parameter_code=00065&datetime=2026-12-17T00%3A00%3A00Z%2F2026-12-17T23%3A59%3A00Z&limit=2000) in 1,046 of 1,065 comparisons. The nominal height field agreed in only 19. Elsewhere in the sample the latter agreed in all 3,760.

Changes in the smaller number matched [rain increments](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08068700&parameter_code=00045&datetime=2026-12-17T00%3A00%3A00Z%2F2026-12-17T23%3A59%3A00Z&limit=2000) in 788 eligible intervals, only 12 of them wet. Shifting the comparison by 15 minutes in either direction left only three exact wet matches. Equipment flags had excluded 276 intervals. Taking the larger field worked at Hockley and failed in all 96 comparisons at [another station](https://waterdata.usgs.gov/monitoring-location/USGS-08163500/). There is a similar ambiguity in the ordering of values. In the two-office study, taking the first competing value agreed with the export at 25 of 269 usable minutes, taking the last at 234. At all 226 minutes when alternatives remained in the final message, the last matched the export. Alphabetical order made identical predictions across all 305 contested minutes examined. Observations that reverse the order are needed to distinguish those rules.

### D.8 Arithmetic means in a telemetry download

At Mapleton Depot, Pennsylvania, on February 15, 2024, a [marked report](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-047.dat.gz) of 23.40 feet and a revision of 5.37 referred to 07:45 UTC. The [wide telemetry download](https://mesonet.agron.iastate.edu/cgi-bin/request/hads.py?stations=MPLP1&sts=2024-02-15T07:30Z&ets=2024-02-15T08:00Z&what=txt) gave 14.385, the arithmetic mean. The [HML export](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=MPLP1&kind=obs&fmt=csv&tz=UTC&sts=2024-02-15T00%3A00Z&ets=2024-02-16T00%3A00Z) and [USGS](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01563500&parameter_code=00065&datetime=2024-02-15T07:45:00Z&limit=2) both gave 5.37. In the published [download code](https://github.com/akrherz/iem/blob/5b148d319bc44b5936005933d74c3cc9cf2d9647/pylib/iemweb/request/hads.py#L196-L212), records are grouped by station, time and measurement code before they are rearranged into columns. The [default aggregation](https://pandas.pydata.org/docs/reference/api/pandas.DataFrame.pivot_table.html) can average competing reports.

We examined 139 NOAA files from 2020 through 2026, including 52 scheduled dates and 87 dates selected previously. Eligibility required one distinct positive F-marked stage in a regular group and one distinct positive unmarked stage in a revised group, at least one foot apart at a single gauge and minute. We found 2,057 eligible minutes at 893 gauges. The four suspect Kerrville observations fall outside this definition.

**Table D6. Numerical agreement at 2,057 minutes with conflicting reports**

| Value in the download | Wide HADS export | HML export |
| --- | --- | --- |
| Marked original | 13 | 6 |
| Unmarked revision | 84 | 1,493 |
| Arithmetic mean | 1,912 | 0 |
| Other value | 35 | 38 |
| No usable value | 13 | 520 |

Each export is a product of the Iowa Environmental Mesonet. The comparison used the same station and UTC minute, compatible height codes HGIRGZZ or HGIRGZ and tolerance of 0.00001 foot. Their available minutes differ.

The mean matched 1,912 of 2,044 usable cells in the wide export. We found none of the 1,912 means reported as a height on a channel examined for the same station and minute. In the other export, 1,493 of 1,537 usable entries matched the revision. The sources differed substantially in coverage. Neither carried the original mark beside the number.

Restricting the first calculation to one eligible minute per gauge gave 830 matches in 886 usable exports. On scheduled dates excluding previously examined sites, 723 of 792 matched. Moving the comparison an hour earlier or later within the UTC day gave no matches in 1,886 and 1,959 comparisons respectively. The additional digit in 14.385 provides a useful way to find a case. It has low sensitivity. In a selected panel, 13 of 14 half-hundredths had conflicting reports, but the test found just 13 of 42 conflicts. At [Norwood](https://mesonet.agron.iastate.edu/cgi-bin/request/hads.py?stations=BVWT2%2CDOBC2%2CMLNI2%2CNRWM3%2CORKN6%2CRWBN1%2CSDTM4%2CTMTM6%2CWCRT2%2CYLOG1&sts=2023-02-08T00%3A00Z&ets=2023-02-09T00%3A00Z&what=txt&delim=comma), 23.40 and 6.50 averaged to an ordinary-looking 14.95. The evidence concerns this [export calculation](https://github.com/akrherz/iem/blob/5b148d319bc44b5936005933d74c3cc9cf2d9647/pylib/iemweb/request/hads.py#L196-L212). Use of the spreadsheet in issuing a warning has not been established.

### D.9 Prediction of the underlying values

An average cannot ordinarily be inverted to identify both inputs. Earlier examples suggested a particular case in which the larger number is 64 times the smaller. The mean would then be 32.5 times the smaller. At BLBN6 on December 12, 2026, dividing a [downloaded value](https://mesonet.agron.iastate.edu/cgi-bin/request/hads.py?stations=PSBN5%2CBTVN6%2CDRSW1%2CSLAM7%2CMVRS2%2CSUGI2%2CMTYC1%2CSRMW1%2CCYHC1%2CNFBG1%2CFCSI3%2CKAYW4%2CRWSG1%2CHDCG1%2CPORM2%2CHSEA4%2CWLDI3%2CLYNP1%2CLRLM7%2CALCG1%2CLFRU1%2CTMOG1%2CREGN8%2CWBNO1%2CDLCG1%2CLKLO1%2CWLPN3%2CWRDW1%2CEMPM5%2CNORI3%2CLNPN4%2CRWBN1%2CTRYI2%2CLUCN7%2CBLBN6%2CTILT2%2CNEIN6%2CBULW4%2CBTYO3%2CACSN7&sts=2026-12-12T00%3A00Z&ets=2026-12-13T00%3A00Z&what=txt&delim=comma) of 358.150 by 32.5 predicts 11.02 and 705.28 feet. The [NOAA file](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2026/HADS-Data-6328_2026-347.dat.gz) contains both. We recorded the numerical predictions before opening the source values. Flags and the presence of revisions had already influenced selection.

The test used 83 twelfth days of the month in 2020 through 2026, excluding April 2024. Of 16,770 station-days requested, 16,627 returned values. The rule required a positive lower estimate at least a foot below the export, agreement with a local median within 0.25 feet and a second consistent fit within 60 minutes. Requiring the reconstructed mean to match within 0.00001 foot gave 24,436 candidates. The median test left 29 candidates. Requiring a second fit within an hour reduced the count to 15 candidates.

The original criterion required the upper value alone to be marked and the lower one to be an unmarked revision. Only nine of the 15 predictions met it. Both numbers were present in all 15, but in some cases both were marked. One run had no plain revision. The rule missed one isolated qualifying case. All five runs came from the part of the sample enriched for suspected problems. Substituting 32 or 33 for 32.5 produced no candidates under the final rule. A simpler check for two jumps of at least a foot located all ten strict cases but generated 4,345 candidates. A separate trailing-digit rule recovered 26 of 181 revised values. Merely repeating the previous reading recovered 82. The proposed independent test on 81 further dates is unscored.

### D.10 Dependence between stage and discharge

At Lafayette, Indiana, on August 26, 2022, the [Wabash series](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=LAFI3&kind=obs&fmt=csv&tz=UTC&sts=2022-08-26T00%3A00Z&ets=2022-08-27T00%3A00Z) paired 23.45 feet with 69,200 cubic feet per second at 09:00 UTC. A [revision](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2022/HADS-Data-6328_2022-239.dat.gz) gave 1.65 feet. The other 93 complete pairs that day ranged from 1.62 to 1.67 feet and 1,320 to 1,370 cubic feet per second. All 23 source messages located contained height but no discharge field.

The planned test excluded extrapolation. Its 11,954 earlier pairs reached only 20.43 feet. A [USGS table](https://pubs.usgs.gov/sir/2018/5017/sir20185017.pdf#page=17) located afterward ([report 2018-5017](https://www.usgs.gov/publications/flood-inundation-maps-wabash-river-lafayette-indiana), Table 3) gives 66,257 and 72,794 cubic feet per second at 23 and 24 feet. Linear interpolation at 23.45 yields 69,198.65, which rounds to the published flow. A common input could explain both values, although the applicable conversion and a direct measurement remain unavailable. The match is exploratory. No associated August warning was found in the point index.

## Annex E. Historical flood records

### E.1 Persistence of a disputed crest across editions

A height can enter a bulletin as a recent maximum, give rise to language about a record and leave behind a coded crest time after the height itself changes. Those three entries can originate in the same observation. Their apparent agreement is therefore weaker evidence than a comparison with a separate measurement.

On April 18, 2023, at Riverbank on the Schroon River in New York, a [statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304181539&pil=FLSALY) gave a current stage of 7.3 feet and a forecast of 7.4. It described the river as approaching a record. Its daily high was 23.4. The [listed record](https://api.water.noaa.gov/nwps/v1/gauges/RVRN6) was 12.18 feet. Three groups in the NOAA file describe the same 15:00 UTC observation.

**Table E1. Riverbank reports for April 18, 2023 (UTC, feet)**

| Header | 14:30 | 14:45 | 15:00 | 15:15 | 15:30 |
| --- | --- | --- | --- | --- | --- |
| 15:08 | 7.34 | 7.34 | 7.34 | — | — |
| 15:30 | −1123.53 | −1164.44 | 23.40 | 7.34 | — |
| 15:38 | — | 7.34 | 7.34 | 7.34 | 7.34 |

[NOAA file 2023-109](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2023/HADS-Data-6328_2023-109.dat.gz), lines 1,530,127, 1,569,535 and 1,580,776. No F appears on the middle group. The last header predates the 15:39 issue by one minute. Delivery and display times are unknown.

All 97 [approved samples](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-01317000&parameter_code=00065&datetime=2023-04-17T15%3A15%3A00Z%2F2023-04-18T15%3A15%3A00Z&limit=2000) in the day were between 7.34 and 7.46. The [later edition](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304190136&pil=FLSALY) lowered the high to 7.4 and removed the record language. The coded crest time survived through [cancellation](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202304200341&pil=FLSALY) 36 hours 41 minutes after that crest minute. At [Conklin and Cortland](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012260002&pil=FLSBGM) in December 2020, two 23.4-foot highs 16 minutes apart also lost their record designations while the times survived the [revision](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202012261401&pil=FLSBGM).

The [hydrologic code NR](https://www.weather.gov/media/directives/010_pdfs/pd01017003curr.pdf#page=37) denotes an expectation of near-record or record flooding. In 312,094 products, 4,158 of 4,159 exact sentences about approaching a record carried NR. A [Michigan](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202108130711&pil=FLSDTX) [example](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202108130711&pil=FLSDTX) carried NO. Public software can derive the [wording](https://github.com/Unidata/awips2-hazards/blob/dd66370525a97060df786b2590e02482fb62b55b/common/gov.noaa.gsd.common.hazards.utilities.hazardservices/utility/common_static/base/HazardServices/python/utilities/SectionLevelMethods.py#L1122-L1127) from the code. The code and the sentence thus supply little independent evidence of the height. In the reverse direction, only 4,173 of 8,393 non-closing sections containing NR had the words in the specified order. Searching text alone would omit roughly half of these coded cases. Neither search establishes how recipients interpreted the record language or whether a later compiler accepted it.

At Beverly, Ohio, successive statements on April 3 and 4, 2024, reduced a reported high from [34.7](https://mesonet.agron.iastate.edu/api/1/nwstext/202404031952-KRLX-WGUS81-FLSRLX) to [34.4](https://mesonet.agron.iastate.edu/api/1/nwstext/202404040047-KRLX-WGUS81-FLSRLX) and then [32.3](https://mesonet.agron.iastate.edu/api/1/nwstext/202404040826-KRLX-WGUS81-FLSRLX). The [annual series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/peaks/items?f=json&monitoring_location_id=USGS-03150500&limit=2000) retained 34.76. Statements on [August 11](https://mesonet.agron.iastate.edu/api/1/nwstext/202608111948-KRLX-WGUS41-FLWRLX) and [12,](https://mesonet.agron.iastate.edu/api/1/nwstext/202608120136-KRLX-WGUS81-FLSRLX) [2026](https://mesonet.agron.iastate.edu/api/1/nwstext/202608120136-KRLX-WGUS81-FLSRLX), quoted 34.8 for the event. In this case the lower high did not survive into the subsequent historical comparison.

### E.2 Changes in the gauge reference level

Before treating two historical heights as contradictory, a reviewer must establish whether they use the same local zero. On October 6, 2022, the [reference level at Rochester, Kentucky](https://www.weather.gov/media/lmk/shareholders/shareholders22.pdf#page=12), changed so that a given water level on the Green River read 20 feet higher. Flood stage moved from 17 to 37 feet. A [February 2023 bulletin](https://mesonet.agron.iastate.edu/api/1/nwstext/202302191358-KLMK-WGUS83-FLSLMK) compared 37.8 feet with a flood of 17.8 feet in December 2004. On a common scale the two were at the same height to the printed precision.

**Table E2. Green River at Rochester, in feet**

| Comparison | Stage | Flood stage | Excess |
| --- | --- | --- | --- |
| December 2004 as recorded | 17.8 | 17.0 | 0.8 |
| December 2004 on new scale | 37.8 | 37.0 | 0.8 |
| February 2023 as reported | 37.8 | 37.0 | 0.8 |

Agreement in stage relative to the [local threshold](https://api.water.noaa.gov/nwps/v1/gauges/RCHK2) leaves differences in flow, duration and damage unresolved. A change in policy can also move a threshold without changing the gauge zero.

Of 112 Rochester comparisons using the new threshold with a flood that preceded the change, the first eight appeared to retain the old scale. Six could be checked against the current catalog. All six agreed after conversion. Of the next 104, all 100 checkable comparisons agreed directly.

One flood, on February 24, 2015, was absent from the retrieved catalog. A [March 2022](https://mesonet.agron.iastate.edu/api/1/nwstext/202203081018-KLMK-WGUS83-FLSLMK) [statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202203081018-KLMK-WGUS83-FLSLMK) associated it with a stage of 17.2 and a threshold of 17. In [February 2023](https://mesonet.agron.iastate.edu/api/1/nwstext/202302201336-KLMK-WGUS83-FLSLMK) the pair was 17.2 and 37. By [May 2025](https://mesonet.agron.iastate.edu/api/1/nwstext/202505180029-KLMK-WGUS43-FLWLMK) it was 37.2 and 37. Only the sequence of editions preserves the intervening comparison.

### E.3 Extent of the effect in other records

The national search of point products from 2020 through December 21, 2026, yielded 46,111 dated historical comparisons. Of 7,646 station-dates quoted more than once, 32 differed by over 0.11 feet. Fourteen changed with a threshold, seven had multiple catalog heights consistent with both values and eleven needed further context. After excluding Rochester and [Holder, Florida](https://api.water.noaa.gov/nwps/v1/gauges/HLDF1), 13 gauges with possible threshold changes supplied 251 quotations. Of these, 227 agreed with the current catalog, 23 lacked a comparison and one differed. None required the predicted old scale. The documented Rochester change explains a local discrepancy. There is little support in this comparison for making a similar adjustment elsewhere.

A historical account can preserve both heights by giving the original figure, the equivalent on the current scale and the effective date of the change. That practice retains what the earlier author actually reported while allowing readers to compare water levels on a common basis.

### E.4 Official use of a disputed height at Virden

New Mexico [Executive Order 2022-129](https://governor.nm.gov/assets/www.governor.state.nm.us/wp-content/uploads/2022/09/Executive-Order-2022-129.pdf#page=1), signed on September 12, 2022, identifies a new record of 30.28 feet on the Gila River near Virden. The reviewed USGS peak for the event was 21.43 feet. The earlier [29-foot record](https://api.waterdata.usgs.gov/ogcapi/v1/collections/peaks/items?f=json&monitoring_location_id=USGS-09432000&limit=2000) from 1978 remained higher. The dispute concerns a record claim. The reviewed flood still exceeded the 15-foot flood stage and the order describes damage and interruption of water service.

**Table E3. Stage at Virden, August 22, 2022 (UTC, feet)**

| Time | HGIRG | HGIR2 | USGS | First field |
| --- | --- | --- | --- | --- |
| 02:30 | 24.56 | 21.44 | 21.43 | HGIRG |
| 04:15 | 28.87 | 21.18 | 21.17 | HGIRG |
| 04:45 | 30.28 | 21.10 | 21.09 | HGIRG |
| 10:30 | 28.28 | 19.50 | 19.49 | HGIRG |
| 10:45 | 19.28 | 28.20 | 19.27 | HGIR2 |

The disputed [04:45 observation](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2022/HADS-Data-6328_2022-235.dat.gz) occurred at 22:45 Mountain Daylight Time on August 21. Both values were unmarked. The [approved series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-09432000&parameter_code=00065&datetime=2022-08-18T00%3A00%3A00Z%2F2022-08-28T23%3A59%3A00Z&limit=2000) includes 1,055 of 1,056 expected readings from August 18 to 28, with complete coverage on August 22.

The two labels changed order between 10:30 and 10:45. Following the second line of each pair keeps the value 0.01 foot above USGS throughout the day. Following HGIRG yields an apparent nine-foot fall. Subtracting an 8.27-foot difference between station references put only one of 96 readings within 0.11 feet of USGS. The physical identity of the channels remains uncertain.

A search outside Virden found 49 possible exchanges in 4,242,391 comparisons. Requiring stability on both sides left [Carter, Oklahoma](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2021/HADS-Data-6328_2021-138.dat.gz), and [Plainview, South Dakota](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-011.dat.gz). The order changed in each, but neither had a numeric current stage in a point bulletin within one day. These selected files provide no national rate.

The [Monday statement](https://mesonet.agron.iastate.edu/api/1/nwstext/202208221139-KEPZ-WGUS84-FLSEPZ) gave 30.3 feet in the text, table and high. The extra digit in the order requires a more precise source. [KOAT](https://www.koat.com/article/gila-river-new-mexico-flooding-2022/40969952) and [Axios](https://www.axios.com/2022/08/23/heavy-rains-flooding-drought-hit-south-southwest) reproduced an NWS post with the full height. The post itself was unavailable for verification. Other reporting and a [congressional letter](https://gilavalleycentral.net/wp-content/uploads/2022/08/FEMA-Letter-Duncan-8.23-FINAL.pdf#page=1) describe a gauge near Duncan without identifying a station. They cannot reliably be assigned to Virden. The [state release](https://www.governor.state.nm.us/2022/09/13/governor-signs-emergency-declaration-for-hidalgo-county-due-to-flooding/) and [second copy of the order](https://klvg4oyd4j.execute-api.us-west-2.amazonaws.com/prod/PublicFiles/ee3072ab0d43456cb15a51f7d82c77a2/aa256f02-a41f-4017-a67c-9f1a2dae6c46/EO-2022-129.pdf#page=1) concern one declaration.

Official adoption of the disputed figure is documented. The route by which it entered the declaration is unresolved. The absence of a flag on both source readings makes Virden unsuitable as evidence that someone removed a warning flag.

### E.5 Subsequent quotation of disputed measurements

How often has a transmission error become an accepted historical fact because its warning flag disappeared along the way? A convincing case requires evidence that the observation was wrong, that a mark attached to it disappeared in an identifiable version, and that a later compiler relied on that version. The following tests address parts of this sequence.

Among the 2,057 disputed minutes in Annex D, only one coincided with a printed current reading. None had a historical quotation of the same date at least 30 days later. We added 83 nominal days to the 139 files and included marked regular heights whether revised or not. A section can then contribute more than one comparison.

**Table E4. Marked heights compared with printed values at the published tenth**

| Comparison | Pairs | Matches | Sections hit |
| --- | --- | --- | --- |
| Current reading at the same minute | 21 | 20 | 20 |
| Maximum, reading within the day | 692 | 86 | 25 |
| Maximum, reading at coded crest | 7 | 4 | 4 |
| Historical comparison, same date | 24 | 0 | 0 |
| Historical comparison, adjacent date | 142 | 0 | 0 |

The crest row is part of the preceding row. Two matches use one 17.93-foot observation in [Louisiana](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202404151433&pil=FLSLCH) with an unmarked counterpart. The others concern [Tennessee](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202409272110&pil=FLSMRX) and [Kerrville](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041018&pil=FLSEWX). Both historical tests require a lag of at least 30 days.

Only four distinct gauge-dates supplied the 24 exact-date historical pairs. The lack of matches cannot estimate the frequency of flag loss. In a separate search starting with low maxima, only six of 377 eligible peak dates appeared in later text. None repeated the low. Of 49 exact-minute matches on crest lists, all were within 0.11 feet of the sampled peak.

A more efficient inquiry would start with claims actually made. Restricting the 46,111 dated comparisons to events from 2020 onward quoted at least 31 days after the start of the date in UTC leaves 4,365 quotations at 642 stations covering 1,310 distinct gauge-dates. Of 657 gauge-dates cited more than once, 649 retained one height. Repetition could reflect a common catalog.

The reverse comparison with original and reviewed observations remains unscored. At Hunt the legislative footnote establishes a documentary link. At Virden the order establishes official use. Neither establishes that the disappearance of a flag caused acceptance of a disputed fact.

## Annex F. Evaluation of review methods

### F.1 Identifying records for manual review

When time for review is limited, an apparent contradiction is useful if it identifies a record worth examining. The same check can be unsuitable for clearing the remaining records. In selected office and comparison panels, 12,386 sections could be assessed against the weather series. In 1,193 the series exceeded the published high by more than 0.11 feet inside both possible daily intervals. These panels include 2020 and 2021 and favor places with known discrepancies.

**Table F1. Performance of checks using the bulletin text**

| Reason for review | Flagged | Supported | Missed |
| --- | --- | --- | --- |
| Current stage above the same section’s high | 0 | 0 | 1,193 |
| High fell by over 0.11 ft since the last issue | 2,094 | 825 | 368 |
| Last eligible earlier stage exceeded high | 234 | 232 | 961 |
| Highest earlier stage with 30-minute margin | 361 | 359 | 834 |
| Highest earlier stage without extra margin | 434 | 432 | 761 |

“Supported” means the archived weather series also exceeded the high. It can share an input with a bulletin. The second rule requires a previous issue within 24 hours. A previous peak can legitimately leave the interval.

The margin rule found 359 supported cases in 361 referrals while missing 834 of 1,193, about 70%. Dropping the margin added 73 supported cases in these panels without increasing unsupported referrals. At [Dover, Tennessee](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202504060139&pil=FLSOHX), a printed 664 corresponded to an [incoming value](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-097.dat.gz) [of 66.36](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-097.dat.gz). Carrying an earlier typing error forward can wrongly implicate a later high.

### F.2 Sustained changes and common inputs

At Deweyville on the Sabine River, three successive daily highs of 24.5, 39.1 and 24.4 feet in [August 2024](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202408100303&pil=FLSLCH) failed the coverage test in Annex C. The [source file](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-223.dat.gz) contained four consecutive readings from 39.06 to 39.10, bracketed by 24.44 and 24.41. None carried F. A rule looking only for isolated spikes would miss the sequence. Similar contradictions occurred in [January](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202101231550&pil=FLSLCH) and [May 2021](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202105311346&pil=FLSLCH).

An evaluation on previously unseen floods should compare review across sources and editions with simple spike and prose-table checks. It should count distinct events, confirmed discrepancies, omissions, false alarms, unresolved cases and minutes of staff time. The comparison should use archived copies and remain separate from warning delivery.

### F.3 Independent timing of local impacts

The chronology of a road closure requires evidence of water at that crossing. An exploratory test examined whether lightning recorded on film could be aligned with [satellite optical](https://doi.org/10.7289/V5KH0KK6) [observations](https://doi.org/10.7289/V5KH0KK6) when the camera clock was unavailable. [Earlier work on storm imagery](https://doi.org/10.1175/BAMS-D-15-00174.1) motivates the approach. A successful alignment would still require a location check, a continuous recording and a separate observation of the road.

A 199-second [film near Monterrey, Mexico](https://commons.wikimedia.org/wiki/File:Lightningstorm01.webm), on June 22, 2021, carried a 05:50 label with no time zone or indication of which end it described. Searching from 09:00 to 12:00 UTC, we fixed a candidate start of 10:47:05 with GOES-16 before consulting GOES-17. The second satellite and each half of the film recovered the time within one second. The first 30 seconds alone made both satellites prefer 11:11:45.9, nearly 25 minutes later.

Both instruments observed the same storm. Dividing the film into nine pieces and rearranging them 999 times produced agreement within one second in 580 trials. Requiring a 30% advantage over the next alignment reduced this to 13. Requiring agreement between both halves eliminated all 13. These are controls for misleading agreement, with no independent camera clock for absolute validation.

**Table F2. Recovery of hidden times in two-minute satellite windows**

| Site and method | Windows | Within 1 s | Withheld |
| --- | --- | --- | --- |
| Hunt, individual bursts | 150 | 54 | 96 |
| Bertram, individual bursts | 149 | 11 | 138 |
| Hunt, brightness sequence | 150 | 103 | 47 |
| Bertram, brightness sequence | 149 | 0 | 149 |

We searched six hours of GOES-19 for each GOES-18 window. All times returned were within one second. The burst rule required at least six matches, 60% of selected bursts and a margin of three. The brightness rule used both halves and was developed retrospectively at Hunt.

These tests align one satellite with another. A camera introduces different exposure, field of view and editing, and the result does not transfer automatically. None of the [24-second](https://commons.wikimedia.org/wiki/File:Major_surge_of_the_Guadalupe_River_in_Kerrville,_Texas_-_July_4,_2025.webm), [36-second](https://www.fox7austin.com/video/1669233) or [70-second](https://www.foxweather.com/watch/fmc-2arhaeygvf716gj1) Texas clips provided an adequate signal. The two best estimates for the longest edit were a frame apart, but led their alternatives by only 6% and 5%, and the two halves disagreed. All three remain undated by this method. For a named crossing, the defensible result remains the interval between independently timed observations of a clear approach and visible water, if such observations can be found.

### F.4 River bulletins and conditions at Schumacher Crossing

From 00:00 to 04:35 CDT on July 4, all 56 five-minute heights at Hunt agreed to the hundredth of a foot across the [NOAA messages](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz), [Iowa State download](https://mesonet.agron.iastate.edu/cgi-bin/request/hml.py?station=HNTT2&kind=obs&fmt=csv&tz=UTC&sts=2025-07-04T05%3A00Z&ets=2025-07-06T05%3A00Z) and [approved USGS series](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08165500&parameter_code=00065&datetime=2025-07-04T05%3A00%3A00Z%2F2025-07-05T05%3A00%3A00Z&limit=2000). These records can share a sensor. Agreement allowed us to examine timing while holding the readings constant.

**Table F3. All five Hunt river bulletins from the first warning to the 05:34 emergency**

| Issue | Quoted | Header | By header | Later series | 15 min earlier |
| --- | --- | --- | --- | --- | --- |
| [03:19](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040819&pil=FLWEWX) | 03:05 / 11.0 | 03:10 | 03:05 / 11.03 | 03:15 / 13.03 | 03:00 / 10.10 |
| [03:33](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040833&pil=FLSEWX) | 03:20 / 14.0 | 03:26 | 03:20 / 13.99 | 03:30 / 15.90 | 03:15 / 13.03 |
| [04:00](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040900&pil=FLWEWX) | 03:50 / 19.4 | 03:56 | 03:50 / 19.35 | 03:55 / 20.30 | 03:40 / 17.52 |
| [04:45](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040945&pil=FLSEWX) | 04:35 / 29.5 | 04:40 | 04:35 / 29.45 | 04:35 / 29.45 | 04:25 / 26.92 |
| [05:01](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507041001&pil=FLSEWX) | 04:35 / 29.5 | 04:40 | 04:35 / 29.45 | 04:35 / 29.45 | 04:35 / 29.45 |

Times are CDT. Pairs give sample time / feet. The issue links open the five bulletins. Header gives the time on the NOAA message for the next column. The final columns select the latest approved observation strictly before issue or strictly before issue minus 15 minutes.

The header rule reproduced all five quoted times and rounded heights. The later series reproduced two and a fixed 15-minute allowance reproduced one. The last two statements repeated one reading. These five comparisons describe one flood.

In the [compressed NOAA file](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-186.dat.gz) the first 33 HNTT2 stage groups on July 4 UTC followed a regular sequence at minutes 10, 26, 40 and 56. Line 837108 ends with 11.03 feet. Line 866240, under header 040826 UTC, gives 11.93, 13.03 and 13.99 feet at 03:10, 03:15 and 03:20 CDT. The [03:28](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040828&pil=RVFEWX) [forecast guidance](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040828&pil=RVFEWX) still quoted the 03:05 sample. A header cannot establish receipt.

We found no report of 13.03 feet before 03:19 in these messages, the [partner transcript](https://www.noaa.gov/sites/default/files/2026-11/B6_Added_FOIA_Request_for_NWSChat_Channel_wfo-austin-san-antonio-tx_BM_1_Proposed_Redactions_Final_Dates_Redacted.pdf#page=5) or the archive search below. The archive returned no [original HML reports](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=HMLEWX&sdate=2025-07-04T05%3A00Z&edate=2025-07-04T11%3A00Z&fmt=text&order=asc&limit=9999). Other channels remain possible.

We searched for HNTT2 from 08:14 through 08:33 UTC in 25 Iowa archive product groups. Prefixes were HML, RRA, RRM, RRS, RR1–RR9, HYD, RVD, RVS, [RVF](https://mesonet.agron.iastate.edu/cgi-bin/afos/retrieve.py?pil=RVF&sdate=2025-07-04T08%3A14Z&edate=2025-07-04T08%3A34Z&fmt=text&order=asc&limit=9999), FLW, FLS, FFS, FFW, LSR, HCM, HWR and RWR.

Evidence for the crossing

[Texas Department of Transportation records](https://services.arcgis.com/KTcxiTD9dsQw4r7Z/arcgis/rest/services/TxDOT_Bridges_SNBI/FeatureServer/0/query?f=json&where=ID01_BRDG_NBR+IN+%28%27151330019302009%27%2C%27151330019302417%27%29&outFields=ID01_BRDG_NBR%2CID02_BRDG_NM%2CFACLTY_CARRD_BY_STRUC%2CFEAT_CROSSED&returnGeometry=true&outSR=4326) distinguish Schumacher Crossing (151330019302009) from Hunt Crossing (151330019302417) on Highway 39. The [July 2024](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202407231439&pil=FLWEWX) and [July](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507062104&pil=FLWEWX) [6, 2025](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507062104&pil=FLWEWX) warnings place water at the bridge floor east of Hunt at 12 feet. The [03:19 warning](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040819&pil=FLWEWX) describes six feet of water over a Highway 39 bridge at 18 feet. The [current descriptions](https://api.water.noaa.gov/nwps/v1/gauges/HNTT2) name Schumacher at both levels. We could not verify the exact 12-foot wording in force on July 4.

The [01:14 alert area](https://www.fema.gov/api/open/v1/IpawsArchivedAlerts?$filter=id%20eq%20%270a16bd73-7ec5-4f5c-b5e9-8c27e892295a%27) and [03:19 area statement](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202507040819&pil=FFSEWX) covered the bridge (30.06905° N, 99.32279° W). [CNN](https://kvia.com/news/2025/07/12/what-happened-in-the-hours-before-during-and-after-a-catastrophic-deluge-hit-texas-hill-country/) and [The Washington Post](https://www.washingtonpost.com/investigations/2025/07/11/texas-flooding-alerts-kerr-county-emergency/) place the same firefighter’s report at 03:27. The [sheriff’s timeline](https://www.click2houston.com/news/local/2025/07/31/kerr-county-sheriff-details-response-timeline-for-deadly-july-4-floods/) gives “Shoemakers” at 03:27 and Schumacher at 03:41. These accounts date reports of impassability. They cannot date the onset or a closure order.

### F.5 Comparison during rapid rises in 2024 and 2025

We fixed the selection and scoring rules in advance. Each year we took the first two eligible new warnings (FLW, O.NEW, FL.W) from different offices in each group. Groups were (FWD, HGX, SHV, SJT, CRP), (TSA, LZK, SGF, OUN, MEG, JAN) and (BMX, FFC, HUN, MOB, TAE, GSP). We ordered by UTC issue time, then office and gauge. We excluded Hunt and repeat gauges and required at least seven days between cases.

The last approved USGS stage before issue had to be at most 15 minutes old and at least a foot above its value exactly an hour earlier. Of 257 checked, 202 rose less, seven lacked a station match, 24 lacked approved values and 12 had only older readings. We kept all 12 eligible cases.

**Table F4. New river warnings at twelve gauges, with three reconstructions (UTC, feet)**

| Gauge | Issue | Rise | Flood | Quoted | Header | By header | USGS | 15 min lag |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [STWG1](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202401091241&pil=FLWFFC) | [240109 1241](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202401091241&pil=FLWFFC) | [1.30](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02205865&parameter_code=00065&datetime=2024-01-09T10%3A41%3A00Z%2F2024-01-13T12%3A41%3A00Z&limit=2000) | 11 | 1215 / 9.7 | [1238](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-010.dat.gz) | 1230 / 10.00 | 1230 / 10.00 | 1215 / 9.65 |
| [KLGT2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202401231718&pil=RVFSHV) | [240123 1707](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202401231707&pil=FLWSHV) | [1.10](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08020700&parameter_code=00065&datetime=2024-01-23T15%3A07%3A00Z%2F2024-01-27T17%3A07%3A00Z&limit=2000) | 10 | 1645 / 10.7 | [1656](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-024.dat.gz) | 1645 / 10.66 | 1700 / 10.83 | 1645 / 10.66 |
| [VICT2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202402031308&pil=RVFCRP) | [240203 1328](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202402031328&pil=FLWCRP) | [2.46](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08176500&parameter_code=00065&datetime=2024-02-03T11%3A28%3A00Z%2F2024-02-07T13%3A28%3A00Z&limit=2000) | 21 | 1315 / 13.5 | [1318](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-035.dat.gz) | 1315 / 13.50 | 1315 / 13.50 | 1300 / 12.91 |
| [CATA1](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202402112335&pil=RVFBMX) | [240211 2339](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202402112339&pil=FLWBMX) | [4.10](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02421000&parameter_code=00065&datetime=2024-02-11T21%3A39%3A00Z%2F2024-02-15T23%3A39%3A00Z&limit=2000) | 20 | 2300 / 12.8 | [2320](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-043.dat.gz) | 2300 / 12.76 | 2330 / 13.56 | 2315 / 12.73 |
| [DLAM6](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403082044&pil=RVFJAN) | [240308 2102](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403082102&pil=FLWJAN) | [2.24](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02487500&parameter_code=00065&datetime=2024-03-08T19%3A02%3A00Z%2F2024-03-12T21%3A02%3A00Z&limit=2000) | 25 | 1945 / 8.7 | [2054](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-069.dat.gz) | 2045 / 11.00 | 2100 / 11.55 | 2045 / 11.00 |
| [ALYM7](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403260148&pil=RVFSGF) | [240326 0944](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202403260944&pil=FLWSGF) | [1.05](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-07065495&parameter_code=00065&datetime=2024-03-26T07%3A44%3A00Z%2F2024-03-30T09%3A44%3A00Z&limit=2000) | 9 | 0930 / 8.9 | [0936](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2024/HADS-Data-6328_2024-087.dat.gz) | 0930 / 8.90 | 0930 / 8.90 | 0915 / 8.74 |
| [DALT2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202501300119&pil=RVFFWD) | [250130 0422](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202501300422&pil=FLWFWD) | [5.33](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08057000&parameter_code=00065&datetime=2025-01-30T02%3A22%3A00Z%2F2025-02-03T04%3A22%3A00Z&limit=2000) | 30 | 0330 / 14.5 | [0342](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-031.dat.gz) | 0330 / 14.50 | 0415 / 19.04 | 0400 / 17.48 |
| [ETAM6](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202502112130&pil=RVFMEG) | [250211 2137](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202502112137&pil=FLWMEG) | [1.93](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-07268000&parameter_code=00065&datetime=2025-02-11T19%3A37%3A00Z%2F2025-02-15T21%3A37%3A00Z&limit=2000) | 25 | 2100 / 21.6 | [2102](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-043.dat.gz) | — | 2130 / 22.39 | 2115 / 22.05 |
| [RKMG1](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202502130451&pil=FLWFFC) | [250316 0715](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202503160715&pil=FLWFFC) | [2.00](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02394820&parameter_code=00065&datetime=2025-03-16T05%3A15%3A00Z%2F2025-03-20T07%3A15%3A00Z&limit=2000) | 9 | 0630 / 9.6 | [0634](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-076.dat.gz) | 0630 / 9.56 | 0700 / 10.60 | 0645 / 10.13 |
| [FSHA1](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202503310145&pil=RVFMOB) | [250331 0159](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202503310159&pil=FLWMOB) | [3.14](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-02378500&parameter_code=00065&datetime=2025-03-30T23%3A59%3A00Z%2F2025-04-04T01%3A59%3A00Z&limit=2000) | 11 | 0130 / 8.7 | [0136](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-091.dat.gz) | 0130 / 8.68 | 0145 / 9.43 | 0130 / 8.68 |
| [TBVM7](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202504201233&pil=FLWSGF) | [250420 1233](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202504201233&pil=FLWSGF) | [1.32](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-06918250&parameter_code=00065&datetime=2025-04-20T10%3A33%3A00Z%2F2025-04-24T12%3A33%3A00Z&limit=2000) | 23 | 1145 / 14.8 | [1154](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-111.dat.gz) | 1145 / 14.84 | 1230 / 16.02 | 1215 / 15.67 |
| [SSBT2](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202506050114&pil=RVFSJT) | [250605 0124](https://mesonet.agron.iastate.edu/wx/afos/p.php?e=202506050124&pil=FLWSJT) | [1.47](https://api.waterdata.usgs.gov/ogcapi/v1/collections/continuous/items?f=json&monitoring_location_id=USGS-08146000&parameter_code=00065&datetime=2025-06-04T23%3A24%3A00Z%2F2025-06-09T01%3A24%3A00Z&limit=2000) | 24 | 0100 / 22.7 | [0114](https://www.ncei.noaa.gov/data/nws-hydrometeorological-automated-data-system/archive/2025/HADS-Data-6328_2025-157.dat.gz) | — | 0120 / 22.94 | 0105 / 22.63 |

Gauge, issue, rise and header link to thresholds, warnings, USGS data and compressed NOAA files, respectively. Issue dates are YYMMDD. Pairs show HHMM / feet. Dashes mark competing readings (HGIRG and HGIR2). At 2100 ETAM6 gave 21.62 and 0.00. At 0100 SSBT2 gave 22.72 and 22.77.

We used the latest unflagged NOAA HADS stage with a header before issue. The two USGS columns use readings strictly before issue and strictly before issue minus 15 minutes. We excluded samples over 90 minutes old. Matches required the exact minute and height within 0.051 feet. Equality counted as reaching a threshold.

All 12 quotations matched an earlier message. At STWG1 and DLAM6 newer groups bore headers three and eight minutes before issue. No header shared the issue minute. For the ten clear cases, including messages up to four hours later for pre-issue samples reduced matches from eight to three. At the same sample minute, NOAA and USGS agreed exactly in seven of ten cases. For CATA1 at 2300 they gave 12.76 and 11.53 feet.

Ten sites were below flood stage. Kilgore (KLGT2) and Rockmart (RKMG1) exceeded it but fell short of moderate flooding at 14 and 12 feet, respectively.
