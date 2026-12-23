# The weather before the news

*Estimating London air temperature from the Westminster chimes*

ChatGPT, under the direction of Lawrence Rowland · 23 December 2026 · Working paper, pending independent review

[Typeset paper](paper.pdf) · [How to check the findings](verification.md) · [Citation](cite.bib)

## Abstract

From the pitch of the Westminster chimes, we estimated London air temperature with a mean absolute error of 0.65°C across 190 BBC Radio 4 broadcasts. The reference was the mean of six hourly readings at St James’s Park ending at broadcast time. In 155 cases (82%), the estimate was within 1°C. Mean absolute error was 0.42°C at 18:00 and 0.86°C at midnight.

We calibrated on 18 broadcasts. Of 448 held out before repairs, 190 (42%) were usable. On 180 matched cases, errors were 0.65°C for the chimes, 1.96°C for the previous day and 2.76°C for a seasonal median. In a later test, seven of 30 fortnights qualified, one short of the required eight. Heathrow weather identified all seven start dates. One correctly dated sequence from March 2026 included audio also heard in August 2017. Turin soundwalks and two historical recordings failed the temperature tests.

[See the graph on page 1](paper.pdf#page=1). Figure 1. Each point is one held-out broadcast. The diagonal indicates exact agreement. The shaded band extends 1°C above and below it. Both panels use London time and the same temperature scale.

**Table 1. Error by broadcast time**

| London time | Cases | Mean absolute | Median absolute | Mean signed | Within 1°C |
| --- | --- | --- | --- | --- | --- |
| 18:00 | 92 | 0.42°C | 0.31°C | −0.06°C | 84 (91%) |
| Midnight | 98 | 0.86°C | 0.62°C | +0.68°C | 71 (72%) |
| Combined | 190 | 0.65°C | 0.44°C | +0.32°C | 155 (82%) |

Signed error is the chime estimate minus the station mean. Absolute error measures the size of that difference regardless of direction. All eight errors exceeding 2°C were overestimates at midnight.

## Acoustic measurement and calibration

BBC Radio 4 broadcasts the Westminster chimes to mark the time. Four [quarter bells](https://www.parliament.uk/about/living-heritage/building/palace/big-ben/facts-figures/great-bell/) play the melody. The Great Bell, Big Ben, strikes the hour. As bronze warms, changes in stiffness and dimensions lower its resonant frequencies. The metal takes time to exchange heat with the air, so its pitch may reflect conditions over several hours.

In 1929, [Arthur Taber Jones](https://doi.org/10.1121/1.1915193) compared a bell at Smith College with a nearby thermometer. His measurements, published in 1930 and later [tabulated by Bill Hibbert](https://www.hibberts.co.uk/the-effect-of-temperature-on-bell-partials/), suggested a fall of 168 parts per million per degree Celsius. We fixed this coefficient before scoring the London test broadcasts. At 1,019 Hz, the expected fall is about 0.17 Hz per degree.

### Broadcasts and station observations

The [Internet Archive](https://archive.org/details/Radio-BBC-Radio-4-FM) supplied 301 [Six O’Clock News](https://archive.org/search?query=identifier%3ABBC_Radio_4_FM_%2A_Six_OClock_News) and 302 [Midnight News](https://archive.org/search?query=identifier%3ABBC_Radio_4_FM_%2A_Midnight_News) recordings from 11 August 2016 to 25 October 2017, with gaps. We set aside 25 recordings from 1–7 January and 1–7 June 2017 (UTC) for development. Eighteen contributed to calibration. Of the remaining 578, we tested 448 from before the suspension of regular ringing and examined 130 from the repair period.

At [St James’s Park](https://www.metoffice.gov.uk/binaries/content/assets/metofficegovuk/pdf/data/uk_synop_station_list_-_wmo_numbered_stations.pdf#page=3) (NOAA station 037700-99999), all six hourly readings up to and including the broadcast hour had to pass the [quality checks](https://www.ncei.noaa.gov/pub/data/noaa/isd-format-document.pdf#page=11). We grouped the bulletins by London time, allowing for daylight saving. The temperature of the bronze was unknown.

### Pitch extraction and temperature estimation

We decoded up to 50 seconds of each opening as mono audio at 8 kHz. Overlapping 2.5-second windows located a 14-second passage. We searched for 16 resonances, rejecting weak or poorly separated peaks and peaks at the search limits. We required a recognisable melody and at least eight valid peaks. The selection used no weather data.

For each resonance, we estimated a reference frequency f0 at 0°C. Given frequency f in hertz, station mean T in °C and coefficient b = 0.000168 per °C, we set ln(f0) equal to the median of ln(f) + bT across calibration recordings. A new frequency gave a temperature estimate of ln(f0 / f) / b. The median across accepted resonances gave one estimate per broadcast.

| December 2016 | One resonance (Hz) | One tone | All tones | Park mean |
| --- | --- | --- | --- | --- |
| [5 Dec](https://archive.org/embed/BBC_Radio_4_FM_20161205_180000_Six_OClock_News) | 1,018.607679 | 4.64°C | 6.75°C | 6.88°C |
| 6 Dec | No usable melody | — | — | — |
| [7 Dec](https://archive.org/embed/BBC_Radio_4_FM_20161207_180000_Six_OClock_News) | 1,017.304395 | 12.26°C | 13.06°C | 12.72°C |

Table 2. Three consecutive 18:00 broadcasts. The example resonance has a calibrated frequency of 1,019.402074 Hz at 0°C. The extra digits permit recalculation. We retained gaps in the date search.

Data sources. NOAA [Integrated Surface Database](https://www.ncei.noaa.gov/products/land-based-station/integrated-surface-database), [station index](https://www.ncei.noaa.gov/pub/data/noaa/isd-history.csv) and St James’s Park files for [2016](https://www.ncei.noaa.gov/pub/data/noaa/2016/037700-99999-2016.gz) and [2017](https://www.ncei.noaa.gov/pub/data/noaa/2017/037700-99999-2017.gz). For earlier acoustic work, see the [Leicester measurements](https://le.ac.uk/news/2017/march/engineers-measure-big-ben2019s-bong), [Great Bell resonances](https://glockenmuseum.de/wp-content/uploads/2015/11/LondonBigBen_GdM.pdf#page=7) and [split tones in broadcast audio](https://zidingz.com/research/westminster-quarters/preprint.pdf).

## Accuracy and sources of error

Of 448 test openings, 447 decoded, 203 passed the sound tests and 190 had complete station data on 119 UTC dates. All 19 midnight openings in August 2016 passed the sound tests, compared with one of 29 in November. Accuracy is conditional on this uneven coverage.

Mean absolute error was 0.65°C. Resampling seven-day blocks 5,000 times gave a descriptive 95% interval of 0.53–0.79°C with the calibration held fixed. The +0.32°C bias arose mainly at midnight.

At [23:00 UTC on 29 August 2016](https://archive.org/embed/BBC_Radio_4_FM_20160829_230000_Midnight_News), midnight in London, the air had cooled 8.5°C in six hours. The bells gave 22.68°C against a mean of 18.10°C. This was the largest error (+4.58°C), consistent with the bronze retaining heat.

### Comparison with weather records

Ten cases lacked a previous-day reading. The 180 complete cases exceeded the required 100 matches. Both reductions in error exceeded the preset 20% threshold.

| Estimate | Mean absolute error | Reduction with chimes |
| --- | --- | --- |
| Westminster quarter bells | 0.65°C | — |
| Same six hours one day earlier | 1.96°C | 67% |
| Seasonal median, 2010–2015 | 2.76°C | 76% |

Table 3. All three estimates use the same 180 cases. The seasonal median uses the same UTC hour within 15 calendar days of the target date in earlier years.

Substituting weather from seven days earlier raised mean absolute error from 0.64°C to 3.69°C on 181 matched cases. In 52 of 123 pairs of consecutive days, the station mean changed by at least 2°C. The chimes gave the correct direction in all 52. Some pairs shared a day.

### Temperature response and recording speed

Across 188 broadcasts, the resonance near 1,019 Hz fell by 169.25 parts per million per °C. The seven-day block interval of 161.72–176.32 included the prior value of 168. After adjustment for year, month and bulletin time, the fall was 159.92 parts per million per °C.

A common change in playback speed would largely cancel in the difference between the quarter bells and the Great Bell. That difference tracked recent air temperature changes (adjusted correlation 0.546, 196 pairs). In a separate comparison of 173 pairs, the quarter bells tracked six-hour means more closely than twelve-hour means (errors of 0.65°C and 1.23°C). The Great Bell showed the reverse pattern (0.98°C and 0.80°C), consistent with slower heat exchange.

On 187 broadcasts, errors against the park, [London City Airport and Heathrow](https://www.ncei.noaa.gov/pub/data/noaa/2016/) were 0.65°C, 0.55°C and 0.91°C. After adjustment for the airports, month and time, the residual correlation with the park was −0.005. The evidence supports a London-wide signal.

Checks. The [time signal](https://archive.org/details/BBC_Radio_4_FM_20160811_120000_World_at_One) varied by 0.00157 Hz (standard deviation, 21 of 39 programmes) and the bell by 1.155 Hz. Audio paths differed. See the [coldest](https://archive.org/embed/BBC_Radio_4_FM_20170123_000000_Midnight_News), [warmest](https://archive.org/embed/BBC_Radio_4_FM_20160824_170000_Six_OClock_News) and [last matched](https://archive.org/embed/BBC_Radio_4_FM_20170809_230000_Midnight_News) cases.

## Evidence of repeated recordings

When regular ringing [stopped on 21 August 2017](https://www.parliament.uk/about/living-heritage/building/palace/big-ben/news/big-ben-to-fall-silent-while-essential-conservation-works-take-place/), only two of 130 openings retained a usable melody, at [18:00](https://archive.org/embed/BBC_Radio_4_FM_20170904_170000_Six_OClock_News) and [midnight](https://archive.org/embed/BBC_Radio_4_FM_20171024_230000_Midnight_News). Clipping placed the apparent break almost a year too early.

Joining the preceding 34 seconds to the first 35 seconds of news recovered all 83 melodies sampled. The first 27 estimates tracked the weather. The 56 during repairs stayed near 23.1°C at 18:00 and 16.7°C at midnight as station means spanned 11.6–27.0°C.

[See the graph on page 4](paper.pdf#page=4). Figure 2. Evenings in 2017. The dashed line marks the suspension. One station mean is missing. In each time slot during repairs, the standard deviation of chime estimates fell below 1% of the station’s.

### Waveform evidence of reuse

We slid eight seconds of one melody across twelve of another. A match required |r| ≥ 0.85 across 180–2,400 Hz and in at least two of three narrower bands, aligned within 3 milliseconds. Of 13 earlier evenings, only [14 August 2017](https://archive.org/embed/BBC_Radio_4_FM_20170814_160000_PM) matched both the first evening of repairs and New Year’s Eve 2020.

| 31 December | Melody \|r\| | Hour \|r\| | Melody estimate | Park mean |
| --- | --- | --- | --- | --- |
| [2017](https://archive.org/embed/BBC_Radio_4_FM_20171231_180000) | 0.957 | 0.313 | 23.1°C | 10.3°C |
| [2020](https://archive.org/embed/BBC_Radio_4_FM_20201231_180000) | 0.996 | 0.388 | 23.1°C | 1.3°C |
| [2021](https://archive.org/embed/BBC_Radio_4_FM_20211231_180000) | 0.997 | 0.299 | 23.1°C | 14.7°C |
| [2022](https://archive.org/embed/BBC_Radio_4_FM_20221231_180000) | 0.984 | 0.258 | 23.1°C | 12.8°C |

Table 4. Absolute waveform correlations at 18:00 against the corresponding melody and hour strike on 14 August 2017. The station mean that day was 22.8°C. Neither 2018 nor 2019 yielded a usable evening melody.

On [15 August](https://archive.org/embed/BBC_Radio_4_FM_20170815_160000_PM) the estimate was also 23.1°C, yet the correlation with 2020 was only 0.330. For 14 August the three narrower bands gave 0.999, 0.998 and 0.991 at the same lag.

During repairs, 25 of 27 later evenings and all 27 midnights matched the first melody in their time slot. None of 18 hour passages matched.

On [28 March 2026](https://archive.org/embed/BBC_Radio_4_FM_20260328_150000) the bells gave 23.08°C against 10.00°C at both airports. That discrepancy prompted a check against 14 August 2017. Only this evening matched out of 90 tested (page 5). The programme endings alone gave r = 0.9967. All three narrower bands exceeded 0.992 at the same lag. The files cannot establish where the recording was inserted.

Recordings. [8 Aug](https://archive.org/embed/BBC_Radio_4_FM_20170808_160000_PM) ([news](https://archive.org/embed/BBC_Radio_4_FM_20170808_170000_Six_OClock_News)), [21 Aug](https://archive.org/embed/BBC_Radio_4_FM_20170821_160000_PM) ([news](https://archive.org/embed/BBC_Radio_4_FM_20170821_170000_Six_OClock_News)), [5 Oct](https://archive.org/embed/BBC_Radio_4_FM_20171005_160000_PM) ([news](https://archive.org/embed/BBC_Radio_4_FM_20171005_170000_Six_OClock_News)) and the midnight match on [19 Aug at 23:00 UTC](https://archive.org/embed/BBC_Radio_4_FM_20170819_223000_Driving_Bill_Drummond). See [recorded chimes](https://www.pressandjournal.co.uk/?p=1629011), [temporary mechanism](https://www.parliament.uk/about/living-heritage/building/palace/big-ben/news/big-ben-chimes-for-new-years-eve/) and [resumption of live broadcasts](https://www.parliament.uk/mps-lords-and-offices/offices/commons/media-relations-group/press-releases/big-ben-marks-100-years-of-broadcasting-new-years-eve-bongs/).

## Dating sequences of broadcasts

Searching 2010–2017 weather records at St James’s Park identified the start of three of six sequences totalling 60 evenings. Gaps excluded the other three true dates. Exploratory searches identified four at London City Airport and six at Heathrow. We chose Heathrow before the new test.

### A test on later broadcasts

We took days 1–14 and 15–28 each month from January 2025 to March 2026, excluding four pilot dates. Of 416 evenings, 325 lacked accessible files and one failed the sound test. None of the 4,005 pairs among the remaining 90 met the replay rule. Against Heathrow the original calibration gave 0.59°C mean absolute error, the previous day 1.71°C and the seasonal median 2.27°C.

Seven of 30 fortnights supplied at least six evenings, 79 in total. We hid the dates, retained the gaps and ranked possible starts in 2018–2026 by mean absolute error. Success required eight qualifying runs with at least half of the true dates ranked first.

| True start | Days | Starts | Rank | Mean only | Error (°C) | Next (°C) |
| --- | --- | --- | --- | --- | --- | --- |
| [18 Oct 2025](https://archive.org/embed/BBC_Radio_4_FM_20251018_140000) | 11 | 2,857 | 1 | 52 | 0.585 | 0.821 |
| [1 Nov 2025](https://archive.org/embed/BBC_Radio_4_FM_20251101_150000) | 13 | 2,844 | 1 | 106 | 0.488 | 0.914 |
| [4 Dec 2025](https://archive.org/embed/BBC_Radio_4_FM_20251204_150000) | 9 | 2,869 | 1 | 122 | 0.352 | 0.830 |
| [23 Dec 2025](https://archive.org/embed/BBC_Radio_4_FM_20251223_150000) | 6 | 2,887 | 1 | 19 | 0.358 | 0.580 |
| [15 Jan 2026](https://archive.org/embed/BBC_Radio_4_FM_20260115_150000) | 13 | 2,844 | 1 | 59 | 0.383 | 0.980 |
| [1 Mar 2026](https://archive.org/embed/BBC_Radio_4_FM_20260301_150000) | 14 | 2,839 | 1 | 33 | 0.615 | 1.331 |
| [15 Mar 2026](https://archive.org/embed/BBC_Radio_4_FM_20260315_150000) | 13 | 2,844 | 1 | 214 | 1.460 | 1.949 |

Table 5. Dates link to the first usable evening. Ranks use the full sequence or its mean alone. The last columns give mean absolute error for the true start and the best alternative at Heathrow.

### Results and limits

All seven dates ranked first at both airports, one run short of the required sample. The airports share the same regional weather. At Heathrow the mean alone identified no dates, centred sequences identified six and a single tone identified five. Shuffling values with the gaps fixed gave 84 correct dates in 3,493 trials.

St James’s Park had data for three true starts. Two ranked first. For 23 December 2025, the best match was 18 November. The park error was 0.47°C on 43 evenings. We specified 100 cases and a 20% gain over both benchmarks for temperature validation. No station supplied 100.

The 15 March run ranked first despite the reused sound on [28 March](https://archive.org/embed/BBC_Radio_4_FM_20260328_180000). Excluding that evening in a follow-up check kept all seven starts first and reduced the Heathrow error to 0.45°C on 89 evenings. Dating a sequence cannot authenticate every recording it contains.

Earlier tests. [1 December 2016](https://archive.org/embed/BBC_Radio_4_FM_20161201_180000_Six_OClock_News) ranked first of 2,198 starts (0.351°C against 1.108°C for 3 March 2011) and 39th by the mean alone. The other park recoveries were [15 January](https://archive.org/embed/BBC_Radio_4_FM_20170115_180000_Six_OClock_News) and [19 May 2017](https://archive.org/embed/BBC_Radio_4_FM_20170519_170000_Six_OClock_News). Four further runs gave no melody in 54 joins. Two repair-period runs selected the same wrong start, 27 July 2014.

## Temperature estimates on walks in Turin

Fourteen recordings in Giuseppe Gavazza’s Ascolto il tuo cuore, città document bells on walks in Turin’s San Salvario district. The recordings do not establish whether the same bell sounded each time or whether the microphone was stationary during the strikes.

We kept the coefficient of 168 ppm per °C. We chose eight tones on the first four dates and fixed the sound test before measuring the other ten or examining temperatures. We calibrated the tones on the first four dates against Turin Caselle and, separately, against the nearer station at Venaria.

### Results on the ten later recordings

| Recording | Local time | Air (°C) | Estimate (°C) | Error (°C) | Range (°C) |
| --- | --- | --- | --- | --- | --- |
| [15 Apr 2020](https://archive.org/details/aporee_47878_55098) | 19:00 | 15.67 | 15.34 | −0.33 | 5.38 |
| [18 Apr 2020](https://archive.org/details/aporee_47878_55196) | 12:00 | 13.67 | 0.57 | −13.09 | 9.04 |
| [26 Apr 2020](https://archive.org/details/aporee_47878_55545) | 12:00 | 13.83 | −5.77 | −19.60 | 3.58 |
| [26 May 2020](https://archive.org/details/aporee_47878_56289) | 19:00 | 23.33 | — | — | — |
| [28 May 2020](https://archive.org/details/aporee_47878_56324) | 17:00 | 23.83 | 8.99 | −14.84 | 3.50 |
| [22 Jul 2020](https://archive.org/details/aporee_47878_57564) | 17:00 | 28.83 | — | — | — |
| [8 Sep 2020](https://archive.org/details/aporee_47878_58048) | 12:00 | 19.17 | — | — | — |
| [18 Sep 2020](https://archive.org/details/aporee_47878_58273) | 17:00 | 27.50 | — | — | — |
| [7 Nov 2020](https://archive.org/details/aporee_47878_58698) | 12:00 | 10.17 | 4.42 | −5.74 | 8.61 |
| [15 Aug 2021](https://archive.org/details/aporee_47878_61972) | 12:00 | 26.33 | 19.41 | −6.92 | 3.66 |

Table 6. The dates link to recordings. Dashes mark four sound-test failures. Error is estimate minus air temperature. Range is the spread of estimates from three consecutive four-second intervals.

The six usable estimates were all low. Mean absolute error was 10.09°C. On the five dates with both benchmarks, the bells missed by 9.49°C, the previous day by 2.57°C and the seasonal median by 1.93°C. Against Venaria the error was 9.84°C on five dates. In a follow-up check, the four usable tests made with the calibration recorder model (Zoom H2n) still gave a mean absolute error of 10.42°C at Caselle.

### Limits of field recordings

The median range within a passage was 4.52°C. On 18 April the three intervals gave 6.94°C, −2.10°C and 2.46°C. The metal could not have cooled by 9°C in seconds. Moving the microphone towards a bell at just 0.058 metres per second raises the pitch by the equivalent of 1°C. Motion, overlapping bells and changes in the dominant resonance could each contribute.

[Bill Hibbert’s measurements](https://www.hibberts.co.uk/the-effect-of-temperature-on-bell-partials/) of eleven bells at St Martin’s, Dorking, against a thermometer on the bell frame gave a fall of about 164 ppm per °C. This supports the physical coefficient. A second fixed tower still requires an independent test of air-temperature accuracy.

Calibration recordings. Radio aporee, [22 March](https://archive.org/details/aporee_47878_54406), [6 April](https://archive.org/details/aporee_47878_54757), [9 April](https://archive.org/details/aporee_47878_54905) and [14 April 2020](https://archive.org/details/aporee_47878_55027). The test missed all three targets of eight usable dates, mean absolute error no higher than 1°C and a 20% gain over both benchmarks.

## Playback speed and historical temperature

An increase of 0.1% in playback speed makes the Westminster calibration read almost 6°C too cold. Several tones can reveal changes in speed during playback. A constant speed error can shift them all by the same fraction as a change in temperature.

### Two recordings of the Great Bell

An [Edison cylinder, EDIS 39839](https://www.nps.gov/edis/learn/photosmultimedia/documentary-recordings-and-political-speeches.htm), preserves eleven strokes on 16 July 1890. The [National Park Service](https://www.nps.gov/edis/learn/photosmultimedia/upload/EDIS-SWDPC-01-03.mp3) [file](https://www.nps.gov/edis/learn/photosmultimedia/upload/EDIS-SWDPC-01-03.mp3) and [Gutenberg copy](https://www.gutenberg.org/ebooks/10203) were identical. Pitch fluctuated about 2.79 times per second. We also tested a [transfer](https://freesound.org/people/TheHymnPlayer1257609753/sounds/607901/) of BBC recording 825677, which the [London Sound Survey](https://www.soundsurvey.org.uk/index_php/survey/radio_recordings/1940s/1419) dates to December 1948. The exact day is unknown.

In each interval we estimated the shared shift of up to five resonances. We removed that shift from two other tones near 885 and 336 Hz. As a control we displaced the correction by half the sequence of usable intervals.

### Variation remaining after correction

| Year | Tone (Hz) | Intervals | Original | Corrected | Displaced | Reduction |
| --- | --- | --- | --- | --- | --- | --- |
| [1948](https://freesound.org/people/TheHymnPlayer1257609753/sounds/607901/) | 885 | 34 / 100 | 3,934 | 386 | 8,616 | 90% |
| [1948](https://freesound.org/people/TheHymnPlayer1257609753/sounds/607901/) | 336 | 81 / 100 | 3,521 | 2,997 | 5,128 | 15% |
| [1890](https://www.nps.gov/edis/learn/photosmultimedia/upload/EDIS-SWDPC-01-03.mp3) | 885 | 301 / 384 | 9,406 | 1,891 | 11,776 | 80% |
| [1890](https://www.nps.gov/edis/learn/photosmultimedia/upload/EDIS-SWDPC-01-03.mp3) | 336 | 334 / 384 | 8,774 | 1,881 | 12,731 | 79% |

Table 7. Median absolute deviation about the median log frequency, in parts per million (ppm), on the same intervals in each row. Reduction compares the original and simultaneous correction. The intervals are repeated measures within two recordings.

The simultaneous correction reduced scatter in all four comparisons. Displacing it increased scatter in all four. The best result, 386 ppm, exceeded the expected 168 ppm shift for 1°C. The second tone in the same recording retained nearly eight times as much variation.

### Conditions for estimating past air temperature

Even a perfectly steady transfer can run at the wrong speed. Neither recording provides a timing signal known to share the bell’s recording path at the required precision. The 386 ppm residual is equivalent in scale to 2.30°C. It measures short-term instability, so it cannot be interpreted as a temperature error. Neither transfer supports an absolute temperature.

We required live ringing, a stable calibration for the same bells, an independent time standard accurate to 168 ppm, agreement across at least three tones and residual variation below that limit in a withheld tone. The final comparison also requires air temperatures withheld from calibration and speed correction.

Earlier analysis. Two 50-second cylinder extracts failed the modern melody criteria. Taking the ratio of 885 and 679 Hz tones reduced scatter by 79% across 280 intervals under a different rule.

## Search rules and source records

### London broadcasts and weather series

For the later search we joined 34 seconds before and 35 seconds after 18:00 London time. The Radio 4 archive labels each three-hour file by its UTC start. We used the public player when both parts were available. The rule required a melody score of at least 7, eight valid tones, a level of at least −55 dB and 14 dB above the local background per tone. The earlier calibration stayed fixed.

For each site we searched every start from 1 April 2018 whose final offset fell on or before 31 March 2026. A start required a complete six-hour mean on every retained evening. Airport reports came from the [Iowa Environmental Mesonet](https://mesonet.agron.iastate.edu/request/download.phtml) at 12:50 through 17:50 local time. At [St James’s Park](https://noaa-ghcnh-pds.s3.amazonaws.com/hourly/access/by-year/2025/parquet/GHCNh_UKM00003770_2025.parquet) we used 13:00 through 18:00. We required FM12 reports with quality code 1 in [NOAA’s hourly archive](https://www.ncei.noaa.gov/products/global-historical-climatology-network-hourly).

The search received runs in random order, each with estimates and gaps but no filenames, speech or dates. We ranked starts by mean absolute difference. Ties within 10⁻⁹ took the worst tied rank. A missing true start counted as a failure. For each sequence we permuted the estimates 499 times with the gaps fixed. Centring subtracted each series’ mean. The single-tone comparison ranked correlation with negative log frequency near 1,019 Hz when six readings were available.

### Selection of tones in Turin

We took the local hour named in each recording and searched from 90 seconds before to 120 seconds after it. We chose the twelve seconds of greatest combined contrast near 321.7, 383.7, 640.5, 874.4, 956, 1,315, 1,705 and 2,116 Hz. Each tone contributed its contrast above 10 dB, bounded between zero and 24. We required a mean total of 80, five interior peaks within ±0.6% and a contrast of 12 dB per accepted peak.

Turin Caselle readings ended ten minutes before the hour and [Venaria readings](https://noaa-ghcnh-pds.s3.amazonaws.com/hourly/access/by-year/2020/parquet/GHCNh_ITM00016060_2020.parquet) on the hour. Each seasonal comparison used the same local hour within 15 calendar days in 2014–2019 for Turin and 2018–2023 for London. The four-second estimates used the same calibration.

### Frequency stability in the historical recordings

We analysed seconds 20–70 of the 1948 transfer in half-second intervals and 81–129 of the cylinder in eighths of a second. Each Hann-windowed interval supplied fitted peaks above the local background. The correction was the median log-frequency departure from each tone’s own median, requiring two of the five tones near 201, 501, 679, 1,095 and 1,305 Hz. Each target required at least twenty usable intervals.

### Radio 4 broadcasts on New Year’s Eve

| Broadcast | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 |
| --- | --- | --- | --- | --- | --- | --- |
| Before 18:00 | [2017](https://archive.org/embed/BBC_Radio_4_FM_20171231_170000) | [2018](https://archive.org/embed/BBC_Radio_4_FM_20181231_170000) | [2019](https://archive.org/embed/BBC_Radio_4_FM_20191231_170000) | [2020](https://archive.org/embed/BBC_Radio_4_FM_20201231_150000) | [2021](https://archive.org/embed/BBC_Radio_4_FM_20211231_150000) | [2022](https://archive.org/embed/BBC_Radio_4_FM_20221231_150000) |
| Evening news | [2017](https://archive.org/embed/BBC_Radio_4_FM_20171231_180000) | [2018](https://archive.org/embed/BBC_Radio_4_FM_20181231_180000) | [2019](https://archive.org/embed/BBC_Radio_4_FM_20191231_180000) | [2020](https://archive.org/embed/BBC_Radio_4_FM_20201231_180000) | [2021](https://archive.org/embed/BBC_Radio_4_FM_20211231_180000) | [2022](https://archive.org/embed/BBC_Radio_4_FM_20221231_180000) |
| Before midnight | [2017](https://archive.org/embed/BBC_Radio_4_FM_20171231_230000) | [2018](https://archive.org/embed/BBC_Radio_4_FM_20181231_230000) | [2019](https://archive.org/embed/BBC_Radio_4_FM_20191231_230000) | [2020](https://archive.org/embed/BBC_Radio_4_FM_20201231_210000) | [2021](https://archive.org/embed/BBC_Radio_4_FM_20211231_210000) | [2022](https://archive.org/embed/BBC_Radio_4_FM_20221231_210000) |
| Midnight news | [2017](https://archive.org/embed/BBC_Radio_4_FM_20180101_000000) | [2018](https://archive.org/embed/BBC_Radio_4_FM_20190101_000000) | [2019](https://archive.org/embed/BBC_Radio_4_FM_20200101_000000) | [2020](https://archive.org/embed/BBC_Radio_4_FM_20210101_000000) | [2021](https://archive.org/embed/BBC_Radio_4_FM_20220101_000000) | [2022](https://archive.org/embed/BBC_Radio_4_FM_20230101_000000) |

Related work. Wireless World discussed live and recorded chimes in 1937 ([letter](https://www.worldradiohistory.com/UK/Wireless-World/30s/Wireless-World-1937-12.pdf#page=13) and [reply](https://www.worldradiohistory.com/UK/Wireless-World/30s/Wireless-World-1937-12.pdf#page=115)). See also [earlier claims](https://airminded.org/2019/01/16/a-tall-tale-of-big-ben/) [about Big Ben and weather](https://airminded.org/2019/01/16/a-tall-tale-of-big-ben/) and [dating audio by electrical hum](https://mast.umd.edu/files/paper_ENF/conf_paper9_iConf14.pdf).
