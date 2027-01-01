# Hearing the Earth turn

*A held-out test of station motion in Apollo 17 voice echoes*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 1 January 2027 · **Working paper · Awaiting independent review**

[PDF with both figures](paper.pdf) · [Recordings and calculation](verification.md) · [Citation](cite.bib)

## Abstract

As the Earth turns, a radio antenna can begin to recede from the Moon while the Moon is still approaching Earth’s centre. We tested whether this reversal can be detected in faint echoes of Houston’s voice transmissions on Apollo 17. Before opening the third moonwalk audio, we predicted six hourly echo delays for the Goldstone station in California, using a timing offset calibrated on the previous two walks.

The six hourly medians of 52 candidate echoes followed the prediction with a root mean square error of **0.73 milliseconds**. A straight line fitted to these medians gave 2.71 ms and a model based on Earth’s centre with a fitted offset gave 3.00 ms. Between the last two hours the delay rose by 1.50 ms against 1.63 ms predicted, even as the distance between the two bodies continued to fall. The timing is consistent with the motion of a rotating station. A smooth drift can also fit the six points after the event. The test depends on the recording clock and assumed radio path.

**[Figure 1](paper.pdf#page=1).** Each small circle is a candidate in the fixed delay band. Orange points show hourly medians at median detection times. The green curve uses Goldstone’s changing position and a fixed offset from earlier recordings. The dashed curve uses the Moon’s distance from Earth’s centre and the offset that best fits this walk. Some detections overlap.

## 1. The changing radio path

During Apollo 17’s third moonwalk, Eugene Cernan reported his camera frame count. Robert Parker in Houston replied, “Copy, 85 for the Commander.” About two and a half seconds later, a fainter “85 for the Commander” can be heard in the [recording](https://apollojournals.org/alsj/a17/A17A1664946.mp3#t=767). The interval includes the time taken by radio waves to travel to the Moon and back. A change in distance should leave a measurable trace in that interval. [1–3]

The lunar surface system relayed the ground voice to the astronauts. Sound could pass from an earpiece to a microphone and return on the downlink. NASA reproduced this coupling in tests after Apollo 11. It offers a plausible explanation for delayed speech on later missions. The recording alone cannot establish the route of every return. [2, 3]

### 1.1 Earlier measurements

Keeports used lunar voice echoes to estimate the speed of light. Girlanda and students measured three Apollo 17 echoes about a day apart to investigate the changing Earth–Moon distance. They explicitly recognised the influence of Earth’s rotation and chose the spacing to reduce it. Their comparison used Houston’s position and discussed the additional delays introduced by the tracking network. [4, 5]

We looked for the rotational effect over several hours of a single walk. The choice of ground station matters. Houston originated the speech, but a distant antenna transmitted it to the Moon. Goldstone moved towards the Moon as the Moon climbed in the California sky. Later, the station began to move away. The Moon’s continuing approach to Earth partially offset that reversal. To predict the combined effect we used

> **Predicted delay = 2 × station-to-Moon distance / c + 69.75 ms**

The distance is from the antenna site to the Moon’s centre, and *c* is the speed of light. The constant combines ground links, the offset of the lunar site from the Moon’s centre, and other delays. We estimated it on the first two walks and held it fixed on the third. The calculation assumes a stable route with both radio legs represented by Goldstone. A change of 1 ms in the round trip corresponds to about 150 km in one-way distance. [6–8]

### 1.2 A reproducible example

Start [the Station 8 audio](https://apollojournals.org/alsj/a17/A17A1664946.mp3#t=767) at 12 min 47 s. Listen for “commander” twice. The one-second window at 12:48.5 matches most strongly at a delay of 2,538.375 ms. The nominal 60 Hz hum measures 60.44333 Hz. Multiplying the delay by 60.44333 / 60 gives **2,557.13 ms**. We predicted 2,558.78 ms at the estimated sample time. The [journal places the call at 167:07:11](https://apollojournals.org/alsj/a17/a17.sta8.html#1670711), about 270 seconds later than the file clock implies. Section 4.1 tests how much this matters.

## 2. Prediction on the third moonwalk

We fixed the analysis before retrieving the third walk’s audio. We knew the station, timeline and likely late handover. The six one-hour intervals began at 163:33:00 on the mission clock, which had been advanced by 2 h 40 min. The test ran from 22:26 UTC on 13 December to 04:26 on 14 December 1972. [1, 6, 7]

The 23 source files covered an estimated 20,004 of 21,600 seconds (92.6%) after trimming. The detector produced 301 candidates across all delays. Of these, 52 from 21 files fell in the fixed 2,500–2,620 ms interval. Each adjacent interval of the same width contained four. All 52 entered the calculation, irrespective of their distance from the prediction.

Predictions at hourly midpoints were 2,573.07, 2,566.27, 2,561.43, 2,558.78, 2,558.37 and 2,560.13 ms. We scored the same curve at the actual detection times.

**Table 1. Hourly echo delays in milliseconds**

| Start UTC | Count | Files | Observed | Predicted | Residual |
| --- | ---: | ---: | ---: | ---: | ---: |
| 22:26 | 8 | 3 | 2,572.70 | 2,572.74 | −0.04 |
| 23:26 | 14 | 4 | 2,565.51 | 2,565.30 | +0.21 |
| 00:26 | 9 | 4 | 2,561.27 | 2,561.07 | +0.21 |
| 01:26 | 5 | 4 | 2,559.28 | 2,558.78 | +0.50 |
| 02:26 | 6 | 3 | 2,559.65 | 2,558.38 | +1.27 |
| 03:26 | 10 | 4 | 2,561.15 | 2,560.02 | +1.13 |

Observed and predicted delays are separate medians at the same detection times. Residuals are observed minus predicted, computed before rounding. A file can contribute to two hours.

### 2.1 Shape and magnitude

From the first hour to the last, the measured delay shortened by 11.55 ms. The station calculation predicted 12.72 ms of shortening and the geocentric calculation predicted 7.47 ms. The six-hour series was distinctly curved. The mean of hours 1 and 6 exceeded the mean of hours 3 and 4 by 6.65 ms, close to the predicted 6.45 ms.

The observed minimum came in hour 4, one interval earlier than predicted. From hour 4 to 5 the delay rose by 0.37 ms while the station model predicted a fall of 0.40 ms. From hour 5 to 6 it rose by 1.50 ms. The station model predicted a rise of 1.63 ms and the geocentric model a fall of 1.45 ms. These six summaries cannot locate the exact turning time.

The station prediction reduced root mean square error by 73% relative to the fitted line and 76% relative to the fitted geocentric model. The error refers to six medians. Across the individual candidates the median absolute discrepancy was 0.98 ms, with 48 of 52 within 2 ms.

## 3. Extracting and testing the echoes

We decoded the Lunar Surface Journal MP3s to mono at 8 kHz. Two stages of spectral whitening reduced the influence of strong tones and persistent background sounds. Every half second we compared a one-second waveform with later passages in the same file, searching delays from 2 to just under 4 seconds. We divided the largest absolute correlation by the standard deviation of the correlations across delays. This score is a selection statistic, with no assumed probability distribution.

**[Figure 2](paper.pdf#page=4).** The example on page 2. Each bar shows the maximum score in a 5 ms interval. The peak scores 10.19. The dashed line is the fixed threshold of 5.45. The search covers the full lag axis before any comparison with the astronomical model.

### 3.1 Recording speed and sample selection

If playback is 1% too fast, a steady tone rises 1% in frequency and a delay shortens by nearly 1%. We used the hum in the archive to estimate this factor. We measured a narrow spectral peak between 54 and 66 Hz over up to eight seconds around each candidate. We required a peak more than eight times the median spectral magnitude in that band. Treating it as a nominal 60 Hz signal gave a local correction for recording speed. We estimated elapsed time from separate 15-second hum measurements and the clip’s filename. Within each file we retained the strongest qualifying peak per 15-second mission-time bin. [1, 9]

We counted all retained delays from 2,500 ms inclusive to 2,620 ms exclusive. The pre-set minimum was 30 overall, four per hour and at least three hours represented by two or more files. The target count had to be at least twice that of either adjacent control. Adjacent windows can share speech. Removing the one close pair’s later detection left 51 candidates and increased the hourly error from 0.73 to 0.76 ms.

### 3.2 Decision rule

Each hour received equal weight. We required a root mean square error at most 2.5 ms and at least 25% below both alternatives. We fitted an intercept to the geocentric medians and a line to the observed medians against median detection time. We also required shortening within 3 ms of the station prediction and an endpoint-to-middle contrast of at least 3 ms. All criteria passed. The final-hour rise was reported separately.

## 4. Calibration and alternative explanations

A change of ground station shifted the echo by roughly half a second on each of the first two walks. Those walks gave Goldstone offsets of 69.5 and 70.0 ms on a 0.5 ms grid. We fixed their mean, 69.75 ms, before opening the third recording. See the annex for the calibration.

Honeysuckle Creek lists two-way tracking from 17:08 local daylight time on day three. Its narrative suggests a handover near the goodwill rock ceremony. Parker mentions a possible switch at 169:40:44, about 15:34 local time. Our interval ends before both. The accounts may cover different operations, and the two radio legs could have used different stations. [6, 7]

### 4.1 Sensitivity to the clock and site

Without speed correction, even fitting an offset to the station curve gave 3.66 ms error. We compared 612 likely transmitter-control tones with their nominal frequencies of 2,475 or 2,525 Hz. Correction reduced the median absolute discrepancy from 19.6 to 2.7 Hz. The remaining discrepancy corresponds to about 2.8 ms over 2.56 seconds. This check cannot certify sub-millisecond accuracy. [9]

For a later check, we matched each of the 52 samples to a journal passage. Eleven passage times differ from the estimated sample time by over a minute. Moving the “commander” sample alone to the passage start gave 0.75 ms error. Substituting all passage starts moved one candidate from hour 5 to hour 6 and gave 0.73 ms. These are approximate labels for speech. Neither check changes the recorded delays or repeats selection. [1]

Could the late rise come from switching between audio clips? We revisited all 16 passages from hours 5 and 6 on a single [NASA reel, 803-AAA](https://archive.org/details/Apollo17). The archived audio ran backwards, so we reversed the samples and matched the speech. Five of six passages in hour 5 and eight of ten in hour 6 passed the echo and hum tests. For the same 13 passages, the corrected median delay rose by 1.78 ms on the reel and 1.35 ms in the original clips. The two versions may share a source and timing errors. This was a later check, not an independent replication.

Girlanda reports 2,526 ± 6 ms for “three” at 166:06:22. Our sample at 04:21.5 in the [Station 7 file](https://apollojournals.org/alsj/a17/A17A1660233.mp3#t=258) falls in the “three decimal three” passage. It gives 2,539.25 ms before speed correction and 2,563.36 ms after. The syllable and exact time marks used in the earlier measurement are uncertain. The discrepancy remains unresolved. Both studies use the same archive. [1, 5]

Omitting one file at a time gave errors of 0.57–0.89 ms. Using hour midpoints gave 0.78 ms. Using Houston’s coordinates from Girlanda with a fitted offset gave 5.02 ms. [5]

### 4.2 Scope of the result

The adjacent bands test only for a local concentration. Elsewhere, 136 candidates fell between 3,700 and 3,820 ms. Their origin remains unclear.

The station curve was fixed in advance. In a later check a quadratic fitted to the six medians achieved 0.18 ms error with three free coefficients. This illustrates how well a smooth drift could fit these points. The observed order ranked first in 720 permutations after removing geocentric motion and a constant. Serial dependence prevents interpreting that rank as a significance test.

The residuals drift upwards. A separately timed recording and independent routing log would help distinguish clock and network effects. We tested a prediction based on known rotation and station location. The data alone cannot identify the signal path or determine the length of a day.

## Annex. Evidence for the station changes

The initial Apollo 15 test found only two candidate returns on the Australian side and one on the Spanish side, below the required minimum. Its estimated switch was nearly 22 minutes late. A revised detector developed on that walk missed by about 13 minutes. We then fixed that detector for Apollo 17 and recorded the two estimates before consulting the Australian timing tables. The expected station order was known. Two clips from the first walk had been screened with an earlier detector. [6, 10]

For each of the first two Apollo 17 walks we searched over a single switch time and two constant offsets, one per station. We maximised the count within 4 ms of the model. Ties favoured the smaller total absolute error, with each error capped at 4 ms. The third walk used no such filter.

| Walk • 1972 | Matches¹ | Audio UTC | HSK² | Equal alt.³ |
| --- | ---: | ---: | ---: | ---: |
| 12 Dec / 1 | 79  +  59 | 04:26:24 | 04:25 | 03:05:14 |
| 13 Dec / 2 | 110  +  16 | 06:06:28 | 06:06 | 04:13:19 |

¹ Goldstone and Honeysuckle Creek matches within 4 ms of a fitted two-route model.  ² Honeysuckle Creek two-way times converted from Australian Eastern Daylight Time to UTC.  ³ Predicted time of equal lunar elevation at the two sites.

The estimated switch is halfway between the last matching California return and the first Australian one. The brackets were 04:23:22–04:29:25 and 06:06:12–06:06:44. The second lies within the recorded minute. The table cannot establish whether the switch fell inside those 32 seconds. Reusing the first walk’s fitted offsets on the second gave the same bracket. [6]

## Reproduction and contributions

Run `python apollo_rotation.py --rows` to repeat the scan or use `--table` for the 52 samples. Run `python apollo_echo.py 17a` for the first handover. The [reproduction guide](verification.md) covers the other walks, checksums and software. We specified the test privately without public preregistration.

Lawrence Rowland directed the research and requested the blind test. ChatGPT designed and ran the analysis and drafted this paper. Separate AI readings checked the question and calculation. Human review and independent replication remain open.

## References and primary material

1. E. M. Jones and contributors. [Apollo 17 Lunar Surface Journal](https://apollojournals.org/alsj/a17/a17.html). Radio recordings and annotated transcripts. See [Station 7](https://apollojournals.org/alsj/a17/a17.sta7.html#1660622) and [Station 8](https://apollojournals.org/alsj/a17/a17.sta8.html#1670711).
2. NASA. [Apollo 17 Press Kit](https://science.nasa.gov/wp-content/uploads/2023/09/Apollo_17.pdf#page=127) (1972). Lunar communications relay unit.
3. NASA. [Apollo 11 Mission Report](https://www.nasa.gov/wp-content/uploads/static/apollo50th/pdf/A11_MissionReport.pdf#page=295) (1969), §16.2.9. Echo during extravehicular activity.
4. D. Keeports. [Estimating the Speed of Light from Earth-Moon Communication](https://doi.org/10.1119/1.2353576). *The Physics Teacher* 44 (2006), 414–415.
5. L. Girlanda. [Echoes from the Moon](https://doi.org/10.1119/1.3098261). *American Journal of Physics* 77 (2009), 854–857. [Open text](https://arxiv.org/pdf/0903.3367#page=4).
6. H. Lindsay. [Apollo 17](https://www.honeysucklecreek.net/msfn_missions/Apollo_17_mission/hl_apollo_17.html). Honeysuckle Creek tracking history, 12–14 December. See also [EVA 3 close-out](https://apollojournals.org/alsj/a17/a17.clsout3.html#1694044).
7. NASA SP-4029. [Apollo 17 timeline](https://www.nasa.gov/wp-content/uploads/static/history/SP-4029/Apollo_17i_Timeline.htm). Mission clock adjustment and surface activity times.
8. B. Rhodes. [PyEphem reference](https://rhodesmill.org/pyephem/quick.html). Observer at 35.425° N, 116.89° W, elevation 1,000 m. Lunar distance in AU.
9. Apollo Lunar Surface Journal. [Quindar tones](https://apollojournals.org/alsj/quindar.html). Transmitter keying and frequencies.
10. H. Lindsay. [Apollo 15](https://www.honeysucklecreek.net/msfn_missions/Apollo_15_mission/hl_Apollo15.html), 31 July 1971 tracking table. [Apollo 15 Lunar Surface Journal](https://apollojournals.org/alsj/a15/a15.html).
