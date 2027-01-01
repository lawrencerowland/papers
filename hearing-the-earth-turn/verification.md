# Reproducing the Apollo 17 test

[Paper](paper.pdf) · [Searchable text and sources](paper.md) · [Timing table](echoes.csv)

## What exactly have we established?

**Can we hear the Earth turning in the echoes on Apollo 17 moonwalk radio recordings?** The repeated speech is audible. The evidence for rotation comes from measuring how the gap changes. We assumed a stable radio path represented by Goldstone on both legs and a usable 60 Hz recording reference.

**A separating case.** Between hours 5 and 6 the distance between the centres of Earth and Moon was still shrinking. That alone predicts a 1.45 ms fall in delay. The rotating California station predicts a 1.63 ms rise. We observed a 1.50 ms rise. In the preceding pair the prediction fell 0.40 ms while the observations rose 0.37 ms. The minimum came one bin early. The final pair was a diagnostic, separate from the pass criteria.

**Result and limit.** The [calculation](apollo_rotation.py) scored a fixed physical prediction against six hourly medians. We specified the test privately before retrieving the third walk’s audio. The record at the top of the script is the retained plan. There was no public preregistration. A three-coefficient quadratic fitted afterwards achieves 0.18 ms error. These six points alone cannot exclude clock drift, identify both radio legs or establish an independent rotation rate.

**Review.** The comparison with the opening question was retrospective. One fresh AI reader saw the question and sources and identified the geocentric alternative. Another used the code and the 301 candidate rows without the manuscript and recovered the score and early minimum. The quadratic and passage-time checks were added later. Independent human review and replication remain open. A separately timed recording and a station routing log would test the crucial assumptions.

**Later check.** ChatGPT [remeasured the final two hours on a single archive reel](#later-check-the-last-two-hours-on-one-archive-reel) using the original speech windows. The rise persists, but the two recordings may share an earlier source. Independent review of this comparison remains open.

## A single exchange

Open [the Station 8 recording](https://apollojournals.org/alsj/a17/A17A1664946.mp3#t=767) at **12:47** and listen for “commander” twice. The one-second window beginning 768.5 seconds into the file gave a peak score of 10.19 at 2,538.375 ms. Multiplying by 60.44333 / 60 gives 2,557.13 ms. The [journal entry](https://apollojournals.org/alsj/a17/a17.sta8.html#1670711) is about 270 seconds later than the inferred file time.

## Check the numbers offline

Run these commands in this directory with Python 3.12. Install the packages once in a virtual environment. The calculation uses local ephemerides and needs no network access after installation.

```sh
python -m pip install numpy==2.3.5 scipy==1.17.0 ephem==4.2.1
python apollo_rotation.py --table
```

[echoes.csv](echoes.csv) contains the original 52 candidates in the target band. Each row identifies the source filename, start of the window in that file in seconds, estimated mission time in seconds, raw lag in milliseconds, hum frequency in Hz, corrected lag in milliseconds and an approximate journal passage time. Tiny differences in the last decimal arise from rounding the frequency for display.

The clock uses the mission’s 2 h 40 min adjustment. Add mission seconds to **7 December 1972, 02:53 UTC**. Divide the interval beginning at 163:33:00 mission time into six hours. For each hour take the median corrected delay and, separately, the median of the predictions at those same sample times. Weight all six differences equally.

| Check | Expected result |
| --- | --- |
| Counts by hour | 8, 14, 9, 5, 6, 10 |
| Root mean square error, Goldstone | 0.7342 ms |
| Earth centre with fitted offset / fitted line | 3.0037 / 2.7099 ms |
| Evaluation at hour midpoints | 0.7845 ms |
| Move only the “commander” sample to the journal time | 0.7479 ms |
| Move all samples to journal passage starts | 0.7324 ms |

Passage starts were matched by listening and reading the [transcript](https://apollojournals.org/alsj/a17/a17.html). They identify stretches of speech and can include overlapping voices. Eleven differ from the file estimates by over a minute. Only the passage at 168:33:22 changes hour. This check holds the selected delays fixed. It cannot recover missing audio or verify every speaker.

## Repeat the detection from the recordings

Install FFmpeg on the command path (tested with 7.1.6). The scripts download public Lunar Surface Journal MP3s into memory and check the first 16 hexadecimal digits of each SHA-256 digest. To use identical local files, set `APOLLO_AUDIO` to the directory containing them with their original names. The scripts contain the filenames, source URLs and digest prefixes.

```sh
python apollo_rotation.py --rows
```

This reads 23 files (about 40 MiB). The detector runs before it reads the CSV. Each printed row gives the filename, estimated mission clock, file seconds, score, raw lag, hum frequency and corrected lag. The script checks the resulting 52 rows against the supplied table after scoring. Different decoders can change borderline peaks. Inspect the output if that check fails.

Expect 20,004.3 seconds of estimated coverage and 301 candidates. The three adjoining 120 ms bands beginning at 2,380 ms contain **4, 52 and 4** candidates. All seven criteria pass. The band comparison is local. For example, 136 other candidates lie between 3,700 and 3,820 ms. The hourly error is 0.73 ms. The largest individual discrepancy is 2.81 ms. Omitting one contributing file at a time gives 0.57–0.89 ms. The order comparison over 720 permutations is descriptive because the observations share a clock.

## Rebuild the calibration and the failed transfer

The [handover script](apollo_echo.py) uses separate recordings from the first two Apollo 17 walks and Apollo 15. These 80 files total about 144 MiB. Running both Apollo 15 commands downloads the same 27 files twice unless cached locally.

```sh
python apollo_echo.py 17a
python apollo_echo.py 17b
python apollo_echo.py 15
python apollo_echo.py 15 --diagnostic
```

The first two results give Goldstone offsets of 69.5 and 70.0 ms. Their mean, 69.75 ms, was fixed for the third walk. The inferred handovers at 04:26:24 and 06:06:28 UTC can be compared with the [Australian tracking history](https://www.honeysucklecreek.net/msfn_missions/Apollo_17_mission/hl_apollo_17.html) at 04:25 and 06:06. The table has minute precision. The second entry cannot verify a 32-second bracket.

The original [Apollo 15](https://www.honeysucklecreek.net/msfn_missions/Apollo_15_mission/hl_Apollo15.html) test failed. It gave two matches before the switch and one after, with a midpoint of 15:14:44 UTC against 14:53. The detector revised on that walk gave 15:05:56. Apollo 15 was development data for the later method.

## Later check: the last two hours on one archive reel

Could the late rise come from switching between audio clips? We located the same speech on [NASA’s Apollo 17 reel 803-AAA](https://archive.org/details/Apollo17) ([catalogue, p. 25](https://www.apollojournals.org/alsj/NASA-Audio-Archive_Digital-Audio-File_Metadata.pdf#page=25)). The sampled portions of the WAV play backwards. We reversed the samples and aligned the direct speech, without using the return lag or station prediction for alignment. We retained the original hour assignments, not the approximate journal passage times.

All 16 speech windows were found. On the WAV, 5 of 6 and 8 of 10 passed the original peak, hum and delay cutoffs. The change is the median in hour 6 minus the median in hour 5, not a median of paired differences.

| Audio and selection | Hour 5 (ms) | Hour 6 (ms) | Change (ms) |
| --- | ---: | ---: | ---: |
| Journal MP3s, original 16 | 2559.655 | 2561.151 | +1.496 |
| Journal MP3s, same 13 as WAV | 2559.804 | 2561.151 | +1.347 |
| Reel WAV, 13 passing | 2559.706 | 2561.489 | +1.783 |
| Reel WAV, same 13 before speed correction | 2544.875 | 2545.750 | +0.875 |

The original +1.63 ms prediction applies to the original sample. This was a later check of the direction of the change, not a new blind test of that prediction. Differences were calculated before rounding, using the original Journal values in [echoes.csv](echoes.csv). We did not rescan the entire reel or verify continuous coverage. The two versions could carry errors from a shared recording.

### Replay

[All 16 measurements](803-AAA.csv) are in the order of the last 16 rows of [echoes.csv](echoes.csv). Target numbers start at 0. Targets 0–5 belong to hour 5. Targets 3, 8 and 14 failed the peak threshold; target 14 also peaked outside the delay band. Target 3 scored 5.447237, below 5.45 before rounding.

For each offset T in wav_reverse_from_s, set S = round(T) − 9. Read 14 seconds from the [original WAV](https://archive.org/download/Apollo17/803-AAA.wav) at byte 1024 + S × 288000 (signed 24-bit little-endian stereo, 48000 Hz). Resample to 8000 Hz stereo using FFmpeg (float32), reverse the order of frames, then average the channels. These short extracts give a different filter context from whole clips. For this mono array x, use the functions in [apollo_rotation.py](apollo_rotation.py):

```python
k = round((S + 14 - T) * 8000)
_, raw_ms, peak = peaky(narrow(x)[k:k + 40000])[0]
hz, ratio = tone(x[k - 16000:k + 48000], 60, 6)
delay = raw_ms * hz / 60
keep = peak >= 5.45 and ratio > 8 and 2500 <= delay < 2620
```

The signed correlation of the direct speech is speech_r. Displayed precision locates the windows; it is not measurement accuracy. Testing each channel separately gave rises of 1.69 and 1.79 ms. Shifting the windows by ±10 or ±50 ms gave rises between 1.70 and 1.93 ms. Using quindar(x), the median discrepancy between candidate control tones and the hum, expressed as 2560 × (measured frequency / nominal frequency − local hum / 60), was +2.46 ms for 10 tones in hour 5 and +1.33 ms for 12 tones in hour 6. Those discrepancies matter at this scale. The tones do not establish an independent clock.
