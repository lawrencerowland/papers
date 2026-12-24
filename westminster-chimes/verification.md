# Checking the Westminster estimates

[Paper](paper.pdf) · [Reading copy](paper.md) · [Broadcast table](broadcasts.csv) · [Edition checksums](../SHA256SUMS)

## What exactly have we established?

**What temperature did the chimes predict?** The target was the [mean of six hourly readings](paper.md#broadcasts-and-station-observations) at St James’s Park ending at broadcast time. If those readings were 10, 10, 10, 10, 10 and 16°C, the target would be 11°C. A thermometer read at the final hour would show 16°C.

The [calculation](verify.py) gives 0.65°C mean absolute error on 190 usable broadcasts out of 448 held out. The result leaves accuracy on the excluded recordings unknown.

## Repeating the calculation

Run the following command in this folder with Python 3.10 or later. The main calculation needs only [verify.py](verify.py) and the broadcast table. NumPy adds the optional interval from 5,000 resamples of seven-day blocks with the calibration held fixed.

```sh
python3 verify.py
```

## Expected results

| Test | Result |
| --- | --- |
| Development | 18 of 25 openings contributed to calibration |
| Held out before repairs | 448 attempts, 447 decoded, 203 passed the sound tests, 190 with complete weather on 119 UTC dates |
| Mean absolute error | 0.65136°C overall, 0.42438°C at 18:00 and 0.86445°C at midnight, London time |
| Within one degree | 155 of 190 |
| Seven-day block interval | 0.53–0.79°C for the mean absolute error |
| Same 180 records | Chimes 0.65°C, previous day 1.96°C, seasonal median 2.76°C |
| Weather a week earlier | 3.69°C error on 181 matched records |
| Repair period | 2 of 130 openings passed the sound tests |

Estimation concerns the mean of the six hourly readings ending at the broadcast hour. Coverage varies across months and programme times. A reused recording can carry the sound of an earlier day.

## How to read the 603 rows

Each `archive_id` identifies a [BBC Radio 4 item at the Internet Archive](https://archive.org/details/Radio-BBC-Radio-4-FM). Append the identifier to `https://archive.org/embed/`. The date and time in the identifier are UTC. The programme name distinguishes the London evening and midnight broadcasts. The first seven days of January and June 2017 UTC were the development periods. The repair period starts at 11:00 UTC on 21 August 2017.

The 16 columns ending in `_Hz` contain measured resonance frequencies. A blank means that a peak failed a quality criterion or the recording was unavailable. The retained peaks are clear of the search edges, at least −55 dB in level and at least 14 dB above the local background. The melody score must reach 7 and at least eight peaks must qualify. The calibration uses the median of log frequency plus 0.000168 times temperature for each resonance across qualifying development recordings. A test estimate takes the median implied temperature across its accepted resonances. The [calculation](verify.py) rebuilds these references from the table.

The weather columns are in °C. Use NOAA’s [Integrated Surface Database](https://www.ncei.noaa.gov/products/land-based-station/integrated-surface-database) files for St James’s Park, including [2016](https://www.ncei.noaa.gov/pub/data/noaa/2016/037700-99999-2016.gz) and [2017](https://www.ncei.noaa.gov/pub/data/noaa/2017/037700-99999-2017.gz). Take on-the-hour FM-12 air temperatures with quality code 1, discard missing values and average duplicates. Require all six hours for `park_6h_C`. The previous-day and week-earlier columns use the same UTC hour. The seasonal comparator takes the median of available six-hour means in 2010–2015 within 15 calendar days of the date at the same UTC hour, wrapping across New Year on a leap-year calendar.

## Re-measure a broadcast

With NumPy, SciPy and FFmpeg installed, supply a local MP3 of the [5 December 2016 evening news](https://archive.org/embed/BBC_Radio_4_FM_20161205_180000_Six_OClock_News). The [single-recording check](measure.py) reads up to 800,000 opening bytes and prints the digest, accepted peaks and temperature. A dash reads the MP3 from standard input.

```sh
python3 measure.py opening.mp3
```

For the study encoding, the opening SHA-256 was `2423d1cd13b5e67fdbe545ae6635cae05b4314f541deabdf4cdb3666f261eafa`. We recovered 16 peaks, including 1,018.607679 Hz. The estimate was 6.75°C against 6.88°C at the park. A different encoding or decoder may alter the result. See [Table 2](paper.pdf#page=2) for the unusable broadcast the next day.

## Later tests

[The additional checks](Bell-checks.py) include the derived London and Turin measurements. With NumPy, the first command runs offline. The second also uses SciPy, FFmpeg, FFprobe and public archive access to test the historical recordings and the repeated passage.

```sh
python3 Bell-checks.py
python3 Bell-checks.py --historical --replay
```

Only seven of the required eight London sequences qualified. The Heathrow search recovered the seven start dates. The Turin test gave a mean absolute error of 10.09°C. Neither historical transfer established an absolute temperature. The broad-band correlation for the 2017 and 2026 passage was 0.9967.

The code rescores measurements with the dates now known. Repeating the original masking or the complete audio extraction would require the source recordings and a new protocol. The table omits rejected spectra and does not cover every secondary comparison in the paper. No audio is distributed here. Rights in the original recordings remain with their holders.
