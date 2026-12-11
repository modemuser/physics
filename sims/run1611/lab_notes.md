# Run 1611: mass shells of the walk with no coin

Date: 30 Nov 2026. Discovery, one round. Floats (numpy); nothing exact.

## Searched first

`registry.py find` and `seen.py` on: bounce / every / ticks / coin; effective / angle / dispersion / dwell;
mass / shell / walk / turn; dwell / stub / mass; dispersion / coin / angle. Found:

- CRY-064, CRY-089 (proven): the kept 8D walk `W_8d(k, mu, th_s, th_m)` has free angles.
- CRY-384, 385, 386 (computed, runs 1576 to 1578): walks with the machine's own step and no coin matrix.
  Run 1577's stored results list small band gaps (0.005 to 0.16).
- CRY-398 (proven): the dwell law sin E = cos(theta) sin E_0.
- Old map, a guide only: BOD-005, 006, 008, 010 (mass angle a quarter turn over n; mass is how often a body bounces).

## What is tested and why

Whether the bare machine gives small turn angles with nothing tuned. On run 1577's E10 walk
(step `U_D10`, order 31; the three bindings of the reading bit, all three run) every avoided
crossing of two bands is located (6001 points of k in [0, pi], then refined), and the two-band
mass shell `omega = omega* + u q +- sqrt(m^2 + c^2 q^2)` is tested in windows of 1, 3, 5, 10 widths
(width = m/c).

## Put in

Only what run 1577 puts in: E8 to E10, the line walked on, the binding of the reading bit to a
built-in sign, the l2 norm. The words mass, speed and shell are readings.

## By hand, before the run

Grouping K ticks multiplies every phase by K, so nothing gets lighter. A mixer applied once every
n ticks is the same walk on a net n times coarser. So a small angle can only come from two bands
nearly touching.

## Predictions (written before running)

1. Each avoided crossing fits a mass shell to better than 1% within five widths.
2. The speed c is not the same from crossing to crossing, and the shells drift (u not nought).
3. Each binding has at least three avoided crossings with gap below 0.05; the gaps are not whole
   multiples of a 31st of a turn.

## Results (16.8 s)

Distinct avoided crossings with gap below 0.10 (each appears four times, at k*, pi - k* and both
shifted by pi/2):

| binding | gap (2m) | m in 31sts of a turn | u | c | error in 1 / 3 / 5 widths |
|---|---|---|---|---|---|
| 5a | 0.0311 | 0.077 | -0.019 | 0.327 | 0.2% / 3% / 9% |
| 5a | 0.0772 | 0.190 | -0.028 | 0.333 | 2% / 19% / 53% |
| 5a | 0.0873 | 0.215 | +0.014 | 0.359 | 3% / 29% / 56% |
| 5b | 0.0299 | 0.074 | -0.055 | 0.371 | 0.8% / 5% / 12% |
| 5b | 0.0343 | 0.085 | -0.109 | 0.285 | 2% / 14% / 31% |
| 5b | 0.0809 | 0.200 | +0.129 | 0.191 | 9% / 25% / 48% |
| 5c | 0.0377 | 0.093 | +0.090 | 0.336 | 0.3% / 3% / 9% |
| 5c | 0.0469 | 0.116 | +0.026 | 0.367 | 0.5% / 5% / 13% |

True crossings (gap below 1e-7 after refining): 1, 1 and 33.

- Prediction 1 FAILED. The shell holds to 1% only within about one width; at five widths it is off
  by 9% to 50%.
- Prediction 2 held. c runs from 0.19 to 0.37; every shell drifts.
- Prediction 3 held by count of places (4, 8, 8) but these are only 1, 2 and 2 distinct crossings,
  each repeated four times. The gaps are not whole multiples of a 31st of a turn.

## Slips

- Before the run I read run 1577's stored "min nonzero gap" of 0.005 as light masses. Refined, the
  smallest avoided gap is 0.030; the 0.005 values were true crossings sampled off centre on its
  401-point grid.
- The finder also lists local minima of the gap near k = pi/4 in binding 5c with c = 0 (gaps
  pi/12 and pi/6 there). They are not avoided crossings and are left out of the table.
- Some large errors at 5 and 10 widths come from a third band arriving, not from the pair itself.

## Limits

- One line only. The walk on all 240 translations (run 1578, test 6c) has one speed, 1, in every
  direction; it was not combined with the machine's inner step here.
- E9 (order 30) and E11 (order 264) not run.
- Floats; no gap identified as an exact number.

## Reading

On a line the bare machine does give mass shells with nothing tuned, but they are few, narrow,
and each has its own speed. A free small angle does not come out of this walk as it stands.
