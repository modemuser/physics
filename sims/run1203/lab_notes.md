# Run 1203: the tick's own turn as the signal for the wall's weight

24 Nov 2026. Complex time gives a turn once a tick for free; the tower has a third of a tick.

## Set-up
Outside turns once a tick. Reader at rest until tick 0, then gains rapidity g = 2e-3 a tick, so it
gets e^{-g t} of a turn a tick. Read s times a tick (s = 1, 2, 3, 4). Smooth window from 20/g before
to 250/g after. Parts at the reader's pitches +w, -w; ratio of sizes squared.

## Predictions
 T1 whole ticks: fails (a turn just short of full reads as a small turn backwards); about w over a turn.
 T2 thirds: exp(-2 pi w/g).   T3 halves: also, once the reader moves.

## Results
 T1 HELD in kind: 0.498, 0.227, 0.062, 0.159 for w/g = 0.5, 1, 1.5, 2; my size estimate was wrong.
 T2 HELD: 4.3212e-02, 1.8674e-03, 8.0699e-05, 3.4872e-06 (weight 4.3214e-02, 1.8674e-03,
    8.0700e-05, 3.4873e-06); g = 5e-4, 2e-3, 1e-2 alike at w/g = 1.
 T3 HELD: halves and quarters the same to 4-5 figures.

## Limits
The pitch law (R10's gain for ever) is put in. Readings between ticks are assumed possible.
