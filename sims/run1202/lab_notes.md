# Run 1202: the wall's weight exp(-2 pi w/g) from the pull on a line, on whole ticks

24 Nov 2026.

## Set-up
Reader gains rapidity g a tick. Signal of one sense of turning with pitch w e^{-g n} at tick n
(pitch w at tick 0), phase = running sum. Smooth window: opens over the first 45% of the 'blue'
e-foldings traced back, closes smoothly between 8/g and 250/g. Parts at the reader's steady
pitches +w and -w; ratio of sizes squared against exp(-2 pi w/g).

## Predictions
 W1 ratio = exp(-2 pi w/g) on fine ticks.
 W2 fails when the traced-back pitch passes half a turn a tick.
 W3 a plain number going up and down: ratio one, exactly.

## Results
 W1 HELD: 2.0781e-01 / 2.0788e-01, 4.3214e-02 / same, 1.8674e-03 / same, 8.0699e-05 / 8.0700e-05,
    3.4874e-06 / 3.4873e-06 for w/g = 0.25 .. 2; alike for blue = 6, 8, 10.
 W2 FAILED as predicted: with blue = 10 the ratio holds up to highest pitch 1.4 turns a tick,
    then 0.98 and 0.49 of the weight at 3.5 and 10.5 turns; with blue = 6 it holds (1.0000,
    0.9997) for g up to 2e-2. The weight is made near where the pitches agree.
 W3 HELD: 1.000000000000.
 Passes 1 and 2 were wrong: late end of the window kinked, then too near (ratio/weight 1.04 at
 late = 45/g, 0.9986 at 70/g, 1.0002 at 100/g for w/g = 1).

## Limits
The pitch law and the sense of turning are put in. The integral is the textbook's. Nothing here
is a box or a wall of cells: one reader on one line.
