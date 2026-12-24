# Run 2860: the electron's frames placed on the walk

## Searched first

ONE-589 to ONE-593 (this branch); ONE-574 (the tick on the links); CRY-2093 (the walk's spin-one
triple points and flat bands); CRY-831 (a day is not thirty steps of the walk).

## Tested, and why

The owner: the electron, like light, needs two frames to be part of the seesaw; build the
placement that puts the machine's frames on the walk's readings. The placement: the period of a frame's landing
under the tick picks the walk's sector of the same period. Put in, counted: the step keeps step in parity with the tick.

## Predicted before running

The periods: left electron and neutrino 2, right electron 1 (held). The phase-pi
sector: one spin-one-half doublet and a singlet, so the period-2 electron would land on one copy and give 2 n^2.
FAILED: the phase-pi sector is spin one (J^2 = 1/2 on all three states).

## Results

In the record (ONE-594).

**Failed prediction, a target that passed for the wrong reason, and a test restated.** The first module counted the
phase-pi sector's two positive states and the 2 n^2 target passed (TargetReached), but those two states are the
helicities +-1 of a spin-one band, not an electron's two spin states; the count did not check spin. The module now
reads each sector's spin, the spin test states spin one, and 2 n^2 stays an expected failure. All before any commit.

## Slips

None recorded at the time.

## Limits

One momentum and mass for the massive counts; the spin from first-order generators at rest.
