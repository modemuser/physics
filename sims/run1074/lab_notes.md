# Run 1074: where the remainder of the energy comes from (19 Nov 2026)

Why: run 1073 (three dimensions): energy of body and field constant to 2e-4 of what moves, a slow rise; run 1072
(one dimension): 5e-7, no drift. Track it down, and keep in mind that it may be something real.

Hypothesis A (my reading of the body's energy): -arg <psi(t)|psi(t+1)> is the phase of a sum over the body's
momenta. With kappa_n the cumulants of its energies, arg <exp(-ikH)> = -k kappa_1 + k^3 kappa_3/6 - ..., so the
one-step phase is off the mean energy by kappa_3/6, the lopsidedness of the spread, which is larger for a
narrower packet (1D run: mass x width 8; 3D run: 2.1). A better reading: with p1 = -arg <psi(t)|psi(t+1)> and
p2 = -arg <psi(t)|psi(t+2)>, (8 p1 - p2)/6 removes kappa_3.
Hypothesis B: the remainder is in the model.

Setup: run 1072's one-dimensional run (g = 3e-7, 3000 steps, counted at one instant), m = 0.2, widths 40, 20, 10
(mass x width 8, 4, 2), each with the two readings.

Predictions, before the run (if A):
- K1. One-step reading: the largest change of the total, over the body's change, grows from 5e-7 (width 40) to
  about 1e-5 (width 20) and 1e-4 (width 10).
- K2. Two-step reading: at least ten times smaller than the one-step reading for width 10.
If the remainder does not depend on the width, or the better reading does not help: B.

## Results (one dimension)

| width | mass x width | one-step reading: largest change of the total / body's change | two-step reading | the readings differ by |
|---|---|---|---|---|
| 40 | 8 | 3.9e-7 | 4.0e-5 | 1.2e-8 |
| 20 | 4 | 4.9e-6 | 1.9e-5 | 3.3e-8 |
| 10 | 2 | 2.0e-4 | 1.2e-5 | 1.4e-6 |

- K1 held: 3.9e-7, 4.9e-6, 2.0e-4. The last is the 1.9e-4 of run 1073 (three dimensions, mass x width 2.1).
- K2 held: sixteen times smaller for width 10.
- The two-step reading has a floor of 1e-5 to 4e-5 (1e-9 to 4e-9 in absolute size) and is worse than the
  one-step reading for the wide body. I pair the overlap over steps t-1..t+1 with the mean of the two one-step
  phases and the mean of the field terms around step t; that pairing is crude.
- So hypothesis A: the remainder is my reading of the body's energy (the phase of a sum over its momenta is off
  the mean energy by the third cumulant over six), not the model. No sign of B in these numbers.

Second part: run 1073 again with the two-step reading (`energy3d1074.py`). Prediction: the remainder falls from
1.9e-4 to about 1e-5 of the body's change, and the slow rise goes.

## Second part, result (three dimensions, run 1073's setup, 80 steps)

FAILED. One-step reading: the total changes by 3.5e-8, 9.5e-5 of the body's change (slow rise: -9e-9, +7e-9,
+2.1e-8, +3.0e-8, +3.4e-8). Two-step reading: 7.3e-7, 2.0e-3 of the body's change: twenty times WORSE, with a
swing of +6.6e-7 in the first ten steps settling to about +2e-7. The readings differ by 5.4e-6 on average.

Why I think this test does not decide (not checked): my pairing of the two-step overlap with the means of the
neighbouring one-step phases and field terms has an error of the size of the second difference in time of
those terms. Here the body's energy changes by 3.7e-4 within about 30 steps (coupling 0.3), a second difference
of about 4e-7 per step squared: the size of the swing. In the one-dimensional run things change a hundred times
more slowly and the same pairing had a floor of 1e-9 to 4e-9.

What stands: in one dimension the remainder of the one-step reading grows with the narrowness of the body as
the third cumulant says, and equals the three-dimensional remainder at the same mass x width. The slow rise in
three dimensions is 0.6% of the mean difference between the readings (3.4e-8 of 5.4e-6), and the field under
the body changes by 50% in that run. What does not stand: a direct confirmation in three dimensions.

A clean test would not read the body's energy off overlaps at all: on a small one-dimensional lattice the step
of each tick can be diagonalised, and the body's energy taken as the mean of the step's own phases over the
body's parts. Then what is left can only be the term in the count that compares the amount at a tick boundary
with the mean of the two ticks around it: second order in time, and real if it is there.
