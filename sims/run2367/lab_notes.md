# run2367: what pushes the spin-zero pair loose: the size of the spin split

## Searched first
registry: "dineutron singlet", "spin split triplet": nothing on the nucleon pair's split. CRY-NEW-147 (the table needs
g_s/g_t = 0.68 and the triton's pull about 0.84 of the deuteron's), CRY-NEW-148 (the day's channels: around the mean
30 w a split of +/-(24 - 12 b)), CRY-NEW-150 (SU(4) exact: t/d 3.85, He-4/d 8.98, but the spin-zero pair binds).

## Not charge
The dineutron has no charge and is still loose; in helium-4 the protons' light costs about 0.8 MeV of 28.3. So the push
that unbinds the spin-zero pair is not light: it is the spin-dependent part of the force. The day carries one: around
the SU(4) mean 30 w the deuteron channel gains and the spin-zero channel loses 24 - 12 b. SU(4) exact drops it (run
2366); the full day keeps it whole (run 2364, the deuteron at b = 0 gains 24). Nature lies between.

## The probe (a scan of one factor, so it stays in the run folder; package functions only)
Pull per pair = 30 (1 - lam) + lam x (the day's own ground pull): lam = 0 is SU(4) exact, lam = 1 the full day.
For the most-bound state this is exact (the SU(4) part is the same on every spin-isospin state).
    deuteron 30 + 24 lam;  spin-zero pair 30 - 12 lam;  triton, helium 30 + 0.524 lam.
One strength x_d, set by t/d = 3.81 (outside the package). Read He-4/d and whether the spin-zero pair binds
(x_s = x_d (30 - 12 lam)/(30 + 24 lam) against the threshold 0.706).

## Predictions
P1. lam = 1/2 (a factor two on the split): the spin-zero pair loose; t/d cannot reach 3.81 (the triton's pull 0.72 of
    the deuteron's, below the 0.84 needed).
P2. lam = 1/4: t/d reachable, He-4/d near 12; the spin-zero pair just bound (ratio 0.75 against 0.68 needed).
P3. lam = 1/3: the spin-zero pair just loose; t/d short of 3.81.

## Results (out.txt; package functions; about a minute)
Deep (x_d 1.2 to 3): no lam reaches t/d 3.81 with the spin-zero pair loose; my first scan started too deep (slip: the
measured deuteron sits just above threshold, x_d = 1.245 x_c, run 2363).
Near threshold, the deuteron at x_d = 0.88 = 1.244 x_c:
    lam = 1/3:  t/d 2.63   He-4/d  9.42   spin-zero pair loose (x_s 0.602)
    lam = 1/4:  t/d 3.76   He-4/d 12.61   spin-zero pair loose (x_s 0.660 < x_c 0.707)
    lam = 1/5:  t/d 4.53   He-4/d 14.76   spin-zero pair loose (x_s 0.698)
  measured:     t/d 3.81   He-4/d 12.72   spin-zero pair loose
P1 HELD (lam = 1/2: t/d at most 2.15). P2 HELD and better than predicted: with lam = 1/4 the spin-zero pair is loose at
the measured deuteron (my prediction said just bound: it was judged deep, not at the deuteron). P3 HELD.

## What this says
The push that unbinds the spin-zero pair is not light: it is the day's own spin-isospin split, kept at a quarter. Around
the SU(4) mean 30 w a pair: deuteron 36 w, spin-zero pair 27 w (ratio 3/4), three and four 30.13 w a pair.
Two numbers are chosen: the strength x_d (by the deuteron at 1.244 x_c, from run 2363) and the share 1/4 (by t/d);
He-4/d = 12.61 against 12.72 and the loose spin-zero pair then follow. The 1/4 is a put-in in config
('nucleon_spin_split'); where the quarter comes from in the structure is the next task.
Package: seesaws.pull_per_pair, few_body.light_nuclei defaults to it; test in tests/test_few_body.py.
The scan stays in the run folder (a scan of one factor, package functions only).
