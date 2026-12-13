# run2387: does the slot exclusion give a three-body term?

## Searched first
CRY-NEW-173 (the Tjon line misses: something must cost He-4 more than the triton beyond pairs; a repulsive three-body
term would, 4 triples against 1), CRY-NEW-170 (no three disjoint slots; one pair splits 54, 42, 30 w at b = 0, 1, 2),
matter.seesaws.ground_pull. The day product is quadratic (pairs only) and E8 has no cubic invariant, so a three-body
term can come only from the exclusion or the walk.
## What is tested
For A = 3 and 4: the many-body ground split (ground_pull x number of pairs) against the sum of each pair at its own
best for its slot relation. The shortfall, per triple and per pair.
## Prediction
F1. The shortfall scales with the triples (repulsive three-body term): per triple equal in t and He-4.

## Results (out.txt)
Shortfall: A = 3: 46.4275 w (15.4758 per pair, 46.43 per triple); A = 4: 92.8550 w (15.4758 per pair, 23.21 per triple).
F1 FAILED: the shortfall is exactly per pair; the slot exclusion gives no three-body term. With the day product
quadratic and no cubic invariant of E8, no three-body term comes from the structure as it stands.

## Second question (no new solve): the unit
With a neighbour pull the walk's curve B(He-4)/kappa against B(t)/kappa is universal; kappa = m c^2/(4 n^2/... ) comes
from n = raster_unit_in_compton (6): kappa = 3 m c^2/(2 n^2). A different n rescales the curve in MeV.
U1 (prediction): some n puts the measured pair on the curve; it is not a whole number near 6. (Light ignored in the
scaling: it is 0.7 MeV of 28 and scales as 1/n, not 1/n^2.)
U1 result: the rescaled curve meets the measured pair at kappa = 30.56 MeV = m c^2/30.72 (n = 6.79, x_d = 0.919);
the deuteron there 2.332 MeV (+4.8 per cent). Not a whole n (U1 held as stated), but kappa is near m c^2/30, the day:
a reading formed after seeing the number.
## Direct check (prediction before running)
U2. At kappa = m c^2/30 (n^2 = 45), with the light at that unit and x set so the triton is 8.48: He-4 within 1 per
    cent of 28.30 and the deuteron near 2.33 (+5 per cent).
U2 result (direct, day_unit.py): kappa = m c^2/30 = 31.297 MeV, light unit 1.0214 MeV, x_d = 0.91431 set by the triton:
    d 2.323 (2.225, +4.4%)  t 8.482 (set)  He-3 7.889 (7.718, +2.2%)  He-4 28.380 (28.296, +0.30%)
U2 HELD: He-4 within 0.3 per cent once the triton is right, the deuteron +4.4 per cent as the rescaling said.
At the unit of 30 the walk's Tjon line passes through the measured pair: the unit, not the strength, was off.
What it does not fix: He-3 is now over-bound (the t - He-3 gap 0.593 MeV against 0.764 measured: the light is weaker
at the larger unit u = sqrt45 hbar/(m c) = 3 sqrt5 hbar/(m c)), and the deuteron is 4.4 per cent over.
Readings formed after the numbers: kappa = m c^2/30 (one over the day); x_d = 0.91431 is within 2e-5 of 32/35
(a guide only: the root was solved to 1e-5 against the measured triton).
