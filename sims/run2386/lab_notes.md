# run2386: the Tjon line of the walk's pull

## Searched first
CRY-NEW-172 (He-4 converged near 30.4 MeV without light at R2 = 16; about 5 per cent over-bound), CRY-NEW-169 (the
ratios t/d, He-4/d), CRY-NEW-170 (one pull per pair for A = 3, 4), CRY-NEW-171 (x_d = 7/8 read off the deuteron).
The Tjon line (published, from memory): any short-range two-body pull puts B(t) and B(He-4) on one curve as its
strength varies; measured point B(t) = 8.482, B(He-4) = 28.296 MeV.

## What is tested
The strength x_d only, at 0.80, 0.85, 7/8, 0.95, 1 (x_3 = x_4 = x_d * 30.131/36): d (R2 = 400), t (R2 = 50), He-4
(R2 = 16) with its light (light_per_unit * mean_inverse_distance). Nothing else changes.
## Predictions
T1. The walk's curve misses the measured point: where B(t) = 8.48, B(He-4) is about 5 per cent above 28.3. Then no
    strength fixes He-4 and the shape of the pull (neighbours only, unit u) is what is off.
T2. At x_d = 1 the deuteron is bound by about 4 MeV and the triton by about 12 (far too much): 1 is not the strength
    at this unit.

## Results (out.txt)
x_d:  0.80   0.85   7/8    0.95   1.00
d     1.063  1.784  2.196  3.603  4.665
t     4.425  6.967  8.334  12.776 15.986
He-4  19.288 26.131 29.711 41.113 49.257   (with light, R2 = 16)
Near the measured triton the curve is B(He-4) = 2.6 B(t) + 8 MeV: at B(t) = 8.482 it gives 30.1 MeV (measured 28.296,
+6 per cent); the strength that gives He-4 its measured value leaves the triton near 7.8 MeV (-8 per cent).
T1 HELD: the measured pair lies off the walk's Tjon line; no strength fixes both, 7/8 or 1 or between.
T2 HELD in kind: at x_d = 1 the deuteron is 4.67 MeV and the triton 16.0 (predicted about 4 and 12).
Reading: what is off is the pull's shape (neighbours only, one raster unit), not its strength; with the right shape the
strength would be the deuteron's to fix, and 7/8 may be 1 read through the wrong shape. Not tested.
