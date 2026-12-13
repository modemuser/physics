# run2385: is helium-4 converged in its box?

## Searched first
CRY-NEW-171 (hostile read: He-4 at x_d = 7/8 gives 25.45, 27.52, 29.12, 29.38 MeV at R2 = 6, 8, 10, 12; R2 = 14 not
tried), CRY-NEW-156 (28.65 MeV quoted at R2 = 12, with light), matter.few_body.gain.
## What is tested
gain(4, x_4, R2) * kappa at R2 = 12, 14, 16 (no light; x_4 = x_d * 30.131/36, x_d = 7/8). Time each.
## Prediction
K1. The increments shrink (1.60, 0.26 from 8 to 12): R2 = 14 adds under 0.1 MeV and 16 under 0.05; the quoted He-4
    stands to 0.3 per cent. If it grows by more than 0.3 MeV, CRY-NEW-156's He-4 is not converged.

## Results (out.txt)
R2 = 12: 29.382, 14: 30.383 (+1.00), 16: 30.434 (+0.05) MeV (no light). With the earlier shells (hostile read):
25.45, 27.52, 29.12, 29.38, 30.38, 30.43 at R2 = 6 to 16.
K1 FAILED: R2 = 14 adds 1.0 MeV, not under 0.1; the small step from 10 to 12 was a thin shell of the raster, not
convergence. R2 = 16 adds 0.05: settling near 30.4 to 30.5 MeV. With the light as at R2 = 12 (0.73 MeV), He-4 is about
29.7 MeV against 28.296 measured: over-bound by about 5 per cent, not 1.2 (CRY-NEW-156 quoted the box of 12).
Reading: the pull on the raster has no short-range repulsion, so the densest nucleus over-binds most. Run 2330's core
(one coupling read twice: vector minus scalar, repulsive at short range) is in the package and was not used here.
