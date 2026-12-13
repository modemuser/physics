# run2393: pin and sweep, part 1: the binding curves tabulated once

## Searched first
CRY-NEW-175, 176, 177 (the light nuclei hang on x = pull w/kappa; s and w set by d and t), CRY-NEW-179 (alpha_s window
at the hinge), CRY-NEW-163 (alpha(0) route fixes E_h to about 1 per cent).
## What is done
Every light nucleus depends on the pull only through x. Tabulate once: few_body.gain(A, x, R2) and
mean_inverse_distance(A, x, R2) for A = 2 (R2 400), 3 (R2 50), 4 (R2 16), x in [0.60, 1.10] by 0.02. A sweep then
interpolates instead of solving (18 s a point for He-4 becomes microseconds).
## Prediction
T1. The curves are smooth (a cubic spline reproduces a held-out point to 1e-4 relative); the deuteron's slope at
    x_d = 0.91 is about fifteen times its binding per unit x (the amplification of run 2390).

## Part 1 result
Tabulated in 80 s (not ten minutes): curves.json. The module is matter/sweep.py (tests/test_sweep.py, in run_all).

## Part 2: the sweep of the two nuclear settings (declared before running)
Settings: s in [0.20, 0.30] and kappa/w in [38, 41]; kappa = m c^2/ℸ, light at the unit (alpha_em as in config).
Allow-list: fractions with denominator <= 12 in each window; for kappa/w also 4 pi^2, 15 phi^2, 24 phi, 25 phi.
Errors (model, declared now; measurement errors are negligible against them): d 1%, t 1%, He-3 3% (the light's
known weakness at this unit), He-4 1%. Survive: chi2 <= 9.49 (95 per cent, four observables, nothing fitted).
Chance: the area of the continuous region with chi2 <= 9.49 times the density of allow-list pairs.
## Predictions
S1. The continuous best point is near s = 0.239, kappa/w = 39.37, chi2_min about 1 (He-3 dominates).
S2. The region is narrow in kappa/w (about +-0.05: the deuteron amplifies) and wide in s (about +-0.02).
S3. Several allow-list pairs survive, about as many as chance gives: the sweep cannot single out w at this model accuracy.
S4. s = 1/4 survives.

## Part 2 results (out_sweep.txt, out_chance.txt)
T1 HELD: spline = direct solve to 1e-6 at three points off the grid.
S1 HELD: best s = 0.2398, kappa/w = 39.39, chi2 = 0.49 (d 2.224, t 8.459, He-3 7.866 +1.9%, He-4 28.322).
S2 PARTLY: s 0.230 to 0.250 (as predicted); kappa/w 39.21 to 39.57, wider than the +-0.05 predicted (the deuteron's
1 per cent model error is wide against its amplification).
S3 FAILED: no allow-list pair survives. The first chance estimate (11.97, area times a uniform density) was a slip: the
allow-list holds only six values of s in [0.2, 0.3] (1/5, 2/9, 1/4, 3/11, 2/7, 3/10); counted per allowed s, chance
is 1.28 survivors. Only s = 1/4 comes near: chi2 9.39 at kappa/w = 39.515; at 79/2 9.51, at 4 pi^2 10.10, at 118/3
27.1, at 4ℷ = 40 128 (all four nuclei 5 to 8 per cent under).
S4 at the edge: s = 1/4 reaches chi2 9.39, inside by 0.1.
What it says: at the declared model errors the light nuclei want s about 0.24, between the allow-list's 2/9 and 1/4;
with s = 1/4 the pull's unit is kappa/39.5 and the fit is at the 95 per cent edge (t -1.6%, He-4 -1.0%). The sweep
cannot pick a value for w; the model's own errors (He-3's light, the box) have to shrink first.
