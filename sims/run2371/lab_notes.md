# run2371: take the deuteron's pin out: the scale from u = 6 hbar/(m c), kappa = m c^2 / 24

## Searched first
CRY-NEW-152 (kappa = 38.73 MeV, u = 1.267 fm from the deuteron's binding), run 2370 (a_t = 5.45 fm at x_d = 0.88; the
open threshold 0.650; s = 0.310 from a_s).

## Why
The MeV scale was pinned by the deuteron's binding, which sits just above threshold: B_d ~ (x - x_c)^2, so a small error
in the strength x_d is amplified into kappa and u. The unit came out u = 1.267 fm = 6.03 hbar/(m_N c): a guide (a count
match), not a result. If u = 6 hbar/(m c), kappa = 3 hbar^2/(2 m u^2) = m c^2/24 = 39.12 MeV, and nothing measured pins
the scale; x_d stays the one strength.

## The probe
kappa = m c^2/24. Scan x_d; for each: B_d, a_t, triton, helium-3, helium-4 in MeV (s = 1/4 and s = 0.310).
## Predictions
K1. The x_d that gives B_d = 2.2246 MeV is within 1 per cent of 0.88 (kappa only 1 per cent away).
K2. Then a_t, t, He-3, He-4 move by under 2 per cent from runs 2368 and 2370: the 24 is consistent, not a fix.

## Results (out.txt; package functions; about a minute)
kappa = m c^2/24 = 39.12 MeV, u = 6 hbar/(m c) = 1.261 fm. Bigger balls (deuteron R2 = 400, three 50, four 12), light first order.
    s = 1/4:   x_d   d       t       He-3    He-4     a_t
              0.870  2.111   8.056   7.412   27.89    5.59
              0.875  2.196   8.334   7.688   28.65    5.51
              0.880  2.282   8.615   7.966   29.41    5.42
    measured         2.225   8.482   7.718   28.296   5.42
At x_d = 0.877 (by interpolation): d 2.23, t 8.45, He-3 7.80, He-4 28.95, a_t 5.47: all within 2.5 per cent.
s = 0.310 (the singlet's length): t 6.6, He-4 24: under-bound as in run 2370.
K1 HELD (x_d = 0.877 for B_d, within 0.4 per cent of 0.88). K2 HELD for d, t, He-3, a_t (under 2 per cent); helium-4
moved more (+2 per cent, the bigger ball).
## What this says
With the scale from u = 6 hbar/(m c) instead of the deuteron's binding, nothing collapses; one strength x_d and the share
1/4 give the deuteron, triton, helium-3, helium-4 and a_t within 2.5 per cent. The miss is the spin-zero pair: at s = 1/4
it is bound by a few keV (a = +89 fm) where nature is unbound (-23.7 fm); s = 0.31 fixes it and under-binds the three
and four. The 6 (and 24) is a count match, a put-in in config ('raster_unit_in_compton'); few_body.walk_scale.
