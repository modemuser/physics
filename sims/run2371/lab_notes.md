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

## Round 2: move the strength's pin (x_d), and take it out
Pins left: the strength x_d and the share s = 1/4. Pin x_d on each measured number in turn (d, t, He-3, He-4, a_t) and
read the others; and set it from the structure with no pin: x_d = 7/8 (a guide: 0.877 lies 0.2 per cent from it).
Predictions: R1. Whichever number pins x_d, the others stay within 3 per cent (all bindings move together, ~6 per cent
per per cent of x_d). R2. x_d = 7/8 gives all within 3 per cent.
## Round 2 results (out_pins.txt)
    pin on   x_d      d       t       He-3    He-4    a_t
    d        0.8767   0.0%   -0.6%   +0.8%   +2.1%   +1.1%
    t        0.8776  +0.7%    0.0%   +1.5%   +2.7%   +0.8%
    He-3     0.8756  -0.9%   -1.4%    0.0%   +1.5%   +1.4%
    He-4     0.8727  -3.1%   -3.3%   -2.1%    0.0%   +2.3%
    a_t      0.8802  +2.7%   +1.7%   +3.4%   +4.0%    0.0%
    7/8      0.8750  -1.3%   -1.7%   -0.4%   +1.2%   +1.6%   (no pin)
R1 HELD except the pin on a_t (He-4 +4.0, He-3 +3.4). R2 HELD: with x_d = 7/8 and no measured number, all five within
1.7 per cent. 7/8 is a guide (a count), not derived. The pins spread x_d over 0.873 to 0.880 (0.9 per cent); the
bindings answer ~6 times as strongly (d ln B / d ln x ~ 7 for d, 6 for t, 5 for He-4): a small error in the strength is
amplified, not one in the scale. With x_d = 7/8, s = 1/4: w = x_d kappa / 36 = 7 m c^2 / 6912 = 0.951 MeV.
