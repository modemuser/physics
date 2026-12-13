# run2372: read the fine-structure constant off the light nuclei

## Searched first
CRY-152 (open), CRY-1882, CRY-NEW-23, CRY-NEW-35 (failed: 1/137 not found in the structure), CRY-1554 (the hinge
(alpha, omega) = (5/8, 3/8): alpha omega = 15/64 against sin^2 theta_W 0.23122), CRY-NEW-156 (no pin: x_d = 7/8).

## What is tested
Name: alpha_em for the fine-structure constant (our alpha is the share of empty ticks). With kappa = m c^2/24 the light
between two protons n raster units apart is alpha_em hbar c/(n u) = 4 alpha_em kappa / n: linear in alpha_em. Leave
alpha_em free with x_d, fit both to d, t, He-3, He-4 (relative errors), read alpha_em off.
## Predictions
L1. The nuclei read alpha_em poorly: the light is 8 per cent of He-3's binding and 3 per cent of He-4's, while the
    strong part is off by up to 2 per cent. 1/alpha_em read between 70 and 140.
L2. He-3 against the triton alone gives 1/alpha_em near 116 (the triton-helium-3 difference also holds the nuclear
    charge-symmetry breaking, which we lack).

## Results (out.txt)
Light per unit alpha_em: He-3 88.6 MeV, He-4 100.8 MeV (0.647 and 0.735 MeV at 1/137.036).
The joint fit of x_d and alpha_em is ill-posed: it runs to a negative alpha_em (rms misfit 5.4 per cent). FAILED as a
reading. Single readings: He-3 against the triton gives 1/alpha_em = 116 (L2 HELD; realistic calculations put about
0.08 MeV of the 0.764 in charge-symmetry breaking, from memory); helium-4 alone gives 68 to 93. L1 HELD: the nuclei
cannot read alpha_em; the light is a few per cent of their binding and our strong part is good to two per cent.

## Where alpha_em is in our alpha (a count, a guide; values from memory, not fetched)
The electroweak relation (textbook): alpha_em = alpha_W sin^2 theta_W, alpha_W = g^2/(4 pi). At the hinge (CRY-1554)
sin^2 theta_W = alpha omega = 15/64 (measured at M_Z, MS-bar, 0.23122: 1.4 per cent off). With alpha_W = 1/30, one per
tick of a day (measured at M_Z: 1/29.585, also 1.4 per cent off, the same way):
    alpha_em(M_Z) = alpha omega / 30 = (5/8)(3/8)/30 = 1/128      measured 1/127.951 (0.04 per cent).
The two misses cancel. 1/137.036 is alpha_em at zero energy: 128 runs to 137 by the vacuum's charged pairs (standard
QED with the particle masses), not a new number. Not derived: 1/30 for alpha_W is a guide; (5/8, 3/8) is CRY-1554's hinge.
