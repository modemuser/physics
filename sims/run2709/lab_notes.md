# Run 2709: hydrogen's three faults of run 2708 fixed, and the Birge ratio as the headline (15 Dec)

The question: run 2708 found three faults in the package's hydrogen (the scoreboard's levels lose 10 to 19 kHz to
rounding; the nucleus's size is the proton's for every nucleus; CODATA 2022's eq. (30) recoil on l > 0 is missing).
Fix them test first, add deuterium's polarizability if CODATA 2022 carries it, and give one headline number for how
well the package's hydrogen fits the measured transitions: the Birge ratio

    R_B = sqrt( (1/N) sum_i ((nu_i^package - nu_i^measured)/sigma_i)^2 ),

as the lines are (a), with the scale divided out (b, "the shape"), on NIST's 66 levels in the shape form (c); beside
it the data's own blur (CODATA's expansion factor, and the rows that measure one interval against each other); and
two plain numbers: order (d) and digits (e).

## Searched first
- physics-cloud registry: CRY-NEW-341 (run 2467, leading Lamb shift), CRY-NEW-443 (run 2703, every level, NIST),
  CRY-NEW-444 (run 2704, NIST, 31 of 66 within), CRY-NEW-448 (run 2708, the 29 measured rows: 6 of 21 H within, 0 of
  8 D). `grep -ri birge registry/ src/python/physics`: nothing; no Birge ratio anywhere in the package or records.
- The source re-read from the paper, not recalled: Mohr, Newell, Taylor, Tiesinga, Rev. Mod. Phys. 97, 025002 (2025),
  arXiv:2409.03787v1 (pdftotext):
  - eq. (30) hydrogen: E_M(H) = M + [f - 1] m_r - [f - 1]^2 m_r^2/(2M) + (1 - d_l0)/(kappa(2l + 1)) (Z alpha)^4
    m_r^3/(2 n^3 m_N^2) + ...; eq. (31) deuterium: the same with 1/(kappa(2l + 1)) on EVERY l (no 1 - d_l0).
    So eq. (31) is the deuterium form, also borrowed here.
  - eq. (53), (55): deuterium's alpha^5 nuclear term carries the two-photon polarizability
    E_pol^(5)(D)/h = -21.78(22) d_l0/n^3 kHz (Yerokhin et al. 2019). Borrowed. Its neighbours in eq. (53) and
    hydrogen's eq. (51) (the Friar radii, r_pF = 1.947 fm, r_nF = 1.43 fm) are 0.1 to 0.2 kHz at 1S: not added.
  - Sec. XV: the initial adjustment had chi^2 = 109.6 for nu = 54 (R_B = 1.42); eight data had normalized residuals
    above 2, A12-A15, A22, A23 among them (3.1, 2.5, 2.5, 3.1, 2.7, 3.4); "an expansion factor of 1.7 is applied to
    the uncertainties of all the data in Tables XI, XII and XIV" (XI the 29 transitions A1-A29, XII the 25 additive
    corrections to theory B1-B25, XIV the six muonic Lamb shifts); the final adjustment chi^2 = 44.2, R_B = 0.90.
    Run 2708's 1.7 checked: right, and it applies to all 29 rows (and to the theory's B rows), to bring every
    residual of the whole adjustment (R_inf, r_p, r_d fitted) to 2 or less.

New relative to CRY-NEW-448: the three fixes, the deuteron's polarizability, and the Birge ratio in three forms
with the data's own.

## Test list (first, seen red)
- tests/atoms/test_transitions.py: a binding difference (2S - 1S, 3S - 1S, 8D5/2 - 2S, 2P1/2 - 2S) from
  atoms.transitions agrees with an mpmath evaluation (50 digits) of mu (sqrt(1 - u_1^2) - sqrt(1 - u_2^2)) at the
  same u to better than 1 Hz.
- tests/test_scoreboard.py: the scoreboard's hydrogen levels (_hydrogen_level_cm and the ionization) the same, 1 Hz.
- tests/atoms/test_binding.py: finite_size takes the nucleus ('proton', 'deuteron') and reads its own radius;
  eq. (30) at 2P1/2 +2.16 kHz, 2P3/2 -1.08 kHz, 0 on s (H); eq. (31) on D's 1S -13.0 kHz; the deuteron's
  polarizability -21.78 kHz at 1S, as 1/n^3, 0 on l > 0 and on hydrogen.
- tests/atoms/test_transitions.py: facts: the Birge ratios (a)-(c), the data's own, order and digits as numbers of
  the package; TARGET (expected failure, reason computed): the package's shape Birge ratio on hydrogen's measured
  rows no larger than the data's own; the per-row targets kept.

## Predictions (before computing)
- Fix 1: the scoreboard's levels rise by the lost 10 to 19 kHz (2s +10.0, 3s +9.9, 8d +19.3, 2p +10.0 kHz, run
  2708's numbers); NIST within 33 of 66 (was 31), largest pull 336, 2s -3.4e-7 cm^-1, limit -1.0e-6 cm^-1. The
  ionization (mu (1 - sech y)) moves by up to mu x 1e-16, 5e-11 eV, against NIST's 1.2e-11.
- Fix 2 (the deuteron's radius): A3 +0.5, A4 -0.4, A5 -2150 (-32 kHz), A13-A19 -2.3 to -4.6 (run 2708's reason).
- Fix 3 (eq. 30, 31): A29 +4.0 -> +1.9 kHz (pull +0.6, within), A27 -13.3, A26 -30.3, A28 +9.6, A24 +0.27 kHz,
  A25 -0.14 kHz, the 4P centroid 0; deuterium (eq. 31, every l): 1S -13.0 kHz, 2S -1.6 kHz, so A5 +11.4 kHz and
  A13-A19 +1.6 kHz.
- Polarizability (D): 1S -21.78, 2S -2.72 kHz: A5 +19.1 kHz, so A5 -32 + 11.4 + 19.1 = -1.6 kHz, pull about -100;
  A13-A19 +2.7 kHz more: -12 to -23 kHz, pulls -2 to -3.5; A3 -2.4 kHz.
- (a) hydrogen as the lines are: A6, A7 (-1000, -911) dominate: R_B about 295; deuterium about 36 (A5).
- (b) the shape (ratios to H's 1S-2S, A7; the scale cancels exactly, so the same under either scale): the package's
  1S-2S sits -4.07e-12 low (scale A), so every absolute row gains nu_i x 4.07e-12: 1S-3S -1.7 / -7.4 kHz (pulls
  -2.3, -2.8), 2S-8D5/2 A12 -3.2, A23 -3.7; the difference and Lamb rows unchanged. By hand: sum of pulls^2 about
  59 over 20 rows: hydrogen's shape R_B about 1.7 (1.6 to 1.9). Deuterium's shape stays about 36 (A5's 15 Hz).
- The data's own: the four pairs, z = 2.1, 2.0, 1.6, 1.6: R_B = 1.84; the rows grouped by interval, each group's
  chi^2 about its weighted mean ({A6, A7}, {A9, A22}, {A12, A23}, {A26, A27, A29}: 5 degrees of freedom):
  chi^2 about 14.5, R_B about 1.70, CODATA's 1.7.
- (c) NIST's 66 in the shape form (ratio to NIST's 2s): R_B 50 to 100 (NIST's older adjustment).
- (d) order: with the Lamb shift, 0 inverted pairs, Spearman 1 to rounding; the lens alone ties Dirac's j-degenerate
  levels.
- (e) digits: 1S-2S 11.4 (4.07e-12); the median over hydrogen's 21 rows about 10.5 (11 absolute rows near 1e-11,
  6 difference rows near 1e-6, 4 Lamb rows near 1e-5).

## Results
Computed (atoms.transitions, atoms.lamb, atoms.lamb_orders, scoreboard; tests/atoms/test_transitions.py,
test_binding.py, test_scoreboard.py). Scale A (alpha^2 m_e/2 from alpha_em and m_e) unless said.

The three fixes and the polarizability:
1. Digits. The scoreboard read the lens as mu (sech y_n - sech y_1): against mpmath at 50 digits it lost -10.0 kHz
   (2s), -9.9 (3s), -19.3 (8d5/2), and the ionization -9.0 kHz. Now scoreboard._hydrogen_binding_ev reads
   atoms.transitions.lens_binding, mu u^2/(1 + sqrt(1 - u^2)): within 1 Hz of mpmath (tests, H and D, five
   differences each). test_binding's lens_levels and its ionization helper read the same. NIST, 66 rows: 33 within
   (was 31), median relative deviation 1.28e-11 (was 1.35e-11), largest 4.9e-10, largest pull 2s -336, 2s
   -3.4e-7 cm^-1, the limit -1.0e-6 cm^-1; with CODATA's R_inf 37 within (was 35). The ionization target now
   -1.23e-10 eV off (10 of NIST's errors). As predicted.
2. The nucleus's own radius: finite_size(..., nucleus) reads "<nucleus> rms charge radius" (CODATA 2022);
   level_shift and lamb_orders.beyond carry the nucleus; transitions.NUCLEUS = {H: proton, D: deuteron}. The
   deuteron's 1S size term is 6.4 times the proton's.
3. CODATA 2022 eq. (30)/(31), re-read from the paper: H (1 - d_l0)/(kappa(2l + 1)) (Z alpha)^4 m_r^3/(2 n^3 m_N^2),
   D 1/(kappa(2l + 1)) (...) on every l. lamb_orders.nucleus_recoil: 2P1/2 +2.16 kHz, 2P3/2 -1.08 kHz (as
   predicted), D 1S -13.0 kHz. Hydrogen's Lamb rows: A29 +4.03 -> +1.87 kHz (+0.58, now within), A27 -13.3 (-1.48),
   A26 -30.3 (-1.52), A28 +9.6 (+0.80), A24 +0.27 kHz, A25 -0.14 kHz. Hydrogen 7 of 21 within (was 6).
4. The deuteron's polarizability, CODATA 2022 eq. (55): -21.78(22) d_l0/n^3 kHz, lamb_orders.polarizability.
   Deuterium with 2-4: 2 of 8 within (was 0): A3 +6.6 kHz (+0.33), A4 -18.6 (-0.45), A5 -1.79 kHz (-120 against
   15 Hz; predicted -1.6), A13 -21.4 (-3.10), A14 -19.5 (-3.10), A15 -22.5 (-3.81), A18 -15.5 (-1.80), A19 -12.5
   (-1.84) (predicted -12 to -23).

The Birge ratio, R_B = sqrt((1/N) sum ((nu^package - nu^measured)/sigma)^2):
| form | hydrogen | deuterium |
|---|---|---|
| (a) the lines, scale A | 296.0 (21 rows; A6, A7 at -1004, -911) | 42.33 (8; A5 -120) |
| (a) the lines, CODATA's R_inf (partly circular) | 112.6 | 42.22 |
| (b) the shape, ratios to H's 1S-2S (A7), fit-free | 1.724 (20 rows, 8 within) | 42.25 (A5 -119) |
| (b') the scale fitted out (one factor, N - 1 dof) | 1.722 | 44.1 |
| (c) NIST's 66 in the shape form (ratios to 2s1/2) | 3.279 (65 ratios, 34 within) | |
| the data's own: rows of one interval about their weighted means | 1.705 (chi^2 14.5, 5 dof) | |
| the four pairs apart, sqrt mean z^2 | 1.835 | |
| CODATA 2022's expansion factor (Sec. XV) | 1.7 | |
The shape's largest pulls: A23 -3.67, A12 -3.23 (both 2S-8D5/2, de Beauvoir 1997 and Brandt 2022, both above the
package), A22 -2.83, A9 -2.31 (1S-3S, both above), A6 -1.15 (the other 1S-2S row). NIST's shape: the n = 6 rows
(6d5/2 +14.0, 6s1/2 +7.5, 6h11/2 -5.8, 6g9/2 -5.7, 6p +5.6) and the limit (-5.5).
(d) Order: Spearman 0.999875 on NIST's 66; 3 of 2145 pairs the other way round, each two levels Dirac leaves
degenerate split by about 1e-5 cm^-1: 4d5/2/4f5/2 (+0.6 sigma of NIST's split), 5d5/2/5f5/2 (+2.3), 5f7/2/5g7/2
(+0.75).
(e) Digits: 1S-2S 11.39 (4.07e-12), the median over hydrogen's 21 rows 10.51; NIST's median relative deviation
1.28e-11.

Which data number is the target's: the grouped one (1.705): no theory, each row once, the degrees of freedom right;
it equals CODATA's expansion factor to two digits. CODATA's 1.7 is a choice for the whole adjustment (theory
corrections and muonic data included) to bring every residual to 2; the pairs' 1.835 counts A29 twice.

Targets restated (expected failures, reasons computed): hydrogen's shape R_B <= the data's own (1.724 > 1.705,
0.02 short); hydrogen's lines R_B <= the data's own (296); deuterium's shape (42.25); NIST's shape R_B <= 1 (3.28);
NIST's order, no pair inverted (3). The per-row targets kept (H 7 of 21, D 2 of 8).

## Slips
- Predicted NIST's shape R_B 50 to 100; it is 3.28: the shape divides out NIST's older R_inf, which set the lines'
  41.7; what is left is NIST's n = 6 shell and the limit.
- Predicted 0 inverted pairs in NIST's order; 3, all among Dirac's degenerate pairs (one at 2.3 sigma).
- The shape's first code formed nu_i/nu_ref in floating point: 1e-16 of a ratio is 0.4 of 1S-3S's error. Rewritten
  in differences, d_i - nu_i d_ref/nu_ref; the shape is then the same under either scale to 1e-4 of a pull.
- The first order reason said every inverted pair lies within NIST's uncertainty; 5d5/2/5f5/2 is 2.3 sigma. Fixed
  before use.
- Run 2708 left "deuteron mass energy equivalent in MeV" unread in the scoreboard's CODATA_INPUTS (the inputs test
  would have failed on it); added, with "deuteron rms charge radius".

- The polarizability first read CODATA's 'Planck constant in eV/Hz', a constant the scoreboard does not map; now
  h nu in J to eV (si), and the test's own eV/Hz conversion, as CODATA prints it, agrees to 2e-10.

## Limits
- The package carries no theory uncertainty; CODATA's R_B weighs its 25 theory corrections (Table XII) too.
- The shape's reference row's error is correlated across the ratios; neglected (its 11 Hz scaled by nu_i/nu_A7 is
  below every other row's error).
- Not added: the Friar-radius terms at alpha^5 (eqs. 51, 53; 0.1 to 0.2 kHz at 1S), the nuclear terms at alpha^6
  and beyond (eqs. 56-62), the hadronic pairs (0.671 of the muon's, eq. 43), CODATA's G_REC.
- The two law entries (law_nucleus_recoil, law_deuteron_polarizability) are not in config.py (not mine to edit);
  every test here was run with them registered in memory, exactly as listed for the coordinator.
- test_transitions now imports in about 45 s (NIST's 66 rows need Bethe's logarithm of every level, as the
  scoreboard's with_lamb rows already do).
