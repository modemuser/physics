# Run 2708: hydrogen's measured transition frequencies, CODATA 2022's input data (15 Dec)

The question: run 2704 set the package's hydrogen against NIST's level table and found the table carries an older
adjustment (its finest rows imply r_p = 0.867 fm and R_inf 2.7e-11 above CODATA 2022). The clean target is the measured
transitions themselves, each from a named experiment with its own error: CODATA 2022's Table XI (the input data for
R_inf). Does the package's nu = [E(upper) - E(lower)]/h land within each row's error? If not, which row, which term or
which input stops it?

## Searched first
- The earlier records (registry of physics-cloud): no record compares with measured transition frequencies; the
  records that matter are CRY-NEW-341 (run 2467, leading Lamb shift of 1s), CRY-NEW-443 (run 2703, every level, NIST)
  and CRY-NEW-444 (run 2704, two loops, alpha (Z alpha)^6, Salpeter; NIST, median 1.35e-11, 31 of 66 within).
  `grep Parthey|Matveev|Bezginov|Grinin registry/`: nothing. `grep "1S-2S|transition frequenc"`: only old records on
  lepton masses (CRY-717, CRY-1571), not this.
- The package: atoms.lamb (lens + level_shift), atoms.lamb_orders (run 2704's orders), physics.codata (CODATA 2022
  constants). No data module for transitions; no `physics/data/` folder yet.
- The source, read from the paper (pdftotext of arXiv:2409.03787v1), not recalled: Mohr, Newell, Taylor, Tiesinga,
  "CODATA recommended values of the fundamental physical constants: 2022", Rev. Mod. Phys. 97, 025002 (2025),
  doi:10.1103/RevModPhys.97.025002 (checked at api.crossref.org: title, journal, volume, article number, authors).
  Table XI: 29 rows, A1 to A29 (H 22, D 7 counting A5, the D - H isotope shift, as D); Table XVII: the observational
  equations (the 1/4 in A1-A4, A20, A21, A24, A25; A8's 4P is the centroid (1/3) 4P1/2 + (2/3) 4P3/2; a row
  "nl - n'l'" means E(n'l') - E(nl), so the Lamb rows "2P1/2 - 2S1/2" are E(2S) - E(2P1/2) > 0); every row is
  between hyperfine centroids. The experiments' references from the paper's bibliography; their 16 DOIs each checked
  at api.crossref.org (title, journal, volume, page, year, first author all match).

New relative to CRY-NEW-444: the comparison with the measured frequencies, not NIST's compiled levels; a data module
for them; and the lens's binding read without the cancellation that cost run 2704 nothing at cm^-1 but costs here
(mu (sech y_2 - sech y_1) loses about mu x 1e-16 = 5e-11 eV = 12 kHz to the rounding of two numbers near 1; the
binding is written mu u^2/(1 + sqrt(1 - u^2)), u = tanh y, the same law).

## Test list (first, seen red): tests/atoms/test_transitions.py
- facts: the csv holds every row of Table XI (29: A1-A29), each with a value, an uncertainty, a lab, an author, a
  year and a checked DOI; the 1S-2S row reads 2 466 061 413 187.018(11) kHz (Matveev 2013) from the data module.
- TARGET `test_target_every_measured_hydrogen_transition_is_the_packages_within_its_error`: each hydrogen row of
  Table XI, nu from the package (atoms.transitions: the lens's Dirac level plus atoms.lamb.level_shift, scale alpha
  and m_e), within the row's uncertainty.
- TARGET deuterium: the same for the D rows; level_shift reads the proton's radius, not the deuteron's, so this is
  an expected failure with the computed pulls.

## Predictions (before computing)
Scale A (alpha^2 m_e/2, 5.6e-12 below CODATA's R_inf by the printed digits, run 2704); scale B (CODATA's R_inf).
- 1S-2S (A6, A7; 10, 11 Hz): run 2704 had NIST's 2s (which is this measurement) at -20 kHz (A), -6 kHz (B): so
  package - measured about -20 kHz, pull about -2000 (A); -6 kHz, pull about -600 (B). Out under both. And A6 and A7
  differ by 17 Hz, 1.1 combined sigma, so no prediction can sit within both at 1 sigma anyway unless between.
- 1S-3S (A9 0.72 kHz, A22 2.6 kHz): the scale alone -16 kHz (A); the terms left about -7 kHz; so -23 kHz (A,
  pulls -32 and -9), -7 kHz (B, pulls -10 and -3). Out. A9 and A22 differ by 5.7 kHz (2.1 sigma, CODATA says so).
- 2S-8S/8D/12D (A10-A12, A16, A17; 6-9 kHz): the scale -4.3 kHz (A), the 2S level's share of what is left about
  -0.8 kHz: about -5 kHz (A), pulls about -0.6, within; within under B. Brandt's 2S-8D5/2 (A23, 2.0 kHz): pull
  about -2.5 (A), within or near under B. A12 and A23 differ by 13.3 kHz (2.0 sigma): at most one is near.
- 2S-4P centroid (A8, 2.3 kHz): -3.4 kHz scale, -0.8 left: about -4 kHz, pull -1.8 (A); within (B).
- Differences 2S-4S - 1S-2S/4 and the like (A1, A2, A20, A21, A24, A25; 10-24 kHz): the scale cancels at leading
  order (3/16 R both, 2/9 R both); only the Lamb shift remains, known to a few kHz: within, all six.
- Lamb shift 2S-2P1/2 (A26 20 kHz, A27 9 kHz, A29 3.2 kHz) and 2S-2P3/2 (A28 12 kHz): the scale is nothing here
  (1e6 kHz x 5.6e-12). Bezginov's 1 057 829.8 implies r_p = 0.833 fm, 0.008 fm below CODATA's; the 2s size term is
  about 140 kHz, so dnu/dr_p about 330 kHz/fm, 2.6 kHz for 0.008 fm: package - Bezginov about +3 kHz, pull about +1;
  Lundeen-Pipkin and Newton (older, higher): -12 and -29 kHz, pulls -1.3 and -1.5. Hagley-Pipkin within.
- Deuterium: level_shift's finite size reads r_p = 0.841 fm, the deuteron's is 2.128 fm: at 1S the term is
  1.1 MHz x (r_d^2 - r_p^2)/r_p^2 = about 6 MHz short; 1S-2S(D) off by +5 MHz, A5 (D - H, 15 Hz) by +5 MHz, pull
  about 3e5; the 2S-nl rows of D by +0.7 MHz, pulls about 1e5. Plus the deuteron's polarizability (about -20 kHz at 1S),
  not in.
- Proton radius per 0.01 fm (leading size term, d nu = 2 (dr/r) x size term): 1S-2S about -2.3 MHz x 2 x 0.012 x
  7/8 ... by hand: size(1S) = 1.1 MHz, its derivative 2.6 MHz/fm, 26 kHz per 0.01 fm at 1S; 1S-2S moves -23 kHz,
  1S-3S -25 kHz, the 2S-nl rows +3 kHz (2S rises), the Lamb rows +3.3 kHz per 0.01 fm.

## Results
Computed (atoms.transitions on atoms.lamb.level_shift; `python -m physics.tests.atoms.test_transitions --table`).
Scale A: alpha^2 m_e/2 from the measured alpha and m_e (the package's default); B: CODATA's R_inf (partly circular:
CODATA fits R_inf chiefly from these very rows). Pull = (package - measured)/u. Last column: how far the package's
row moves when the radius grows by 0.01 fm (the size term (2/3)(Z alpha)^4 mu^3 r^2/n^3 goes as r^2).

| row | interval | measured (kHz) | lab, year | A: package - measured (kHz) | A: pull | B: diff (kHz) | B: pull | per +0.01 fm (kHz) |
|---|---|---|---|---|---|---|---|---|
| A1 | H 2S1/2-4S1/2 - 1/4 H 1S1/2-2S1/2 | 4 797 338(10) | Weitz MPQ 1995 | -17.082 | -1.71 | -17.082 | -1.71 | +2.876 |
| A2 | H 2S1/2-4D5/2 - 1/4 H 1S1/2-2S1/2 | 6 490 144(24) | Weitz MPQ 1995 | -23.323 | -0.972 | -23.323 | -0.972 | +2.465 |
| A3 | D 2S1/2-4S1/2 - 1/4 D 1S1/2-2S1/2 | 4 801 693(20) | Weitz MPQ 1995 | -643.618 | -32.2 | -643.618 | -32.2 | +2.879 |
| A4 | D 2S1/2-4D5/2 - 1/4 D 1S1/2-2S1/2 | 6 494 841(41) | Weitz MPQ 1995 | -575.953 | -14 | -575.953 | -14 | +2.467 |
| A5 | D 1S1/2-2S1/2 - 1 H 1S1/2-2S1/2 | 670 994 334.606(15) | Parthey MPQ 2010 | +5200.105 | +3.47e+05 | +5200.109 | +3.47e+05 | -0.019 |
| A6 | H 1S1/2-2S1/2 | 2 466 061 413 187.035(10) | Parthey MPQ 2011 | -10.043 | -1e+03 | +3.810 | +381 | -23.009 |
| A7 | H 1S1/2-2S1/2 | 2 466 061 413 187.018(11) | Matveev MPQ 2013 | -10.026 | -911 | +3.827 | +348 | -23.009 |
| A8 | H 2S1/2-4P | 616 520 931 626.8(2.3) | Beyer MPQ 2017 | -0.978 | -0.425 | +2.485 | +1.08 | -3.287 |
| A9 | H 1S1/2-3S1/2 | 2 922 743 278 665.79(72) | Grinin MPQ 2020 | -13.544 | -18.8 | +2.875 | +3.99 | -25.323 |
| A10 | H 2S1/2-8S1/2 | 770 649 350 012.0(8.6) | de Beauvoir LKB/SYRTE 1997 | -13.886 | -1.61 | -9.557 | -1.11 | -3.236 |
| A11 | H 2S1/2-8D3/2 | 770 649 504 450.0(8.3) | de Beauvoir LKB/SYRTE 1997 | -18.731 | -2.26 | -14.402 | -1.74 | -3.287 |
| A12 | H 2S1/2-8D5/2 | 770 649 561 584.2(6.4) | de Beauvoir LKB/SYRTE 1997 | -23.768 | -3.71 | -19.439 | -3.04 | -3.287 |
| A13 | D 2S1/2-8S1/2 | 770 859 041 245.7(6.9) | de Beauvoir LKB/SYRTE 1997 | +710.144 | +103 | +714.475 | +104 | -3.238 |
| A14 | D 2S1/2-8D3/2 | 770 859 195 701.8(6.3) | de Beauvoir LKB/SYRTE 1997 | +723.604 | +115 | +727.934 | +116 | -3.290 |
| A15 | D 2S1/2-8D5/2 | 770 859 252 849.5(5.9) | de Beauvoir LKB/SYRTE 1997 | +720.648 | +122 | +724.978 | +123 | -3.290 |
| A16 | H 2S1/2-12D3/2 | 799 191 710 472.7(9.4) | Schwob LKB/SYRTE 1999 | -9.690 | -1.03 | -5.200 | -0.553 | -3.287 |
| A17 | H 2S1/2-12D5/2 | 799 191 727 403.7(7.0) | Schwob LKB/SYRTE 1999 | -13.542 | -1.93 | -9.052 | -1.29 | -3.287 |
| A18 | D 2S1/2-12D3/2 | 799 409 168 038.0(8.6) | Schwob LKB/SYRTE 1999 | +727.635 | +84.6 | +732.126 | +85.1 | -3.290 |
| A19 | D 2S1/2-12D5/2 | 799 409 184 966.8(6.8) | Schwob LKB/SYRTE 1999 | +730.599 | +107 | +735.090 | +108 | -3.290 |
| A20 | H 2S1/2-6S1/2 - 1/4 H 1S1/2-3S1/2 | 4 197 604(21) | Bourzeix LKB 1996 | -15.528 | -0.739 | -15.528 | -0.739 | +3.165 |
| A21 | H 2S1/2-6D5/2 - 1/4 H 1S1/2-3S1/2 | 4 699 099(10) | Bourzeix LKB 1996 | -4.989 | -0.499 | -4.989 | -0.499 | +3.044 |
| A22 | H 1S1/2-3S1/2 | 2 922 743 278 671.5(2.6) | Fleurbaey LKB 2018 | -19.254 | -7.41 | -2.835 | -1.09 | -25.323 |
| A23 | H 2S1/2-8D5/2 | 770 649 561 570.9(2.0) | Brandt CSU 2022 | -10.468 | -5.23 | -6.139 | -3.07 | -3.287 |
| A24 | H 2S1/2-4P1/2 - 1/4 H 1S1/2-2S1/2 | 4 664 269(15) | Berkeland Yale 1995 | -24.222 | -1.61 | -24.222 | -1.61 | +2.465 |
| A25 | H 2S1/2-4P3/2 - 1/4 H 1S1/2-2S1/2 | 6 035 373(10) | Berkeland Yale 1995 | +1.972 | +0.197 | +1.972 | +0.197 | +2.465 |
| A26 | H 2P1/2-2S1/2 | 1 057 862(20) | Newton Sussex 1979 | -28.168 | -1.41 | -28.168 | -1.41 | +3.287 |
| A27 | H 2P1/2-2S1/2 | 1 057 845.0(9.0) | Lundeen Harvard 1981 | -11.168 | -1.24 | -11.168 | -1.24 | +3.287 |
| A28 | H 2S1/2-2P3/2 | 9 911 200(12) | Hagley Harvard 1994 | +10.643 | +0.887 | +10.644 | +0.887 | -3.287 |
| A29 | H 2P1/2-2S1/2 | 1 057 829.8(3.2) | Bezginov York 2019 | +4.032 | +1.26 | +4.032 | +1.26 | +3.287 |

Hydrogen, 21 rows: 6 within under A (A2, A8, A20, A21, A25, A28), 6 under B (A2, A16, A20, A21, A25, A28).
- 1S-2S: package - measured = -10.0 kHz (A), +3.8 kHz (B), against 10 and 11 Hz: pulls -1000/-911 (A), +381/+348 (B).
  Under A the scale alone is -13.9 kHz (alpha^2 m_e/2 sits 5.6e-12 below R_inf by the printed digits, run 2704);
  under B what is left, +3.8 kHz, is the terms not in the package (below).
- 1S-3S: -13.5 / -19.3 kHz (A), +2.9 / -2.8 kHz (B) against Grinin's 0.72 and Fleurbaey's 2.6.
- 2S-8S/8D/12D (the LKB/SYRTE rows of 1997, 1999): -10 to -24 kHz (A), -5 to -19 (B); Brandt's 2S-8D5/2 (2022):
  -10.5 (A), -6.1 (B), pull -3.1. The LKB rows sit at the older R_inf and r_p (as run 2704 found for NIST's finest
  rows): CODATA's own initial adjustment had residuals above 2 for A12-A15, A22, A23 (3.1, 2.5, 2.5, 3.1, 2.7, 3.4)
  and expanded all 29 errors by 1.7 (read in the paper, Sec. XV).
- The rows with a quarter of 1S-2S or 1S-3S taken off (A1, A2, A20, A21, A24, A25): the scale cancels (3/16 R and
  2/9 R on both sides); four within, A1 -17 kHz (-1.7), A24 -24 kHz (-1.6).
- The Lamb shift 2S-2P1/2: package 1 057 833.8 kHz; Bezginov +4.0 kHz (+1.26), Lundeen-Pipkin -11.2 (-1.24), Newton
  -28.2 (-1.41); 2S-2P3/2 (Hagley-Pipkin) +10.6 (+0.89).
- The data themselves: four pairs of rows measure one interval and lie further apart than their errors added
  (A9/A22 2.1 sigma, A12/A23 2.0, A26/A29 1.6, A27/A29 1.6): no set of levels lies within one sigma of both rows of
  a pair. So the target, as stated, cannot be reached by any theory; it stays an expected failure stating it.

What is not in the package and moves the rows (computed by hand from CODATA 2022's equations, not added):
- CODATA 2022 eq. (30), the recoil term on l > 0, (1 - d_l0)/(kappa(2l + 1)) (Z alpha)^4 m_r^3/(2 n^3 m_N^2)
  (read in the paper): 2P1/2 +2.16 kHz, 2P3/2 -1.08 kHz; it moves A29 from +4.0 to +1.9 kHz (pull +0.58, within),
  A27 to -13.3 (-1.48), A26 to -30.3 (-1.52), A28 to +9.6 (+0.80), A24 +0.27, A25 -0.14; 0 on the 4P centroid
  (the weights 2/6 and 4/6 cancel 1/3 and -1/6). atoms.lamb.recoil holds only Barker-Glover's second term.
- Left out as in run 2704: three loops, the nucleus's self energy, hadronic pairs, the polarizability, the size at
  next order: each a few kHz or less at 1S; together they are what B's +3.8 kHz on 1S-2S measures.

Deuterium, 8 rows: 0 within. atoms.lamb.finite_size reads the proton's radius (0.8407 fm) whatever the nucleus; the
deuteron's is 2.1278 fm. Pulls: A3 -32, A4 -14, A5 (isotope shift 1S-2S, 15 Hz) +3.5e5 (+5.2 MHz), A13-A15 +103 to
+122 (+0.71 to +0.72 MHz), A18-A19 +85, +107. With the deuteron's radius put into the same size term (in the
reason's computation only): A3 +0.52, A4 -0.37, A5 -2150 (-32 kHz), A13-A19 -2.3 to -4.6 (-16 to -27 kHz). CODATA
eq. (31) (a spin-one nucleus, every l) adds +11.4 kHz to A5 and +1.6 kHz to A13-A19; the deuteron's polarizability
(not in; by recall about -20 kHz on 1S, so about +18 kHz on 1S-2S) would close most of A5's remaining -32 kHz:
a lead, not computed.

The numerics (found on the way): the lens's binding written mu (1 - sech y) loses mu x 1e-16 to rounding; the
scoreboard's hydrogen levels (scoreboard._hydrogen_level_cm, mu (sech y_n - sech y_1)) lose 10 to 19 kHz on the 2s,
3s, 8d and 2p levels (computed against atoms.transitions: -10.0, -9.9, -19.3, -10.0 kHz). Run 2704's NIST table with
the stable binding (monkeypatched, not changed): 33 of 66 within (was 31), 2s -3.4e-7 cm^-1 (was -6.7e-7), the
limit -1.0e-6 (was -1.3e-6), largest pull 336 (was 670); 8p1/2 and 8p3/2 come within. Run 2704's conclusions on
the table's older adjustment stand in kind; its numbers move by these amounts.

## Slips
- Predicted 1S-2S at -20 kHz (A), -6 kHz (B) from run 2704's NIST 2s; computed -10.0 and +3.8: half of run 2704's
  number was the rounding of mu (sech - sech) (above).
- Predicted the 2S-nl rows move +3 kHz per +0.01 fm; they move -3.3 kHz (2S rises, so E(nl) - E(2S) falls): sign.
- Predicted all six difference rows within; A1 and A24 are out (-1.7, -1.6).
- Predicted the LKB 2S-8l rows within under A at about -5 kHz; they lie -10 to -24 kHz (the older adjustment, as
  CODATA's own residuals say).
- The deuterium reason's first draft scaled A5's size term as a whole, H's share with it; corrected to scale the
  deuterium intervals only (before the reason was used).
- A6's printed relative uncertainty (4.2e-15) is 4 per cent above 10 Hz/2.466e15 (4.06e-15); the test allows 5 per
  cent. Read as printed.

## Limits
- Hyperfine: every row is between hyperfine centroids (CODATA's convention), as the package's levels are.
- CODATA's additive corrections delta (Table XII) and its correlations (Table XIII) are not used: the pulls are on
  each row's own experimental uncertainty, as the target says.
- The muonic Lamb shifts (Table XIV) are not electronic transitions and not in this table.
