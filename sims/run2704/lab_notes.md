# Run 2704: hydrogen's 66 NIST levels with the next QED orders, and the scale (15 Dec)

The question: with two loops, alpha (Z alpha)^6, Salpeter's recoil and the scale read two ways, do the 66 rows of
NIST's H I table come within NIST's errors? If not, which row, which term, or which floor stops them?

## Searched first
- `registry.py find lamb` (the earlier records): 218 fuzzy hits, none on the Lamb shift beyond the old map's "2s/2p degenerate
  before the Lamb shift"; `seen.py two loop`: hits on loops of gates and the hypercharge (HL-26), nothing on two-loop
  QED. The registry of physics-cloud holds the two records that matter:
  - CRY-NEW-341 (run 2467): leading Lamb shift of 1s, Bethe's logarithm computed, 0.42 per cent short.
  - CRY-NEW-443 (run 2703): every level; recoil (Barker-Glover), alpha (Z alpha)^5 on s levels, the proton's size;
    median 1.26e-10, largest 6.26e-10, 27 of 66 within; the ground's 0.39 MHz left; the R_inf floor 5.6e-12.
- The package: `particles/test_anomalous_moment.py` holds Petermann's two-loop moment as a test helper
  (`_petermann`), not as a setting; nothing on Kallen-Sabry, B50, A6x, Salpeter.
- Source read for every coefficient below (pdftotext of the arXiv copy, not recalled): Mohr, Taylor, Newell, CODATA
  2010, Rev. Mod. Phys. 84, 1527 (2012), section IV.A.1, eqs. (26)-(80), Tables V, VI, VIII, IX, X.

New relative to CRY-NEW-443: the orders beyond (Z alpha)^5 alpha, the reduced-mass factors CODATA puts on the leading
order (the log's argument (m/mu)(Z alpha)^-2; the moment term on l > 0 by (mu/m)^2, not (mu/m)^3), and the scale.

## Test list (first, seen red)
- facts (atoms/test_binding.py), each against the published size at 1s and 2s:
  - `test_the_two_loop_lamb_shift_from_kallen_sabry_the_slope_and_the_moment`: B40 = 4 S2 + a2 - 82/81 = 0.538941
    (CODATA eq. 54) on s; -a2/(kappa(2l+1)) on l > 0; B50 = -21.55447.
  - `test_the_one_loop_lamb_shift_at_alpha_z_alpha_six`: A62, A61, G_SE (Table VI), V61, G_VP (Table VIII).
  - `test_salpeters_recoil`: E_S (eq. 28) with a_n (eq. 29), D60 (eqs. 31, 33), radiative recoil (eq. 79).
  - `test_the_scale_two_ways`: (A) alpha^2 m_e/2 against CODATA's R_inf; (B) R_inf read.
- TARGET stays `test_target_every_hydrogen_level_is_nists_within_its_error` (expected failure unless every row passes).
- `test_scoreboard::test_the_lamb_shift_brings_nists_hydrogen_levels_to_parts_in_ten_billion`: updated to what is reached.

## Predictions (before computing; by hand from the coefficients above, (alpha/pi)(Z alpha)^4 m = 814 MHz)
At 1s (MHz; s levels scale about as 1/n^3):
- the log's argument (m/mu): +(4/3) 814 ln(1 + m/M) = +0.59; the moment on 2p by (mu/m)^2: 9 kHz.
- two loops: B40 (alpha/pi)^2 (Z alpha)^4 m = 0.539 x 1.894 = +1.02; B50: -0.30; together +0.72.
- alpha (Z alpha)^6: (alpha/pi)(Z alpha)^6 m = 43.3 kHz times [-L^2 + 5.42 L - 30.29] (L = 9.84) = -3.20; the
  screening pairs at that order -0.08; the muon's pairs -0.005. Together -3.29.
- Salpeter: (m/M)(alpha^5 m/pi) x 5.446 = +2.41; D60 -0.007; radiative recoil -0.014.
- Sum at 1s +0.41 MHz, against the 0.39 MHz left: the ground lands within about 0.05 MHz (1.7e-6 cm^-1).
- Proton size at next order: (Z alpha)^2 ln(...) relative: under 1 kHz at 1s. Not worth adding (to be computed).
Rows: with scale (A) the floor 5.6e-12 x 1e5 cm^-1 = 6e-7 cm^-1 stays; so median about 1e-11, largest a few 1e-11;
within error: the 27 plus the 7e-6 to 2e-6 rows (3s, 3p, 3d, 6p, 6d, 10d): about 40 of 66. Scale (B): the rows of
8e-8 to 5e-7 (4s, 4p, 5f-6h, 8s-8d, 12d) come within or near; 2s (1e-9) cannot: R_inf's own uncertainty, 1.1e-12 x
82259 cm^-1 = 9e-8 cm^-1, is 90 times NIST's error on 2s. So the target stays red, for the floor of the inputs.

## Results (computed; atoms.lamb.level_shift now the full sum, atoms.lamb_orders the new orders)

What each term adds to a level (MHz; the rows feel the difference to 1s):

| term | 1s | 2s | 2p_1/2 | 2p_3/2 |
|---|---|---|---|---|
| leading order, reduced mass in the log (m/mu)(Z alpha)^-2 and the moment's (mu/m)^2 | +0.5899 | +0.0737 | -0.0092 | +0.0046 |
| two loops: B40 = 4 S2 + a2 - 82/81 = 0.538941 | +1.0172 | +0.1271 | +0.0258 (moment) | -0.0129 |
| two loops: B50 = -21.55447 | -0.2969 | -0.0371 | 0 | 0 |
| two loops: (Z alpha)^2 (B63 L^3 + B62 L^2 + B61 L + B60) | +0.0074 | +0.0015 | 0 | 0 |
| one loop, alpha (Z alpha)^6, own light: A62 L^2 + A61 L + G_SE | -3.1934 | -0.3768 | } +0.0248 | } +0.0144 |
| one loop, alpha (Z alpha)^6, pairs: V61 L + G_VP + Wichmann-Kroll | -0.0811 | -0.0112 | } | } |
| the muon's pairs, (m/m_mu)^2 times the package's screening share | -0.0051 | -0.0006 | 0 | 0 |
| Salpeter (Z alpha)^5 m^2/M | +2.4095 | +0.3413 | } -0.0167 | } -0.0167 |
| D60 (Z alpha)^6 m^2/M | -0.0074 | -0.0009 | } | } |
| radiative recoil alpha (Z alpha)^5 m^2/M | -0.0123 | -0.0015 | 0 | 0 |
| sum of the new | +0.4278 | +0.0644 | +0.0247 | -0.0106 |

The ground's prediction held: +0.41 predicted, +0.428 computed, against the 0.39 MHz run 2703 left. The terms cancel
hard: two loops (+0.73) and (Z alpha)^6 (-3.28) each alone make the table worse; Salpeter's +2.39 brings it back.
The proton's size at next order, E_NS [-C_eta (mu/m)(r_p/lambda_C) Z alpha - (Z alpha)^2 (ln((mu/m)(r_p/lambda_C) Z alpha)
- C_theta)] with C_eta = 1.7, C_theta = 0.47 (CODATA 2010 eq. 75): 0.65 kHz at 1s, below every NIST error but 2s;
left out (it does not matter at this precision).

The table (66 rows; within = |pull| <= 1; scale A: alpha^2 m_e/2 from alpha and m_e; scale B: CODATA's R_inf):

| step | scale | median rel | largest rel | rms cm^-1 | within | largest pull (row) |
|---|---|---|---|---|---|---|
| current (run 2703) | A | 1.26e-10 | 6.26e-10 | 2.02e-5 | 27 | 9.8e3 (2s) |
| + reduced mass in the leading order | A | 6.33e-11 | 4.39e-10 | 1.38e-5 | 30 | -7.5e3 (2s) |
| + two loops | A | 2.87e-10 | 5.93e-10 | 3.14e-5 | 20 | -2.9e4 (2s) |
| + alpha (Z alpha)^6 (+ muon pairs) | A | 7.36e-10 | 1.25e-9 | 8.17e-5 | 1 | 6.8e4 (2s) |
| + Salpeter (+ D60, radiative recoil) | A | 1.35e-11 | 4.90e-10 | 1.32e-5 | 31 | -670 (2s) |
| current (run 2703) | B | 1.32e-10 | 6.31e-10 | 2.06e-5 | 27 | 1.0e4 (2s) |
| + reduced mass in the leading order | B | 5.76e-11 | 4.45e-10 | 1.37e-5 | 30 | -7.0e3 (2s) |
| + two loops | B | 2.82e-10 | 5.87e-10 | 3.09e-5 | 21 | -2.8e4 (2s) |
| + alpha (Z alpha)^6 (+ muon pairs) | B | 7.41e-10 | 1.25e-9 | 8.22e-5 | 1 | 6.8e4 (2s) |
| + Salpeter (+ D60, radiative recoil) | B | 1.40e-11 | 4.96e-10 | 1.33e-5 | 35 | -208 (2s) |

Every term in, scale A (the package's default): 31 of 66 within; the limit -1.30e-6 cm^-1 (-39 kHz, 13 of NIST's
errors); 2s -6.7e-7 cm^-1 (-20 kHz). Scale B: 35 of 66; the limit -6.8e-7 (-20 kHz), 2s -2.1e-7 (-6 kHz); 2p, 4s,
4p_3/2, 8p come within. CODATA's R_inf is itself fitted chiefly from hydrogen and deuterium spectroscopy (1S-2S among
them), so (B) is partly circular against NIST's hydrogen table: computed and reported; the default stays (A).

Why the rest misses (the target stays an expected failure), computed:
1. The 2s row is the measured 1S-2S, 1e-9 cm^-1 (30 Hz). Any scale carries its input's uncertainty: R_inf's
   1.1e-12 is 9e-8 cm^-1 on 2s, 90 times NIST's error; alpha and m_e's 3e-10 and 1.6e-10 are 4e-5 cm^-1. No
   theory with today's inputs can put 2s within 1e-9; its pull cannot fall below about 90.
2. NIST's finest rows (5f to 6h at 8e-8, the limit at 1e-7, theory values of Kramida's compilation) sit 2 to 18
   errors off, all on the same side (-20 to -40 kHz), as the limit does: a common offset, not a term on high-l levels.
   A least-squares fit of a scale change and a proton-size change to the rows NIST gives to 1e-6 or better (2s left out)
   says NIST's table implies R_inf = 10973731.56846 m^-1 (2.7e-11 above CODATA 2022's 10973731.568157) and
   r_p = 0.867 fm (CODATA 2022: 0.84075 fm). By recall, not checked here: Kramida 2010 rests on CODATA 2006,
   R_inf = 10973731.568527(73) m^-1, r_p = 0.8768(69) fm, the radius before the muonic-hydrogen one. So those rows
   cannot come within with CODATA 2022's constants: they carry the older adjustment.
3. The n = 3 rows (3s, 3p, 3d), 5d and the n = 6 rows (6s, 6p, 6d) sit off together, s, p and d alike:
   +2.1e-5 cm^-1 (0.64 MHz, 3 errors) at n = 3, +5e-5 (1.5 MHz, 2.2 errors) at 5d, +5.5e-6 (0.15 MHz, 5 to 15
   errors) at n = 6. A shift shared by s, p and d of one n is no QED term (those differ by l and j by orders of
   magnitude at these n); it belongs to those rows (NIST's values from older measurements of those shells, by reading;
   not checked).
4. Left beside these, small: the fine-structure splits of 5g and 6h differ from NIST's by 7 and 15 kHz (above their
   2.4 kHz errors); not chased (one round).

## Put in or borrowed, with prices
- put in (priced in config): lamb_two_loop_kallen_sabry -82/81 (rational); lamb_two_loop_slope
  -4819/5184 - (49/72) zeta(2) + 3 zeta(2) ln2 - (3/4) zeta(3) (modem); lamb_two_loop_moment
  197/144 + zeta(2)/2 - 3 zeta(2) ln2 + (3/4) zeta(3) (modem); hydrogen_scale (switch, default 'alpha and m_e').
- borrowed (tables and coefficients, CODATA 2010): law_one_loop_binding (A62, A61, G_SE Table VI, V61, G_VP Table
  VIII, Wichmann-Kroll), law_two_loop_binding (B50, B63, B62, B61 Table IX, B60 Table X), law_salpeter_recoil
  (eq. 28 bracket, D60, radiative recoil). Tables read exactly where listed, linear in 1/n between, held beyond.
- computed, not borrowed: Bethe's logarithms (as in run 2703); the muon's pairs from the package's own screening
  share at the muon's mass.
- read: CODATA's R_inf (scale B only), the PDG's muon mass.

## Slips
- Predicted about 40 of 66 within under (A); 31. The n = 3 and n = 6 rows did not come in: their offset is shared by
  s, p and d (point 3), which no term here can move.
- Predicted the 8e-8 rows near under (B); they stay 2 to 10 errors off: the table's own R_inf and r_p (point 2).
- In the first test draft A61(2s) was written 5.930101 by hand; the formula gives 5.930118 (corrected before green);
  the radiative recoil's -14 kHz left out the (2/3) pi Z alpha L^2 term of eq. 79 (-12.3 kHz with it); Salpeter at 2s
  first guessed 0.30 MHz, the formula by hand gives 0.34.
- The test of the leading order's reduced mass first compared against the 1s routine of run 2467 (its Bethe
  logarithm 2.6e-4 low, -0.28 MHz); it now compares at the same logarithm.

## Limits
- G_SE and G_VP of d and higher levels left out (CODATA: below 0.04, under 25 Hz at n = 3); B6x on p levels left out
  (under 0.2 kHz at 2p); three loops C40 (a few kHz at 1s), the nucleus's self energy (about 5 kHz at 1s), the
  hadronic pairs (0.67 of the muon's, 3 kHz at 1s) and the proton's polarizability (70 Hz) not in.
- The tables stop at n = 8 for s and n = 4 for p; beyond they are held (their weight falls as 1/n^3).
