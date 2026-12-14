# Run 2557: the big sheet audited against the links' frame

The big sheet (`physics/cheatsheet.py`, `render_big`) was built toward textbook physics in the SI basis. Here every
row is placed as a vector over the four links (T, L, M, Theta) of `physics/units.py`, every column as a storey and a
corner of the cube (`physics/cube.py`), and every blue constant is read for its kind and the storey where that kind is
first built (`physics/e8/first_numbers.py`, run 2556). Module `physics/unskew.py`, tests `tests/test_unskew.py`.

## Searched first
- `registry.py find`: "big sheet" 0 records; "unskew" 0; "cheat sheet" 4 (CRY-NEW-251 the concepts by layers,
  CRY-NEW-350 the constants page, CRY-NEW-351 the E series page, CRY-NEW-365 time as the fourth link, the D4 frame
  this audit uses); "audit" 266 records, none about the sheet (old-map audits of assumptions and gates).
  Second words: "sheet audit", "dimension links", "column storey corner": 0 records.
- `seen.py`: "big sheet" in runs 2533 (the hbar row), 2534 (area and information in the modem's layers), 2535 (the
  basics in the four views), 2540 (`storeys.born_on_storeys`, the E0 and E1..E7 columns), 2555 (Markov depth of the
  number rows); "unskew", "sheet audit", "dimension links", "column storey corner": nothing; "audit": old-map lines.
- New here: no earlier run places the sheet's rows on the links, its columns on the cube, or checks each blue number
  against the storey where its kind is first built. Run 2556 gave the births; run 2540 filled the E1..E7 cells that
  this audit reads most.

## Predictions (written before `audit()` was run)
The blue constants were listed once (a dump of `big_cell` for every row and column) before these were written, so
the counts below are informed by that list, not blind.
- Rows at the origin (23): the alphabet (4), the shares (6), alpha, sin^2 theta_W, alpha_s, the two mass-ratio rows,
  the six number rows, information and entropy (in k_B). Rows with no single quantity (None): light, the six laws
  with the ticks, and gravity (its cells hold the coupling, the potential and the pull). Vectors: time, distance,
  velocity, energy, momentum, mass, charge (half), area, temperature, and the four rates c, hbar, k_B, G.
- Out of order: about 33 numbers in about 22 cells, nearly all at E1 and E2 (fractions such as u = 1/5, N = 3/2,
  the pair (3/5, 2/5)), the logarithms of temperature below E9 (ln(3/2) at E2; ln(2/3), ln(9/10), ln(10/9) at E4;
  ln 2 at E5; ln(1/2) at E6; four logarithms in the holon), the surds 6 sqrt6 at E2 and 6 sqrt10 at E4, and pi in the
  holons' cell for area (N = 2^63.5 / sqrt(4 pi)).
- No anchor (storey columns only): about 105, most of them E8's side counts shown on the storeys below (14 at E1,
  15 at E2, the shares at E4..E7) and most of those standing again in the holon's cell of their row; the rest the
  weak angles of the sub-storeys (3/20, 9/34, 9/40, 3/10, 27/92), alpha at E4 and E5, and above E9 the wave speeds
  1/sqrt(n-8), the masses d(d+1), the sphere areas and the E9-stack counts.

## Results (`physics/unskew.py`; `tests/test_unskew.py`, 12 tests, about 1 s; registered in `run_all` as "unskew")
The audit reads the cells as the sheet draws them (`cheatsheet.big_cell`: the module's own cells and the run tables
of `sheets/cells/*.tsv`); 386 of the 658 filled cells come from the run tables.

Rows over (T, L, M, Theta), shell = squared length:

| row | vector | shell |
|---|---|---|
| time | (1, 0, 0, 0) | 1 |
| distance | (0, 1, 0, 0) | 1 |
| mass | (0, 0, 1, 0) | 1 |
| temperature | (0, 0, 0, 1) | 1 |
| velocity = c's root | (-1, 1, 0, 0) | 2 |
| momentum = E / c | (-1, 1, 1, 0) | 3 |
| energy (J) | (-2, 2, 1, 0) | 9 |
| area | (0, 2, 0, 0) | 4 |
| charge (C), alpha^(1/2) | (-1, 3/2, 1/2, 0) | 7/2 |
| c | (-1, 1, 0, 0), root the same | 2 |
| hbar | (-1, 2, 1, 0), root hbar/c = (0, 1, 1, 0) | 6 |
| k_B | (-2, 2, 1, -1), root k_B/c^2 = (0, 0, 1, -1) | 10 |
| G | (-2, 3, -1, 0), root G/c^2 = (0, 1, -1, 0) | 14 |
| 23 rows at the origin: the alphabet (counts of ticks), the six shares, alpha, sin^2 theta_W, alpha_s, both mass ratios, the six numbers, information (bits), entropy (in k_B) | (0, 0, 0, 0) | 0 |
| 8 rows with no single quantity: light (E = p c, m = 0), gravity (coupling, potential (-2, 2, 0, 0), pull (-2, 1, 0, 0)), the six laws with the ticks (each names what it fixes) | None | |

Columns: E0..E7, E10, E11, E13..E16 at their storey; holon and holons (several) at E8, waves and projection at E9,
screen and lens at E12; all at the centre, c = hbar = G = k_B = 1. The views, from `cube.corner` of their laws:
Einstein (Einstein, Schwarzschild) c 1, hbar 0, G 1, k_B 0; Newton the same with c to infinity; quantum (Dirac,
Schroedinger) hbar alone; statistical (ideal gas, equipartition) k_B alone.

Headline counts (discovery numbers, pinned after this first run): 44 rows x 24 columns; 658 filled, 267 cannot be,
131 open; 528 numbers read (whole 323, fraction 109, quadratic surd 33, transcendental 27, measured 24, algebraic 12
(the stretches lambda_10..lambda_16, checked against `series.stretch_exact`), symbol only 1); 36 out of order; 100
with no anchor (36 of them stand again in the holon's cell of their row); 3 unread.

Out of order (36): a number shown below the storey where its kind is first built.
- E1 (4): hour b_3 = 2/3 and +-1/3 (3); chronon alpha = omega = 1/2.
- E2 (13): tick (3/5, 2/5) (2); speed -1/5; clock 3/2; mass share 24/25; ruler 4/5; distance 1/5; velocity 1/5;
  sin^2 theta_W 9/40 (fractions, first built at E3); 1/T = ln(3/2) in the share row, the temperature row and the k_B
  row (3; logarithms, first built at E9); mass 6 sqrt6 (sqrt6 first built at E5).
- E4 (7): ln(2/3), ln(9/10), ln(10/9) in the share row and in the temperature row (6); mass 6 sqrt10 (E5).
- E5 (2): ln 2 in the share row and the temperature row.  E6 (2): ln(1/2) in both.
- E15 (3): c_w = 1/sqrt7 in the light, velocity and c rows: sqrt7 is built by no storey up to E16 (no clock 7 or 28).
- holon (4): 1/T = ln(21/19), ln(10/9), ln(3/2), ln 2 (logarithms at E8).  holons (1): area, N = 2^63.5 / sqrt(4 pi).

No anchor (100), by row (H: the same number stands in the row's holon or holons cell):
- tick (8): E4 2/5, 3/5, 9/19, 10/19; E5 2/3, 1/3; E6 1/3, 2/3.
- day (5): E10 2, E11 3, E14 6, E15 7, E16 8 (the E9-stack counts; E13's 5 matches an exponent of its clock 8).
- year (1): E16 70.
- speed u (5, all H): E4 +-1/19, 1/5; E5 -1/3; E6 1/3.
- clock N (3): E4 2/3, 9/10, 10/9.  mass share (2): E4 360/361; E5 2/9 (H, the sheet's bold birth of 2/9).
- ruler psi (5, all H): E4 18/19, 20/19, 6/5; E5 2/3; E6 4/3.
- chronon (11): E1 14 (H); E2 6 (H), 9, 15 (H); E4 9, 6 (H), 19 (H); E5 10; E6 10; E7 10, 20 (H).
- charge alpha_em (4): E4 1/120 (H), 1/125, 3/361; E5 1/135.
- light (5): c_w = 1/sqrt2, 1/sqrt3, 1/sqrt5, 1/sqrt6, 1/sqrt8 at E10, E11, E13, E14, E16.
- distance (2, H): E4 1/19, E5 1/3.  velocity (8): E4 1/19 (H), E5 1/3 (H), E6 1/3 (H), and c_w at E10..E16 (5).
- energy (5, all H): E1 14, E2 15, E4 6 and 19, E7 20.  momentum (1, H): E2 -3.
- mass (10): E1 14 (H), E4 6 (H), E5 10 sqrt2 (H), E7 20 (H); E10 2, E11 6, E13 20, E14 30, E15 42, E16 56
  (d(d+1); the H on 6, 20, 30 is a match of values).
- area (6): E10 2; E11 2 pi, E13 2 pi^2, E14 8 pi^2/3, E15 pi^3, E16 16 pi^3/15 (sphere areas).
- information (1): E16 3.  entropy (4): Q = 14, 15, 6, 20 at E1, E2, E4, E7.
- c (5): c_w at E10, E11, E13, E14, E16.
- alpha (4): E4 1/120, 1/125, 3/361; E5 1/135.
- sin^2 theta_W (5): E3 3/20, E4 9/34, E5 9/40, E6 3/10, E7 27/92.

Unread (3): mass, holon: "34|39" (a pipe, not a number); information, projection: H = 2.97 and H = 2.10 (rounded
decimals with no form in the cell).

Against the predictions: rows at the origin 23 as predicted, rows with no vector 8 as predicted. Out of order 36
against about 33: the 33 predicted are all there; missed were the three 1/sqrt7 at E15. No anchor 100 against
about 105: E4 has 30, not about 33 (the momenta +-1 and 3 match E4's exponents by value).

What the lists say: the out-of-order numbers are almost all E8's numbers shown at the storey of the root that first
carries them (run 2540's `born_on_storeys`): the share of a root of E2 inside E8 is a fraction of E8's day, so it
stands at E2 though fractions are first built at E3; the temperature 1/T = ln(E_o / E_e) is a logarithm wherever it
is written, and logarithms come with the projection. The no-anchor list in the storeys E1..E7 is the same E8 numbers
(36 of them stand in the holon's cell), plus the numbers that stand nowhere else: the weak angles of the sub-storeys,
alpha at E4 and E5, the tick pairs and clocks at E4..E6, the side counts 9 and 10. Above E9 it is the link-net
geometry in d = n - 9 directions (c_w = 1/sqrt(d + 1), masses d(d + 1), sphere areas), none of which the storey's
Coxeter data computes.

## Slips
- The first test of an unknown stretch used lambda_10 = 1.2, which is lambda_10 = 1.17628 rounded to one place, so the
  reader accepted it; the test was wrong, not the reader. It now uses 1.23.
- 6 / phi^2 was first unread (sympy left the root in a denominator); `radsimp` before reading fixed it (9 - 3 sqrt5).

## Limits
- Anchoring is by value: a small whole number passes when it equals any of the storey's own numbers (E3's chronon
  (6, 6), B = 12 pass as h = 6 and |W| = 12; E4's momenta +-1, 3 as exponents). The holon flag is by value too.
- A number and its opposite count as one when anchoring (E1 brings opposites).
- Only the blue constants are read; the black mathematics is not (log_2 3 at E11 stays in black, as `split_cell`
  sorts it).
- The views have no storey, so no order is checked there; the layer columns are checked for order, not for anchor.
- In blue, \phi and \varphi are read as the golden ratio (the rapidity is never a blue constant).
- A decimal is measured when its cell's own text names data (measured, CODATA, PDG, per cent, NIST, IAEA, Planck 2018);
  the rest are unread.
- The alphabet rows are at the origin as counts of ticks; a tick read as a duration is T. Gravity has no single
  vector here; its potential (-2, 2, 0, 0) and pull (-2, 1, 0, 0) are given as its parts.
- The Einstein column's corner has G on (its laws in `cube.LAWS` are Einstein's and Schwarzschild's); the sheet's
  comment calls it the corner c = 1.
