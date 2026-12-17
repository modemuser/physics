# Run 2777: length and mass from the tick and the bit

Branch run/2777 from run/2769 (the bit a base unit). Budget 75 min, one round.

## Searched first

- `registry.py find`: "Margolus Levitin", "Compton bits", "mass meetings per tick", "Bekenstein area bits", "bits per tick": no record.
  "tick and bit": CRY-1867, CRY-738, BOT-385, STA-003, BOT-254, none on units.
- `seen.py Margolus`: CRY-183 (the Margolus-Levitin bound, open: a top-down target, the E12 spin-1/2 saturates it);
  test H-026 (`tests/laws/test_established.py`, the two-level superposition saturates t = pi/(2E)); run 1737's lab notes,
  line 16: "left chi becomes right chi at t = pi/(2m); rate of meeting 2m/pi" (CRY-617, CRY-635, computed on the old walk).
- CRY-1557 (7 Dec): omega = Q/30 the share of ticks carrying a bit, alpha the share of own time; no unit is missing
  between level and height. The package: `observer/particles/pdg_views.py` says "the electron's mass sets the scale":
  the package gives mass ratios only, no absolute mass.
- `math/cube.py`, `math/units.py` (run 2769): the four axes (T, L, M, bit), det(c, hbar, G) = -2 over (M, L, T).

New here: the projection of the four axes onto (tick, bit) with c and hbar as counts; the walk of today's package
(modem.translation.walk_spin) tested for the hand flip at the Margolus-Levitin time; the absolute masses as targets.

## Predictions (by hand, before computing)

P1. With c = hbar = 1 the four axes fall onto two: tick exponent = t + l - m, bit exponent = bit. c and hbar go to
    (0, 0), k_B to (0, 1), G to (2, 0). The kernel is span_Z(c, hbar) exactly (unimodular), so |det(c, hbar, G)| = 2
    is G's tick exponent: the one number left. Prediction: holds (it is linear algebra).
P2. Energy, mass, momentum, frequency at (-1, 0); time, length at (1, 0); area at (2, 0); force, power, curvature at
    (-2, 0); entropy at (0, 1); temperature (energy per bit) at (-1, -1); inverse temperature at (1, 1).
    Cells with |b| = 2 are empty of any textbook quantity.
P3. The cube's eight corners land on four points (the hbar switch is invisible); in bits every law lies on the tick
    axis at 2 e_G, and the in-between laws (Hawking's luminosity and lifetime) are exactly those at |tick| = 4.
P4. The walk's rest state of one hand flips wholly to the other hand at t = pi/(2m): flips per tick nu = 2m/pi and the
    rest energy per flip rate is pi/2 exactly: Margolus-Levitin saturated, the pi/2 forced by the walk's mass term.
P5. Absolute masses: the package's bits per tick of the electron (its L root: Q = 15, nu = 1/2) and of the proton
    (u, Q, d roots: 12 + 16 + 14 = 42 a day, nu = 7/5) give masses of order the Planck mass: a miss by ~22 orders
    (electron) and ~19 (proton); the ratio 2.8 against 1836. Expected failures.
P6. lambda_C r_s = 2 l_P^2 is an identity (green). Its 2 is Schwarzschild's coefficient, not the determinant's: with h
    in place of hbar the coefficient changes (4 pi), the determinant does not. Expected failure for "the same 2".
P7. (the owner's later target) |g_t| = 2 exactly when w^t a = +-theta (Cauchy-Schwarz on norm-2 roots): the size-two bit is
    <theta, theta>. The cube's 2 is the area of the square spanned by hbar/c and G/c^2, two orthogonal roots of norm 2:
    the same kind of 2 (a root's squared length), no mechanism tying the quark's bit to G. Expected failure for
    "the same 2, with a mechanism".

Targets added mid-run from the owner (through the coordinator), each a test before code: the base is the tick and the bit
alone (0); the 2 left over is the size-two bit (6); area is bit, one unit plus counting, the 4 (7); a tick is an empty
bit: every quantity a count of ticks, mass per tick omega/alpha (8).

## Tested

`src/python/physics/tests/math/test_tick_and_bit.py` (LEVEL 1), written first and seen red (5 FAIL on missing code, the
rest xfail), then `physics/math/cube.py` (over_tick_and_bit, law_over_tick_and_bit, tick_and_bit_table, over_the_tick,
kernel_index_of_c_and_hbar, kernel_index_of_the_counts, over_the_constants, horizon_area_per_nat, compton_links,
schwarzschild_links, two_lengths_coefficient, QUANTITIES, CELL_LAWS, MARGOLUS_LEVITIN_FACTOR) and
`physics/modem/translation/hand_flip.py` (the walk's hand flip). Every xfail checked to fail by AssertionError.

## Results

11 green, 10 expected failures.

Green (computed, exact where it is linear algebra):
- (m, l, t, k) -> (t + l - m, k): c, hbar -> (0, 0); G -> (2, 0); k_B -> (0, 1); Lambda -> (-2, 0). Kernel = span_Z(c, hbar),
  index 1, so |det(c, hbar, G)| = 2 = G's tick exponent. Every law's tick exponent is even. [P1 held]
- Table: tick^-1: energy, mass, momentum, frequency, acceleration; tick: time, length; tick^2: area; tick^-2: force, power,
  curvature, mass^2; bit: entropy; tick^-1 bit^-1: temperature; tick bit: inverse temperature; tick^-1 bit: entropy rate;
  bit^-1: inverse entropy (no named law); bit^+-2: empty. [P2 held]
- The cube's 8 corners land on 4 points (0,0), (0,1), (2,0), (2,1), each a classical and a quantum corner. In bits every
  law on the tick axis; in between <=> tick^+-4 (Hawking's luminosity, lifetime). [P3 held]
- The walk: |<psi_L, W(0,m)^t psi_L>| = |cos m t| to 1e-12 for m = pi/(2k), k = 3, 5, 7; weight 1 in the other hand at
  t = k. Rest energy / flip rate = pi/2. [P4 held]
- lambda_C r_s = 2 l_P^2 for every nu; CODATA electron gives 2 within 5e-5.
- One bit of horizon = 4 ln 2 (c tick)^2 from CODATA c, hbar, G; 4 = Schwarzschild's 2 squared (from LAWS).
- With k_B a count: one unit, the tick (index 1); tick = sqrt(hbar G/c^5) = CODATA's Planck time to 5e-5.
- Every quantity: G's power = tick exponent / 2 (half-integer exactly for odd tick exponents).
- |g| = 2 <=> w^t a = +-theta; 2 carriers every tick; 60 over a day (Q, Qbar). Gram(hbar, G) = diag(2, 2), area 2.

Expected failures (targets stated): m_e (1.71e-8 kg from nu_e = 1/2: 1.9e22 x; needed nu_e = 2.66e-23), m_p (4.79e-8 kg
from 7/5: 2.9e19 x; needed 4.9e-20), m_p/m_e (2.8), both Compton lengths, the 2 of lambda_C r_s as the determinant (h
gives 4 pi), the 2 as the size-two bit, the 4 as the size-two bit squared, a bit as an area in general, mass per tick as
omega/alpha. [P5, P6, P7 held as predicted]

## Slips

- First draft of the mass helper had a stray pi/2 bookkeeping (cancelled to the same value; rewritten plainly).
- A test helper named pytest_two renamed.

## Limits

- 'One flip of hand = one bit' is a naming; the package forces only m = (pi/2)(flips per tick) on the walk.
- The tick-and-bit table is dimensional bookkeeping with c, hbar as counts; quantity names are the SI's, borrowed.
- Bit = 4 ln 2 tick^2 is the Bekenstein-Hawking law on a horizon, not a tie of the units.
- Pre-existing reds seen in touched tests, not from this run (same on run/2769): test_turn's pi guard
  (tests/established/test_est_thermodynamics.py lines 133, 145) and test_rotation_sheet (the PDF has 2 pages).
- Not in Lean; no hostile read.
