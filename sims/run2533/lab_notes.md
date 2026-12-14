# Run 2533: the row of the reduced Planck constant (the quantum of action) on the big sheet

Cells: row `$\hbar$` of `CONSTANTS` in `src/python/physics/cheatsheet.py`, columns E1..E7, holon, holons, waves,
projection, screen, lens, E10, E11, E13..E16, einstein, statistical, newton (E0 has 1; quantum has
E = hbar omega, p = hbar k, hbar = 1 on the walk).

## Searched first

- `registry.py find hbar action`, `registry.py find quantum of action`, `seen.py hbar`, `seen.py "planck constant"`.
  Closest: QUA-132 (old map, proven as bookkeeping): Planck's constant inside the net is the unit of turn; energy a
  turn a tick; a single factor converts energy, momentum and mass when E^2 = mu^2 + k^2 keeps unit coefficients;
  the exact law cos E = cos mu cos k has angles whose unit is the full turn. CRY-485 (parked archive: "unit of turn").
  Nothing on the new map or in the package states hbar storey by storey.
- Package: `modem/tick_laws.window_energy` (E_k = m c^2 DALETH/k), `walk_scale` (hbar/(mc) raster unit),
  `quantum/walk` (law_F, the step's phases), `modem/lens.level_speed` (u = alpha/n on circular levels),
  `e8/series` (Coxeter elements, clocks, Salem factors), `machine/tick.bits` (g_t), `machine/reflect.sides`,
  `modem/modulation` (carriers 1, 2, 3, 5 and their projectors).
- New relative to QUA-132: the unit of turn is followed storey by storey (each storey's clock turns a whole number of
  full turns per period), in the holon as a whole action per day, on the carriers, across the windows, in meetings,
  on the screen's walk and on the lens's circular levels; and two storeys where it cannot be.

## What is tested and why

hbar is the exchange rate between an angle (a phase) and an action (energy x time, momentum x length). A quantum of
action exists where something turns and comes back: the action of one closed period is then a whole number of full
turns, h = 2 pi hbar each (Bohr and Sommerfeld). So the test, column by column: where does a period close, and is
the action over it whole?

## Predictions (written before running)

P1 storeys E1..E8: the Coxeter element C_n has C_n^h = 1, every eigenvalue exp(2 pi i m/h), so every mode turns m
   whole turns in a period of h steps:
   E1 h=2 m={1}; E2 h=2 {1,1}; E3 h=6 {2,3,4}; E4 h=5 {1,2,3,4}; E5 h=8 {1,3,4,5,7}; E6 h=12 {1,4,5,7,8,11};
   E7 h=18 {1,5,7,9,11,13,17}; E8 h=30 {1,7,11,13,17,19,23,29}. Forms positive definite for n <= 8 (no direction
   of space beside: energy x time only, no momentum x length).
P2 holon: the action of a root over a day S = sum_t g_t^2 = E_e + E_o, whole; g_t in {0, +-1, +-2}, so g_t^2 in
   {0, 1, 4}; the least nonzero action a tick is 1; the mean action of a day over the 240 roots is 15 (mean square
   bit 1/2 x 30).
P3 waves: on carrier d = 2, 3, 5 the tick returns after d ticks (W^d P_d = P_d) and not before; modes turn j whole
   turns a period, j coprime to d: d=2 {1}, d=3 {1,2}, d=5 {1,2,3,4}; the steady part does not turn (j = 0).
P4 projection (windows): E_k k = DALETH m c^2 for k = 1, 2, 3, 5, 10, 30, 120: E = h nu with h = DALETH m c^2, the
   rest energy turning once a day.
P5 holons: in every meeting that keeps both sides of the pair (reflect.seesaw_kept) with a recoil, the action handed
   over a day, Delta B, is whole; the least |Delta B| is 1.
P6 einstein: scaling E by a and p by b keeps m^2 = E^2 - p^2 = 4 E_e E_o (times a^2) over the 240 roots only for
   b^2 = a^2: one hbar for energy and momentum.
P7 screen: the walk's law F(a, b, c, nu) is 2 pi periodic in every link phase and in the step's phase nu; the tick is
   orthogonal (its eigenvalues are phases); tick(k + 4 pi e_x) = tick(k), tick(k + 2 pi e_x) = -tick(k). CODATA
   h/hbar = 2 pi.
P8 lens: circular levels n_r = 0 (j = n - 1/2) read u = alpha/n; with the circular orbit's balance m u^2/r = alpha/r^2
   (hbar = c = 1) the action of one orbit is 2 pi m u r = 2 pi alpha/u = n h; with CODATA hbar, m_e, c, alpha the
   first orbit's radius is CODATA's Bohr radius.
P9 E10..E16: E10 and E16 have no cyclotomic factor: nothing of the clock returns, no whole action per period (the
   cannot-be cells); E11 {2}: h=2 m={1}; E13 {2,8}: h=8 m={1,3,4,5,7}; E14 {5}: h=5 m={1,2,3,4}; E15 {2,3}: h=6
   m={2,3,4}; the Salem root lambda_n > 1 never returns.
P10 newton: over D days a root's action is D (E_e + E_o) exactly (W^DALETH = 1); the share of one quantum, 1/(D B),
   goes to 0: the classical limit is many quanta.

## Results

Package: new module `src/python/physics/modem/action.py`; tests `src/python/physics/tests/modem/test_action.py`
(10 tests, registered in `tests/run_all.py` as "modem/action"). Seen red first (ImportError: no module action), then
all 10 pass. Also run: test_alphabet (4 ok), test_config (4 ok). The meeting test takes about 5 s (23 x 240 pairs).

- P1 held: E1..E8 periods 2, 2, 6, 5, 8, 12, 18, 30 with the predicted whole turns (the exponents); forms positive
  definite; eigen-angles checked numerically against exp(2 pi i m/h).
- P2 held: S = sum g_t^2 = E_e + E_o on all 240 roots; g_t^2 in {0, 1, 4}; least 1; mean 15 = 30 x 1/2.
- P3 held: carriers return after exactly 2, 3, 5 ticks (exact Fractions), Phi_d(W) P_d = 0, turns 1 | 1, 2 | 1..4.
- P4 held (it is the window law's shape): E_k k = DALETH m c^2 at k = 1, 2, 3, 5, 10, 30, 120.
- P5 held in part: least nonzero |Delta S| = 1 and every exchange whole and taken exactly by the body (6456 recoils).
  Not predicted: Delta S = 0 in 436 recoils (the sides change, only momentum moves); |Delta S| takes 0..9, 11, 13, 15
  and never 10, 12, 14; the largest is 15 = half a day.
- P6 held: (E^2 - 4 E_e E_o)/p^2 = 1 on every moving root.
- P7 held, with one slip: CODATA's hbar is tabulated to ten digits, so h/hbar = 2 pi holds to 1e-9, not 1e-12
  (first run failed at 1e-12; tolerance set to 1e-9).
- P8 held: alpha/u = n on circular levels; L = n hbar and r_n = n^2 a_0 against CODATA (1e-9).
- P9 held: E10 (Lehmer) and E16 have no clock; their Salem polynomials have n - 2 roots on the unit circle that turn by
  no fraction of a turn; det(C^k - 1) != 0 for k = 1..30 (exact). E11, E13, E14, E15: the predicted whole turns on
  the clock part; the whole element never returns.
- P10 held: over 1, 2, 4 days ticked one by one, S = D (E_e + E_o).

Cells delivered: `cells.tsv` (21 cells: E1..E7, holon, holons, waves, projection, screen, lens, E10, E11, E13..E16,
einstein, newton; E10 and E16 cannot be). Statistical left open: no test found here for a phase-space cell in h.

## Limits

- The projection cell (h = DALETH m c^2) is Planck's E = h nu laid on the window law; the window law's rest energy is
  the caller's scale (one put-in scale, as in modem.windows); the test checks the shape, not a value of hbar in SI.
- The lens cell uses the orbit's balance m u^2/r = alpha/r^2 (Coulomb with Newton) as the textbook law; alpha is
  CODATA's, as level_speed takes alpha given.
- The einstein cell is the identity E^2 - p^2 = 4 E_e E_o read as a constraint on two scales (QUA-132's bookkeeping,
  now on the 240 roots).
- The meeting test covers one root of each of the 23 rings as the light, all 240 as the body; not all 240 x 240.
- hbar's value in SI is not reached anywhere: everywhere hbar = 1, the unit of turn.
