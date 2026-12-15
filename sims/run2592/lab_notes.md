# Run 2592: the one-loop moment: window, coupling's normalization, the modem's continuous read-out

Follows run 2591 (commit 26831acf, CRY-NEW-411; `physics/particles/anomalous_moment.py`).

## Searched (before any prediction)

- `registry.py find anomalous moment`: CRY-NEW-411 (run 2591, the moment on the histories: a_2 = 8/5, ten times
  Schwinger) and CRY-NEW-341 (run 2467, the Lamb shift, where the anomalous moment's 5/6 piece is put in).
- `registry.py find Schwinger`: CRY-448 (parked target archive, Schwinger tunneling named as missing), CRY-666 (run
  1684, the walk's own Schwinger pair-creation exponent, a different Schwinger), CRY-NEW-411.
- `seen.py g-2 magnetic moment loop`: CRY-409, CRY-590, CRY-659, CRY-859 (charge as a steady source of turns), the
  record "the walk's own link current has Gordon's spin curl with g = 2 exactly" (run 2186), CRY-NEW-411; run 1645's
  note on plaquette current loops; run 1945's source list for the muon g-2 measurement.
- `seen.py gyromagnetic electron vertex photon`: CRY-666, CRY-963, CRY-964 (line experiments with typed couplings),
  CRY-1008, CRY-1203 (the W vertex, no projector).
- grep of the package for schwinger / g-2 / gyromagnetic: only anomalous_moment.py and its test (and an unrelated
  word in nuclei/test_deformation).
- Nothing on file ties the corner amplitude g_c of `particles.feynman` to the Coulomb law. The Coulomb strength is put
  in twice elsewhere: `light.kernel` writes V = q_e q_p (pi alpha) K_walk(r) with K_walk -> 1/(pi r) (four BCC poles,
  each 1/(4 pi r)), and `light.exchange` writes E = -2 g^2 c_a c_b <s, s> K(r) = (3/2) g^2 q_a q_b K(r) with "the strength
  and |exchange_factor(1)| go into alpha".

NEW relative to CRY-NEW-411: the window sweep below 30 and off the multiples of ten; the normalisation table; the
continuous read-out (all of question 3).

## Predictions (written before the computations of questions 2 and 3; see the slip for question 1)

1. Window. a_2 is a constant of the loop, not a rate: a_2(N)/N -> 0. It exists only at windows where the line comes
   back to itself with no corner (the tree non-zero). 8/5 is not special to the day.
2. Normalisation. The package fixes nothing: no computation brings the corner amplitude g_c into the Coulomb law, so
   the structure forces neither alpha = g_c^2 nor g_c^2 = 4 pi alpha. Under Heaviside-Lorentz the coefficient grows by
   4 pi (32 pi/5 alpha), away from Schwinger, not toward him.
3. Continuous read-out. With S^u = sum_j P_j e^(2 pi i j u/30) (j the principal angle) the insertion read over one tick is
   X_bar = int_0^1 S^-u X S^u du = D + (30/(2 pi)) Y,  D = sum_j P_j X P_j (X averaged over the tick's orbit),
   Y = sum_(j != j') P_j X P_j' (zeta^(j'-j) - 1)/(i (j'-j)).
   (a) The tree is unchanged at every return window: the sum over the ticks of a period integrates a trigonometric
       polynomial exactly. (b) A 1/pi appears in the loop, as (15/pi) times a number of Q(zeta_60): a_2 = r + (15/pi) y.
   (c) a_1 stays zero. (d) The eigenvalue -1 of the tick (multiplicity 15) has no principal angle: +15 and -15 give
       different results; a complex part may appear. (e) The coefficient does not come down by ten to 1/(2 pi); it stays
       of order one.

## Slip (question 1)

The window sweep (probe1, probe4) ran before these notes were written, while reading the module; the existing test
already held a_2 = 8/5 at 10, 20, 30, 60 ticks. Prediction 1 is therefore not a clean prediction; it is recorded as
written. A second slip in the first probe of question 3: the corner on the insertion's own tick was dropped
(row_(N-t-1) S X instead of row_(N-t-1) (1 + C) S X); a check that the discrete form with X_bar = X reproduces
`insertion` caught it, and every number below is after the fix.

## Results

All in `physics/particles/anomalous_moment.py` (new functions after the run-2592 line; the old ones unchanged) and
`physics/tests/particles/test_anomalous_moment.py` (8 new tests, red first: AttributeError on every new name; then
green; 20 tests in all, 57 s).

### 1. The window (computed exactly; prediction 1 held)

- Each line comes back after its own period: e after p = 5 ticks with S^5 E_a = -E_a, L(-1) after 10 with +1
  (`return_period`). The tree, so a_2, exists only at N in p Z.
- theta's turn: a_2(N) = 8/5 on e at every N = 5, 10, ..., 60 and at N = 300; -18/5 on L at N = 10, ..., 60, 300.
  So a_2(N)/N -> 0: a constant of the loop, set by the line's own period (5 = a sixth of the day), not by the day.
- The screen's turn on e is not window-blind: 17 at even multiples of 5, -4 at odd ones (e_1; e_2: 9 and 4;
  e_4, e_5: 11 and 2); on L it is constant (384/25, 132/17, 264/25, 64/17, 164/25, 108/17).

### 2. The coupling's normalisation (searched; prediction 2 held)

No computation in the package joins a corner of the photon's roots (E8's root space, `particles.feynman`) to the
Coulomb law (`light.kernel`, `light.exchange`, E12's net). The structure forces none of
    Gaussian            g_c^2 = alpha          a = (8/5) alpha        = (16 pi/5)    alpha/(2 pi) = 10.05 x Schwinger
    walk kernel         g_c^2 = pi alpha       a = (8 pi/5) alpha     = (16 pi^2/5)  alpha/(2 pi) = 31.6  x
    Heaviside-Lorentz   g_c^2 = 4 pi alpha     a = (32 pi/5) alpha    = (64 pi^2/5)  alpha/(2 pi) = 126   x
(the walk kernel's: light.kernel writes V = q q (pi alpha) K_walk with K_walk -> 1/(pi r), four poles of 1/(4 pi r)).
Every reading with a pi moves the coefficient away from Schwinger. The only hint of structure: the package writes the
Coulomb law as alpha/r with alpha the charge squared (Gaussian), which matches alpha = g_c^2 IF the corner amplitude
is the charge; that "if" is the missing computation (`coupling_readings`, `one_loop_per_alpha`).

### 3. The modem's read-out (exact, in Q(zeta_60))

S^u = sum_j P_j e^(2 pi i j u/30), principal angles; the tick's spectrum on the 240 roots has every j from -14 to 15,
the eigenvalue -1 (j = +-15) 15 times. Over one tick

    X_bar = int_0^1 S^-u X S^u du = D + (30/(2 pi)) Y,
    D = sum_j P_j X P_j = (1/30) sum_s S^s X S^-s,       Y = sum_(j != j') P_j X P_j' (zeta_30^(j'-j) - 1)/(i (j'-j)),
    A_modem(N) = sum_t row_(N-t-1) (1 + C) S X_bar col_t = A_D + (30/(2 pi)) A_Y.

- (a) held: the tree equals the discrete tree at every return window; the Y part of the tree and the order g_c vanish
  (also on L).
- NEW: the steady part of theta's turn is -1/10 of the steady part of the charge on all 240 roots (the tick fixes one
  direction of the Cartan, so both averages are multiples of it). Hence the steady part gives r = 0 exactly: the whole
  one-loop moment of the read-out comes from the part of the turn that turns with the tick.
- (b) held, and more: on all five e, for both readings of the eigenvalue -1, at windows 5, 10, 30,

      a_2 = (30/(2 pi)) y,   30 y = (4/3)[11 sin(2 pi/5) - 7 sin(pi/5)] = (2/3)(11 phi - 7) sqrt(3 - phi) = 8.46283,
      y = (4 z + 22 z^3 - 18 z^9 - 4 z^11 + 11 z^15)/45,   z = e^(i pi/30)

  so a_2 = 8.46283/(2 pi) = 1.34690 (discrete day: 8/5 = 1.6 = 10.053/(2 pi)). The 1/(2 pi) of Schwinger's term is the
  read-out's own (the integral of e^(i phi u) over a tick, (e^(i phi) - 1)/(i phi), with phi = 2 pi m/30); what multiplies
  it is the algebraic number (2/3)(11 phi - 7) sqrt(3 - phi) of Q(zeta_60), 8.46 where Schwinger has 1. Family-blind on e.
  Against the measured a_e (CODATA 2022), Gaussian reading, one loop: 8.48 times (discrete: 10.07).
- (c) held: a_1 = 0.
- (d) held on L only: on the ten L(-1) the two readings of j = +-15 give complex conjugate a_2 (imaginary parts up to
  0.27); the common real part takes four values 1.94, 2.02, 2.27, 2.93 (L is not family-blind here; it was, -18/5, in
  the discrete day). On e the reading does not matter.
- The screen's turn is steady on every orbit (Y = 0): the read-out changes nothing (17, 9, 17, 11, 11 on the e).
- (e) held: the coefficient came down from 10.05 to 8.46 times Schwinger's, not to 1.

### Failed or partial

- Nothing brings the coefficient near 1: with the Gaussian reading the read-out misses by 8.46; the readings with a pi
  miss by more.
- On the L lines the read-out is not defined without a choice for the eigenvalue -1, and complex with either choice.
- A side remark, not used: y = 0.2820944 is within 1.2e-6 (relative) of 1/(2 sqrt(pi)) = 0.2820948; y is algebraic,
  so this is a near-miss of digits, kept only as a note.

## Limits

- One loop only for the read-out (insertion_modem works at any order, one_loop_modem stops at a_2); a_4 through the
  modem was not computed.
- The corners stay on whole ticks; only the insertion is read at a continuous phase. Reading the corners at a
  continuous phase too (a continuous-time interaction picture) is the next step and would change the loop's own sums.
- The principal angle is the choice that makes "a tick is the angle 2 pi/30"; other branches (j + 30 k) were not tried.
- Q(zeta_60) arithmetic is exact (Fractions modulo the cyclotomic polynomial); the numbers in the tests are its values.
- Tests: test_anomalous_moment.py (20, green), test_config (green), test_sides (green). test_numbers is RED on
  quantum/spin.py (113 -> 114 bare numbers), a file this run did not touch (it is modified in the working tree by other
  work); anomalous_moment.py has no bare number.
