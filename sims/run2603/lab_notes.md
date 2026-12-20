# Run 2603: the family wheel: is the family triangle seen from the side Koide's wheel?

The owner, 15 Dec: "Let's crack this family generation color nut once and for all." His picture: the three families
and the three colours are two triangles that coincide in E8; seen from the side, through the modem's projection, they
differ.

Code: `physics/modem/family_wheel.py`, tests `physics/tests/modem/test_family_wheel.py`, these notes (all three new;
names checked free with ls). Imports `physics.modem.families_from_the_side` (run 2602), `physics.machine.trinification`
(run 2600), `physics.particles`, `physics.particles.measured`, `physics.particles.quark_angle`, `physics.alphabet`. No
existing module edited.

## Searched first

- `registry.py find Koide circulant` (105 records with at least one word) and `find family triangle hand`; read:
  CRY-648 (Koide's circulant from E8's coupling with a P-invariant vacuum: (0, m, m), Q = 1/2; old labels, tower's P),
  CRY-658 (the flux delta from proper time is a gauge; only the triangle's holonomy stays), CRY-661 (both hands: M K M
  gives Koide's values, M K M^T a degenerate pair), CRY-668 (the T1 transport gives the Koide branch), CRY-677 (on the
  stack the helix gives the family flux = frame momentum kappa, delta = kappa/3; its value free), MAT-112 (the tower's
  mass wheel, a parked fit), CRY-664 and CRY-731 (Lean: three events of two round the triangle give
  1 + sqrt2 cos(delta + turn k/3), Q = 2/3 for every phase; Q = (1 + 2 sin^2 theta_B)/3), CRY-725 (for any E8 vector v
  and the family cycle P, cos(v, Pv) is rational, never 1/sqrt2), CRY-954 (the measured sqrt m at 45 degrees to
  (1, 1, 1), azimuth delta = 2/9 + 2.5e-6; old seats), CRY-1112 (no rational reading of a ring of three is
  Koide-balanced, by descent: g_0^2 + g_1^2 + g_2^2 = 4(g_0 g_1 + g_1 g_2 + g_2 g_0) has no nonzero rational solution).
- `seen.py Koide wheel triangle side projection`: CRY-1729, CRY-674 (the family helix), CRY-657, CRY-1112, the tower
  notes on the wheel. `seen.py Brannen phase family weight axis`: CRY-654, CRY-657, CRY-658, CRY-661, CRY-670, CRY-676.
- The 2/9 dossier (the older notes on the angle 2/9), section 3: by Lindemann-Weierstrass no angle phi
  with e^(i phi) algebraic equals 2/9 radian (row 36, CRY-784); 2/9 of a turn (rows 17, 18) is a different number.
- The package: `modem.projection.koide_sqrt_masses` and `koide_ratio` (Q = 2/3 for every delta, CRY-664),
  `particles.quark_angle.koide_parameters` (A, r, delta of three signed roots; there r = 1 is Q = 2/3, i.e. the
  package's r is this run's r/sqrt2), `particles.hand_pairing` (delta = alpha omega = 2/9 at |u| = 1/3, the
  observer's angle per tick), `particles.pdg_views` (koide_Q, tau from e and mu), run 2602's
  `modem.families_from_the_side` (the family A2 on the carrier of five; the golden gnomon on the screen).

New relative to these: none of them reads the family A2 of the ONE label set (places 1, 2, 3) as a triangle with an
off-plane centre and asks which axis of the modem's own objects it is projected on. CRY-1112 read rings of three
under a cycle along lattice directions (rational readings); here the axes include the screen and window parts of
theta and of the hypercharge direction, whose readings lie in Q(phi), outside the descent. CRY-725 and CRY-954 used the
old seats. The exact Brannen invariants (r^2 and cos^2 3 delta) as laws of a triple, and the E8 form of Koide's 45
degrees, are new as code.

## Predictions (written before computing)

P0. The centre. Each of family j's fifteen left roots is x_K + lambda_j with x_K orthogonal to the family plane and the
    same for j = 1, 2, 3 (the family A2's reflections fix everything off its plane); |lambda_j|^2 = 2/3 and
    |x_K|^2 = 4/3 (a root has 2). The colour triangle likewise: the Q roots of one family and one weak slot are
    y + mu_c, y the same for the three colours.
P1. The law of a reading. A reading along an axis a, g_j = <x_K + lambda_j, a>, has Brannen's form with
        A = <x_K, a>,   r^2 = |lambda|^2 |P_F a|^2 / A^2 = (2/3) |P_F a|^2 / A^2,
        cos 3 delta = sign(A) sqrt6 sum d^3 / (sum d^2)^(3/2),  d_j = g_j - A,
    so Q = (1 + r^2/2)/3, and Koide's Q = 2/3 is r^2 = 2, i.e. |P_F a|^2 = 3 A^2. All kinds on one axis share one
    |cos 3 delta| (the phase is the direction of P_F a in the family plane); they differ only in A, hence in r.
P2. The geometry. cos^2(g, (1, 1, 1)) = 1/(3Q) = 1/(1 + r^2/2): Koide is the 45 degrees, for every triple. In E8's own
    form, with a_x the axis's part along the centre x_K: r^2 = (|lambda|^2/|x_K|^2) |P_F a|^2/a_x^2 = |P_F a|^2/(2 a_x^2),
    so Koide is |P_F a| = 2 |a_x|: the axis leans at arctan 2 from the centre towards the family plane (cos^2 = 1/5),
    not cos^2 = 1/3: the three family roots have Gram 1 + J (not the identity), so R^3's 45 degrees is E8's arctan 2.
P3. The candidates (one tick, each tested once):
    b (hypercharge): family-blind, P_F b = 0, r = 0 for every kind: no wheel; colour also r = 0.
    theta: a lattice vector, readings rational, so r^2 != 2 for every kind (CRY-1112's descent); P_F theta != 0 (theta
      has 4/5 of its length on the carrier of five). Colour: P_3 theta != 0, so the colours SPLIT along theta at one
      tick (a contradiction with equal colours at one tick); the day's mean of every reading is A (no steady part on the
      triangle), so the colours are equal on the day.
    the screen's and the window's parts of theta and of b (P_s theta, P_w theta, P_s b, P_w b): readings in Q(phi);
      colour r = 0 exactly (the colour plane is the carrier of three, orthogonal to five); families split. I expect no
      r^2 = 2 and no cos^2 3 delta = 1/4 (no mechanism seen); values in Q(phi).
    the seesaw's E (the day's energy, a quadratic form): E(x_K + lambda_j) = E(x_K) + 2 B(x_K, lambda_j) + 4, linear
      in lambda_j; run 2602 found it the same for j = 1, 2, 3 for every kind, so r = 0: no wheel.
    Over the day the screen axis turns: W^-t P_s theta; r_t and cos^2 3 delta_t repeat with period five.
P4. The phase. Every reading above is algebraic, so cos 3 delta is algebraic and delta != 2/9 radian exactly
    (Lindemann-Weierstrass: cos(2/3) is transcendental). 2/9 of a turn has cos 3 delta = cos(2/3 turn) = -1/2,
    cos^2 = 1/4: possible in principle for an algebraic reading; I expect no candidate to give it.
P5. One round against the measured masses: the measured Brannen phases of charged leptons, up type and down type
    differ (|cos 3 delta| different); one axis gives one |cos 3 delta| to every kind, so no single axis can meet all
    three; I expect no candidate's (r, delta) near any measured triple.
P6. Colour on the same wheel: r_colour = 0 on b, the seesaw and the four screen and window axes; r_colour != 0 along
    theta at one tick.

## Results (tests/modem/test_family_wheel.py: 17 pass, 6 expected failures that state targets; about 10 s)

Test first: the test file was written and run before the module existed (ImportError, red); the module followed.
First full run: 11 held, 3 failed: one on a slip (the Brannen law test: nsimplify turned float readings into nearby
rationals; floats are now left as they are), two because the screen and window parts of b are the zero vector (no
axis; P3's two candidates for b withdrawn, result below). After the coordinator's workflow rule (15 Dec), every
target not reached is an expected failure stating the target (an expected_failure decorator as in
tests/spacetime/test_horizons.py; a body that passes raises); passing tests state exact facts only.

Notation: phi^2 = phi + 1 (FS.golden(), read off the tick); sqrt5 = 2 phi - 1. r^2 in Brannen's convention
(r^2 = 2 is Q = 2/3; the package's quark_angle r is r/sqrt2).

### 1. The centre (P0 HELD)

All fifteen left kinds of family 1 have partners in families 2 and 3 with the same part x off the family plane:
each kind is a triangle x + lambda_j, |x|^2 = 2|lambda|^2 = 4/3. The coloured kinds of family 1 (Q in two weak
slots, u^c, d^c) are four triangles y + mu_c, |y|^2 = 2|mu|^2.

### 2. The law of a reading (P1, P2 HELD, exact for every axis and kind)

    g_j = <x + lambda_j, a> = A (1 + r cos(delta + j turn/3)),  A = <x, a>,  r^2 = |lambda|^2 |P_F a|^2 / A^2,
    cos 3 delta = sign(A) sqrt6 sum d^3/(sum d^2)^(3/2),  Q = (1 + r^2/2)/3,  cos^2(g, (1,1,1)) = 1/(3Q).

All kinds on one axis share one cos^2 3 delta. E8's form of Koide's 45 degrees: r^2 = |P_F a|^2/(2 a_x^2), so r^2 = 2
is |P_F a| = 2|a_x|: the axis leans at arctan 2 from the centre direction towards the family plane (cos^2 = 1/5 with
the centre, 4/5 with the plane). The brief's guess cos^2 = 1/3 FAILED: the three family roots have Gram 1 + J (not
the identity), so R^3's 45 degrees is E8's arctan 2.

### 3. The candidates

| axis | family r^2 | cos^2 3 delta | colour |
|---|---|---|---|
| theta (one tick) | 1/4, 1, 4 (A = -4/3, -1/3, 2/3; e^c: A = -1/3, r^2 = 4) | 1 (two families alike) | split: r^2 = 4 (Q one slot, u^c, d^c), 1 (Q other slot) |
| b (hypercharge) | 0 | none | 0 |
| screen part of theta | 40 (Q, u^c, e^c; A = -1/15); 40(13 - 3 phi)/121 (d^c, L) | 5/32 | 0 |
| window part of theta | 40 (Q, u^c, e^c); 40(10 + 3 phi)/121 (d^c, L) | 5/32 | 0 |
| screen part of b, window part of b | b lies wholly on the steady line, |P_X b|^2 = (5/6, 0, 0, 0, 0): no axis | | |
| seesaw's E | 0 (one E for j = 1, 2, 3, every kind) | none | |
| screen part of theta at tick t (e^c) | 5 phi^-4, 40, 20 phi^-4, 20 phi^-4, 40, then period five | 1, 5/32, 1, 1, 5/32 | 0 |

- P3 for theta HELD (rational, never 2; CRY-1112's descent). Exactly: along theta Koide asks
  A^2 = |P_F theta|^2/3 = 2/9 = alpha omega at the thirds (alphabet.alpha_omega_from_u(1/3)), while the centres read
  thirds of whole numbers, A^2 in {1/9, 4/9, 16/9}. The share product 2/9 appears as the squared centre Koide needs
  along theta; the lattice puts it between 1/9 and 4/9 (sqrt2/3 is no third of a whole number).
- P3 for b HELD; the two side parts of b WITHDRAWN as axes (zero vectors), a result: the steady direction has no side.
- P3 for the seesaw HELD (r = 0).
- P3 for the screen and window: HELD in kind (Q(phi), no r^2 = 2, no 1/4). New: one phase for both planes and every
  kind, cos^2 3 delta = 5/32; the 10 and the 5bar part by their centres only. Nearest to Koide: the 5bar on the screen,
  r^2 = 40(13 - 3 phi)/121 (about 2.69, Q about 0.78), and e^c at ticks 3, 4, r^2 = 20 phi^-4 (about 2.92).
- Over the day the screen wheel repeats with period five, as predicted.

### 4. The phase (P4 HELD)

Every candidate's cos^2 3 delta is in {1, 5/32}, algebraic: delta folded is 0, turn/6, or acos(sqrt(5/32))/3 (0.388 or
0.659 rad by the sign). 2/9 of a turn (cos^2 3 delta = 1/4) is not among them, and by Lindemann-Weierstrass no
algebraic cos 3 delta is cos(2/3): no projection of the package's objects has a phase of 2/9 radian (the dossier's
section 3, now as a test on this run's readings). The mismatch is the turn: a projection gives fractions of the turn
or algebraic angles; the measured phase is a count read in radians.

Measured (particles.measured, sqrt m, quoted scales, quark running ignored):
  charged leptons r^2 = 1.99999, delta = 0.222225 rad (within 1e-5 of alpha omega at the thirds, hand_pairing's
  law; held as a passing test); up type r^2 = 3.09, delta = 0.0745; down type r^2 = 2.39, delta = 0.1096. The three
  |cos 3 delta| differ (0.786, 0.975, 0.946): one axis, which gives one phase to every kind, cannot carry all three.

### 5. One round against the measured masses (P5 HELD: no hit)

Candidate wheels, read as sqrt m (m_2/m_1, m_3/m_2): theta (7.11, massless member), (massless member, 1), (1, 4);
screen (6.85, 10.47) for the 5bar, (6.85, 1.53) for the 10; window (1.53, 4.49), (6.85, 1.53). Measured: leptons
(206.8, 16.8), up (589, 136), down (19.8, 45.1). No candidate within a per cent; none within ten per cent.

### 6. Colour on the same wheel (P6 HELD)

Colour r = 0 on b, the seesaw, the screen and the window. Along theta at one tick the colours SPLIT (theta has 2/3 on
the carrier of three, the colour plane): a contradiction with equal colours at one tick, stated as an expected
failure (test_target_equal_colours_on_every_reading); over the day the colours' sums are equal.

### Expected failures (targets, each stated in its test)

Koide's Q = 2/3 from the triangle (e^c, L); Brannen's lepton phase; m_mu/m_e and m_tau/m_mu; m_c/m_u, m_t/m_c;
m_s/m_d, m_b/m_s; equal colours on every reading.

## Is the triangle seen from the side Koide's wheel?

In form, yes, exactly: every linear reading of a family triangle is Brannen's form, the centre is the part of the
root off the family plane, r is fixed by the axis's lean (|P_F a|/|a_x|) and delta by the direction of P_F a in the
family plane. Koide's Q = 2/3 is one lean, arctan 2 from the centre. In value, no: none of the package's axes has that
lean (theta's readings are rational; the screen's give 40 and 40(13 -+ 3 phi)/121-type values), and the phase of any
projection is algebraic, never 2/9 radian. What is missing: an axis of the package at arctan 2 from the family
centre (or a reason for the centre's reading to be sqrt2/3 along theta), and a phase that is a count read in radians
(a rate times a duration, as hand_pairing's alpha omega per tick), not an angle of the projection.

## Slips and limits

- The first Brannen test failed on a slip: nsimplify on float readings (now skipped for floats).
- P3 named the screen and window parts of b as axes; they are zero.
- Quark masses at the PDG's quoted scales, running ignored; the masses enter only as targets.
- The readings are linear (one tick) or the day's energy; the power that turns a reading into a mass is taken as
  sqrt m = reading (Brannen's), no other tried.
- Guards: test_sides (3), test_config (3), test_turn's guards (bare turn, pi, i/e/phi, the storey guard) and
  test_numbers' test_no_new_bare_numbers pass; family_wheel has no bare number. No Setting; no existing module edited.

- Driver removed from the package on 15 Dec, last in commit 1facc051: modem.family_wheel.hits_against_the_measured.
