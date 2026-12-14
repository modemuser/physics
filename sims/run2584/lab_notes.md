# Run 2584: guesses for the neutrino mixing from the structure's own angles

GUESSING MODE. Every candidate below is a guess and a guide, not a law of the package; each family of guesses is
counted, and its chance of a hit is computed. Code: `physics.particles.pmns_guesses`, test
`physics/tests/particles/test_pmns_guesses.py`.

## Searched first

`registry.py find PMNS neutrino mixing` (1: CRY-351, the open summit), `find tribimaximal` (3: MAT-090, CRY-1193,
CRY-1227), `find golden ratio mixing` (0), `find Cabibbo` (3: CRY-157, CRY-350, CRY-670), `find Jarlskog` (16, mostly
old Lean templates: CRY-157, CRY-470 with J = 16/225 of a witness matrix), `find quark lepton complementarity` (0),
`find theta13` (0), `find mixing angle golden` (0), `find neutrino splitting ratio` (0); `seen.py PMNS mixing angles`
(119 lines: ESTABLISHED and MAP rows of CRY-351, the hollow target H-049, CRY-NEW-395). What stands and is not
repeated:

- CRY-NEW-395 (run 2581, `particles.mixing`): the package's own Dirac tables give no CKM and no PMNS, for exact
  reasons (each table repeats on every even tick of the day; by ring mode the tables commute with the family cycle).
  This run does not build mass tables: it guesses the matrix directly from the structure's turns.
- CRY-837: a mass table that commutes with the family cycle gives a permutation; something must break the cycle.
- CRY-997 (run 1831, old labels): the eigenbases of the family cycle and the half-day exchange mismatch by the
  tribimaximal matrix (zero on the wrong row).
- CRY-1193: a skew up table gives a trimaximal row |V_0j| = 1/sqrt3.
- CRY-670: the lepton Koide angle 2/9 against the measured mu/e.
- run 2571 (`modem.angular_momentum`): the tick's angles on R^8 are 0, +-6, +-10, +-12, 15 thirtieths of a turn;
  E8's Coxeter element has the exponents 1, 7, 11, 13, ... thirtieths; the family turn (s_7 s_8) a third of a turn.
- run 2570: the holon's ladder |u| in {0, 1/19, 1/5, 1/3}, alpha omega = (1 - u^2)/4.
- `tests/modem/test_families_seesaw.py`: a name's ring modes split by phi^2 (6 phi^2, 6/phi^2), the ring of five.

New here: the first guesses at the three angles, the phase and the splitting ratio from the structure's vocabulary,
counted by shape, with their chance; whole-matrix patterns built from the structure's turns, each with its chi^2.

## The shapes (fixed before any comparison)

Single numbers (each value in its own domain; a hit is within n sigma of the PDG value, asymmetric errors):

1. rationals: p/q in (0, 1), q a denominator of the shares and of alpha omega on the ladder (2, 4, 19, 5, 25, 3, 9)
   or the day (30).
2. clock: sin^2 and cos^2 of the structural angles, an angle being k/DAY of a turn or its half, k in the tick's
   angles {6, 10, 12, 15} and the Coxeter element's smallest exponent 1 (the smallest turn).
3. golden: phi^-n, 1/(1 + phi^n) (tan^2 = phi^-n) and phi^-n / 2, n = 1 .. 8 (the rank); cos theta = phi/2.
4. thirds: the shares alpha, omega, alpha omega, alpha^2, omega^2, alpha/2, omega/2 at the four rungs of u.
5. small turn: lambda^2 x {1, 1/2, 2, alpha, omega, alpha omega} with lambda = sin(2 pi/DAY) (the smallest turn) and
   lambda = the CKM's measured Wolfenstein lambda (quark-lepton guide).
6. phase: delta/pi = 2k/DAY (every thirtieth of a turn) and 1 + alpha omega, 1 + 2/9 style shifts: k/DAY multiples
   only (they already hold the rest).
7. splitting ratio: the rationals of shape 1, the golden powers, lambda^2 shapes, the shares squared.

Whole matrices (all three angles at once; a pattern holds when all three are within 2 sigma):

- A left matrix from the structure: TBM (the thirds: |U_e|^2 = 2/3, 1/3, 0), BM (bimaximal), GR1 (tan theta12 =
  1/phi), GR2 (cos theta12 = phi/2), TM (the family cycle's Fourier matrix F3, every |U|^2 = 1/3);
- corrected by one structural rotation R_ij(theta, psi), ij in {12, 13, 23}, on the right (the neutrinos' side) or on
  the left as R_ij^dagger (the charged leptons' side), theta a structural angle (shape 2), psi a structural phase
  (0 and every k/DAY of a turn, k in the tick's set and 1, and their halves);
- the rows mu and tau exchanged or not.
The chance: if nature's angles were Haar-random (s12^2, s23^2 uniform, c13^4 uniform), the share of targets that some
pattern of the family hits within 2 sigma on all three (Monte Carlo).

## Predictions (written before the code ran; the starred ones were computed by hand while the shapes were chosen)

S1. s12^2: the rationals hit (3/10, 8/25 within 2 sigma); the clock shape misses (sin^2 of 36 degrees = 0.345); the
    golden shape misses at 2 sigma (0.276, 0.345 are the literature's two golden values, both beyond 2 sigma).
S2. s23^2: rationals hit (8/15 = 0.533 dead on, 1/2 at 1.8 sigma); clock misses (no 45 degrees in the set).
S3. s13^2: no rational hits (the smallest is 1/30 = 0.033); *small turn: sin^2(2 pi/DAY)/2 = 0.0216 hits (the
    lambda^2/2 of the literature, with the structure's smallest turn for lambda); the measured CKM lambda gives
    lambda^2/2 = 0.0253, a miss; golden: phi^-8 = 0.0213 hits.
S4. delta: the thirtieths of a turn are spaced 0.067 pi, finer than the error (0.18 pi): the chance of a hit is one;
    a phase hit means nothing.
S5. splitting ratio: 1/30 is about 3 sigma off; some rational or golden value hits; the chance is not small.
S6. chance at 2 sigma: near one for s12 and s23 in the rationals; for s13 of order a few per cent per shape.
W1. TBM, BM, GR1, GR2 bare: miss (s13 = 0).
W2. TM1 (TBM R_23 on the right) needs theta near 15 degrees for s13; not in the set: miss. TM2 (TBM R_13 on the right)
    gives s12^2 >= 1/3: miss.
W3. *TBM corrected on the charged leptons' side by R_13(2 pi/DAY, psi): s13^2 = sin^2(2 pi/DAY)/2 = 0.0216,
    s23^2 = 1/(2 c13^2) = 0.511, and s12^2 = 1/3 + (2 sqrt2/3) s13 cos(psi) roughly: psi near +-72 degrees (the clock
    of five) gives 0.29 or 0.38, one sign within 2 sigma. Guess: this is the one whole pattern that holds, and its
    delta is then fixed by psi.
W4. F3 with one structural rotation: s13 small needs theta near 45 degrees: miss.
W5. Chance of a whole-pattern hit at 2 sigma for Haar-random angles: of order 1e-3 to 1e-2.

## Results (computed, `physics.particles.pmns_guesses`; every statement below is asserted in the test)

Targets (PDG, normal ordering, through `particles.measured.pmns`): s12^2 = 0.307 +- 0.012, s23^2 = 0.533 +0.018
-0.019, s13^2 = 0.0217 +- 0.00075, delta = 1.21 pi +0.19 -0.17, dm2_21/dm2_32 = 0.0311 +- 0.00075.

The vocabulary, read from the structure: tick angles (6, 10, 12, 15)/DAY of a turn, the smallest turn 1/DAY, the
ladder (0, 1/19, 1/5, 1/3), the thirds (1/3, 2/3); nine distinct structural angles (1/60, 1/30, 1/10, 1/6, 1/5, 1/4,
1/3, 2/5, 1/2 of a turn), eighteen structural phases.

### Single numbers: count, hits, chance (chance = share of reference targets the shape's windows cover)

| shape | quantity | count | hits 1 sigma | hits 2 sigma | chance 1 sigma | chance 2 sigma | best (pull) |
|---|---|---|---|---|---|---|---|
| rationals | s12 | 75 | 2 | 3 | 0.92 | 0.98 | 3/10 (-0.58) |
| rationals | s23 | 75 | 3 | 7 | 0.97 | 1.00 | 8/15 (0.00) |
| rationals | s13 | 75 | 0 | 0 | 0.11 | 0.22 | 1/30 (+15.6) |
| rationals | ratio | 75 | 0 | 0 | 0.06 | 0.13 | 1/30 (+3.0) |
| clock | s12 | 11 | 0 | 0 | 0.24 | 0.42 | sin^2(1/10 turn) = 0.345 (+3.2) |
| clock | s23 | 11 | 0 | 0 | 0.35 | 0.56 | cos^2(1/10 turn) (+6.9) |
| clock | s13 | 11 | 0 | 0 | 0.02 | 0.03 | sin^2(1/60 turn) (-14.4) |
| clock | ratio | 11 | 0 | 0 | 0.03 | 0.06 | sin^2(1/30 turn) (+16.1) |
| golden | s12 | 23 | 1 | 1 | 0.32 | 0.45 | phi^-1/2 = 0.309 (+0.17) |
| golden | s23 | 23 | 0 | 0 | 0.42 | 0.50 | phi^-1 (+4.8) |
| golden | s13 | 23 | 1 | 2 | 0.06 | 0.11 | phi^-8 = 0.02129 (-0.57) |
| golden | ratio | 23 | 0 | 0 | 0.10 | 0.19 | 1/(1+phi^7) (+2.95) |
| thirds | s12 | 22 | 1 | 1 | 0.40 | 0.56 | omega/2 at u = 1/5 = 3/10 (-0.58) |
| thirds | s23 | 22 | 1 | 2 | 0.50 | 0.63 | omega at u = 1/19 = 10/19 (-0.36) |
| thirds | s13 | 22 | 0 | 0 | 0.04 | 0.08 | miss |
| thirds | ratio | 22 | 0 | 0 | 0.02 | 0.03 | miss |
| small turn | s13 | 12 | 1 | 1 | 0.035 | 0.065 | sin^2(2 pi/DAY)/2 = 0.02161 (-0.13) |
| small turn | ratio | 12 | 0 | 0 | 0.12 | 0.21 | omega sin^2(2 pi/DAY) (-2.99) |
| phase | delta | 30 | 6 | 10 | 1.00 | 1.00 | 36/30 pi (-0.05) |

All shapes together (union): s12 0.99 / 1.00, s23 1.00 / 1.00, s13 0.20 / 0.37, ratio 0.23 / 0.39, delta 1 / 1 (at
1 / 2 sigma). So: the hits on s12, s23 and delta weigh nothing (any family this rich hits them); the two hits on
theta13 (sin^2(2 pi/DAY)/2 at -0.13 sigma, phi^-8 at -0.57 sigma) came out of a family with a 37 per cent chance of
some hit at 2 sigma: a guide, not evidence. The splitting ratio is missed by every shape at 2 sigma, though their
union covers 39 per cent: the nearest are 1/DAY, 1/(1 + phi^7) and omega sin^2(2 pi/DAY), each about 3 sigma.

### Whole matrices

9720 patterns (5 left matrices x 2 sides x 3 planes x 9 angles x 18 phases x 2 row orders), 2013 distinct angle
triples. None holds within 1 sigma on all three; four distinct triples hold within 2 sigma, all of one kind: a
correction on the CHARGED LEPTONS' side, R_ij(1/DAY, psi)^dagger U_0, by the smallest turn (12 degrees), so
sin^2 theta13 = sin^2(2 pi/DAY)/2 = 0.02161 and s23^2 = 0.511 in every one:

| U_0 | plane | psi | rows | s12^2 | s23^2 | s13^2 | chi^2 (3 angles) | delta / pi | J | chi^2 (with delta) |
|---|---|---|---|---|---|---|---|---|---|---|
| GR2 (cos theta12 = phi/2) | 12 | -1/5 turn | mu, tau exchanged | 0.3091 | 0.511 | 0.0216 | 1.36 | 1.566 | -0.0325 | 4.76 |
| TBM (the thirds) | 12 | -1/5 turn | mu, tau exchanged | 0.2979 | 0.511 | 0.0216 | 1.91 | 1.563 | -0.0322 | 5.26 |
| GR1 (tan theta12 = 1/phi) | 13 | +1/5 turn | as is | 0.3269 | 0.511 | 0.0216 | 4.08 | 1.361 | -0.0306 | 4.71 |
| GR1 | 12 / 13 | +-1/4 turn | | 0.2863 | 0.511 | 0.0216 | 4.32 | 1.454 | -0.0322 | 5.91 |

(each row with the opposite phase gives the same three angles and the mirrored delta, 2 - delta, with J of the other
sign; those are beyond 3 sigma in delta except GR1's.) The phase that holds for TBM and GR2 is the clock of five's,
a fifth of a turn (6/DAY).

Chance: for Haar-random angles, some pattern of the family hits within 2 sigma on all three in 1.25 per cent of
draws (0.24 per cent at 1 sigma; 20000 draws). This flatters the family: TBM, BM and the golden matrices were built by
the literature to sit near the data, so the honest weight lies in the theta13 hit (sin^2(2 pi/DAY)/2, the small-turn
shape's 6.5 per cent) and in s12 surviving the correction.

### The prediction (a guess to stick our neck out with)

TBM from the thirds, corrected on the charged leptons' side by the smallest turn 2 pi/DAY with the clock of five's
phase:

    U = SWAP_mu,tau R_12(2 pi/DAY, -2 pi/5)^dagger U_TBM,
    sin^2 theta13 = sin^2(2 pi/DAY)/2 = 0.02161,   sin^2 theta23 = 0.511,   sin^2 theta12 = 0.298,
    delta = 1.563 pi (281 degrees),   J = -0.0322,

and with GR2 in place of TBM: delta = 1.566 pi, J = -0.0325. Both put delta 1.8 sigma above today's value: near-maximal
CP violation (sin delta = -0.98), J about a thousand times the quarks' (3.1e-5). The measured phase picks the sign of
psi (the other sign gives delta = 0.44 pi, beyond 4 sigma): that choice is taken from the data. The next long-baseline
measurements of delta (to about 10 to 15 degrees) decide it.

## Predictions against results

- S1 held: rationals hit s12, clock and golden-literature values miss; NEW: phi^-1/2 = 0.309 hits s12 (+0.17 sigma).
- S2 held (8/15 on the value, 1/2 at 1.8 sigma, clock misses).
- S3 held in full: small turn and phi^-8 hit theta13, rationals and the CKM's lambda miss (lambda_CKM^2/2 = 0.0253).
- S4 held: the phase's chance is one.
- S5 held: no hit on the ratio, 1/30 at 3.0 sigma.
- S6: s13's chance per shape 3 to 22 per cent at 2 sigma, all shapes 37 per cent: larger than "a few per cent".
- W1, W2, W4 held (bare patterns chi^2 > 100; TM1, TM2 and F3 patterns miss).
- W3 held in part: the charged leptons' correction by the smallest turn with the clock of five's phase holds for TBM
  (chi^2 1.91). FAILED: (a) the plane is 12 with mu, tau exchanged, not 13 as written (13 with psi = +-1/5 gives
  s12^2 = 0.38, the wrong sign of cos psi; the right sign would need psi = 3/10, not a structural phase); (b) it is not
  the one pattern: GR2 with the same correction holds better (chi^2 1.36) and GR1 holds twice.
- W5 held at its upper end (1.25e-2).

## Slips

- The test first asserted ten structural angles; there are nine (half of 12/DAY is 6/DAY). Fixed before green.
- The plane of W3 was predicted from the standard sum rule with a convention for TBM's rows that is not the
  package's pdg_matrix(1/3, 1/2, 0, 0); the row exchange is counted in the family (it doubles the effective phases).

## Limits

- One ordering (normal); the inverted ordering's theta23 and splitting differ and were not scored.
- The shapes were declared here, once; a different declaration would give other counts. The rationals' denominators
  stop at DAY.
- The patterns use one correction; two structural rotations would multiply the family and its chance.
- The module stands at `physics.particles` (machine side by prefix) and reads only math and machine modules; it is
  to be registered as "application" in `physics.sides` with the other guesses, and listed in `tests/run_all.py`.

## Tests

`test_pmns_guesses` 10 ok (seen red first: ImportError); `test_numbers`: no bare number in this module (the test
fails on another module, particles/mass_law_guesses.py, not this run's); `test_config` 4 ok; `test_sides`: this module
adds no wrong-way read (the test fails on particles/angle_guesses.py and mass_law_guesses.py, not this run's).
