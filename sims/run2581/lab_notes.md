# Run 2581: the mixing matrices from the package's own Dirac tables

Exploring (a guess is a guide and is said to be one). Code: `physics.particles.mixing`, test
`physics/tests/particles/test_mixing.py`.

## Searched first

`registry.py find CKM mixing` (2: CRY-1770, CRY-1774, old multi-storey fits), `find Cabibbo` (3: CRY-157, CRY-350,
CRY-670), `find PMNS` (15), `find CKM` (27), `find mixing matrix` (6: CRY-725, CRY-837, CRY-997, CRY-1193, CRY-1704,
CRY-1732), `find family mass matrix` (0); `seen.py CKM mixing` (81 lines; the hollow target H-097 with CRY-837 to
CRY-851). What stands and is not repeated:

- CRY-837 (batch 3): "mixing is forbidden by an exact rule as long as the family cycle keeps every charge": the family
  cycle P = s_7 s_8 keeps every charge and the weak root, so every up and down mass table built from E8 commutes with
  it and V is a permutation with no CP phase when the masses differ; on the bare joining matrix J - 1 (spectrum
  2, -1, -1) V is undefined. Missing thing (3): something that breaks the cycle differently for up and down.
- CRY-842 to CRY-848: amounts on the Higgs-shaped roots; only amounts NOT kept by the cycle, different for up and
  down, and different on a root and its opposite can mix; complex amounts within 5 per cent of equal reproduce the
  CKM (CRY-846), but nothing on the stack or E10 fixes them (CRY-847, CRY-848). CRY-849 withdrawn (the fit moved the
  masses); CRY-850: the half tick and 1/sqrt12 have homes, no construction.
- CRY-997 (run 1831, old labels): the family cycle and the half-day exchange give the tetrahedron's 24 symmetries;
  the mismatch of their eigenbases is tri-bimaximal, zero on the wrong row.
- CRY-1193 (reading A): M_down a sign diagonal, M_up skew 3 x 3, singular values (0, R, R): |V_0j| = 1/sqrt3.
- CRY-NEW-42, run 2313/2314: with the lifted tick the electron's day masses by ring mode are 15 sqrt10 (k = 0),
  15 tan(pi/5) (|k| = 1), 15 tan(2 pi/5) (|k| = 2); down = electron mode by mode, once per colour; up the same
  |k| = 1, 2 and massless at k = 0.
- CRY-NEW-390 (run 2576): the day's Dirac mass joins a doublet root a to a singlet root b exactly when b - a is a
  standing root; every non-zero entry is +-15; leptons 30 of 50, up 60 of 225 (same colour, different places), down
  90 of 450 (same colour, the doublet's place not in the singlet's pair).
- CRY-NEW-393 (run 2580): the 2024 review's CKM fit and direct values, Wolfenstein parameters, J.

New here: the 3 x 3 (and 4 x 4, 5 x 5) family mass matrices of the package's own day, in both of the package's two
family conventions, their singular value decompositions and V = U_L,u^dagger U_L,d, compared with the 2024 fit; what
breaks the cycle's commutation, tried with what the structure fixes; the same for the leptons against the PMNS.

## The construction (fixed before any comparison with the CKM; written into the test first)

The day D: the package's lifted day of the standing neutral L and Lbar (`masses.standing_day(masses.standing_higgs())`,
the day of `hand_pairing`). Its blocks are the package's Dirac tables (`masses.mass_tables`): u|Q(2/3), d|Q(-1/3),
e|L(-1), ring|L(0). A table has rows the right-handed (singlet) roots and columns the left-handed (doublet) roots;
M = U_R Sigma U_L^dagger, and the mixing is V = U_L,u^dagger U_L,d with the singular vectors ordered by ascending mass
(u, c, t against d, s, b).

The package has two family conventions; both are its own and both are carried:

- Places (convention C1: `particles.in_family`, `modem.unification.family`): one ring place k0 = 0 is set aside;
  family j is Q(j), u(j), e(j) at place j and d({j, k0}), L({j, k0}) on the pair; the three generations are
  j = 1, 2, 3 (`modem.unification.coefficients`' default). The family matrix is the table's block between those roots,
  one colour at a time (the doublet Q(j, c) carries both charges, so the left index j is shared by up and down).
- Modes (`masses.masses_by_mode`, `tests/modem/test_families_seesaw`): a family is a ring mode k = 0, +-1, +-2 of the
  table, the eigenvalue of W^6 (one ring step) on the doublet's roots.

## Predictions for (1) (written before the family matrices were computed)

F1. Places, 3 x 3, one colour: both M_u and M_d are 15 times a sign matrix with a zero diagonal (a family's two hands
    are never joined, CRY-NEW-390); the three colours give the same matrix up to signs.
F2. Each such matrix has a degenerate pair of singular values: (2, 1, 1) x 15 if the two 3-cycles of signs agree,
    (sqrt3, sqrt3, 0) x 15 if they differ. So V is fixed only up to a U(2) in the degenerate block; the singled-out
    state's overlaps are fixed, of size 1/sqrt3 or 1/3 to 2/3: no hierarchy. Miss of lambda by hundreds of errors.
F3. Modes: both tables are diagonal in one mode basis of the shared Q roots, so V is 1 mode by mode, undefined inside
    the degenerate +-k pairs (CRY-837's rule on the ring of five). Ordered by mass (down = electron: |k| = 1 lightest,
    k = 0 heaviest; up: k = 0 massless) V is a permutation with |V_ub| = 1: the worst possible miss.
F4. The full five places (5 x 5): the cycle commutes, V as in F3.

## Results of (1) as computed (before any CKM comparison was written; see the test)

Places, one colour, families j = 1, 2, 3 (k0 = 0), the down columns aligned to the up columns by the weak lowering
root (the doublet Q(j, c) as one object: E_(Q_d) taken as eps(w, Q_u) [E_w, E_(Q_u)], w = Q_d - Q_u the W root):

    M_u = M_d (up to signs) = 15 S,  S zero on the diagonal, +-1 off it;  singular values 15 (0, sqrt3, sqrt3)

in both sectors and all three colours: F1 held; F2 held with the second branch (the two 3-cycles of signs differ:
det S = 0). The singled-out (massless) states overlap with |<0_u|0_d>| = 1/3 for the triple (1, 2, 3) and 1 for
(1, 2, 4); the heavy pairs are degenerate, so the rest of V is undefined. All four families (4 x 4): singular values
15 (sqrt2 - 1) and 15 (sqrt2 + 1), each twice, in both sectors: two degenerate pairs.

## Predictions for (2) (written before the tries were computed)

The bare places construction already breaks the ring cycle (k0 and the triple break it); what it lacks is a split of
the degenerate pairs and a difference between up and down. Tries, each a rule the structure fixes, each with the
families (1, 2, 3), each fixed in the test before the comparison:

T1 partners: the left-handed square M^dagger M of the whole table (every right-handed root of the sector), on the
   families' doublets. Up and down differ (the up table has a massless k = 0 mode, the down not). Guess: the pairs
   split; V of order one off the diagonal (no hierarchy); |V_us| far from 0.225.
T2 the leptons' angle: the day at the observer's turn delta = 2/9 (Koide's angle of the leptons, run 2576); complex,
   so a CP phase can appear. Guess: degeneracy lifted, J non-zero, of order 0.1, no hierarchy.
T3 the chronon's turn: the day at delta = 2 pi f / DAY with f the sector's joined-pair chronon (up -5, down +1,
   leptons +9; run 2576): up and down turned differently. 30 delta is a whole number of turns, so the day still
   commutes with the tick: guess, the places construction keeps its degeneracy and V stays as in (1).
T4 the X: the X roots standing beside the doublets; the X joins one hand to itself (a hop), so it enters the Dirac
   tables only at second order, through one X meeting and one Higgs meeting in a day, D_H D_X + D_X D_H. Its first
   order effect inside the degenerate pairs fixes V independently of its small weight. Guess: the X splits the pairs in
   the up sector only (X = Q + u, run 2575), V non-trivial, no hierarchy.
T5 the gluon: the same with the gluon roots. Guess: colour-blind in the family index, no split.
T6 the tick's order: the X and the Higgs meetings time-ordered in the day (sum over t < t' of the X at t' after the
   Higgs at t, against the reverse). Guess: same as T4 up to signs.
Prediction for all six: no try gives the CKM's hierarchy (|V_ub| << |V_cb| << |V_us| << 1); the best |V_us| within
a factor two at most by chance; 0 hits of 9 magnitudes within 3 errors in any try.

## Predictions for (3), the leptons (before computing)

Charged leptons: e(i) | L({j, k0}) charge -1 on the families: zero diagonal, the same shape as the quarks.
Neutrinos: the type-I seesaw of the package (the ring orbit 0 standing at weight G, masses.seesaw_day): the light
Majorana matrix on the families' neutral L, m_nu = - m_D^T M_R^+ m_D (M_R^+ the pseudo-inverse of the ring orbit's
block). Guess: large angles (as the PMNS has), a degenerate pair again, the zero of the PMNS's theta_13 not given
(CRY-997's tri-bimaximal with the zero on the wrong row is the closest relative).

## Order kept

The construction tests (zero diagonal, the degenerate spectra, the block weights, the modes' commutator) were written
first and seen red (ImportError), then the module. The tries were written into the module (`TRIES`, `try_matrices`)
and into these notes before any CKM or PMNS value was read; the tests of the tries' values and of the misses were
written after computing them (they state what was found). The neutrino table was first written as -m_D^T M_R^+ m_D,
which is not the package's (its tables are not symmetric); replaced, before the PMNS was read, by the elimination of
the ring roots from the package's own neutral table (A - B M_R^+ C).

## Results (computed, `physics.particles.mixing`; every value below is asserted in the test)

### (1) The family matrices and V

The day's tables are 15 copies of one table: every even tick of the day carries the same Dirac block, every odd tick
none, in all three sectors (`tick_profile`). Places, families (1, 2, 3), one colour, the doublet aligned by the weak
lowering root:

$$ M_u = 15\,S_u,\quad M_d = 15\,S_d,\qquad (S)_{jj} = 0,\ (S)_{ij} = \pm1,\qquad
   \sigma(M_u) = \sigma(M_d) = 15\,(0, \sqrt3, \sqrt3), $$

the same for each colour. A degenerate pair in each sector, so V is fixed only blockwise; the block weights are

| triple | W(light u, light d) = \|V_ud\|^2 | measured 2024 fit | pull of \|V_ud\| |
|---|---|---|---|
| (1, 2, 3) (the package's default) | 1/9 | 0.94936 | -4000 errors |
| (1, 2, 4) | 1 (the light states coincide) | 0.94936 | +160 errors |

All four families (4 x 4): 15 (sqrt2 - 1) and 15 (sqrt2 + 1), each twice, in both sectors.

Modes: on all five places with every right-handed root of the table, [M_u^dagger M_u, M_d^dagger M_d] = 0 (to 1e-12):
one basis diagonalises both; V is 1 mode by mode and free inside the degenerate +-k pairs. That is CRY-837's rule on
the ring of five, exactly.

### Does this run escape CRY-837's rule?

CRY-837: a table that commutes with the family cycle gives a permutation (or, degenerate, nothing). Here the cycle is
one ring step, and the whole tables commute with it: the rule holds. The places convention escapes it only because
setting k0 aside and taking three of the four families is not kept by the step: the bare commutator is 0.22 on
(1, 2, 3) (relative norm) and exactly 0 on (1, 2, 4). So the escape is made by the convention, not by the tables. And
a second exact rule closes most of what is left: the tables are kept by the ring's reflections too (up to one sign a
family, the same for up and down), every three of the five places are kept by one reflection, so up and down share
its odd state: V = (one exact 1) + (one 2 x 2 rotation), for every one of the ten triples (`kept_reflection`); and the
day is real, so J = 0 for every construction here. The 1 + 2 pattern with J = 0 is the one CRY-1774 found on its
class C (an older multi-storey construction): the same zero, now with its reason.

### (2) The tries (fixed before the comparison)

| try | what it does to the tables | V |
|---|---|---|
| bare | 15 (0, sqrt3, sqrt3) both | blockwise: \|V_ud\|^2 = 1/9 |
| T1 partners (every right-handed root) | up^2/225: (x - 3)(x^2 - 9x + 2); down^2/225: (x - 3)(x^2 - 15x + 52); no degeneracy | \|V\|^2 = [[0, 0.88322, 0.11678], [1, 0, 0], [0, 0.11678, 0.88322]], J = 0 |
| T2 the leptons' turn delta = 2/9 | c(delta) times the bare tables, c = mean of e^(i delta t) over the even ticks, \|c\| = 0.0577 | as bare |
| T3 the chronon's turn delta = 2 pi f/DAY (f = -5, +1, +9) | c = (1/15) sum_(s<15) e^(2 pi i f s/15) = 0 since 15 does not divide f: every table vanishes | none (no masses) |
| T4 X at second order | the families' blocks of D_H D_X + D_X D_H are 0 (an X meeting changes the charge by 4/3 or 1/3) | as bare |
| T5 gluon at second order | 0 on every one-colour block (a gluon meeting changes the colour) | as bare |
| T6 X, time-ordered | 0 | as bare |

Against the 2024 fit (lambda 0.22501, A 0.826, rho-bar 0.1591, eta-bar 0.3523, J 3.12e-5): the only full V (T1)
has 0 of 9 magnitudes within 3 errors on either triple; lambda = |V_us| = 0.9398 on (1, 2, 3) and 0 on (1, 2, 4);
A, rho-bar, eta-bar follow from those (A = 0 on (1, 2, 3), lambda = 0 on (1, 2, 4)); J = 0 against 3.12e-5. Mass
order is the construction's; with any relabelling of the levels the V of T1 holds one exact 1 and a rotation of
sin^2 = 0.11678 (sin = 0.342, against |V_us| = 0.225 and |V_cb| = 0.042): no relabelling reaches the hierarchy.

What breaks the commutation: in the modes, nothing tried. Every even tick carries the same table, so any function
of time in the day (the observer's turn at 2/9, the chronon's turn, the order of two meetings) only multiplies the
table by one number; the X and the gluon cannot enter a Dirac table at second order (charge and colour). In the
places, the convention (k0 and the triple) breaks it, the partners split the pairs, and the ring's reflection keeps
one state shared.

### (3) The leptons

Charged leptons: the families' own table is the quarks' shape, 15 (0, sqrt3, sqrt3); with every e as a partner
15 (sqrt2 - 1, sqrt3, sqrt2 + 1). Neutrinos: the package's type-I table (masses.seesaw_day: the doublets plus one
standing ring orbit at large G), the ring roots eliminated, on the families' L(0): never degenerate; the splitting
ratio (m2^2 - m1^2)/(m3^2 - m2^2) is 0.308, 0.686, 1.119 or 3.445 over the four orbits and two triples, against
0.0311 measured (normal ordering).

PMNS (normal ordering: sin^2 theta_12 0.307, theta_23 0.533, theta_13 0.0217): with the partners' charged leptons,
8 constructions (2 triples x 4 orbits), 24 angles: none within 3 errors; the closest sin^2 theta_23 = 0.418 at 5.9
errors ((1, 2, 3), orbit 3); sin^2 theta_13 ranges from 2.4e-5 to 0.98. With the families' own e (degenerate) only
the light e's weights on the three neutrinos are fixed: orbit 0, (1, 2, 3): 0.038, 0.570, 0.392 against 0.678,
0.300, 0.022.

## Predictions against results

F1 held (and the colours agree exactly once the doublet is aligned). F2 held, second branch (det S = 0: the two
3-cycles of signs differ). F3 held in its exact part (V = 1 mode by mode, the pairs free); the mass-ordered
permutation with |V_ub| = 1 is that statement read with the modes' masses. F4 held.
T1 held (pairs split, V of order one) and more than predicted: an exact shared state (the reflection), not guessed.
T2 FAILED: no split and no phase; the turn only scales (not predicted: every even tick carries the same table).
T3 held in kind and stronger: not only the degeneracy is kept, every table vanishes.
T4 FAILED: the X does not split the up pairs; it never reaches a Dirac table at second order.
T5 held (no split; exactly zero). T6 as T4 (failed as predicted "as T4").
The all-tries prediction (no hierarchy, 0 hits) held. The lepton predictions held: large angles, the charged
leptons' degenerate pair; the PMNS's small theta_13 is not given (it ranges over the whole interval).

## The count

- Quarks: 7 tries x 2 classes of triples = 14 constructions (plus the modes and the four families, 2 more). Full V
  in 2 (T1); 0 of 18 magnitudes within 3 errors; 0 of 2 J. Blockwise in 10 (bare, T2, T4, T5, T6 on two triples):
  |V_ud|^2 = 1/9 or 1 against 0.949, 160 and more errors off; 2 (T3) without masses.
- Chance: a magnitude uniform on [0, 1] lands within 3 errors with probability 6 x error; summed over the 9
  magnitudes about 0.02 a V, 0.04 for the two. 0 hits against 0.04 expected: the count says nothing beyond the
  misses' size.
- Leptons: 2 kinds of partner x 2 triples x 4 orbits = 16 constructions; full U in 8: 0 of 24 angles within 3
  errors, against about 1.5 expected by chance for sin^2 uniform on [0, 1] (6 x (0.012 + 0.019 + 0.0008) an angle
  set): the constructions miss by more than chance does.
- Exact statements found on the way (computed exactly by their structure, asserted in the test): the day is fifteen
  copies of one table; the turn only scales and the chronon's turn empties; X and gluon give nothing at second order;
  the ring's reflection keeps a shared state for every triple; the day is real (J = 0).

## Slips

- The first neutrino matrix (-m_D^T M_R^+ m_D) assumed a symmetric Majorana block; the package's tables are not
  symmetric. Replaced before the PMNS was read.
- The first reflection check allowed no signs and found none for four triples; with one sign a family (the same for
  up and down) every triple is kept.
- The first Wolfenstein function divided by a zero |V_us| (A = 3e31 on (1, 2, 4)); now A is infinite there.

## Limits

- The X and the gluon were tried at second order with one Higgs meeting in a day, at the amplitudes the lifted tick
  carries; third order, or the X with two meetings, was not tried. The relative weight of the X's corners is free
  (a put-in if ever used); the second-order tries took the small-weight limit, which does not need it.
- The day is the package's plain day (carrier d = 1); the carriers 2, 3, 5 of the modulation were not tried as
  separate days for up and down.
- Masses at the scale of the tables; no running (the mixing does not run at the precision of these misses).
- PMNS: the normal ordering only; the ring orbit is the seesaw's put-in (masses.seesaw_day), all four counted.

## For the coordinator

- Register `"physics.particles.mixing": "application"` in `physics/sides.py` (it reads particles.masses and
  particles.hand_pairing); test_sides fails on those two reads until then.
- Put-ins: none read from config. The convention C1 (k0 = 0, the generations (1, 2, 3)) is the package's existing one
  (particles.in_family, modem.unification); the run carries both classes of triples instead of choosing. The ring
  orbit of the seesaw is masses.seesaw_day's existing put-in (all four counted). DEGENERATE_TOL, ZERO_TOL and
  PERTURB_EPS are numerics.
- Tests: `test_mixing` 15 ok (5 s); test_numbers ok (no bare number in the new module); test_config ok.
