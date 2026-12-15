# Run 2590: the thirtieth as one tick of the day (the PMNS turn read as time, not as a symmetry)

Code: `physics.particles.pmns_tick`, test `physics/tests/particles/test_pmns_tick.py`. Measured values only through
`particles.measured` (`pmns('normal')`, `pmns('inverted')`).

## Searched first

`registry.py find tick neutrino` (0), `find lonely chronon` (3: CRY-1832, CRY-2044, CRY-NEW-34; none on mixing),
`find tribimaximal` (4: MAT-090, CRY-1193, CRY-1227, CRY-NEW-409), `find tick mixing` (0), `find half-day exchange` (4:
CRY-966, CRY-968, CRY-971, CRY-997), `find neutrino tick evolution` (0), `find weak isospin tick swap` (0), `find photon
one frame meets` (0), `find PMNS` (18: CRY-351, CRY-NEW-395, CRY-1007, CRY-1783, CRY-1785, ...); `seen.py tick PMNS`
(19 lines: MAP rows of CRY-NEW-395, CRY-1007, CRY-351). What stands and is not repeated:

- CRY-NEW-409 (run 2586, `particles.pmns_turn`): the charged leptons' half of TBM is forced (signed circulant, one S3);
  the neutrinos' Klein split, the 1/DAY turn and the phase are put in; exact no-go: no element of W(E8) keeping the
  family roots turns them by 1/DAY (signed permutations: quarters and sixths). The mu row (1/6, 1/3, 1/2) gives
  delta = 1.573 pi +- 0.039 pi at the measured angles. This run reuses its Fourier basis F, the exchange E, the Klein
  basis and the type-I table.
- CRY-NEW-395 (run 2581, `particles.mixing`): each Dirac table repeats on every even tick of the day (tick_profile).
- CRY-NEW-397 (run 2584, `particles.pmns_guesses`): the guess and its angle helpers (angles, pull, chi2, jarlskog).
- CRY-1832: a lonely chronon's root has period DAY under E8's Coxeter element.

New here: the tick itself (the lifted tick of `particles.feynman`, the day's element) used as time evolution on the
lepton family space: the tables tick by tick, the powers of the tick that keep the families, the tick's spectrum on the
lepton and quark roots, the e and nu tables read at different ticks (all thirty offsets), the exchange at every offset.

## A first look (before the predictions; said so the predictions are read with it)

Printed once while reading `particles.masses` and `particles.mixing`: the lifted tick keeps every name and moves the
ring place by one; on the leptons it takes e(j) -> +-e(j + 1) (sign product round the five: -1) and L(-1) on the pair
{a, b} -> +-L(0) on {a + 1, b + 1}, L(0) -> +-L(-1): ONE TICK TURNS A CHARGED LEPTON DOUBLET INTO A NEUTRINO DOUBLET.
The per-tick tables S^-t M S^t (M the standing neutral L, Lbar corners) on the families' e: at even ticks the block
e|L(-1) is the bare table 15 x [[0, -1, 1], [1, 0, 1], [1, 1, 0]] / 15 (one tick's share), e|L(0) zero; at odd ticks
e|L(-1) is zero and e|L(0), in the aligned doublet basis (mixing.neutrino_doublet_root), is minus the even table. The
neutrino Dirac block ring|L(0) is non-zero at even ticks, ring|L(-1) at odd ticks.

## What is tested and why

The 1/DAY of the guess has no symmetry behind it (run 2586's no-go). The idea: it is not a symmetry but one tick of the
day, a time step; the charged leptons (which meet the standing doublet) and the lonely neutrinos may be read one tick
apart. Four constructions, each fixed here before the PMNS is read:

(a) The charged-lepton table tick by tick, M_e(t), t = 0 .. DAY - 1, on the families' e against the doublet component
    it meets; the relative rotation of the mass bases U_e(t)^dagger U_e(t + 1). Also the Schroedinger form: the powers
    S^t that map the families' roots onto themselves (up to sign) and how they act.
(b) U(s) = U_e(t)^dagger U_nu(t + s), s = 0 .. DAY - 1, with U_nu from (b1) the neutrino Dirac table ring|L per tick,
    (b2) the type-I table per tick (the doublet blocks at tick t + s, the ring orbit's day as run 2586), (b3) the
    type-I table with the ring orbit itself taken at one tick (its corners S^-t M_R S^t, not its day). The e basis
    is run 2586's cycle basis F (the mu-tau split put in, as there). Angles, delta, J against the data at every s.
(c) The lifted tick's spectrum on the lepton roots (e, L, ring) and on the quark roots: the eigen-angles per tick are the
    energies; the differences between the e modes and the nu modes are the candidates for a mixing turn of 1/DAY (a
    real plane turned by phi has the complex modes e^(+-i phi)).
(d) The exchange E (run 2586) on the neutrino tables of (b1), (b2), (b3) at every offset: the residual |E H E - H|/|H|.

## Predictions (written before the code below ran)

P1 (a) exact: M_e(t) = (-1)^t M_e(0) in the aligned doublet basis (the component met alternates L(-1), L(0)); the mass
   bases of t and t + 1 coincide: U_e(t)^dagger U_e(t + 1) is the identity on the electron and a unitary inside the
   degenerate mu-tau pair that is the identity in the cycle basis F. No angle, no phase beyond the overall sign.
P2 (a) exact: the powers S^t (t in 0 .. DAY - 1) that keep the three families' e up to sign are t = 0 mod RING (six of
   the day); S^RING acts on them as -1 (the sign product); on the families' doublets S^RING maps L(-1)(j) to L(0)(j)
   with the aligned sign up to one overall sign. So every family-keeping power is +-1 on the family space.
P3 (c) exact: the tick's eigen-angles on the lepton roots are multiples of 1/20 (orbits of length 5, 10 with signs); on
   e the odd tenths; 1/DAY is not among them and no difference of an e angle and an L(0)/ring angle is 1/DAY (1/DAY is
   not a multiple of 1/20). On the quark roots (orbits of DAY, colour's third) 1/DAY IS an eigen-angle. So a turn of
   1/DAY per tick needs the colour; the leptons cannot carry it.
P4 (b1) the neutrino Dirac table per tick is +- the even one at every tick; |U(s)|^2 does not depend on s; no offset is
   forced and offset 1 gives no 1/DAY.
P5 (b2) the same: the per-tick type-I table is the even one at every tick (the sign drops in B M_R^+ C and A); |U(s)|^2
   equals run 2586's type-I matrix (orbit 0) at every s: theta13 beyond 3 sigma.
P6 (b3) the tick carries the four ring orbits among themselves; the per-tick ring table changes with the tick, so U(s)
   does depend on s, with a period dividing 2 RING; no offset gives all three angles within 2 sigma; theta13 misses at
   every offset.
P7 (d) no offset makes any neutrino table keep the exchange (residual above 0.3 everywhere).
P8 If (b) forced an offset with all three angles, delta and J would be the prediction; P4 to P6 say none will.

## Results (computed, `physics.particles.pmns_tick`; every statement asserted in the test)

### (a) The charged-lepton table tick by tick: exact, no turn

With S the lifted tick and M the standing neutral L, Lbar corners, the families' block of S^-t M S^t in the aligned
doublet basis is

    M_e(t) = (-1)^t M_e(0),   met component L(-1) at even t, L(0) at odd t,   M_e(0) = [[0, -1, 1], [1, 0, 1], [1, 1, 0]]

(one tick's share of the bare table; the day's is ENTRY = 15 times it). So M_e(t)^T M_e(t) is the same at every tick
(square_drift = 0), the cycle basis F of run 2586 diagonalises every one, and U_e(t)^dagger U_e(t + 1) = 1: no angle, no
plane, no phase. The mechanism: the standing set (neutral L, Lbar) is carried by S onto the charged ones and back by S^2;
one tick moves the meeting from the charged doublet to the neutral one and flips one sign.

The Schroedinger form: the powers S^t (t = 0 .. DAY - 1) that map the families' e onto themselves up to sign are
exactly t = 0 mod RING (0, 5, ..., 25), with S^RING e(j) = -e(j) (the sign product round the five e is -1); on the
families' doublets the same six powers, S^RING L(-1)(j) = +L(0)(j) in the aligned basis, family to the same family. Every
family-keeping power of the tick is +-1 on the family space.

### (c) The tick's spectrum: the leptons carry tenths, the thirtieth needs colour

Exact, from the signed cycles (a cycle of length n with sign product p has the eigen-angles (m + h)/n, h = 0 for p = +1,
h = 1/2 for p = -1):

| name | roots | signed cycles | eigen-angles (turns) | 1/DAY |
|---|---|---|---|---|
| e | 5 | one of 5, p = -1 | the odd tenths (2k + 1)/10 | no |
| L | 20 | two of 10, p = +1 | the tenths k/10 | no |
| ring | 20 | four of 5, p = +1 | the fifths k/5 | no |
| Q | 30 | one of 30, p = +1 | the thirtieths k/30 | yes |
| u | 15 | one of 15, p = +1 | the fifteenths k/15 | no |
| d | 30 | two of 15, p = -1 | (2k + 1)/30 | yes |

So the tick's energies per tick on every lepton root are multiples of 1/10, and every difference between an e energy and
a neutral one (L or ring) is a multiple of 1/10: never 1/DAY. A real plane turned by phi per tick has the complex modes
e^(+-i phi); no lepton plane is turned by a thirtieth. The thirtieth is in the tick's spectrum only on Q and d, where the
orbit carries the colour's third, the weak half and the ring's fifth together, 1/30 = 1/3 + 1/5 - 1/2.

### (b) The two tables read ticks apart: no offset moves anything

Four neutrino tables, each at every offset s = 0 .. DAY - 1 (the e read at t = 0 and t = 1):

- 'dirac': the ring|L block on the families: ring|L(0) at even ticks, ring|L(-1) at odd, +- the even table. One tick's
  square is an open chain, H = 6 1 - 2 A, A the path 1 - 2 - 3 with no 1 - 3 link (up to signs), masses^2 6 - 2 sqrt2, 6,
  6 + 2 sqrt2; against F, |U|^2 = ((1/6, 2/3, 1/6), (5/12, 1/6, 5/12), (5/12, 1/6, 5/12)) exactly.
- 'type one': m = A - B M_R^+ C with the doublet blocks of the tick and the ring orbit's day: equal to run 2586's orbit-0
  table, |U_e i|^2 = (0.0377, 0.5698, 0.3925).
- 'ring tick': the ring orbit's own corners at the neutrino's tick; 'ring offset': the doublet blocks at the e's tick and
  the ring orbit's corners s ticks later (the lonely neutrino's two meetings at different ticks; this fourth kind was added
  after P6 failed, fixed in code before its scan was read). Both give the type-one |U|^2 above.

For every kind |U(s)|^2 has period ONE in s: U_nu(0)^dagger U_nu(1) has the eigen-angles (0, 0, 0). The tick keeps each of
the ring's four orbits (its cycles on the ring roots are the S^6 orbits themselves), and every table is a conjugate of
tick 0's by S^t, whose family block changes only by its component and a sign while the ring index is summed over a set
the tick keeps. No offset is forced; offset 1 gives no thirtieth.

The scan (4 kinds x 30 offsets x 2 row orders x 2 mass orderings = 480 readings): none has the three angles within
2 sigma; theta13 misses in every reading. Best: type one, inverted columns, s12 = 0.408 (+8.4 sigma), s23 = 1/2, s13 =
0.0377 (+21.5 sigma), chi^2 = 532; Dirac best chi^2 = 3.8e4 (s13 = 1/6).

### Not predicted: a real neutrino table against the cycle basis is mu-tau reflection symmetric

Every neutrino table here is real, and the cycle modes k = +1 and k = -1 are complex conjugates, so for every column v_i
of U_nu

    |U_(k=+1) i|^2 = |f_+1^dagger D v_i|^2 = |f_-1^dagger D v_i|^2 = |U_(k=-1) i|^2,

hence, at every offset and in every variant, sin^2 theta23 = 1/2 and, whenever J != 0, delta = pi/2 or 3 pi/2 exactly (the
published mu-tau reflection symmetry, also called cobimaximal mixing; what the package adds: the complex side is the
charged leptons' own family cycle, forced in run 2586, so ANY real neutrino table gives it). Against the data: s23 = 1/2
pulls -1.72 sigma (normal) and -0.85 sigma (inverted); delta = 3 pi/2 (the J < 0 branch) pulls +1.5 sigma; delta = pi/2 is
-4.3 sigma. Run 2586's construction (a complex turn on the electron's side) moves it to delta = 1.563 pi; its untouched
row sum rule gave 1.573 pi.

### (d) The exchange

|E H E - H|/|H| at every offset: 0.718 (Dirac), 0.955 (type one, ring tick, ring offset): constant in s, never kept. The
neutrinos' Klein split stays put in.

## The count

Fixed before reading: (a) the table at 30 ticks and the 30 powers of the tick; (b) 4 neutrino tables x 30 offsets x 4
variants = 480 readings of the three angles; (c) the spectra on 6 names and the e-L, e-ring mismatches; (d) 4 x 30
residuals. Hits: none on the three angles together; no thirtieth on the leptons anywhere; no offset forced.

Forced (exact): the tick turns the charged doublet into the neutral one and back; the charged leptons' and neutrinos'
tables repeat with period two in their met component and period one in their mass bases; the tick's lepton energies are
tenths; the thirtieth sits on the quark doublet and the d only; F against any real neutrino table gives theta23 = pi/4,
delta = +-pi/2.

Put in or chosen (none written to config; this run adds no typed number): the e basis F (run 2586's mu-tau split along
the cycle modes, choice 1 there), the ring orbit 0 for the type-one and ring tables (run 2586 scanned all four at
offset 0), the row order and the mass ordering scanned, not chosen. The thirtieth of run 2584's guess stays a put-in: it
is not a tick, a power of the tick or an offset between ticks on the leptons.

## Predictions against results

- P1 held exactly ((-1)^t, the component alternating).
- P2 held: t = 0 mod RING, S^RING = -1 on the e, +1 in the aligned doublet basis (L(-1)(j) -> L(0)(j)).
- P3 held on the leptons, sharper than predicted (tenths, not twentieths); FAILED in part on the quarks: u has no
  thirtieth (one cycle of 15, p = +1); Q and d have it.
- P4 held (Dirac: period one, the component alternating).
- P5 held (type one = run 2586's orbit-0 table at every offset).
- P6 FAILED: the tick keeps each ring orbit, and the ring's table at one tick gives the same light table at every
  offset: period one, not a period dividing 2 RING with s-dependence. The added 'ring offset' kind: period one too.
- P7 held (0.718, 0.955).
- P8: nothing forced, so no delta or J from an offset; the real-table form gives delta = 3 pi/2 (J < 0) with s23 = 1/2.
- Not predicted: the mu-tau reflection symmetry of F against every real table; the Dirac table's open chain and its
  exact |U|^2 in sixths and twelfths.

## Slips

- The quark-spectrum test first asserted the thirtieth on Q, u and d; red on u; replaced by the computed set (P3, part).
- The ring-tick test first asserted a period above one; red; replaced by period one for every kind (P6).
- The first scan test read theta13's pull with the normal ordering for every variant; changed to each variant's own
  ordering before the first green run.

## Limits

- The type-one and ring tables are scanned for ring orbit 0 only; the conjugation argument above holds for every orbit,
  tested for orbit 0.
- The neutrino tables are the package's own (one tick of the standing doublet, the ring orbit's day or corners); the
  X standing at the 2/9 turn (run 2585) and complex tables are not tried. A complex neutrino table breaks the mu-tau
  reflection; that is where a delta away from +-pi/2 has to come from.
- Masses and the splitting ratio are not scored (run 2586's table stands).

## Tests

`test_pmns_tick` 13 ok (seen red first: ImportError); `test_numbers` ok (no bare number added); `test_config` 4 ok;
`test_sides` fails on this module only for want of its registration: `physics.particles.pmns_tick` is to be registered as
"application" in `physics.sides` (it reads `particles.masses`, `particles.mixing`, `particles.pmns_guesses`,
`particles.pmns_turn`), and listed in `tests/run_all.py`.
