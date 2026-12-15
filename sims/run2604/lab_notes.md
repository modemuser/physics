# Run 2604: the family ladder: the place set aside and the tick's hand

The owner, 15 Dec: "Let's crack this family generation color nut once and for all."

Run 2602 (modem.families_from_the_side): through the modem's screen the three families split two and one (families 1
and 3 equal, family 2 apart: the mirror 1 <-> 3 of the pentagon about place 2), while the pair roots d^c, L on {0, j}
single out family 1 ((2/5) phi^2 on the screen for j = 1, (2/5) phi^-2 for j = 2, 3). The idea tested here: three
different values need the mirror broken, and the package has two things that break it: the set-aside place 0 (the
pairs are {0, j}, not {4, 4 - j}) and the hand (the tick runs 0 -> 1 -> 2 -> 3 -> 4, one way; the thirds in a fixed
order, BOT-339, QUA-127).

Code: `physics/particles/family_ladder.py`, tests `physics/tests/particles/test_family_ladder.py` (both new; names
checked free with ls). Imports `particles.mixing` (the family convention C1 and the package's family tables),
`particles.feynman` (the lifted tick), `particles.composites` (the holon's mass law on one vector),
`modem.families_from_the_side` (the planes), `modem.momentum` (the seesaw). No existing module edited.

## Searched first

- `registry.py find family hand mirror` (310 records hold half): CRY-644 (run 1670: under hypothesis H "three different
  family masses never occur (the copy block is skew)"), CRY-680 (the meeting reverses the family cycle, old labels),
  CRY-054 (nothing in the roots picks three, or a hand).
- `find set aside place ring`: CRY-NEW-50 (B - L a Cartan charge once k0 is set aside), CRY-1519, CRY-1703.
- `find generation order`: MAT-089, MAT-149/150 (old map: which 16 is left out), CRY-122.
- `find thirds fixed order hand`: BOT-339 (presumed: thirds in a fixed order), QUA-127, QUA-129, QUA-138, MAT-158
  (the order of the thirds labels a tetrahedron, not a hand), BOT-354.
- `seen.py family hand mirror tick direction`: CRY-996 (run 1830: ring-of-five tables give three masses with
  multiplicities 1, 2, 2), CRY-NEW-80 (the lens: "the ring's degeneracy survives, no hierarchy"; its open lead: "the
  hand of the thirds in a fixed order").
- `seen.py generation set aside place signed tick`: CRY-1716 (batch 29: with one joining root the tick's direction
  <a, W b> - <b, W a> = -1, 0, +1 over three generations, undirected quantities two values; open: "a label, not a
  mass ... nothing on file turns them into amounts"), CRY-1720 (no number of one root, no undirected number of a
  joined pair, tells three generations apart; forced for one root kept by the tick), CRY-1114 (run 1871: the mass graph
  on the five places), CRY-1626 (run 1959: the up-type table is antisymmetric, masses (r, r, 0)), CRY-1154.
- In the package: `particles/mixing.py` (run 2581) already holds the families' Dirac tables in convention C1:
  15 (0, sqrt3, sqrt3) for up, down and leptons on (1, 2, 3); the observer's turn only scales; with every right-handed
  root as partner three different values ((x - 3)(x^2 - 9x + 2) up, (x - 3)(x^2 - 15x + 52) down, 15 (sqrt2 - 1,
  sqrt3, sqrt2 + 1) leptons), the state (1, 0, -1)/sqrt2 kept by the swap of families 1 and 3.
- CRY-727 (no count gives the scale or the hierarchy), CRY-1718 (one value per kind at every place: the tick keeps r
  and cycles the places), CRY-1112 (no rational reading of a ring of three is Koide-balanced).

How this run differs: CRY-1716 found the directed number on the joining triples of one Higgs root, in the older
tick-frame labelling; CRY-1626 and run 2581 found (r, r, 0) on the families' tables. Here, in the one label set and
convention C1: (1) every per-family invariant of the three sectors' roots through the modem (screen, window, seesaw)
and the places along the tick's direction, tabulated; (2) the hand <a, W b> - <b, W a> on the family's own pair and on
every entry of the families' tables, and the lifted tick's signs along the walk from the set-aside place; (3) why the
package's law cannot give three family values: which weightings keep (r, r, 0), which keep the zero, and what a
weighting must do to lift both; (4) the colours.

## Predictions (written before the probes' code; the exploration scripts had shown the family tables' signs, the
## own pairs' fused sides and the own pairs' hand, marked (seen))

P1. What a mass couples.
  (a) Q, u^c, e^c (one place) are flat over j on the screen, the window and the seesaw; L, d^c (the pair {0, j}) split
      one and two on the screen and window ((2/5) phi^2 for j = 1, (2/5) phi^-2 for j = 2, 3) and are flat on the
      seesaw (run 2602).
  (b) The places: forward distance from 0 along the tick (1, 2, 3), backward distance to 4 (3, 2, 1), distance on the
      ring from 0 (1, 2, 2): the pair roots' split follows the ring distance, not the forward one.
  (c) The up quark's two roots (Q and u^c) both sit on one place: no family split from any share. The measured
      up-type hierarchy is the steepest: if this holds it is a contradiction, reported as one.
  (d) No family's own pair (doublet of family j, singlet of family j) is joined by the day (zero diagonal, run 2581);
      the holon's mass law m^2 = 4 E_e E_o of the fused own pair is flat over j (seen for leptons and down).
P2. The hand.
  (a) The day's sign S^DAY on every family root is +1 for the order-30 lift: flat.
  (b) The lifted tick's sign along the walk from place 0 to place j is not a property of the family: a change of the
      lift's gauge (conjugation by a character of the root lattice) flips it for some family, while the day's sign and
      every closed loop stay.
  (c) The hand of the family's own pair: +-1 for family 1 (the pair {0, 1} are neighbours on the tick), 0 for
      families 2, 3 (seen): two and one again, family 1 apart.
  (d) On the entries of the families' tables the hand takes -1, 0, +1 and the table of hands is not symmetric: it is
      the one directed number per entry.
P3. One value per family.
  (a) The package's law (the lifted day of the standing doublets, mixing.family_matrix) gives 15 (0, sqrt3, sqrt3) in
      every sector: two values, one massless.
  (b) The tables have zero diagonal and cycle invariant M12 M23 M31 / (M13 M32 M21) = -1. Then any weighting that is
      the same on the two entries of a pair of families keeps (r, r, 0) (by hand: det(x - M M^T) = x (x - a^2 - b^2 -
      c^2)^2), and any weighting by roots (rows times columns, F M G) keeps the zero (det F M G = det F det M det G
      = 0): every per-family invariant of P1, used as a weight on its roots, leaves the lightest exactly massless.
  (c) A weighting by the hand lifts the zero unless w(0)^2 w(-1) = w(+1)^3 in size (leptons); no law in the package
      weights entries by the hand (predict: none found).
  (d) Three values come out only as labels: the tuple (family weight on the screen, pair root on the screen) differs
      for all three families; the package has no law that turns it into one amount.
P4. The colours: every invariant above is the same for the three colours; the three colours' tables have one
    spectrum.

Added before the results, on the coordinator's rule (15 Dec): targets the package does not reach are expected
failures that state the target (pattern of tests/spacetime/test_horizons.py).

## Results (exact unless said; tests/particles/test_family_ladder.py: 16 pass, 3 expected failures)

### 1. What a mass couples

- Places: the tick cycles (0, 1, 2, 3, 4); set-aside pair (0, 4); forward steps from 0: (1, 2, 3); forward steps to 4:
  (3, 2, 1); ring distance from 0: (1, 2, 2). P1b held.
- Shares (a, b) = a + b phi, seesaw (E, u):
      Q, u^c, e^c (one place):  screen = window = 2/5 for j = 1, 2, 3
      L, d^c (pair {0, j}):     screen (2/5) phi^2 (j = 1), (2/5) phi^-2 (j = 2, 3); window the other way
      seesaw flat: L (15, -1/5), d^c (14, 0) for every j
  Partitions: leptons and down ((1,), (2, 3)) through the pair root; up ((1, 2, 3),) on every share of both roots.
  P1a held. The split follows the ring distance from 0, not the forward distance (P1b).
- P1c HELD, a CONTRADICTION: the up quark's two roots sit on one place each, so no share splits the up families,
  while the measured up-type span is the widest (ln(m_c/m_u) = 6.32, ln(m_t/m_c) = 5.29 at one scale; down 2.98,
  3.89; leptons 5.33, 2.82). Kept as the expected failure test_up_quarks_split_by_family.
- P1d held: no family is joined to its own singlet (zero diagonal); the fused own pair's sides are flat: leptons
  (3, 12), down (19, 20), up one value.

### 2. The hand, h(a, b) = <a, W b> - <b, W a>

- Own pair (doublet of j, its right-handed singlet): leptons (+1, 0, 0), down (-1, 0, 0), up (0, 0, 0). P2c held:
  family 1 apart (the pair {0, 1} are neighbours along the tick).
- On the tables' six entries: leptons and down take -1, 0, +1, neither symmetric nor antisymmetric; up is exactly
  antisymmetric, h(i, j) = -h(j, i): +1 when u is one step ahead of Q along the tick, -1 one step behind, 0 between the
  ends 1 and 3. P2d held, with the up's antisymmetry new.
- Lifted tick: S^DAY = +1 on every family root (P2a held). The sign along the walk from place 0 to j by W^(6 d)
  (6 = the least power that steps the ring and keeps the forces, computed) is (-1, -1, +1) for e^c and u^c in the
  package's gauge; conjugating the lift by a character of the root lattice (eta'(a) = eta(a) chi(a) chi(W a), still a
  lift, checked on every pair) flips it for some family and keeps the day's sign. P2b held: the open walk's sign
  belongs to the gauge, not to the family.

### 3. One value per family

- The package's law (lifted day of the standing doublets, mixing.family_matrix): zero diagonal, entries +-15, cycle
  invariant -1 in every sector and colour; det(x - M M^T) = x (x - 675)^2: masses 15 (0, sqrt3, sqrt3) for leptons,
  down and up alike. P3a held.
- Any weight equal on both entries of a pair of families (symbols w12, w13, w23): det(x - M'M'^T) = x (x - r^2)^2.
  Any weight by roots, F M G: det = 0. P3b held. Example: the L screen shares as column weights give masses squared
  0, 540 - 324 phi, 324 + 108 phi: three values with the lightest exactly massless.
- Weighted by the hand, w(-1) = w_m, w(0) = w_0, w(+1) = w_p, up to sign:
      det = 15^3 (w_p^3 - w_0^2 w_m)    leptons
      det = 15^3 (w_m^3 - w_0^2 w_p)    down (the leptons' hands reversed)
      det = 15^3 w_0 (w_p^2 - w_m^2)    up, every colour
  P3c: the predicted sign of the leptons' form was wrong (I wrote w_0^2 w_m + w_p^3; it is the difference): the zero
  stays when all weights are equal, as it must. For leptons and down any w with |w(1)| != |w(0)| lifts the zero; for
  the up only a weight that tells +1 from -1 does.
- The day itself weighs every entry alike (every even tick carries the same table: mixing.tick_profile): no law
  weighs by the hand in the day. P3c held in that form.
- BUT the package has a law that takes the hand in time: run 2585's corners in time order (mixing_broken.history
  tables, the later corner acting last). Not foreseen in the predictions (found during the run). With the standing
  doublets alone, at the turn 0, three-corner term or one and three corners:
      down: masses 0.0645 : 0.456 : 1 (three-corner), 0.0654 : 0.453 : 1; the lightest state mostly family 1 (share
            0.54), the middle mostly family 2 (0.77), the heaviest mostly family 3 (0.64): the order of the forward
            steps from the set-aside place, 1 < 2 < 3; steps ln = (1.96, 0.78) against (2.98, 3.89) measured;
      up:   (0, 1, 1), the table antisymmetric in the two families (run 2585's own test).
  Not robust over the readings (computed, digits): the three-corner term keeps the order 1 < 2 < 3 at the turn 2/9
  as well (0.073 : 0.503 : 1); one and three corners at 2/9 puts family 1 in the heaviest state (0.026 : 0.806 : 1);
  the whole day at turn 0 has the lightest mostly family 1 and the heaviest mostly 3 (0.20 : 0.29 : 1), at 2/9 the
  lightest mostly family 3. The up split appears only in the whole day with the X standing
  (run 2585: 0.248 : 0.984 : 1 at turn 0).
- P3d held: (screen share of lambda_j, screen share of L({0, j})) is three different pairs; no law of the package turns
  the pair into one amount.
- Expected failures (targets): three different non-zero masses in every sector from the package's law; the measured
  steps from the package's family masses within a tenth; the up quarks split by family.

### 4. The colours

Held: every share, the own pairs' hands and sides, the tables' hands and mass polynomials are the same for the three
colours.

## What the place and the hand do

The place (0 set aside) breaks the mirror 1 <-> 3 for the pair roots; the family weights break it the other way; as
labels the three families are then three different pairs, but no law turns labels into amounts. The package's mass
law on the families has cycle invariant -1, and that sign, not the mirror, is what pairs the masses: no undirected or
per-root weighting can give three values. The hand is the one directed number per entry, and the hand in time (corners
in time order) does give the down quarks three masses ordered by the forward steps from the set-aside place, family 1
lightest, family 3 heaviest; it leaves the up quarks paired because their hand is antisymmetric. Against measurement:
the down steps are too small and the second one far too small; the up sector, the steepest measured, is the one the
place and the hand leave unsplit.

## Slips and limits

- P3c's sign of the leptons' determinant was predicted wrong (sum for difference).
- I did not foresee that run 2585's time-ordered corners are a law that takes the hand; the results on it are computed
  in floats (singular values), the family order read from the largest share in each mass state.
- test_sides FAILS on the new module: particles.family_ladder reads the application modules mixing, composites,
  mass_law_guesses, mixing_broken and modem.families_from_the_side / modem.momentum; it needs one line in sides.py,
  "physics.particles.family_ladder": "application", which this run may not edit (sides.py is out of bounds).
- Guards: test_config's put-in test, test_turn's three guards pass; bare_in_source of the new module is [] (no bare
  number); test_numbers' ratchet not run whole (run 2601 is editing other modules).
- No Setting needed; no existing module edited.
