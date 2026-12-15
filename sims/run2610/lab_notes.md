# Run 2610: colour as the quarks' extra motion in Koide's table

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Module: `src/python/physics/particles/colour_table.py` (application side; one line added to `physics/sides.py`).
Tests: `src/python/physics/tests/particles/test_colour_table.py`. Names checked free with ls before writing.

## Searched first

- `registry.py find colour Koide`: 0. `find quark Koide`: CRY-NEW-396 (run 2582: guesses for the quark angles, no uniform
  form hits up and down at once; the quark matches sit where chance covers most of the window). `find colour family
  table`: 0. `find nine places`: 0. Also `find Koide colour`, `quark masses colour`, `colour cycle family cycle`,
  `circulant colour`: 0.
- `find Koide` (103 records), the quark ones: CRY-658 (run 1681: "the quarks do not fit the same matrix", Brannen's form
  has Q = 2/3 for every phase; the identity weight would have to be 0.80 (up), 0.92 (down) against 1; the n-gon
  M_n = (n - 2) 1 + (u P + conj(u) P^-1)/sqrt2, Q = 2/3 only at n = 3), CRY-664 (Lean: the three events of two, Q = 2/3
  for every phase; identity coefficient n - 2), CRY-661, CRY-668, CRY-670.
- `seen.py Koide colour quark`, `seen.py family colour circulant nine`: nothing. `seen.py Koide quark`: runs 1745, 2570,
  2582. `seen.py colour cycle`: CRY-1734, CRY-1737, CRY-1844 (Lean: on a quark's three colours the colour cycle C and the
  own-time phase U obey C U C^-1 = omega U; no common eigenvector).
- Read: run 2609 (`particles/koide_table.py`, CRY-NEW-427), run 2608 (`modem/rolling_triangle.py`, CRY-NEW-425), run 2576
  (`particles/hand_pairing.py`: the colour sum of the joined pairs, |u| = 15/61 up and 3/73 down; one gluon fused; the
  hop variant delta = alpha omega/3), run 2579 (`particles/quark_colour.py`: SU(3) factors on the angle, chance-level
  hits), runs 2600 and 2602 (the fused hour as four turns of three; colour on the carrier of three, family on five).

New relative to these: run 2576's notes end with "colour in the form of the triangle (three colours as three events of
two) is not tried". Nobody has built the events of two on the nine cells family x colour, nor the commutant of the
family cycle and the colour cycle, nor the rolling's triangle at its clicks as a step of the nine cells, nor the
rolling's first return to the family cells. Those are this run.

## The chapter (the test list, written before the code)

The cells: a quark of one charge has nine cells (family j, colour c), j the ring place 1, 2, 3, c the colour slot; a
lepton three (family j). The family cycle P is the fused hour on the family weights (koide_table); the colour cycle C
is the hour W^HOUR on the colour slots (rolling_triangle.colour_turn), measured on the Q roots.

Facts (pass, exact where possible):
- F0 the steps from the package: C is a turn of three on the colour slots of every family's cells; the rolling's
  triangle, at the three steps where it clicks onto the family places, has its corners on the orbits of P (x) C (the
  joint step); the rolling's first return to the family cells is one cycle of nine whose cube is 1 (x) C^2 for the
  quarks, and P for the leptons.
- F1 the form forced on family (x) colour: the tables commuting with P (x) 1 and 1 (x) C are the nine P^a C^b
  (commutant of dimension 9, exact); eigenvalue sum c_ab w^(ak + bl) on the joint mode v_k (x) y_l; the colour-singlet
  modes (l = 0) carry the circulant d = sum_b c_0b, c = sum_b c_1b, Q = (1 + 2|c|^2/d^2)/3; every eigenvalue threefold
  (one colour triplet each) when the table is a function of one family-moving step P C^b alone.
- F2 the events of two on the nine cells, for the steps family (P (x) 1), joint (P (x) C, the rolling's clicks), both
  (their mean) and nine (the rolling's first return, a nine-gon): the effective family table on the colour singlet and
  on the colour average, each with d, |c|, Q exactly; whether |c|/d rises above 1/sqrt2 and by how much; the bound
  |c|/d <= s on the singlet for every mean of family-moving steps; a colour-only step adds 1 + sqrt2 Re v to the
  singlet's staying part.
- F3 the phase: tick (alpha omega at the sector's |u|, run 2609), shared (the joint step's angle over the clocks it
  advances: 1/2 for quarks, 1 for leptons), rolling (the family loop's rolling steps over the cell's own orbit: 5/15
  quarks, 5/5 leptons); each exact; and that the joint table's singlet carries the joint step's whole phase.
- F4 the leptons: every table and every phase rule gives back koide_table's lepton table exactly.
- F5 the masses of every (table, phase, view), one round, against the measured asks (a guide).

Targets (expected failures until reached; measured values from particles.measured through quark_angle, at one scale):
- T1 the down quarks' m_s/m_d and m_b/m_s from a table the package builds, within two PDG errors at one scale.
- T2 the up quarks' m_c/m_u and m_t/m_c, likewise.
- T3 the quarks' Koide Q (down and up) within two errors at one scale.
- T4 the leptons unchanged: every construction gives run 2609's lepton ratios to 1e-5 (must stay green).

## Predictions (written before the module)

P0. C maps slot c -> c + 1 at every family place (seen in the exploration); the clicks are at s = 0, 5, 10 with corners
    (1, c), (2, c + 1), (3, c + 2): the joint step is exactly P (x) C. The first return: (1, c) -> (2, c + 1) ->
    (3, c + 2) -> (1, c + 2) (three rolling steps through places 4, 0 with the colour advancing three): one cycle of
    nine, cube 1 (x) C^2. Leptons: P.
P1. Commutant dimension 9 = |Z3 x Z3|; the singlet law as stated.
P2. family: singlet = average = the lepton table (d = 1, c = s u). joint: singlet = the lepton table exactly (on the
    singlet C is 1), average d = 1, c = 0 (Q = 1/3), full spectrum the lepton values each three times. both (mean):
    singlet the lepton table, average c = s u/2 (|c|/d = 1/(2 sqrt2), Q = 5/12), full spectrum not colour-threefold.
    nine: singlet d = 7, c = s u (|c|/d = s/7, Q = 50/147). So colour as extra motion does NOT raise |c|/d on the
    singlet: it stays 1/sqrt2 exactly (the events' half share caps it: |c|/d <= s for every mean of family-moving
    steps), and the average lowers it. Rise above 1/sqrt2: zero.
P3. Phases: tick down 650/2601, up 546/2209; shared 325/2601, 273/2209; rolling 650/7803, 182/2209; leptons 2/9 in all.
P4. Leptons: every construction gives the run 2609 table exactly.
P5. Targets: T1, T2, T3 stay expected failures (r = 1 on the singlet in every construction that keeps colour
    threefold; the asks are r = 1.10 down, 1.27 up at one scale); T4 green.

## Added mid-run (coordinator): F6, the clock of two

The tick is 1 + W2 + W3 + W5; colour sits on W3, family on W5 (the ring), W2 has been in no table. W^(DAY/2) is the
clock of two alone. Probed, as facts (test list extended before the module was written):
- F6a up against down: W^(DAY/2) is the reflection in the W root and swaps the doublet's members; the hand on the
  Dirac entries split by clocks (projectors sum_t c_d(t) W^t/DAY, Ramanujan's sums); the lifted W^(DAY/2)'s sign on
  the right-handed roots; the day split into even and odd ticks, and the clock of two's sign on each Dirac row.
- F6b why sqrt m: whether a Dirac join is a step of W2; W2 on the doublet pair; the event of two at u = 1; whether run
  2609's table is the square root of M M^dag.
- F6c the -1: whether chi = -1 follows W2's sign; the tables on the doublet's W2 modes.
Predicted: the hand has no W2 part (W = W^-1 = -1 there: by hand); W2 fixes the singlets; chi = -1 in all sectors does
not follow any sector-dependent sign; the mode tables are sqrt2 times the tables.

## Red

First run: ImportError (no `physics.particles.colour_table`): every test red, the three targets xfail by ImportError.

## Results (22 facts and T4 green; T1, T2, T3 expected failures; about 3 s)

F0, the steps (HELD as P0). C: c -> c + 1 at every family place, 1 (x) C exactly. The rolling's triangle clicks onto
the family places at three steps of fifteen (s = 0, 5, 10), corners (1, c), (2, c + 1), (3, c + 2): the joint step is
exactly P (x) C (for the leptons, P). The first return to the family cells: one cycle of nine, F^3 = 1 (x) C^2,
commuting with 1 (x) C and not with P (x) 1; leptons: P. Orbits 15 (quarks) and 5 (leptons); a family loop is 5
rolling steps in both.

F1, the form (HELD). The commutant of P (x) 1 and 1 (x) C has dimension 9, spanned by P^a C^b (exact nullspace).
Eigenvalue on v_k (x) y_l: sum c_ab w^(ak + bl) (exact, symbolic). On the colour singlet a Hermitian table is the
circulant d = sum_b c_0b, c = sum_b c_1b, so Q_singlet = (1 + 2|c|^2/d^2)/3. A table of one family-moving step P C^b
has every eigenvalue threefold (colour triplets); the mean of P (x) 1 and P (x) C does not.

F2, the events of two on the nine cells (HELD as P2). Round one step's orbits: (n - 2) 1 + s (u g + conj(u) g^-1)
(n = 3 family and joint, 9 the rolling's return). The effective family tables, exact, s = 1/sqrt2:

    table   singlet (d, c)   |c|/d   Q        average (d, c)   |c|/d    Q
    family  (1, s u)         s       2/3      (1, s u)         s        2/3
    joint   (1, s u)         s       2/3      (1, 0)           0        1/3
    both    (1, s u)         s       2/3      (1, s u/2)       s/2      5/12
    nine    (7, s u)         s/7     50/147   no circulant     -        0.336 (computed)

The colour singlet is the view the mass law reads: it is an invariant subspace of every table here (each commutes with
1 (x) C), so its eigenvalues are masses of states of the table; the average is no spectrum of the table. Rise of |c|/d
over the leptons' 1/sqrt2 through colour: exactly 0 (family, joint, both); nine lowers it to 1/(7 sqrt2); on the
average joint gives 0, both 1/(2 sqrt2). The bound: for a mean of the events of the three family-moving steps P C^b at
phases u_b, the singlet is d = 1, c = s (u_0 + u_1 + u_2)/3, so |c|/d <= s, equal only when the phases agree. A
colour-only step at phase v adds 1 + 2 s Re v to the singlet's staying part and nothing to the moving part. Colour as
extra motion therefore does not move |c|/d toward the quarks' asks (0.78 down, 0.90 up): the events' half share caps it.

F3, the phase (HELD as P3). tick: down 650/2601 = 0.2499, up 546/2209 = 0.2472; shared (over the two clocks the joint
step advances): 325/2601 = 0.1250, 273/2209 = 0.1236; rolling (5/15): 650/7803 = 0.0833, 182/2209 = 0.0824; leptons
2/9 under all three. The joint table's singlet carries the joint step's whole phase u_f u_c (C is 1 there): the shared
rule is a rule on top of the table, not what the table gives.

F4, the leptons (HELD). Every table and every phase rule gives koide_table's lepton table exactly (sympy).

F5, the masses (one round; ratios m2/m1, m3/m2 at the singlet; Q; Brannen r, delta):

    sector  table/rule              ratios             Q       r      delta
    down    family|joint|both tick    2665, 14.72      2/3     1      0.2499
            ... shared                9.574, 28.39     2/3     1      0.1250
            ... rolling               4.217, 36.78     2/3     1      0.0833
            nine tick/shared/rolling  1.21/1.10/1.07, 1.60/1.70/1.73   0.340   0.143
    up      family|joint|both tick    1736, 14.91      2/3     1      0.2472
            ... shared                9.301, 28.62     2/3     1      0.1236
            ... rolling               4.147, 37.00     2/3     1      0.0824
            nine                      about 1.1, 1.7   0.340   0.143
    measured at one scale (guide)     down 19.77 +- 0.33, 48.91 +- 0.38;  up 556 +- 18, 199.1 +- 0.9
    asks (|c|/d, delta), one scale    down 0.781, 0.1048 (minus_down 0.861, 0.159); up 0.898, 0.0609 (minus_up 0.907, 0.066)

The averages: joint gives three equal masses; both (2.56, 4.34) down at tick, Q = 5/12. No (table, phase) is within
two errors of either sector's ratios; the shared rule's down phase 0.125 is nearest the down ask 0.105, but at r = 1
the ratios are 9.6 and 28.4 against 19.8 and 48.9.

F6, the clock of two (computed exactly unless said):
- (a) W^(DAY/2) negates exactly the two W roots and fixes 126 roots: every u, d, e, u^c, d^c, e^c, ring root and
  gluon; it moves Q, Qbar, L, Lbar, X and swaps Q_u(j, c) <-> Q_d(j, c). The hand h = <a, (W - W^-1) b> on every
  Dirac entry of the three sectors is wholly the clock of five's: the parts on the steady line, the clock of two and
  the clock of three are 0 entry by entry. The up quarks' antisymmetric hand (run 2604) is therefore NOT the odd mode
  of W2; it is W5's. The lifted W^(DAY/2) (an involution on the 240 root vectors) has sign +1 on every u, u^c (and
  ring, gluon) and -1 on every d, d^c, e, e^c: the right-handed up quarks are its even mode, the down quarks and the
  charged leptons its odd mode. The day is unchanged by it, and its odd ticks are its image of the even ticks; the
  package's Dirac tables sit wholly on the even ticks (the odd ticks give 0 there) and the odd ticks put the same
  entries, signed, on the doublet's other member. Each right-handed row is an eigen-row of the clock of two on the
  doublet pairs with its own sign: up +1, down -1, leptons -1. So up and down ARE the two modes of W2, in this sense:
  the up row joins the doublet pair's even mode, the down row its odd mode.
  Seen in the exploration only (not in a test): the lifted signs on the doublet members of colour 0 are (-1, +1, +1)
  over the families, of colours 1 and 2 (+1, -1, -1): colour-dependent, no family invariant.
- (b) W^(DAY/2) fixes every right-handed root: a Dirac join (doublet to singlet) is no step of the clock of two. On a
  doublet pair it is sigma_x in the basis (q, sign q'), and the event of two at u = 1 is s (sigma_z + sigma_x), the
  half-share mean of staying and that swap (an identity of 2 x 2 tables; run 2609's events pair families, not doublet
  members). Run 2609's sqrt m table squared has Q = 2/3; the Dirac table's masses (its singular values 15 (0, sqrt3,
  sqrt3)) have Q = 1/2: the events table is not the square root of M M^dag, and M M^dag is not the clock of two's full
  cycle in any table here.
- (c) chi = -1 in all three sectors, while the clock of two's sign on their rows is +1 (up), -1 (down, leptons): chi
  does not follow W2's eigenvalue. chi is unchanged by any sign on rows and columns, so the lifted signs cannot move
  it; on the doublet's W2 modes each table is sqrt2 times itself (chi = -1, |c|/d = 0 for the Dirac table). The package
  puts up and down on different modes of W2 but at one phase and one |c|/d. A table on family (x) colour (x) W2 that
  separates them would need an event on the doublet pair (or a weight by W2's sign); no law of the package puts one
  there, and none was built.

Targets: T1 expected failure (down ratios); T2 expected failure (up ratios); T3 expected failure (Q 2/3 or 50/147
against about 0.74 and 0.87); T4 green (all twelve constructions give run 2609's lepton ratios to 1e-5). No expected
failure in test_koide_table turns green (T5, T6 stay).

## Slips

- The test first called `singlet_view`; the module names the view `effective(T, sector, "singlet")`: the test was
  corrected (one line).
- The Dirac Q met a float zero mass under a square root: tolerance 1e-6 there, as in run 2608.
- F5's first test form only checked that Koide's form reproduces its own masses (true for any triple); it was replaced,
  before the module, by the checks r = sqrt2 |c|/d and delta = the rule's phase.

## Limits and what rests on what

- The cells use the Q roots (the doublet member of each sector's charge) for both quark sectors; the steps P and C act
  the same on the up and the down members.
- The views: the singlet is taken as the mass law's view (an invariant subspace); the average is computed beside it.
- The phase rules shared and rolling are rules on the package's counts (the clocks the joint step advances; the
  rolling's steps of a family loop over the cell's orbit); neither is what the joint table gives on the singlet, which
  carries the whole phase. None of them reaches a target; had one, the rule would be the choice to count.
- Tests run: test_colour_table, test_koide_table, test_rolling_triangle, test_hand_pairing, test_sides, test_targets,
  test_numbers, test_turn: all pass (expected failures as listed).
