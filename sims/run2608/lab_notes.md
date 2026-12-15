# Run 2608: the rolling triangle: a triangle rolling inside the pentagon

The owner, 15 Dec: "if we kind of see the two triangles from the side, and it turns out it's a triangle and a
pentagon. Now imagine a triangle rolling inside the pentagon, where the corners click into place at every step. That
removes 2 things from the pentagon. So it leaves 3."

Code: `physics/modem/rolling_triangle.py`, tests `physics/tests/modem/test_rolling_triangle.py`, these notes (all three
new; names checked free with ls). One line added to `physics/sides.py`. No other existing file edited.

## Searched first

- `registry.py find triangle pentagon`: 0 records. `find fifteen 15 clock`: 0 records.
- `find rolling`: CRY-141, CRY-491, CRY-509 (inflaton "rolling", unrelated).
- `find three of five`: MAT-048 (old map: "why three of five differ from two" left open), CRY-996 (run 1830: ring-of-five
  tables give masses with multiplicities 1, 2, 2; "nothing singles out three of the ring's five places").
- `seen.py triangle rolling pentagon clock`: BOT-066, BOT-214, BOT-215 (the old gate loops: triangle, pentagon, latch;
  gates are off the map), CRY-1154 (batch 14: the tick's five places see only the pentagon average of a static link
  set; up (0.3804 x2, 0.2351 x2, 0) for a triangle of links), CRY-NEW-420 (run 2602: the two triangles from the side),
  CRY-1114, CRY-1168, CRY-1169.
- `seen.py Coxeter element fused clock colour family product`: CRY-NEW-417 (run 2599: no power c^k keeps hypercharge),
  CRY-NEW-419 (run 2600: c*^10 = W^10 t_family t_right t_weak).
- Read: runs 2602, 2603, 2604 lab notes; `modem/families_from_the_side.py`, `modem/family_wheel.py`,
  `particles/family_ladder.py`, `machine/trinification.py`, `machine/two_ticks.py`, `particles/mixing.py`
  (`family_matrix`, `tick_profile`, `turn_factor`).

New relative to these: none of them takes the product of the clock of three and the clock of five as one step (the
rolling), nor tabulates which colour corner sits on which family place over the rolling's cycle, nor weights the
families' table by the rolling's steps. Run 2604 found (r, r, 0) under every undirected or per-root weight and named
the hand as the one directed number; the rolling's step count between families is a second directed number, tested
here. CRY-1154's "pentagon average" is the day of the five places; the rolling's cycle is a different average (the
even ticks), tested here.

## The chapter: the test list (written first, run red)

TARGETS (expected failures until reached, each stating the target):
- T1 test_target_three_family_masses_from_the_rolling: the rolling gives three different masses in every sector
  (leptons, down, up), not two and one.
- T2 test_target_the_order_e_mu_tau: the lightest mass state is mostly family 1, the middle mostly family 2, the
  heaviest mostly family 3, in every sector (e < mu < tau, d < s < b, u < c < t).
- T3 test_target_koide_from_the_rolling: Koide's Q = 2/3 for the charged leptons' masses from the rolling.
- T4 test_target_brannen_phase_from_the_rolling: the rolling's lepton phase is Brannen's measured phase (from
  particles.measured), 2/9 radian = alpha omega at the thirds, to 1e-3.
- T5 test_target_lepton_mass_ratios: m_mu/m_e and m_tau/m_mu from the rolling within 1%.
- T6 test_target_up_quarks_split_by_family: the up quarks' table weighted by the rolling has three different masses.

FACTS (pass once established exactly):
- F1 the rolling as an element: R = W^k with k the least power advancing the clock of three by one, the clock of five
  by one and the clock of two by none; R = t_colour t_ring = W^HOUR W^(DAY/5); its order, characteristic polynomial,
  fixed dimension; whether it is a power of, or conjugate to a power of, the Coxeter element c' or the fused clock c*;
  the fused counterpart c*^k = -c*; which A2 of the quad each keeps; the group R generates.
- F2 clicks into place: at step s the places the triangle occupies and the two left empty; whether the empty pair stays
  {0, 4}.
- F3 the record over the cycle: for each family place, which colour corner sits on it at each step, how often it is
  empty, and the phase spiral(s/period) of each corner's visits.
- F4 the record fed to the family law: the rolling's step counts between families as weights on the table's entries
  (forward against backward), the cycle invariant that follows, the masses; the law of a table with equal entries and
  any phases; the rolling's day.
- F5 the colours stay equal: each colour corner visits every family place equally often, with equal-size phases.

## Predictions (written before the module; marked (seen) where the exploration printed it first)

P1 (F1). k = 16 by the Chinese remainder theorem (16 = 1 mod 3, 1 mod 5, 0 mod 2), so R = W^16 = W^15 W: the tick with
    its clock of two silenced. Order 15 = DAY/2; characteristic polynomial Phi_1^2 Phi_3 Phi_5 (seen); fixed dimension 2.
    Not a power of any Coxeter element and conjugate to none (a power of a Coxeter element has Phi_d^(8/phi(d))).
    gcd(16, DAY) = 2, so R generates the even ticks <W^2>. R keeps the colour A2 and turns it as the hour W^10 does
    (seen), and carries the family A2 (places 1, 2, 3) onto the ring A2 on places 2, 3, 4. The fused counterpart
    c*^16 = c*^15 c* = -c* has Phi_15 (seen), the class of c*^2 ((c*^2)^8 = c*^16, 8 prime to 15); it keeps no A2 of
    the quad (seen: it carries weak onto colour), so in the package's labels the fused rolling is not a turn of colour.
P2 (F2). The 15 Q roots of one charge (5 places x 3 colour slots) are one orbit of R (seen: Q, u^c, d^c, u, d orbits of
    15; e^c, L, e orbits of 5). The triangle's corners at step s occupy places {s+1, s+2, s+3}; the empty pair is
    {s, s+4}: it moves one place a step, and is {0, 4} only at s = 0 mod 5 (3 of the 15 steps). At step s the occupied
    places are convention C1's families with the set-aside place k0 = s: the rolling walks the set-aside place round
    the ring.
P3 (F3). Each family place is occupied 9 of 15 steps (three runs of three) and empty 6; each colour corner sits on it
    3 times. Corner c's visits to place j have the phase sum b_jc = spiral(t_jc/15) x (one common factor), t_jc the
    cell's index on the rolling orbit: equal size for all j, c; family j's phases differ from family 1's by
    (j - 1)/15 of a turn, up to whole thirds (the colour relabelling). The colour-blind occupancy has no part at the
    rolling's own phase 1/15 (period 5 against 15).
P4 (F4).
  (a) The rolling's day: every rolling step is an even tick and every even tick carries the same family table
      (mixing.tick_profile), so the rolling's average is the package's table and any phase spiral(m s/15) of the
      rolling multiplies the whole table by one number (zero for m != 0): no new table.
  (b) A per-family record (occupancy, colour phase) weights rows and columns: a unitary or scalar factor, masses
      unchanged.
  (c) The law of the table: a 3 x 3 table with zero diagonal, entries of one size a and cycle invariant
      chi = spiral(psi) has masses 2a |cos(turn (psi + k)/6)|, k = 0, 1, 2 (by hand: det(x - M M^dag) =
      x^3 - 6a^2 x^2 + 9a^4 x - 2a^6 (1 + cos(turn psi)), y = x/a^2 - 2, y^3 - 3y = 2 cos(turn psi)). Three different
      iff psi != 0, 1/2. Q = sum m/(sum sqrt m)^2 lies in [Q(0), 1/2]: never 2/3. The heaviest over the middle is at
      most 2.
  (d) The rolling's step count between families, s(j -> i) = the least s >= 1 with R^s carrying family j's one-place
      root of the sector to family i's, as the phase spiral(s/n), n the root's own rolling orbit: quarks n = 15 with
      s in {3, 6, 9, 12} (the colour must come back), leptons n = 5 with s in {1, 2, 3, 4}. Forward and backward
      differ (w+ != w-). The cycle 1 -> 2 -> 3 -> 1 is one full orbit (one roll round the pentagon), the reverse two;
      their phases are whole turns, so chi stays -1 in every sector: masses 15 (0, sqrt3, sqrt3) unchanged.
  (e) The same counts with the rolling's own step 1/15 for every sector: quarks unchanged; leptons chi = -1 x
      spiral(5/15) or its conjugate, psi = 5/6 (or 1/6) of a turn: three different lepton masses
      30 |cos(turn (5/6 + k)/6)| (about 10.3, 19.3, 29.5), steps 1.9 and 1.5; nothing near 206.8 and 16.8.
P5 (F5). Each colour corner visits every family place 3 times in 15 steps, phase sums of one size.
Targets: T1 to T6 all stay expected failures: (d) gives two and one everywhere; (e) gives three lepton masses only,
with steps below 2.

## Results (tests/modem/test_rolling_triangle.py: 23 pass, 6 expected failures; about 1.5 s)

Test first: the test file was written and run before the module existed (ImportError, red); the module followed. The
first full run had four failures, all slips in the tests: the family wheel's sector key is "charged leptons"; the
rolled family triangle sits on cycle[2:5], not cycle[1:4]; Koide's Q at psi = 1/2 met a float zero under a square
root (tolerance 1e-6 there); those were fixed. One fact was added after the records were printed (a place holds one
colour three steps, the next visit a third back).

### F1: the element (all HELD as predicted)

    R = t_colour t_ring = W^HOUR W^(DAY/5) = W^16 = W^(DAY/2) W,   16 = 1 mod 3 = 1 mod 5 = 0 mod 2

Order 15 = DAY/2; clocks Phi_1^2 Phi_3 Phi_5; two fixed directions (the steady line and the line of the clock of two).
No power of c' or of c* has these clocks: R is a power of the tick and of no Coxeter element, and conjugate to none.
gcd(16, DAY) = 2: R's fifteen steps are exactly the fifteen even ticks, <R> = <W^2>. R keeps the colour A2 and acts on
it as the hour W^10; it carries the family A2 (places 1, 2, 3) onto the ring A2 on places 2, 3, 4.
The fused counterpart: c*^16 = c*^15 c* = -c*, clocks Phi_15, and (c*^2)^8 = -c* (the class of c*^2). It carries the
weak A2 onto the colour A2 and keeps no A2 of the quad: in the package's labels the fused rolling turns no colour.
So the triangle rolling in the pentagon, as the owner draws it, is the side-by-side product of the tick's clocks of
three and five, not the fused clock.

### F2: clicks into place (HELD)

Orbits of R: Q, u^c, d^c, u, d in orbits of 15 (five places by three colour slots); e^c, L, e in orbits of 5. The 15 Q
roots of one charge are one orbit, the cells in rolling order (place, colour slot):

    (1,0) (2,1) (3,2) (4,0) (0,1) (1,2) (2,0) (3,1) (4,2) (0,0) (1,1) (2,2) (3,0) (4,1) (0,2)

The triangle is three cells in a row; at step s it covers cells s, s+1, s+2, i.e. places cycle[s+1], cycle[s+2],
cycle[s+3], and leaves {cycle[s], cycle[s+4]} empty. The empty pair MOVES one place a step in the labels' frame; it is
the set-aside pair {0, 4} only at s = 0 mod 5 (3 of 15 steps). At every step the occupied places are convention C1's
families with k0 = cycle[s]: the rolling walks the set-aside place round the ring. (In the frame that rolls along it
stands still, by construction.)

### F3: the records (HELD, one fact added)

Each family place: occupied 9 of 15 steps in three runs of three, empty 6 (two at a time), each colour 3 times:

    place 1:  0 . . 2 2 2 . . 1 1 1 . . 0 0
    place 2:  1 1 . . 0 0 0 . . 2 2 2 . . 1
    place 3:  2 2 2 . . 1 1 1 . . 0 0 0 . .

A cell stays a corner for three steps, so a place shows one colour for three steps; the next visit is the cell five
on, its colour a third back (5 = -1 mod 3): the clock of three, seen at a fixed corner of the pentagon, turns
backwards. Phases: b_jc = spiral(t_jc/15) b_0, b_0 = 1 + spiral(-1/15) + spiral(-2/15) (|b_0| = 2.827), t_jc the
cell's index: family 1 at t in {0, 5, 10}, family 2 at {1, 6, 11}, family 3 at {2, 7, 12}. Each family's three
colours add to nothing; the colour-blind occupancy has no part at the rolling's phase 1/15. Three families, three
phases (t = j - 1 mod 5, one fifteenth of a turn apart up to whole thirds), one size.

### F4: the record fed to the families' table

- The rolling's day (P4a HELD): every rolling step is an even tick, each carries the table once
  (mixing.tick_profile), so the rolling's average is the package's table; a phase spiral(m s/15) on the steps
  multiplies the table by sum_s spiral(m s/15) = 15 (m = 0) or 0. No new table.
- Per-family records (P4b HELD): rows and columns times phases and the common occupancy 9: masses unchanged.
- The law of the table (P4c HELD, exact, tested on two sets of phases): zero diagonal, entries of size a, cycle
  invariant spiral(psi):
      m_k = 2a |cos(turn (psi + k)/6)|,  k = 0, 1, 2
  psi = 1/2 (the package's -1): (0, sqrt3 a, sqrt3 a); psi = 0: (a, a, 2a). Koide's Q <= 1/2 for every psi (max at
  psi = 1/2), so Q = 2/3 is out of reach of any phase; the heaviest is at most twice the middle (2 at psi = 0).
- The rolling's steps s(j -> i) (P4d HELD):
      leptons (e, orbit 5):     s(2->1) = 4, s(3->1) = 3, s(1->2) = 1, s(3->2) = 4, s(1->3) = 2, s(2->3) = 1
      down (Q), up (u) (15):    s(2->1) = 9, s(3->1) = 3, s(1->2) = 6, s(3->2) = 9, s(1->3) = 12, s(2->3) = 6
  w+ != w-: the rolling tells forward from backward on every pair (a second directed number beside run 2604's hand).
  But the loop 1 -> 2 -> 3 -> 1 is exactly one orbit of the sector's root (5 or 15 steps: one roll round the
  pentagon) and the reverse loop two: as phases spiral(s/n) of the root's own orbit both are whole turns, and chi stays
  -1 in every sector: masses 15 (0, sqrt3, sqrt3) unchanged, the up quarks' zero kept.
- The roll's step 1/15 for every sector (rule 'fused', P4e HELD): the quarks' steps are multiples of three, chi = -1
  kept; the leptons' loop is a third of the roll, chi = -spiral(1/3) = spiral(5/6): three different lepton masses
      30 |cos(turn (5/6 + k)/6)| = 30 (cos(7 turn/36), cos(5 turn/36), cos(turn/36)) = (10.26, 19.28, 29.54)
  ratios 2 cos(turn/18) = 1.879 and 2 cos(turn/9) = 1.532 (the nonagon's numbers, y^3 - 3y = 1); lightest mostly
  family 3, middle family 1, heaviest family 2; Q = 0.348; Brannen's folded phase 0.561 rad.

### F5: the colours (HELD)

Each colour corner visits every family place 3 times in a roll, with phase sums of one size |b_0|.

### Targets (all six stay expected failures)

- T1 three different masses in every sector: the quarks keep chi = -1 under every rolling weight (their loop of
  families is whole rolls, the colour must come back); only the leptons split, and only with the roll's 1/15 step.
- T2 the order e < mu < tau: the quarks stay paired; the split leptons order (3, 1, 2), not (1, 2, 3).
- T3 Koide's Q = 2/3: Q <= 1/2 for every table with entries of one size; the rolling's leptons give 0.348.
- T4 Brannen's phase (measured 0.222225 rad, alpha omega at the thirds to 1e-5): the rolling's 0.561 rad. The
  rolling's own shares (3 of 5 places occupied, 2 empty) give alpha omega = (2/5)(3/5) = 6/25, not 2/9.
- T5 m_mu/m_e, m_tau/m_mu (206.8, 16.8): the rolling's (1.88, 1.53); the law caps heaviest/middle at 2.
- T6 the up quarks split: no; the up loop is whole rolls.

## What the rolling triangle does

The rolling is exactly the tick's clock of three times its clock of five, R = W^16, a turn of order 15 that keeps the
labels; its corners click into the cells (place, colour) of one orbit, three of the five places filled and two empty,
and the empty pair walks round the ring, so the set-aside place of convention C1 is the rolling's step. It gives the
three families three different phases of one size, and a directed step count between families (w+ != w-). It does not
give three masses: the families' table has entries of one size, its masses are 2a |cos(turn (psi + k)/6)| with psi its
cycle phase, and the rolling's loop round the families is one whole roll, so psi stays one half (chi = -1) in every
sector. What is missing is a weight that changes the SIZES of the entries, not their phases; the measured lepton step
m_tau/m_mu = 16.8 is beyond any phase (at most 2).

## Slips and limits

- Four test slips in the first run (above), none in the physics.
- The rule 'fused' gives the colourless leptons the roll's 1/15 step although their own orbit is 5; it is computed as
  the one alternative, not adopted. With it the leptons alone split; no other rule was tried.
- The weights are phases only; size weights from the rolling (co-occupancy by ring distance) are pair-symmetric and
  keep (r, r, 0) by run 2604's theorem; not coded separately.
- test_sides needed the module's side: "application" (it reads particles.mixing and particles.family_ladder, both
  applications, as family_ladder does); one line added to sides.py. Guards: test_sides, test_targets, test_turn's five
  guards, test_numbers (the new module has no bare number) pass; test_family_ladder and test_family_wheel unchanged
  and passing (their expected failures stand).
- No Setting needed; no other existing module edited.
