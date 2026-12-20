# Run 2597: the tick W and E8's Coxeter element c, side by side; the framework piped through c

The owner, 15 Dec: "it again reads like the same thing from two perspectives ... What if we take our framework and pipe
it through the Coxeter element? Will it just break? Or is it maybe usable ... as a mathematical tool?"

The tick is W = s_0 s_1 ... s_8 (E9's Coxeter element, the nine reflections of affine E8; `machine.tick.tick_matrix`).
E8's own Coxeter element is c = s_1 ... s_8 (the eight reflections). Both have order DAY = 30.

## Searched first

- `registry.py find Coxeter element`, `find tick Coxeter`: CRY-053 (Lean: c of order 30, c^15 = -1, eight rings of
  30), CRY-063 (Lean: W's E8 part is, after 70 mirrors, the product of the hub's three arms' turns, orders 2, 3, 5;
  "E8's own turn of thirty is a different element", Lean file Physics/Tick/TwoThirtiesApart: c fixes no vector,
  W fixes the day vector, no invertible rational matrix intertwines them), CRY-246 (all 256 orders: W of order 30, the
  day the nine-turn's own round), CRY-1617 (Lean: for each node, the other eight reflections times the node's own
  has order 30; for the affine node the other eight ARE E8's Coxeter element: W = s_theta c' is already there),
  CRY-1863 (computed: "predicted conjugate, are not"; W: det -1, polynomial (x-1)(x+1)(x^2+x+1)(x^4+...+1), 23 rings;
  c: det +1, Phi_30, 8 rings; bits counted with c give 5 classes of counts, not 7), CRY-563 (c's rings are
  Zamolodchikov's radii; "the E12 day's T_9 is not T_8"), CRY-552 (the day is an Eichler transformation), HL-102
  (c^15 = -1 negates every charge: nothing in E8 picks the 16 over its mirror), HL-12 (the tick taken apart at every
  node).
- `seen.py Coxeter element tick` and `seen.py affine node reflection conjugacy class Carter`: the same rows (HL-12,
  HL-19, HL-22, HL-25, CRY-1617); no Carter label for W recorded anywhere, no relation between the two spectra beyond
  "nothing in common", no run of the package under c.
- Package: `machine.tick` builds W from `e8.word(STANDARD_ORDER)`; `modem.modulation` splits W into the steady part and
  the carriers 2, 3, 5 by Ramanujan sums; `particles.feynman.tick_perm/signed_tick` lift W to the algebra;
  `quantum.thread.tick_generator` reads the lifted tick as exp(-i H).

New relative to those: the Carter label, the exact relation between the two spectra (below), and the whole framework
run under c.

## Predictions (written before computing)

Exact relations:
(a) W = s_theta c' with c' the eight reflections in the tick's own order (node 0 is applied last in STANDARD_ORDER):
    PASS (CRY-1617 has it in Lean).
(b) W: angles {0; 6, 24; 10, 20; 12, 18; 15}/30, rings 2, 3, 5, 6, 10, 15, 30 (23 rings); c: angles the units mod 30,
    eight rings of 30. PASS.
(c) W fixes the hypercharge direction (in the package: sum_i (2,2,2,-3,-3)_i CS5_i), parallel to the day vector b;
    c fixes nothing. PASS.
(d) Characteristic polynomial of W's E8 part Phi_1 Phi_2 Phi_3 Phi_5; Carter class A4 + A2 + A1 (conjugate in W(E8)
    to the product of the Coxeter elements of the three arms). c is in the Coxeter class E8, polynomial Phi_30.
(e) My guess before computing: the relation is the Chinese remainder theorem Z/30 = Z/2 x Z/3 x Z/5. W is the three
    clocks SIDE BY SIDE (a direct sum, plus the steady part): W = 1 + c_2 + c_3 + c_5 on 1 + 1 + 2 + 4 directions.
    c is the three clocks MULTIPLIED (a tensor product): c ~ c_2 (x) c_3 (x) c_5 on 1 x 2 x 4 = 8 directions. So c's
    angles are the SUMS (mod a turn) of one angle from each of W's clocks, not their union: 15 + {10, 20} +
    {6, 12, 18, 24} = the eight units mod 30. Prediction: conjugate in GL_8(Z) (Z[zeta_15] has class number one).
    And both split as g = g^15 g^10 g^6 (15 + 10 + 6 = 31): for W the three factors sit on orthogonal parts
    (a reflection, an order-3 turn of a plane, an order-5 turn of four directions); for c they all act on all eight
    (c^15 = -1, c^10 with Phi_3^4, c^6 with Phi_5^2). The modem's Ramanujan projectors read W on d = 1, 2, 3, 5 and c
    on d = 30 alone.

The pipe-through (switch `tick_element` = "eight reflections"):
- The owner's prediction: the labels in the tick's frame and everything built on the clocks of 2, 3, 5 break; pure
  counts of E8 (240, orbit sums of a whole day) hold; Euler's half turn appears only with c.
- Mine: LOST THE STEADY PART: the day vector b = sum_t c^-t theta = 0, so every day sum f = 0: drift = hypercharge,
  latch frames, generation day sums F..F+3, the seesaw's momentum, the steady carrier all break. LOST THE CLOCKS: the
  carriers 2, 3, 5 have rank 0 under c (only d = 30 lights); periods of single roots all 30. LOST THE ORBIT LENGTHS:
  23 rings become 8 of 30; ring-of-nine / C4 objects do not move (they do not read the tick). HOLD: 240, the mean
  square bit 1/2 (any element permuting roots keeps sum_t <c^t a, theta>^2 summed over all roots), sum of bits over
  a whole day = 0 per root (holds trivially under c, W holds it only for f = 0 roots), anything that needs only an
  element of order 30. The lifted tick: a lift of c to the algebra exists (any Weyl element lifts); its order 30 or
  60 I do not know.

## Results

### The exact relations (tests/machine/test_two_coxeter_elements.py, 9 tests, all pass at the default)

(a) PASS. W = s_theta c', c' = the eight reflections in the tick's order (node 0 is applied last), so c' = s_theta W.
    det W = -1, det c' = +1; c' has polynomial Phi_30 like c = s_1 ... s_8 (all Coxeter elements of a tree conjugate).
(b) PASS. W: angles k/30, k in {0, 6, 10, 12, 15, 18, 20, 24}; rings 2, 3, 5, 6, 10, 15, 30 (23 rings); W^15 has
    polynomial Phi_1^7 Phi_2 (a reflection) and negates 2 roots. c: k prime to 30; eight rings of 30; c^15 = -1.
(c) PASS. h_Y = sum_i (2, 2, 2, -3, -3)_i CS5_i = -5 b (b = (3, 6, 8, 15, 10, 6, 3, 1), the day vector): W h_Y = h_Y.
    det(c - 1) = 1: c keeps no direction.
(d) PASS. chi_W = Phi_1 Phi_2 Phi_3 Phi_5. The day vector's dominant image is omega_4 (the hub's weight); the Weyl
    element w taking b there gives w W w^-1 in the hub's stabiliser, acting on the arms {2}, {1, 3}, {5, 6, 7, 8} by
    Phi_2, Phi_3, Phi_5: a Coxeter element of A1 x A2 x A4. Carter's class A4 + A2 + A1 (CRY-063 had the 70 mirrors in
    Lean; the label is new). c: the Coxeter class E8, chi_c = Phi_30.
(e) PASS, the prediction held: the relation is the Chinese remainder theorem Z/30 = Z/2 x Z/3 x Z/5.
    - W = 1 (+) W_2 (+) W_3 (+) W_5 on 1 + 1 + 2 + 4 directions (a sum of parts); c ~ W_2 (x) W_3 (x) W_5 on
      1 x 2 x 4 directions (a product), conjugate in GL_8(Z): an explicit whole-number P, det +-1, with P c = K P,
      K = kron(W_2, W_3, W_5) built from W's own clock blocks. c's cyclic vector is the lowest root -theta (its eight
      images under c are a basis of E8).
    - Angles: spec W = {0} u A_2 u A_3 u A_5 (the union), spec c = A_2 + A_3 + A_5 mod a turn (the sums), with A_d the
      primitive angles j/d: 1/2 + 1/3 + 1/5 = 31/30 = 1/30 mod a turn. The two sets are disjoint. So c's smallest turn
      1/30 (pmns_guesses.smallest_turn) is W's three clocks added.
    - g = g^15 g^10 g^6 for both (15 + 10 + 6 = 31): for W the factors are a reflection, a turn of a plane (Phi_1^6
      Phi_3), a turn of four directions (Phi_1^4 Phi_5), on orthogonal parts; for c they are -1, Phi_3^4, Phi_5^2,
      each on all eight directions.
    - The modem's carriers P_d = (1/30) sum_t c_d(t) g^t over all d | 30: W lights d = 1, 2, 3, 5 (ranks 1, 1, 2, 4),
      c lights d = 30 alone (P_30 = 1). The modem sees W as a steady part and three carriers, c as one carrier of a
      day. There is no "same turn on different subspaces": the angle sets do not meet.

### The pipe-through: 55 tick-dependent test modules, 636 tests

Default ("nine reflections"): 636 pass, 0 fail (after the change to machine.tick). Under "eight reflections"
(PHYSICS_SET): 353 hold, 283 break (6 modules fail at import; their 71 tests are counted as broken). Wall time:
40 s under c, 91 s at the default (6 and 5 in parallel). Nothing skipped.

| module | tests | hold under c | break under c |
|---|---|---|---|
| atoms/test_binding.py | 15 | 0 | 15 (import fails) |
| atoms/test_hydrogen.py | 5 | 0 | 5 |
| e8/test_first_numbers.py | 5 | 4 | 1 |
| e8/test_icosian.py | 3 | 0 | 3 |
| e8/test_series_overview.py | 15 | 10 | 5 |
| laws/test_edge_cases.py | 5 | 0 | 5 (import fails) |
| laws/test_laws.py | 39 | 38 | 1 |
| laws/test_views_of_the_basics.py | 61 | 60 | 1 |
| machine/test_conservation.py | 7 | 3 | 4 |
| machine/test_loop.py | 9 | 4 | 5 |
| machine/test_plate.py | 28 | 15 | 13 |
| machine/test_reflect.py | 5 | 4 | 1 |
| machine/test_world.py | 10 | 0 | 10 (import fails) |
| modem/test_action.py | 10 | 6 | 4 |
| modem/test_e12_tick.py | 8 | 6 | 2 |
| modem/test_families_seesaw.py | 1 | 0 | 1 |
| modem/test_four_frame_window.py | 8 | 7 | 1 |
| modem/test_light.py | 8 | 4 | 4 |
| modem/test_modem.py | 25 | 10 | 15 |
| modem/test_momentum.py | 7 | 4 | 3 |
| modem/test_momentum_lens.py | 3 | 3 | 0 |
| modem/test_places.py | 12 | 0 | 12 (import fails) |
| modem/test_screen.py | 14 | 0 | 14 |
| modem/test_seesaw.py | 16 | 6 | 10 |
| modem/test_views.py | 4 | 4 | 0 |
| nuclei/test_chart_shake.py | 6 | 6 | 0 |
| nuclei/test_force.py | 11 | 1 | 10 |
| nuclei/test_seesaws.py | 14 | 1 | 13 |
| nuclei/test_sweep.py | 3 | 3 | 0 |
| particles/test_angle_guesses.py | 8 | 1 | 7 |
| particles/test_anomalous_moment.py | 20 | 2 | 18 |
| particles/test_masses.py | 13 | 1 | 12 |
| particles/test_particles.py | 12 | 10 | 2 |
| particles/test_pmns_tick.py | 13 | 0 | 13 (import fails) |
| quantum/test_gravity_entangles.py | 14 | 14 | 0 |
| quantum/test_thread.py | 11 | 9 | 2 |
| spacetime/test_dictionary.py | 10 | 4 | 6 |
| spacetime/test_durations.py | 6 | 3 | 3 |
| spacetime/test_gravity.py | 13 | 7 | 6 |
| spacetime/test_higher.py | 5 | 5 | 0 |
| spacetime/test_horizons.py | 16 | 15 | 1 |
| test_alphabet.py | 5 | 5 | 0 |
| test_labels.py | 7 | 2 | 5 |
| test_layers_sheet.py | 4 | 0 | 4 |
| test_machine_sheet.py | 12 | 12 | 0 |
| test_observer.py | 9 | 6 | 3 |
| test_paper.py | 40 | 29 | 11 |
| test_storeys_below.py | 5 | 1 | 4 |
| test_turn.py | 9 | 7 | 2 |
| test_universe.py | 16 | 0 | 16 (import fails) |
| test_unskew.py | 12 | 12 | 0 |
| thermo/test_boltzmann.py | 5 | 3 | 2 |
| thermo/test_entropy.py | 3 | 1 | 2 |
| thermo/test_information.py | 6 | 2 | 4 |
| thermo/test_temperature.py | 5 | 3 | 2 |
| all 55 | 636 | 353 | |

Breaks by group (sorted by the failing line and its error; 283 in all):

- LOST THE STEADY PART, 170 (b = sum_t c^-t theta = 0, every day sum f = 0): five_chi (five roots with f = -6
  summing to -b) cannot be found, which takes down the nucleons' slots, the seesaws, nuclei.force, hydrogen, the
  world, places, the universe, the photon roots of the anomalous moment, the base layer (58 tests behind import
  failures alone); drift = hypercharge (-f/6 = Y), the 28 roots that close against the 212 that do not (CRY-080),
  light is one link for 212, the four renderings' Gram 30, 24, 22, 24, the frame of 120 (= 4 |b|^2), the arrow and
  the now, the stack level against the paper's level (the throw s_0 is gone), the seesaw's ends f = -6Y and
  s2 = 30 T3 and with them the PDG table's matter seesaw (W mass from Fermi, sin^2 theta_eff, lepton places), wave
  velocity and fisheye (divide by the steady brightness), meetings in the world (nothing drifts, so nothing meets).
- LOST THE CLOCKS, 75: the carriers' ranks 1, 1, 2, 4 become 0 (only d = 30 lights), so brightness, forms, carrier
  periods, lowest harmonics, the dictionary "carriers are the forces" (|P_1 a|^2 = 6/5 Y^2, |P_2 a|^2 = 2 T3^2),
  colour by the hour (W^10), the three hours are the three colours, the icosians (the clock of five on the fixed four),
  the screen's A4 basis and cut-and-project, the standing Higgs set (closed under W^6, eight orbits of 5; not closed
  under c^6, which turns all eight directions), and with it masses, angle guesses, pmns_tick (13 at import),
  page demodulation, the thread's eigen-angles.
- LOST THE ORBIT LENGTHS, 11: 23 rings, period = ring length, the period-5 roots of the plate, the plate's period 60
  and run 2139's paths, each line's return period, the ring moved by one.
- THE COUNTS OF A DAY, 21: (E, Q) are a function of f for f != 0 (CRY-1509), so the seven classes become the five of
  CRY-1863; the action set {6, 12, 14, 15, 19, 20, 30}, the share product 2/9 on six roots, the storeys' births of u
  and the alphabet, the layers sheet.
- EULER'S HALF TURN, 2: test_turn's guard (W^15 != -1) fails because c^15 = -1; a quark reflected off an antiquark
  no longer comes back half a turn on (phase 15/30 is W's).
- OTHER, 4: E12's Coxeter stretch from the tick in the order t mod 4 and the balanced order's polynomial (the E12 tick
  is built on s_0's link), the beat of pure space [0, 28, 29] (a test written to tell which tick runs: it does), the
  sign of E8 on the links.

What holds under c (353): everything that needs only an element of W(E8) of order 30: order 30 in all 256 orders,
W^30 = 1 on E8, bits shift by one, the mean square bit 1/2, 126 empty and 114 carrying on every tick, a day brings
every root back, the turn of three and four, the ring of nine, the latch's identity A +- x, A +- y, Koide's 2/3 for
every phase; all label-only results (names, SU(5) x SU(5) counts, Pauli, B - L, confinement, hydrogen neutral); the
laws suite 38 of 39 (Einstein, Dirac, Bell, Born, Noether, Schwarzschild, perihelion: they do not read the tick),
views of the basics 60 of 61, horizons 15 of 16, gravity_entangles 14 of 14, higher dimensions, the plate's
reversibility and meetings as reflections, the quarter-turn generator and the 1s/2p readings of the thread, light runs
back exactly and E = mc^2 back to back, 6 of 8 of the E12 tick (it keeps E12's form). The lifted tick exists for c
too; both sign lifts have order 30 (for W one has 60): the freedom sigma^f is empty because f = 0. Under c,
S^15 sends E_a to +E_(-a).

Tick-specific (need W, not just any element of order 30): the steady part b (hypercharge, the drift, the throw to the
stack, the day sums, everything on five_chi), the three clocks as separate parts (colour by the hour, weak by the
alternating sum, the ring of five, the carriers), the 23 rings and their periods, the seven classes of counts.

The owner's predictions: labels in the tick's frame and everything on the clocks 2, 3, 5 break: YES for every reading
of the labels through the tick (drift, hours, carriers); the labels as fixed vectors (CS5, CSB5) hold. Pure counts of
E8 hold: YES (240, order 30, 126/114, mean square 1/2); orbit sums of a whole day hold as identities but their values
f all become 0. Euler's half turn appears only with c: YES (c^15 = -1; W^15 is a reflection).
Mine: all held; new beyond them, the lifts' orders (both 30 under c).

### c as a tool

- c is the tick's three clocks multiplied (Kronecker product, GL_8(Z)), W the same three side by side plus the steady
  part. Whatever needs only the joint clock Z/30 (one carrier of a day, the Coxeter plane, Zamolodchikov's radii
  CRY-563, the Coxeter polynomial behind n(s), the smallest turn 1/30) is c's, and the package already uses c for
  these: e8.lattice.coxeter_element, modem.angular_momentum.coxeter_angles, particles.pmns_guesses.smallest_turn,
  the plate's LOOP (the full hop = c' then the throw), test_paper's Coxeter polynomial.
- c = s_theta W: E9's node is the only difference, and it carries all of the steady part (f, the level, the stack).
- The switch is a probe: a result that survives "eight reflections" rests only on an element of order 30 of W(E8);
  one that breaks names its group above.

### Slips and limits

- Caches keyed only on the order are stale if the setting changes inside one process: particles.feynman.tick_signs,
  modem.modulation._powers, modem.screen._five_chi_for and others. machine.tick's own cache is keyed on the
  reflections applied. The process-level switch (PHYSICS_SET at import) is the safe way, and the runs used it.
- The sorting into groups is by the failing line and its message, one group per test; a test that breaks for two
  reasons is counted once, in the first group it hits.
- Feynman's tick_perm and signed_tick needed no change: they call tick_matrix() at call time.
