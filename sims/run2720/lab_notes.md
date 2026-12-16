# Run 2720: the CPT sweep: every rule of motion (rule 21, the debugger)

Test-driven physics: the targets come first as tests (tests/machine/test_cpt_sweep.py), seen red, then whatever plain
operation a test needs goes into the package. No scripts here; the tests are the run.

## Searched first

The coordinator's search (brief, two sets of words) and mine (`registry.py find CPT`, `find time reversal`, `find
QUA-143`; grep of the package's tests for reverse, unstep, time_reversal):

- QUA-143 (computed, run 1471): the fixed-order walk keeps CT, CP, PT and breaks C, P, T and textbook CPT, each
  because it reverses the order of the thirds. QUA-138, QUA-142, WAL-169, WAL-180 (old map: the walk's reversal by
  the reversed links, Lean). CRY-1107 (the sixty inverters; on the walk C and P act alike, CP = 1, CPT = T),
  CRY-1196 (the fifteen conjugations on the walk), CRY-641, CRY-724 (the walk's K).
- Run 2718 (CRY-NEW-512, tests/machine/test_cpt.py): the plate. CP exact for every meeting rule; the reversal
  Theta = (links in reverse order, c0, t -> -t) holds on the free hop, turning and light, breaks on fusion and
  passing. Run 2719 (CRY-NEW-513, another agent, tests/machine/test_arrow.py): fusion and passing per rule.
- In the package's tests already: tests/machine/test_world.py::test_backward_is_the_antiparticle_forward_in_the_mirror_hand
  (E12's tick run back for a year = -w a_end forward in the OTHER machine, reflections reversed, links mirrored);
  test_world::test_the_world_runs_back_exactly (unstep); pipeline.cpt_audit (labels and census under C, P, T, not
  the step); test_spacetime/test_kinematics (P and T as automorphisms of the 1 + 1 part).

What is new here relative to run 2718: 2718 did the plate only. Here every OTHER rule of motion of the package:
the bare tick (machine.loop.Roots, pipeline.Machine), the world's meetings (machine.world), the E12 tick with the
modem's places (modem.places), the holon net (machine.holons.HolonNet, three hop rules, two meetings), the thread
(quantum.thread), the one-dimensional Dirac walk of gravity_entangles, the pair walk and the massive walk of
quantum.walk; and the table of all of them comes out of the tests (mirror_table()). The test_world CPT used a second
machine (the reversed hand); here the reversal is sought inside the same machine.

## Not rules of motion, or dissipative (facts, not CPT failures)

- physics.markov.step(lam) is the index of a number on the Markov ladder: no state, no motion; nothing to reverse.
- The walkers of atoms.walkers (Feynman-Kac, signed walkers, the cloud) run in imaginary time: a contraction toward the
  ground state, with no time reversal. Their T is detailed balance of the hop; none of them claims it in its text; it
  is tested as a guard (the symmetric hop on the eight links is its own transpose; the forward-only hop on four is not).
- The thread at real z (the machine's count, theta = 0) likewise contracts; only z = i t (the observer's reading) is
  reversible.

## Predictions (by hand, written before any computation)

Notation: w the tick, theta the highest root, g(alpha) = <w alpha, theta>, c0 the inverter with c0 w c0 = w^-1 and
w c0 theta = -theta (2718). "Symmetry" = X step X^-1 = step; "reversal" = X step X^-1 = step^-1. The CPT target: CPT is
a reversal.

1. Bare tick (state: roots only). C = -1 central: symmetry. No place, so P = 1. Every one of the sixty inverters c is a
   reversal (c w c = w^-1). All seven held. The pipeline's own flips: apply_C a symmetry; apply_P (reversed reflection
   order, w -> w^-1) is NOT a symmetry but a reversal (it is the arrow, named P); apply_T (delta -> -delta) touches
   no step: a symmetry, not a reversal. Its CPT = C P T is a reversal (held), with P and T exchanged in role.
2. World's meetings, rule by rule (a meeting a map on the pair; reversal of a meeting at the tick's boundary means
   Theta0 M Theta0 = M^-1). reflect and recoil: hand-overs a' = a - h, b' = b + h; the hand-over -h undoes it and
   keeps the names, so each is an involution where the way is unique; C (a -> -a, the names conjugated) keeps it;
   c0 (names conjugated, 2718) keeps it: T held. recoil reads the two sides (even, odd ticks), which c0 swaps (2718):
   the pair's sides kept iff kept after swapping: T held. annihilate: two leave, none is born going forward: T
   broken; C held. fuse: two become one: T broken (as on the plate); C held.
3. E12 tick with the modem's places, links 'forward then mirror' (period 8, its reverse is the mirror 0<->2, 1<->3).
   Theta = (alpha -> c0 alpha, place c -> -sigma(c), t -> 0) over n = 8k ticks: held while no two places meet. C alone
   (roots negated) and P alone (places negated) each broken, CP held (as on the plate). The modem's own parity
   J/2 - I of modem.links is not a map of a body's hop (P e_j is not a link step): broken for bodies. With meetings:
   merging is two places into one for ever: T broken, CP held.
4. Holon net, x -> x + k alpha with k from g(w alpha). 'bit' and 'every': C alone and P alone broken, CP held.
   'signed' (k = g, C-odd): C alone held, P alone broken, CP broken. T: Theta = (x -> M x, alpha -> c alpha) with
   M = -+ c w: 'every' held with every inverter, 'bit' and 'signed' with +-c0 only. So CPT held for 'bit', 'every';
   broken for 'signed' (by P). Meetings at the boundary: 'reflect' (an involution, linear in the roots): T held;
   'pass' (reflection in theta, which c0 carries to w^-1 theta): T broken, CP held.
5. Thread at z = i t: H real symmetric and V(-x) = V(x): P (inversion) held; K (the one shared i conjugated) is the
   reversal: T held; C is the module's sign, which on the net IS the inversion (the -1 of W(E8) landing on x -> -x):
   C = P, CP = 1, CPT = T: all held.
6. The 1D Dirac walk psi <- S C(theta) psi, C(theta) = exp(-i theta sigma_x), any field of theta (the clock of the
   other body, carried along as a source): C = sigma_z K symmetry; P = (x -> -x) sigma_x, symmetry when the field is
   reflected with it; T = sigma_x K C(theta) (the coin on the tick's boundary) a reversal for every field. All seven
   held, the field carried. In a fixed field with no mirror symmetry P breaks by the field alone (a source put in,
   not a rule).
7. Pair walk U(k) and massive walk W(k) = (cos m - sin m K) U (quantum.walk, real 16 x 16): U has the module's K,
   K U K^-1 = U^T at the same k: CPT held for U (a unitary reversal keeping k). W: K commutes with the mass coin, so K
   does not reverse it; a k-independent X with X W(k) X^-1 = W(k)^T is predicted to exist (the walk is Dirac's at
   small k and CPT holds for Dirac): held, by another X. Not predicted: what X is.

## Results

All in tests/machine/test_cpt_sweep.py: 40 ok, 5 expected failures, 17 s. Seen red first (every row's maps missing),
then the maps written. The table below is the tests' output (`mirror_table()`; `_pattern` per row, + held, - broken,
. no such map); each cell's test is `cell_test(row, op)`: the row's guard, or for CPT the row's target. The same grid
stands on the machine sheet (sheets/machine.tex, extended page, from machine_sheet.mirror_grid()).

    rule                C P T CP CT PT CPT   CPT breaks on (measure: share of states, best candidate)
    tick                + + + +  +  +  +
    pipeline            + - - -  -  +  +     (its P is the reversal, its T a label)
    world: reflect      + + + +  +  +  +     (367 of 1729 sampled pairs hand over; all reversed)
    world: recoil       + + + +  +  +  +     (410 of 1729)
    world: annihilate   + + - +  -  -  -     annihilation: 240/1729 = 0.139, exactly the annihilating pairs
    world: fuse         + + - +  -  -  -     fusion: 277/1729 = 0.160, exactly the pairs it acts on
    places: free        - - + +  +  +  +
    places: annihilate  - - - +  -  -  -     the merge (and annihilation): 0.75 of the places
    places: reflect     - - - -  -  -  -     radiation's headings by the order of adding: CP 0.5, CPT 0.75
    holons: bit         - - + +  +  +  +
    holons: signed      + - + -  +  +  +
    holons: every       - - + +  +  +  +
    holons: reflect     - - + +  +  +  +
    holons: pass        - - - +  -  -  -     passing in theta: 0.75 of the chronons
    thread: observer    + + + +  +  +  +     (norms 1e-15)
    thread: count       + + . +  .  .  .     dissipative: |U(0.4) psi| < |psi|; no reversal exists (a fact)
    dirac walk          + + + +  +  +  +     (field carried; 5e-16)
    pair walk           + + + +  +  +  +     (class dimensions 2, 2, 2, 2)
    mass walk           + + + +  +  +  +     (class dimensions 1, 1, 1, 1: one X each)

The reversals found (equations):

- Bare tick: every one of the sixty inverters, c w c = w^-1 on all 240 (test_tick_mirrors: 60).
- E12 tick with places, links 'forward then mirror' (0 1 2 3 1 0 3 2, read backwards = relabelled by sigma =
  (2, 3, 0, 1), links.reversed_links): Theta = (alpha -> c alpha, c_(sigma j) -> s c_j, t -> 0) over 8k ticks, with
  (c, s) = (c0, +1), (-c0, -1), AND (c0 w^15, +1), (-c0 w^15, -1), on all 240 roots at 8, 16, 24, 40, 120 ticks
  (test_the_places_have_a_second_reversal). Under the plate's 't mod 4' only +-c0; c0 w^15 misses exactly the 114
  doublet roots. NOT predicted: the balanced link order admits a second reversal, w^15 (the half day, -1 on the clock
  of two) composed with c0. A lead: why the balanced order frees the clock of two; not derived.
- Holon net: Theta = Meet, then (x, alpha) -> (s c w x, c alpha). 'every': all sixty c, s = -1; 'bit': +-c0, s = -1;
  'signed': (c0, +1), (-c0, -1) (test_which_reversals_the_holon_rules_admit). As derived by hand:
  k(c alpha) c w alpha = -k(w alpha) s c w alpha.
- Thread: K psi = psi* (the one i conjugated), K U(it) K = U(-it) since H is real; C = P = the inversion.
- Dirac walk: T = sigma_x K C(theta), T U T^-1 = U^-1 for any field (the coin on the boundary); C = sigma_z K; P =
  (x -> -x) sigma_x with the field reflected.
- Pair and massive walk (real 16 x 16, so K V(k) K = V(-k)): classes of k-independent X solved as null spaces of
  X A = B X over five k: S0 (X V(k) = V(k) X, CP), S1 (X V(-k) = V(k) X: C antiunitary, P unitary), R1
  (X V(-k) = V(k)^T X: T, and CPT), R0 (X V(k) = V(k)^T X: CT, PT; the module's K is one, K U = U^T K). For W the
  module's K commutes with the mass coin and does not reverse it (|K W K^T - W^T| > 1e-3), but each class holds one
  invertible X. As on the walk of CRY-1107: CP = 1 (the reality of V), CPT falls in T's class.

### The debugger's reading: each CPT break and the rule it points at

1. Annihilation (machine.world 'annihilate', and through it modem.places): two leave, none is ever made. A rule that
   could be wrong (or is the arrow itself): config `world_meeting` is the put-in switch that chooses it.
2. Fusion (machine.world 'fuse'): two into one, never one into two; the same on the plate (2718, 2719). Put in by
   `world_meeting`; run 2719 finds the variant that also splits.
3. The modem's merge (modem.places: places landing on one point share a place for ever, "a decay is open"): not a
   Setting; a rule of the modem that could be wrong. It breaks T even where the world's meeting is elastic.
4. Radiation's headings (modem.places._headings_after, meeting 'reflect'): e_j to the place added first, P e_j to the
   other. The rule reads the order of adding, a label of bookkeeping; it breaks even CP (the only CP break in the
   sweep). A rule that is wrong as written: the headings should be fixed by the roots, not by ids
   (test_target_radiation_does_not_depend_on_the_order_of_adding). Put in by `world_meeting` = 'reflect' (run 2448).
5. Passing in theta (machine.holons 'pass'): the reversal carries the reflection in theta to one in c theta; as on the
   plate (2718, 2719). A put-in of the holon net (HolonNet.MEETS), not a Setting.

Not breaks: the pipeline's P is the reversal and its T (delta -> -delta) a label touching no step; CPT holds there
with P and T exchanged in role (pipeline.apply_P's docstring calls it a spatial mirror). The thread at real z and the
walkers are dissipative: no reversal at all (the eight-link hop is its own transpose: detailed balance with the
uniform measure; the four forward links alone are not).

### Predictions against the results

1. Bare tick: HELD. The pipeline: C, P (the reversal), T (a label), CPT HELD; CP predicted held: FAILED (a slip by hand:
   with P a reversal, CP is a reversal, not a symmetry).
2. World's meetings: reflect, recoil HELD (T held); annihilate, fuse broken HELD.
3. Places: free HELD; that c0 w^15 also reverses: NOT predicted. Merging breaks T: HELD. The 'reflect' places: not
   predicted (CP broken by the order of adding).
4. Holons: 'bit', 'every', 'reflect', 'pass' HELD as predicted; the inverters admitted HELD ('every' all sixty, 'bit'
   +-c0). 'signed': C held, P and CP broken HELD; CPT broken: FAILED. The family of reversals (s c w, c) is closed
   under C ((c, s) -> (-c, -s)) and P (s -> -s), so CPT is a reversal whenever one member is. The test was written as
   an expected failure and raised TargetReached; its mark was removed.
5. Thread: HELD.
6. Dirac walk: HELD.
7. Walks: CPT for U and W HELD; the classes were first assigned with C unitary (S0), which made the mass walk's C
   broken; re-assigned with C antiunitary (first-quantized particle to hole), see Slips.

## Slips

1. The guards' patterns for 'pipeline', 'places: reflect' and 'holons: signed' were written from the predictions and
   corrected to the computed patterns (the misses above stay failed predictions in these notes).
2. The walk's classes were first mapped with a unitary C (S0, k kept); corrected to the first-quantized assignment
   (C antiunitary, k -> -k: S1), under which CP is the walk's reality and CPT falls in T's class (CRY-1107). This is a
   choice of convention for a real walk, said here; the four class dimensions are the computed facts.
3. The places' C, P, T were first added to modem.places; test_places_read_the_world_only_through_the_bus failed (the
   modem may read no root), so the view across world and places lives in the test module; only
   links.reversed_links went into the package.
4. The thread's count row was first an expected failure; it is no CPT failure but a dissipative rule (brief), so its
   CPT cell is 'none' and its guard pins it.

## Limits

Samples: the world's meetings on 1729 ordered pairs (240 opposite, the rest random), not all 57600; places on ten free
chronons and on three meeting pairs (and all 240 for the reversal family); holons on two gases of twelve; the thread
at L = 12; the walks at five k. The walks' C, P, T are classes of X, not named matrices (except K); which X spans R1
for W is not written down. The plate's rows are run 2718's (tests/machine/test_cpt.py) and run 2719's, not repeated.
The Weyl step is run 2718's (test_on_the_walk_the_arrow_is_the_hand). No Lean.

Package: modem.links.reversed_links; machine.holons: conjugate_state, invert_state, meet_state, reverse_state;
quantum.gravity_entangles: conjugate, invert, reverse (all additive). The machine sheet gains the row "mirrors and the
arrow" (E8, E12) and the grid. Settings read, none edited: reflection_order, world_meeting (set per row), link_order (the default),
walk_turn_in_clock (not used: the field is drawn directly), thread_krylov, and on_the_net's own settings at their defaults (L, a_B and the potential passed). test_paper: the letter's
count of expected failures moves by +5 (cpt_sweep).
