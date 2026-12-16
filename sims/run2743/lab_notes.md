# Run 2743: the machine only ticks; every meeting is the modem's; a meeting's light is what the vacuum does not see

Test-driven physics: the targets come first, as the chapter (tests/test_sides.py::test_the_machine_only_ticks, written
by the coordinator and red on 19 meetings in machine/; tests/modem/test_meeting.py, written here first and seen red),
then the physics in the package. Record CRY-NEW-548.

The owner, 16 Dec: the bracket [E_a, E_b] is math; finding two chronons at one place is the modem's (places are the
modem's); the event is the observer's; so the machine only ticks.

## Searched first

The coordinator's search, two sets of words in both registries (`meeting modem places`; `plate world meet light
vacuum`): CRY-NEW-538 (run 2742: light is the Cartan direction the condensate does not see), CRY-NEW-539 (run 2744:
the tick's w^6 orbit vacuum, rho = 1 with the whole Cartan, the ring heavy only as an expected failure), CRY-NEW-532
(the dictionary in layers), CRY-NEW-527 (run 2731: the found meeting wired into the plate, the world and the modem
behind config.meeting_rules, 55 tests red under 'found', 30 of them 'no fusion, no merge'), CRY-NEW-518 (run 2724:
meetings from the holon, the pigeonhole), CRY-NEW-523 (run 2728: one rule for light and bodies), CRY-NEW-514 and 515
(CPT sweep, one arrow), CRY-NEW-516 (the machine holds no state, the chronons carry it), CRY-NEW-213 (the world on
E12's tick). In the package: machine/meetings.py (run 2724, 2725: the candidate pair maps, the Cartan meeting K),
machine/photon.py (run 2728: the one rule, the found meeting `meet`), machine/plate.py (the plate's modes and the found
meeting), machine/world.py (World.meet, _meet_two, _meet_found), machine/holons.py (HolonNet._meetings, meet_state),
modem/places.py (the merge, MeetFrames), modem/meeting_fluid.py (run 2733: the bracket's whole meeting), machine/
condensate.py (runs 2742, 2744), e8/bracket.py (bracket_of_roots, meeting_step). What is new relative to these: no
module of physics/machine defines or reads a meeting; the modem's meeting reads its light through the vacuum of
CRY-NEW-539 instead of H_(u2); the bracket's fusion under the found rule.

## What is tested, and predictions (written before any code of the move or the light)

1. The target test_the_machine_only_ticks. Of the 19, one is not a meeting of chronons at all: holons._clip's inner
   `meet` is where two edges of a polygon cross (geometry); it is renamed. The rest move: machine/meetings.py whole to
   the modem; photon's one rule (meeting_ticks, keeps_meeting, meeting_frequency, kind_of, is_light, rest_energy) and
   its found meeting `meet` to the modem; the plate's modes (_meeting, _found_meeting, _unfuse, BothWaysPlate, the
   pair rules, the reversal with its boundary meeting) to a modem plate that subclasses the machine's ticking plate;
   the world's meet, _meet_two, _meet_found, meetings to the modem acting on the world's chronons; HolonNet's
   meetings to a modem net. Predict: the machine cannot read the modem (sides.ALLOWED), so the loop that steps a
   plate WITH meetings lives in the modem; the machine's plate, world and net only tick. Green, with test_sides green.
2. Every test that passed before passes after (a sweep of the touched modules both ways, one process each). Predict:
   green, with only import lines in the tests changed (no assertion rewritten). Risk: tests that monkeypatch
   World._meet_two or Plate._meeting by name (test_light_lead's knock-out) need the knock-out pointed at the modem.
3. The meeting's light. The modem's meeting of (a, -a) makes H_a; with the tick's vacuum (run 2744, a neutral root's
   w^6 orbit) the Cartan splits into the massless directions (what the vacuum does not see), the plane's massive one,
   and the ring. Predict: the massless space is exactly span(A, the two neutral gluons) (3 of 8); an electron root's
   light is e Q A-hat with e^2 = 3/4 (share 3/4 of |a|^2 = 2 for |Q| = 1), the Z channel (g/cos)(T3 - 3/8 Q) with
   (g/cos)^2 = 16/5 at m^2 = 4/5 (rho = 1), the ring part 2 - 3/4 - 1/20 = 6/5 (left-handed e) on the ring's four
   massive directions; no part of the ring in the light. Below the ring's scale only light and the Z: RED (the tick's
   vacuum puts the ring at m^2/m_Z^2 = 1/(4 phi^2) = 0.0955 and phi^2/4 = 0.6545, below the Z itself), an expected
   failure stating the PDG's Z' floor.
4. The bracket's fusion as the modem's meeting: two alone at one place with a + b a root, [E_a, E_b] = N E_(a+b),
   N = +-1. Predict: charge, weight and colour kept (linear in the root); reversible with the hidden partner (as the
   plate's 'fuse'); of run 2731's 30 'no fusion' reds under 'found' some turn green, the ones counting the put-in's
   one-wave fusions (fused == 12, the hydrogen that fuses at its first tick under PURE) stay red: guess about half.
5. Charge, weight and count kept at every moved or new rule; CPT: C (a -> -a) gives the conjugate light (A is C-odd)
   with the same shares; the bracket's fusion commutes with C (N_(-a,-b) = +-N_(a,b), the sum -(a+b)).

## Results

1. Target reached: tests/test_sides.py::test_the_machine_only_ticks green, its expected-failure mark removed (test_sides
   all ok, its other marks unchanged). The machine holds the tick, the chronons and the holons; its plate, world and
   holon net only tick:

       machine.plate.Plate.advance:   x -> x + g(alpha) n_(t mod 4) (shown chronons only, when a mask is given),
                                      alpha -> w alpha;   retreat: the inverse
       machine.world.World.tick:      alpha -> w alpha, each living chronon's bit g = <w alpha, theta> crosses
       machine.holons.HolonNet.advance: x -> x + k alpha, alpha -> w alpha

   The modem subclasses them (the machine reads no modem): modem.meeting_plate.Plate (every mode: True, 'light', 'fuse',
   'pass', 'found', BothWaysPlate, the pair rules, Theta and C with the hidden roots, vertices and pictures, the
   one-arrow counts), modem.world_meetings (meet(world, frame), meet_two, meet_found, MEETINGS), modem.holon_meetings
   (HolonNet with meet and where, meet_state, reverse_state with the boundary meeting), modem.meeting_rule (the one rule
   and the found meeting, out of machine.photon, which keeps places, null movers, the energy form and the frequencies),
   modem.meetings (machine/meetings.py moved whole). holons._clip's inner `meet` is where two polygon edges cross:
   geometry, renamed `crossing`. modem.places hands its MeetFrames to modem.world_meetings.meet.
2. The sweep, both ways, one process each (53 modules: the 47 touched by the move and the six the brief names; HEAD
   46b37cb9 against HEAD plus this run's move; the new test_meeting after): every module that passed before passes
   after. Three regressions were found on the way and fixed without touching an assertion: test_cpt_sweep
   called machine.holons.reverse_state with the meeting argument (now the machine's has none); test_places' bus test
   listed world.meet among the world's attributes the places use (the meeting is now the modem's own); and
   test_hidden_choices swaps machine.plate._SIGN, which the modem's plate had imported by name (now read at call time).
   test_numbers and test_procedure fail before and after for other runs' files (nuclei/white_dwarf.py's bare numbers,
   sims/run2748/run.py without its reason); the two picture colours moved from machine/plate.py (10 -> 8) to
   modem/meeting_plate.py (0 -> 2) in the baseline.
3. The meeting's light (tests/modem/test_meeting.py, red first: ImportError on all 10; now 13 ok, 1 expected failure).
   With the tick's vacuum (CRY-NEW-539) and M_hk = sum_i |c_i|^2 <h, v_i><k, v_i> on the whole Cartan:

       massless directions = span(A, G3, G8)   (3 of 8; W3 = H_(u2) not among them)
       H_a = e Q(a) A-hat + (g/cos theta_W)(T3 - (3/8) Q) Z-hat + ring,
       e^2 = 2 sin^2 theta_W = 3/4,   (g/cos theta_W)^2 = 16/5,   m_Z^2 = 4/5,   m_W^2 = 1/2,   rho = 1
       ring share of |H_a|^2 = 2:   6/5 for T3 = -1/2 (left-handed e),   4/5 for T3 = 0

   The ring part lies wholly on the ring's four massive directions and does not mix into A or Z. C: H_(-a) = -H_a, the
   conjugate light with the same shares; weight a + (-a) = 0 and |H_a|^2 = 2 kept.
4. Expected failure (PDG S056): below the Z' floor (42.8 m_Z)^2 only the photon and the Z come out. The tick's vacuum
   puts the ring at m^2/m_Z^2 = 1/(4 phi^2) = 0.0955 (two) and phi^2/4 = 0.6545 (two), below the Z.
5. The bracket's fusion: [E_a, E_b] = N_(a,b) E_(a+b) on 13440 = 240 x 56 ordered pairs (a + b a root), N = +-1;
   charge Q(a + b) = Q(a) + Q(b), weight kept; C commutes (N_(-a,-b) = +-N_(a,b), the sum -(a + b)).
   Wired into the found meeting (meeting_rules = 'found'): the plate fuses two bare chronons alone on a pixel with
   <a, b> = -1 (lower index shows a + b, the other held hidden on the pixel), and a fused one alone on the pixel of the
   one it holds splits back to (w^t a0, w^t b0): an involution on the tick's boundary. Tests: it fuses with the charge
   kept and splits within 60 ticks; a day forward and back is the start exactly; Theta (either sign of c0) carries the
   run back into a run forward for one fusing pair and twelve (CPT, Lueders and Pauli); in the world the first takes
   a + b and the other ends, and a step back gives both again. The places end the one the fusion leaves behind.
6. Run 2731's 30 'no fusion, no merge' reds under 'found', each test on its own both ways (this run's move alone,
   then with the found fusion): 12 turn green, 18 stay red. Two guards of run 2731's found rule moved with the new
   rule (test_found_meetings): the gas's charge is summed over the chronons shown, as its docstring states (a held
   chronon's charge is in the a + b shown), and the world's year under 'found' now lists 4 fusions beside the 52
   lights and 52 pairs (a year back is still exact).
   Green: atoms.test_binding owed_a_fusion_sends_no_light; plate_guards visible_colour_of_a_fusing_plate_is_kept;
   test_arrow forced_meetings_are_involutions_that_keep_the_counts, reversals_are_involutions; test_cpt
   cp_is_a_symmetry_of_every_meeting, what_c_p_and_the_reversal_do_to_the_sums; test_stateless
   world_steps_from_its_chronons_alone, target_the_world_runs_back_from_its_chronons, cut_holds_fusions_made_before_it,
   full_hops_past_and_the_worlds_events_never_feed_back; test_places a_proton_and_an_electron_sent_to_one_point_merge_or_
   never_meet; test_universe hydrogen_in_the_world_meets_as_on_the_plate.
   Red, by what they ask: annihilation events (test_conservation, 3: the found rule makes two lights, nothing ends);
   the put-in fuse's own bookkeeping (11: held until a step back, each pair fusing once, fused == 12 on a gas,
   BothWaysPlate's forced split at the next tick, the hidden count kept under C and P on a fusing gas: plate_guards 5,
   test_plate 2, test_arrow 2, test_stateless 1, test_cpt 1); the places merging (test_meetings merge_is_fusion,
   test_places blocks_held_by_the_bond, nothing_leaves_a_place_yet: the found rule merges no places); the universe run
   both ways through its meetings (1). These are reported, not rewritten (the brief). The switch stays 'put in'.

## Predictions against results

1. The move, with test_sides green: HELD.
2. Only imports changed in the tests: HELD in kind; three regressions (above), each a moved name read by name, fixed
   without touching an assertion. Not predicted: the sign-table swap of test_hidden_choices.
3. The light: massless span(A, G3, G8), e^2 = 3/4, the Z at 16/5 and 4/5, the ring 6/5 for the left-handed e: HELD
   exactly. The ring-scale target red at 0.0955 and 0.6545: HELD.
4. About half of the 30 fusion reds green: 12 of 30 (0.4); the put-in counts stay red as predicted.
5. C and CPT kept by every moved or new rule: HELD (the moved rules are the same code; the found fusion's CPT test green).

## Slips

- The first retargeting regex unindented a local import (test_condensate); caught by parsing every changed test.
- The import of the modem's plate was first inserted into a string that test_hidden_choices runs in a subprocess.
- A `git stash` in a scratch worktree stashed every staged path there; restored from the copies at once (no effect on
  the shared checkout).
- The places under 'found' did not end the chronon a world fusion leaves behind (KeyError in the places' bit sum);
  fixed (died += ev.died) before the sweep that counts.

## Limits

- machine/reflect.py still computes the elastic and the energy-and-momentum-keeping hand-overs (named reflections; the
  target reads names, not what a function does). The world keeps its `meeting` field: the modem's rule carried as data.
  config's used_by text for meeting_rules still names machine.plate.Plate and machine.world.World (config not touched:
  it would touch every test).
- The found fusion is run on the plate and the world, not on the holon net, and not under the merge that splits.
- One vacuum (the tick's w^6 orbit); its scale is not forced (run 2752: u/v = YEAR puts the ring at 70.5 and 114 m_Z).
- Run 2751's four-way split moves files; it should know: machine/meetings.py is now modem/meetings.py, and the new
  modem modules meeting, meeting_plate, meeting_rule, world_meetings, holon_meetings.

