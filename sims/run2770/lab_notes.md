# Run 2770: the cosine reading of the bit, into the ledger as an ansatz

The owner (16 Dec): "put everything that makes sense into an ansatz, like the cosine reading."

## Searched first

- `scripts/registry.py find cosine reader`, `find half-norm bit velocity`, `seen.py cosine reading`, `seen.py bit reading ansatz`:
  the reading is CRY-NEW-556 (run 2768: the bit read in the unit of a root's half-norm, h = g/2, there called
  'halves'), with CRY-NEW-555 (run 2767: one link a step red under the whole reading), CRY-1557 (the whole reading,
  alpha the share of own time), CRY-1651 (tau^2 = -3 on the 60, Lean). No earlier Setting for the reading of the bit.
- What is new here relative to CRY-NEW-556: the reading becomes the ledger's ansatz `bit_reading` (value "cosine"), the
  default of `Places` and of the readers comes from config, and the switch of the default is measured on every test
  that uses `Places` or the bit as a step.

## The targets (tests first)

The ansatz's targets, each a test stating the target, under the default reading (config):
1. one link a step for every lone chronon, per tick (test_size_two, test_bit_readings);
2. one link a step over every window on E12's links and on the line (test_size_two, test_bit_readings);
3. the ledger's guards: test_ansatze (an ansatz names its target tests, they carry no expected-failure mark, its
   functions say "ansatz: bit_reading"), test_config, test_numbers, test_procedure, test_targets, test_sides,
   test_one_text.

Run 2767's expected failures (one link a step under the whole reading) stay expected failures, now with
reading="whole" passed explicitly.

## Prediction (before the switch)

Under the cosine reading every place's path is half the whole path started at twice the place (linearity, CRY-NEW-556),
and a place's energy is sum h^2 = (sum g^2)/4. So: (a) the one-link-a-step targets turn green under the default;
(b) tests that read places' coordinates or energies as whole numbers, or start two bodies one link apart to make them
meet, may turn red; (c) the counts E, Q, alpha, omega, N and every law resting on them do not move (v = 0 iff g = 0).

## Tested (red, then green)

Before any change the 28 test modules touched by `Places`, `size_two` and `bit_readings` were run at the branch's tip
(`tools/touched_tests.py`; 29 modules, the level-2 `test_knock_sweeps` left out and stopped, its pins run): all green
with their expected failures.

1. Tests first: `test_ansatze.test_the_cosine_reading_of_the_bit_is_an_ansatz` (red: no Setting `bit_reading`) and two
   targets in `test_size_two` under the ledger's default reading, `test_one_link_a_step_for_every_lone_chronon_under_the_bit_reading`
   and `test_one_link_a_step_over_every_window_under_the_bit_reading` (red read whole: max link excess > 0).
   The reading 'halves' of run 2768 renamed 'cosine' everywhere in code and tests (one object, one name); its tests
   `..._read_in_halves` are now `..._read_as_the_cosine`.
2. The physics: `config.Setting("bit_reading", "cosine", kind="ansatz", reaches=those four tests, ...)`; `Places.reading`
   from `config.get("bit_reading")` (default_factory, no hard-coded "whole"); `bit_readings.velocity` and every reader of
   `bit_readings` and `size_two` default `reading=None` -> config. Run 2767's targets pass `reading="whole"` explicitly and
   stay expected failures (4 xfail in test_size_two unchanged). Green: test_ansatze, test_config, test_size_two 12 ok 4 xfail.

## Result: what the switch moved (default "cosine")

| module | before ok/xfail | cosine default ok/xfail/FAIL |
|---|---|---|
| machine.test_chronon | 11/0 | 4/0, stops at its first failure (events after a meeting) |
| machine.test_conservation | 7/0 | 1/0, stops (new - place != step: steps are halves) |
| machine.test_cpt_findings | 11/2 | 7/0/6: test_target_cpt_of_radiation, test_target_cpt_of_the_merge_for_ever, the CP image of a radiating pair, CP of radiation broken by the roots, the merge that splits (involution, fusion both ways) |
| machine.test_cpt_sweep | 40/5 | 38/3/4: test_target_cpt_places_annihilate, test_target_cpt_places_reflect, and their mirrors |
| machine.test_found_meetings | 10/7 | 9/7/1: the found rule's event counts (light 52, pair 52, fuse 4) |
| modem.screen.test_meetings | 16/6 | 15/6/1: test_the_merge_is_fusion, "the places did not merge at the first tick" |
| modem.screen.test_places | 12/0 | 0/0, stops (places at -3k after k days) |
| modem.test_light | 8/0 | 2/0, stops (energies sum g^2) |
| observer.atoms.test_binding | 28/2 | 27/2/1: test_the_four_holons_hold_as_one_body_at_rest |
| observer.matter.thermo.test_temperature | 5/0 | 2/0, stops (c_even + c_odd sums) |
| observer.nuclei.test_nucleus_views | 6/0 | 1/0, stops (a year's rest motion -6 per link) |
| observer.sheets.test_layers_sheet | 4/4 | 3/4/1: test_shares_through_the_six_layers |
| observer.spacetime.test_gravity | 13/0 | 5/0, stops (places at start + day sum) |
| observer.test_universe | 16/0 | 0/0, stops (places moved by p.c) |
| modem.stack.test_size_two | 10/4 | 12/4/0 (the two new targets green) |

Unchanged (14): test_edge_cases, test_knock_sweeps_pins, test_light_lead, test_first_numbers, test_series_overview,
test_two_pairs, test_one_arrow, test_bit_readings, test_recoil, test_seesaw, test_surface_bits, test_machine_sheet,
test_storeys_below, and test_size_two's run-2767 tests.

So: at least 22 tests red in 14 modules, CPT targets and a law module (gravity) among them. The prediction (b) held: the
set-ups are in whole links (bodies started one link apart to meet, places at start + day sum, energies sum g^2); under
the cosine each path is half the whole path from twice the start, so a body one link apart is two whole links apart,
and meetings, fusion and the CPT patterns of the places change. Prediction (c) held on the modules that read only
counts (light_lead, seesaw, machine_sheet, surface_bits unchanged). Whether the places' laws hold under the cosine with
their set-ups scaled to twice the links is NOT tested here: that is the next run on this lead.

## By the brief's rule: the default back to "whole"

A law test went red, so: `bit_reading` stays in the ledger with value "whole", kind "interpretation" (the reading of a
mathematical object, the bit, as a step: the ledger's own definition of an interpretation; an ansatz must reach a green
target, and "whole" reaches none that the other readings miss). The cosine is a candidate ansatz, named in the
Setting's meaning and to_find. Its would-be reaches: test_one_link_a_step_for_every_lone_chronon_read_as_the_cosine,
test_one_link_a_step_on_the_links_over_any_window_read_as_the_cosine (green, explicit reading). The two
"under_the_bit_reading" targets were taken out again (under "whole" they repeat run 2767's expected failures);
test_ansatze's new test was replaced by `test_bit_readings.test_places_and_the_readers_read_the_ledgers_setting`
(Places, velocity, link_path, line_excess read the ledger's value; config.override(bit_reading="cosine") switches them).
After the revert all 28 modules are back to their baseline counts (test_bit_readings 19 ok 5 xfail with the new guard).

## The papers

- Article appendix A: one row, `bit_reading`, in the interpretations table ("the bit read as the cosine of the angle
  between a chronon and the reader theta" named as the candidate). Counts regenerated (`tools/paper_counts.py`):
  settings 129 -> 130, interpretations 22 -> 23; ansätze stay 11.
- test_paper was already red on line/13 (runs 2767/2768 added 9 expected failures with no letter group and no rows in
  appendix B, counts stale). Fixed here: `size_two` and `bit_readings` in the letter's group "Lorentz invariance and its
  theorems", nine rows in appendix B, targets 396 -> 405. test_paper 52 passed.

## Ansatz candidates in runs 2760 to 2769

- run 2768, the cosine reading: reaches green targets, structure (a projection in E8), not a fit; NOT added as an ansatz
  because as the default it turns law tests red (above); kept as a candidate.
- run 2765, 2 m_t(m_t) and M_Z e^(2 pi/5) as the strong coupling's reading scale: fits to one number (alpha_s(M_Z));
  the target stays an expected failure. Skipped.
- run 2764, Cartan-weighted photon corners (signed, unsigned, normalised by |h_Q|^2 = 4/3 or sum w_b^2 = 7/36), A_J
  normalised by -A_Q, the read-out window: "None gives 1", no green target. Skipped.
- run 2766, reading_share: already an ansatz. run 2763, the electron reads the same full turn: part of
  gravity_full_turn, and it misses (no second green target). Skipped.
- runs 2760, 2761, 2762: their ansätze (gravity_full_turn, universe_combinations) are already in the ledger.
- run 2767: no candidate. run 2769: no lab notes yet.
Added: none.

## Slips and limits

- My first runner script collided with a scratch folder of another session (`scratchpad/base`); nothing written there
  was used; the runs used `scratchpad/r2770_*`.
- test_knock_sweeps (level 2, 23 minutes, spawns subprocesses that would see the edits) was stopped and left out.
- Modules that stop at their first failure hide how many of their tests the cosine moves: "at least 22" is a floor.
