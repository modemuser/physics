# Run 2607: the six older misses split into a fact and a target (rule 14)

## Tested and why
`tests/test_targets.py` listed six tests in `OLDER`, written before rule 14 (15 Dec). Each spoke of a measured or
published target and a miss, with no expected-failure mark. Each is now split: the facts about the package's own
numbers, and the hits, stay as passing tests, and each target not reached is its own `@expected_failure` test that
states the target. No physics module and no number changed. Measured values come only from the data modules.

## Searched (references to the six names)
grep over the repo (py, jsonl, json, md, tex, html): none in cheatsheet.py, sides.py, run_all.py, registry/results or
any sheet. Found only in lab notes and old suite logs:
- `test_the_spin_rule_holds_by_induction_and_reads_the_whole_table`: sims/run2337/lab_notes.md, suite logs (run2378,
  2445 to 2470, 2540, suite-2026-12-13). Name kept.
- `test_the_family_turn_is_a_third_of_a_turn_and_the_smallest_turn_guides_to_cabibbo`: sims/run2580/lab_notes.md
  (run2574 cites an older name). Name kept.
- `test_the_swap_on_clusters_of_nucleon_roots`: suite logs. Name kept.
- `test_theta13_from_the_smallest_turn`: none. Name kept (now a plain hit).
- `test_hits_and_misses`, `test_owed_c_misses_where_a_layer_is_small_or_nearly_closed`: none. Renamed.

## Done, per test
1. atoms/test_valence (c). Kept: the spin rule by induction (n = 1, 3), and 2S + 1 = NIST's at all 95 elements
   outside the seven named before comparing (`SEVEN`: Cr, Nb, Mo, Pd, Ce, Gd, Cm); Pb set aside (jj).
   Target, xfail: `test_every_ground_multiplicity_comes_from_the_package` (NIST, every element in LS).
2. particles/test_pmns_guesses (c). Kept: sin^2(2 pi/DAY)/2 within 1 sigma of sin^2 theta13, phi^-8 within 1 sigma,
   the chances. Targets, xfail: `test_theta13_from_the_measured_cabibbo_angle` (lambda_CKM^2/2 within 2 sigma);
   `test_theta13_from_a_rational_or_a_clock_of_the_counts` (rationals, clock or thirds within 2 sigma).
3. particles/test_quark_angle (c). `test_hits_and_misses` renamed `test_the_hits_at_two_standard_deviations`:
   15 verdicts, the leptons' hits, (-s, c, b) at one scale r(+1/19) within 1.1 sigma, the nearest candidates' names.
   Targets, xfail: `test_the_quark_angles_come_from_the_ladder`, `test_the_quark_radii_come_from_the_ladder` (the up
   and the down triple, either branch, either scale, within 2 sigma).
4. modem/test_angular_momentum (a). Kept: the family turn a third of a turn, the smallest turn 2 pi/DAY, the |V_us|
   reader. Target, xfail: `test_the_cabibbo_angle_comes_from_the_package` (|V_us| of the PDG global fit within its
   errors from the family turn or the smallest turn).
5. nuclei/test_force (a). Kept: the swap's facts (22 carriers, 11/20/10 clusters, gains 1 and sqrt3, helium-4 bound).
   Target, xfail: `test_the_swap_gives_the_light_nuclei_bindings` (triton, helium-3, helium-4 binding against the
   deuteron's, nuclei.measured.binding, within a tenth).
6. nuclei/test_deformation (c). `test_owed_c_misses_...` renamed
   `test_c_reads_the_two_seat_layer_as_closed_and_counts_the_near_closures`: the eleven with no E(2+) are exactly
   those with a kind at 6, x~(6) = 0, 26 near closures. Targets, xfail, each within FACTORS[0] = 1.5 at every nuclide:
   light at six; beside a closure; actinides; doubly closed and the lightest (Ca-40, Pb-208, O-16, He-6, Be-6);
   Zr-96 and Zr-98.
Each module's main is now `run_module(globals())`. OLDER is an empty set; the expected failure
`test_every_older_miss_is_split_into_a_fact_and_a_target` was removed with its mark (checked that it would raise).

## Results
Every xfail fails on its target's own assertion (checked unwrapped: AssertionError at the target line, not an import
or attribute error). Times are wall-clock, six at a time:
test_targets 3 ok; test_valence 5 ok 1 xfail (10 s); test_pmns_guesses 10 ok 2 xfail (3 s); test_quark_angle 13 ok
2 xfail (0 s); test_angular_momentum 13 ok 1 xfail (6 s); test_force 11 ok 1 xfail (28 s); test_deformation 12 ok
5 xfail (4 s); test_numbers 4 ok; test_sides 3 ok; test_cheatsheet 11 ok. No FAIL.

## Slips and limits
- The bands that pinned the size of each miss (the up triple's 2.7 sigma, the down's 2.2 and 9.7, the deformation's
  median e^0.61 and e^0.35, the ratios for Ca-40, Pb-208, O-16, He-6, Be-6, Zr-96, Zr-98, sin(2 pi/30) 7.6 per cent
  below |V_us|) are no longer asserted: a passing test may not assert a miss. They stand in the xfail reasons only,
  so a drift in them is no longer seen until a target is reached.
- Tolerances I chose where the old test stated none: the light nuclei's binding ratios within a tenth; the
  deformation's groups within FACTORS[0] = 1.5 at every nuclide (the module's own tighter band).
- The guard's regex does not see other tests in these modules that still assert a miss against a measured value:
  test_valence::test_open_modes_read_the_ground_multiplicities (Cr), test_quark_angle::test_no_law_picks_the_x_for_
  the_leptons, ::test_third_mass_from_two (top 14 sigma, strange 12 sigma), ::test_higgs_guides (m_H = v/2 and two
  others), test_pmns_guesses::test_single_angles_theta12_theta23_and_the_ratio (clock, golden, ratio),
  ::test_the_bare_patterns_miss, test_deformation::test_a_rigid_..., ::test_a_irrotational_..., ::test_owed_r42_...
  Left as they are (out of this run's six).
