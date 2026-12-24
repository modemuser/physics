# Traced Read Graph (`sims/run2795/read_graph.json`)

- **Reachable level-1 test modules traced**: 457 (failed/timeout: 5)
- **Test functions traced**: 4559
- **Total CPU time across workers**: 5070.6 s
- **Bulk-scan meta-test modules**: physics.tests.observer.quantum.test_spin, physics.tests.observer.test_phase_reach_observer, physics.tests.observer.test_universe, physics.tests.test_abstract, physics.tests.test_ansatze, physics.tests.test_config, physics.tests.test_marks, physics.tests.test_paper, physics.tests.test_sides, physics.tests.test_site_status
- **Unread fuzzable settings (all tests) (0/95)**: none
- **Unread fuzzable settings (physics tests only, excl. bulk meta-tests) (1/95)**: `lens_plane`
- **Unread settings across all 164 settings (0)**: 

## Comparison with Run 2785 Static Reach & Red Sets

- **Static `used_by` pairs**: 3615
- **Static `union` pairs**: 3936
- **Traced `(setting, test_module)` pairs**: 2288 (41.9% reduction vs static union)
- **Run 2785 red tests inside traced read sets**: 1920 direct + 71 same-module manual cache + 65 moved by `clean/math-pure` + 6 bulk-scan/cache meta-tests + 2 run-2785 timeouts
- **Unexplained red tests outside traced read sets**: 0

## Top 15 Settings by Traced Test Modules (vs Static Union)

| Setting | Static `used_by` | Static `union` | Traced modules | Traced tests | Red in run 2785 |
|---|---:|---:|---:|---:|---:|
| `reflection_order` | 278 | 305 | 368 | 3171 | 569 |
| `tick_element` | 278 | 305 | 364 | 3037 | 699 |
| `ring_place_set_aside` | 185 | 186 | 132 | 797 | 1 |
| `stay_and_step_alike` | 15 | 32 | 105 | 701 | 3 |
| `down_quark_in_its_proton` | 15 | 32 | 105 | 700 | 17 |
| `least_moved` | 15 | 32 | 105 | 700 | 2 |
| `nothing_told_apart` | 15 | 32 | 105 | 700 | 3 |
| `quark_stretch_by_charge` | 3 | 32 | 105 | 700 | 2 |
| `three_steps_plus` | 16 | 32 | 105 | 700 | 20 |
| `ticks_gathered` | 16 | 32 | 105 | 700 | 28 |
| `weak_per_day` | 117 | 119 | 54 | 256 | 116 |
| `reading_share` | 63 | 64 | 52 | 304 | 43 |
| `meeting_rules` | 56 | 57 | 34 | 175 | 38 |
| `gravity_halvings` | 118 | 121 | 33 | 121 | 16 |
| `strong_per_day` | 117 | 119 | 29 | 115 | 27 |
