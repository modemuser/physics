# Traced Read Graph (`sims/run2795/read_graph.json`)

- **Reachable level-1 test modules traced**: 293 (failed/timeout: 3)
- **Test functions traced**: 3241
- **Total CPU time across workers**: 3723.6 s
- **Bulk-scan meta-test modules**: physics.tests.observer.test_labels, physics.tests.observer.test_universe, physics.tests.test_ansatze, physics.tests.test_config, physics.tests.test_marks, physics.tests.test_paper, physics.tests.test_sides, physics.tests.test_site_status
- **Unread fuzzable settings (all tests) (1/87)**: `ecg_basis`
- **Unread fuzzable settings (physics tests only, excl. bulk meta-tests) (4/87)**: `ecg_basis`, `echo_reflectivity`, `echo_surface_links`, `lens_plane`
- **Unread settings across all 150 settings (32)**: borrowed=25, found=6, numerics=1

## Comparison with Run 2785 Static Reach & Red Sets

- **Static `used_by` pairs**: 3322
- **Static `union` pairs**: 3464
- **Traced `(setting, test_module)` pairs**: 1316 (62.0% reduction vs static union)
- **Run 2785 red tests inside traced read sets**: 1924 direct + 8 same-module manual cache + 68 moved by `clean/math-pure` + 6 bulk-scan/cache meta-tests + 2 run-2785 timeouts
- **Unexplained red tests outside traced read sets**: 0

## Top 15 Settings by Traced Test Modules (vs Static Union)

| Setting | Static `used_by` | Static `union` | Traced modules | Traced tests | Red in run 2785 |
|---|---:|---:|---:|---:|---:|
| `reflection_order` | 218 | 219 | 244 | 2767 | 570 |
| `tick_element` | 218 | 218 | 191 | 1726 | 703 |
| `chart_layer` | 16 | 17 | 187 | 2299 | 27 |
| `reading_share` | 59 | 60 | 64 | 526 | 43 |
| `weak_per_day` | 113 | 115 | 52 | 255 | 117 |
| `strong_per_day` | 113 | 126 | 36 | 153 | 31 |
| `meeting_rules` | 55 | 56 | 33 | 171 | 38 |
| `gravity_halvings` | 114 | 116 | 31 | 119 | 16 |
| `place_merge` | 26 | 27 | 23 | 90 | 3 |
| `bit_reading` | 27 | 27 | 22 | 107 | 16 |
| `mass_angle` | 24 | 26 | 18 | 49 | 25 |
| `gravity_base_field` | 56 | 56 | 18 | 48 | 2 |
| `universe_combinations` | 113 | 115 | 17 | 51 | 6 |
| `chart_closures` | 16 | 17 | 16 | 123 | 39 |
| `ring_place_set_aside` | 174 | 175 | 16 | 107 | 1 |
