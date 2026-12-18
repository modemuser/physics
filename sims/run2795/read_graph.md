# Traced Read Graph (`sims/run2795/read_graph.json`)

- **Reachable level-1 test modules traced**: 297 (failed/timeout: 5)
- **Test functions traced**: 3311
- **Total CPU time across workers**: 3669.9 s
- **Bulk-scan meta-test modules**: physics.tests.observer.test_universe, physics.tests.test_ansatze, physics.tests.test_config, physics.tests.test_marks, physics.tests.test_paper, physics.tests.test_sides, physics.tests.test_site_status
- **Unread fuzzable settings (all tests) (0/87)**: none
- **Unread fuzzable settings (physics tests only, excl. bulk meta-tests) (1/87)**: `lens_plane`
- **Unread settings across all 150 settings (31)**: borrowed=25, found=6

## Comparison with Run 2785 Static Reach & Red Sets

- **Static `used_by` pairs**: 3322
- **Static `union` pairs**: 3464
- **Traced `(setting, test_module)` pairs**: 1094 (68.4% reduction vs static union)
- **Run 2785 red tests inside traced read sets**: 1924 direct + 8 same-module manual cache + 68 moved by `clean/math-pure` + 6 bulk-scan/cache meta-tests + 2 run-2785 timeouts
- **Unexplained red tests outside traced read sets**: 0

## Top 15 Settings by Traced Test Modules (vs Static Union)

| Setting | Static `used_by` | Static `union` | Traced modules | Traced tests | Red in run 2785 |
|---|---:|---:|---:|---:|---:|
| `reflection_order` | 218 | 219 | 211 | 2058 | 570 |
| `tick_element` | 218 | 218 | 208 | 1941 | 703 |
| `weak_per_day` | 113 | 115 | 51 | 254 | 117 |
| `reading_share` | 59 | 60 | 50 | 299 | 43 |
| `strong_per_day` | 113 | 126 | 35 | 152 | 31 |
| `meeting_rules` | 55 | 56 | 33 | 171 | 38 |
| `gravity_halvings` | 114 | 116 | 30 | 118 | 16 |
| `place_merge` | 26 | 27 | 23 | 90 | 3 |
| `bit_reading` | 27 | 27 | 22 | 107 | 16 |
| `chart_layer` | 16 | 17 | 21 | 192 | 27 |
| `gravity_base_field` | 56 | 56 | 18 | 48 | 2 |
| `mass_angle` | 24 | 26 | 17 | 48 | 25 |
| `chart_count` | 16 | 19 | 16 | 139 | 31 |
| `chart_pair` | 16 | 20 | 16 | 139 | 28 |
| `ring_place_set_aside` | 174 | 175 | 16 | 112 | 1 |
