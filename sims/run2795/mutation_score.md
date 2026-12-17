# Mutation Score and Surviving Mutants (`sims/run2795/mutation_score.json`)

- **Run 2785 reported mutation score**: **134/176 (76.1%)** alternatives killed; 68/87 (78.2%) settings load-bearing
- **Crash-corrected mutation score** (counting uncaught-exception `ok -> None` kills on `place_order` and `observer_directions_continuous`): **137/176 (77.8%)** alternatives killed; **70/87 (80.5%)** settings load-bearing
- **Weak/strong (red or |Delta| >= 0.01)**: 147/176 (83.5%)

## Per-Side Mutation Score (Run 2785 Reported)

| Side | Settings | Load-bearing | Alternatives | Killed | Mutation score | Moved (incl. Delta) |
|---|---:|---:|---:|---:|---:|---:|
| `application` | 27 | 20 | 45 | 37 | 82.2% | 84.4% |
| `dictionary` | 22 | 20 | 53 | 46 | 86.8% | 94.3% |
| `machine` | 2 | 2 | 4 | 4 | 100.0% | 100.0% |
| `math` | 2 | 2 | 6 | 2 | 33.3% | 100.0% |
| `modem` | 28 | 21 | 58 | 42 | 72.4% | 79.3% |
| `observer` | 1 | 0 | 2 | 0 | 0.0% | 0.0% |
| `space-time` | 5 | 3 | 8 | 3 | 37.5% | 37.5% |

## Verdicts for All 16 Reported Slack Settings

- `chronons_meeting` [unwired_label] (phys_tests=1, all_tests=3): 0 config.get calls in library code (Chronons takes meeting='annihilate' parameter); only checked as a ledger entry in test_light_lead
- `meeting_by_demodulation` [read_shadowed] (phys_tests=16, all_tests=18): read by 16 physics tests, all of which explicitly use config.override(meeting_by_demodulation=...), shadowing PHYSICS_SET
- `meeting_weights` [read_shadowed] (phys_tests=5, all_tests=7): read by 5 physics tests, all using explicit config.override(meeting_weights=...) or marked @expected_failure
- `link_order` [unwired_label] (phys_tests=1, all_tests=3): 0 config.get calls in library code; only checked as a ledger entry in test_light_lead
- `modem_placement` [unwired_label] (phys_tests=1, all_tests=3): 0 config.get calls in library code; only checked as a ledger entry in test_light_lead and test_universe
- `lens_plane` [unwired_label] (phys_tests=0, all_tests=2): 0 config.get calls in library code and 0 physics tests; documentation/put-in manifest label only
- `electron_screen` [read_equivalent_label] (phys_tests=6, all_tests=6): read by 6 physics tests via information.particle_phases; copied into metadata 'config' dict without altering computed outputs
- `neutrino_screen` [read_equivalent_label] (phys_tests=6, all_tests=6): read by 6 physics tests; copied into metadata 'config' dict without altering computed outputs
- `photon_screen` [read_equivalent_label] (phys_tests=7, all_tests=7): read by 7 physics tests; copied into metadata 'config' dict without altering computed outputs
- `ecg_basis` [untested] (phys_tests=0, all_tests=0): 0 traced tests call correlated.py; changing ecg_basis alters correlated.ground(2, 2) (-2.90372 -> -2.90070)
- `fk_box_L` [read_shadowed] (phys_tests=1, all_tests=2): read in 1 physics test via config.override(fk_box_L=32) or explicit L=..., shadowing PHYSICS_SET
- `fk_sign_source` [read_equivalent_label] (phys_tests=1, all_tests=1): read by 1 physics test; stored only as metadata string 'config_sign_source'
- `place_order` [false_slack_killed_by_crash] (phys_tests=1, all_tests=3): actually crashes test_fermions with ValueError under PHYSICS_SET; recorded in other_marks (ok -> None) instead of red by fuzz_ledger.py
- `observer_directions_continuous` [false_slack_killed_by_crash] (phys_tests=1, all_tests=2): actually crashes test_born with ValueError under PHYSICS_SET; recorded in other_marks (ok -> None) instead of red by fuzz_ledger.py
- `echo_surface_links` [untested] (phys_tests=0, all_tests=3): 0 traced physics tests call echo_delay_seconds/delay under an active surface; changing it shifts delay (0.2513s -> inf)
- `echo_reflectivity` [untested] (phys_tests=0, all_tests=1): 0 traced physics tests call echoes.reflectivity(); changing it alters reflectivity(0.5, 1.0) (0.00187 -> 1.0)

## Partially-Killed Load-Bearing Settings with Surviving Alternatives

- `net_levels_k=12` (dictionary): n_deltas=0
- `ring_place_set_aside=2` (math): n_deltas=4
- `ring_place_set_aside=3` (math): n_deltas=4
- `ring_place_set_aside=4` (math): n_deltas=3
- `cut_and_project_window=0.5` (modem): n_deltas=6
- `alpha_one_loop_budget=0.05` (math): n_deltas=1
- `moving_source_reading=doppler links` (space-time): n_deltas=0
- `entropic_constraint=phase_only_K` (application): n_deltas=7
- `fk_dtau=0.125` (dictionary): n_deltas=8
- `thread_krylov=20` (dictionary): n_deltas=9
