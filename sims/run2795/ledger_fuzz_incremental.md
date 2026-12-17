# Ledger Fuzzing Summary (`sims/run2785/ledger_fuzz.json`)

- **Baseline modules**: 289
- **Fuzzable settings**: 87 (176 setting-alternative pairs)
- **Load-bearing settings**: 70
- **Only-a-label settings**: 17 (14 slack, 3 moving numeric assertions within passing bounds at |Delta| >= 0.01)
- **Candidate transitions (0 red, >=1 reached)**: 0 across 0 settings
- **Noise floor**: `|Delta| >= 0.01`, `|eps| >= 0.01` (excludes `<= 0.00286` unseeded `eigsh` ULP jitter)

## Top 15 Load-Bearing Settings

| Setting | Kind | Max red tests | Reached | Moved assertions |
|---|---|---:|---:|---:|
| `tick_element` | interpretation | 914 | 5 | 127 |
| `reflection_order` | put in | 741 | 5 | 280 |
| `weak_per_day` | ansatz | 195 | 0 | 69 |
| `reading_share` | ansatz | 93 | 2 | 74 |
| `meeting_rules` | put in | 79 | 1 | 36 |
| `bit_reading` | interpretation | 55 | 4 | 17 |
| `strong_per_day` | put in | 44 | 3 | 43 |
| `chart_closures` | put in | 42 | 2 | 59 |
| `chart_count` | put in | 40 | 0 | 57 |
| `chart_push` | put in | 39 | 0 | 49 |
| `chart_bit_positions` | put in | 38 | 0 | 61 |
| `chart_pair` | put in | 36 | 0 | 55 |
| `gravity_halvings` | ansatz | 35 | 0 | 42 |
| `mass_angle` | put in | 30 | 0 | 63 |
| `chart_layer` | put in | 30 | 0 | 44 |

## Only-a-Label Settings (No Mark Changed)

- `chronons_meeting` (put in): default `annihilate` — slack (0 shifted assertions above noise)
- `coupling_per_light` (put in): default `one per light` — moves 3 assertions (max|Delta|=174.85) within bounds
- `cut_and_project_radius` (numerics): default `6.0` — moves 2 assertions (max|Delta|=2.99) within bounds
- `ecg_basis` (numerics): default `{'size': {1: 24, 2: 100, 3: 300}, 'trials': 20, 'widths': (0.005, 30.0), 'pair_widths': (0.1, 30.0), 'pair_share': 0.5, 'walk': 0.3, 'independence': 1e-07, 'seed': 2738, 'sweeps': 2}` — slack (0 shifted assertions above noise)
- `echo_reflectivity` (interpretation): default `thermal` — slack (0 shifted assertions above noise)
- `echo_surface_links` (put in): default `1` — slack (0 shifted assertions above noise)
- `electron_screen` (interpretation): default `{'kind': 'ebar', 'chi_sign': -1, 'm': (1, 1, 1, 0), 'axis': 'lepton', 'causal': 'time-like', 'norm': -6, 'charge': -1}` — slack (0 shifted assertions above noise)
- `fk_box_L` (numerics): default `40` — slack (0 shifted assertions above noise)
- `fk_sign_source` (interpretation): default `chronon_pair` — slack (0 shifted assertions above noise)
- `lens_plane` (put in): default `E12 boost plane on the screen` — slack (0 shifted assertions above noise)
- `link_order` (put in): default `forward then mirror` — slack (0 shifted assertions above noise)
- `meeting_by_demodulation` (put in): default `off` — slack (0 shifted assertions above noise)
- `meeting_weights` (put in): default `count` — slack (0 shifted assertions above noise)
- `modem_placement` (put in): default `theta` — slack (0 shifted assertions above noise)
- `neutrino_screen` (interpretation): default `{'kind': 'nu^c/singlet', 'm': (0, 0, 0, 0), 'phase_only': True, 'charge': 0}` — slack (0 shifted assertions above noise)
- `photon_screen` (interpretation): default `{'causal': 'null', 'single_null_link': True, 'charge': 0}` — slack (0 shifted assertions above noise)
- `scoreboard_close` (interpretation): default `0.001` — moves 1 assertions (max|Delta|=9.00) within bounds

## Candidate Alternatives (0 Red, >=1 Reached)

None (every alternative that reached an expected failure also broke passing tests, or reached none).
