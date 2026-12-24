# Coupling Metrics per Side (`sims/run2795/coupling.json`)

- **Modules analyzed**: 446, **import edges**: 2678, **traced setting reads loaded**: True
- **Architectural ladder crossings (`math < machine < modem < space-time < observer < universe`)**: 0

## Per-Side Metrics (Physics Imports vs Combined with Traced Settings)

| Side | Modules | Ca (imp) | Ce (imp) | I (imp) | Ce (settings) | I (combined) |
|---|---:|---:|---:|---:|---:|---:|
| `bus` | 3 | 197 | 0 | 0.0000 | 0 | 0.0000 |
| `settings` | 1 | 82 | 3 | 0.0353 | 0 | 0.0353 |
| `math` | 24 | 299 | 0 | 0.0000 | 1 | 0.0033 |
| `machine` | 5 | 129 | 3 | 0.0227 | 2 | 0.0373 |
| `modem` | 105 | 125 | 21 | 0.1438 | 30 | 0.2898 |
| `space-time` | 26 | 28 | 21 | 0.4286 | 9 | 0.5172 |
| `dictionary` | 5 | 64 | 16 | 0.2000 | 3 | 0.2289 |
| `observer` | 1 | 5 | 4 | 0.4444 | 0 | 0.4444 |
| `universe` | 1 | 0 | 8 | 1.0000 | 0 | 1.0000 |
| `application` | 275 | 2 | 69 | 0.9718 | 88 | 0.9874 |

## Top 10 Most Afferently Coupled Modules (Highest Ca)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.math.alphabet` | `math` | 192 | 2 | 0.010 | 1 |
| `physics.math.e8` | `math` | 183 | 1 | 0.005 | 0 |
| `physics.cache` | `bus` | 166 | 2 | 0.012 | 0 |
| `physics.math.counts` | `math` | 134 | 1 | 0.007 | 0 |
| `physics.modem.kind` | `modem` | 101 | 3 | 0.029 | 0 |
| `physics.machine.tick` | `machine` | 98 | 3 | 0.030 | 2 |
| `physics.config` | `settings` | 83 | 3 | 0.035 | 0 |
| `physics.observer.particles.mass_choices` | `application` | 72 | 1 | 0.014 | 0 |
| `physics.observer.dictionary` | `dictionary` | 51 | 2 | 0.038 | 0 |
| `physics.data.pdg` | `machine` | 42 | 2 | 0.045 | 0 |

## Top 10 Most Efferently Coupled Modules (Highest Ce)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.observer.scoreboard` | `application` | 1 | 25 | 0.962 | 4 |
| `physics.observer.particles.neutrino_table` | `application` | 2 | 22 | 0.917 | 5 |
| `physics.observer.particles.one_formula` | `application` | 36 | 22 | 0.379 | 9 |
| `physics.observer.particles.colour_table` | `application` | 1 | 17 | 0.944 | 2 |
| `physics.observer.particles.day_and_height` | `application` | 2 | 17 | 0.895 | 9 |
| `physics.observer.sheets.storeys` | `application` | 0 | 17 | 1.000 | 11 |
| `physics.observer.particles.shift_order` | `application` | 20 | 16 | 0.444 | 9 |
| `physics.observer.particles.two_in_one_go` | `application` | 7 | 16 | 0.696 | 9 |
| `physics.observer.atoms.walkers.feynman_kac` | `application` | 2 | 15 | 0.882 | 5 |
| `physics.observer.dictionary.numbers` | `dictionary` | 4 | 15 | 0.789 | 3 |
