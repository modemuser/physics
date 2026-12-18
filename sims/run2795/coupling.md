# Coupling Metrics per Side (`sims/run2795/coupling.json`)

- **Modules analyzed**: 296, **import edges**: 1521, **traced setting reads loaded**: True
- **Architectural ladder crossings (`math < machine < modem < space-time < observer < universe`)**: 0

## Per-Side Metrics (Physics Imports vs Combined with Traced Settings)

| Side | Modules | Ca (imp) | Ce (imp) | I (imp) | Ce (settings) | I (combined) |
|---|---:|---:|---:|---:|---:|---:|
| `bus` | 3 | 146 | 0 | 0.0000 | 0 | 0.0000 |
| `settings` | 1 | 73 | 3 | 0.0395 | 0 | 0.0395 |
| `math` | 22 | 190 | 0 | 0.0000 | 1 | 0.0052 |
| `machine` | 5 | 93 | 3 | 0.0312 | 2 | 0.0510 |
| `modem` | 77 | 75 | 20 | 0.2105 | 30 | 0.4000 |
| `space-time` | 25 | 24 | 19 | 0.4419 | 9 | 0.5385 |
| `dictionary` | 3 | 43 | 12 | 0.2182 | 3 | 0.2586 |
| `observer` | 1 | 5 | 4 | 0.4444 | 0 | 0.4444 |
| `universe` | 1 | 0 | 8 | 1.0000 | 0 | 1.0000 |
| `application` | 158 | 1 | 55 | 0.9821 | 80 | 0.9926 |

## Top 10 Most Afferently Coupled Modules (Highest Ca)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.math.alphabet` | `math` | 127 | 2 | 0.016 | 1 |
| `physics.math.e8` | `math` | 125 | 1 | 0.008 | 0 |
| `physics.cache` | `bus` | 119 | 2 | 0.017 | 0 |
| `physics.math.counts` | `math` | 81 | 1 | 0.012 | 0 |
| `physics.machine.tick` | `machine` | 79 | 3 | 0.037 | 2 |
| `physics.config` | `settings` | 74 | 3 | 0.039 | 0 |
| `physics.modem.kind` | `modem` | 56 | 3 | 0.051 | 0 |
| `physics.observer.dictionary` | `dictionary` | 34 | 2 | 0.056 | 0 |
| `physics.modem.readout` | `modem` | 28 | 3 | 0.097 | 0 |
| `physics.modem.modulation` | `modem` | 25 | 5 | 0.167 | 2 |

## Top 10 Most Efferently Coupled Modules (Highest Ce)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.observer.scoreboard` | `application` | 1 | 25 | 0.962 | 4 |
| `physics.observer.particles.neutrino_table` | `application` | 1 | 22 | 0.957 | 5 |
| `physics.observer.particles.colour_table` | `application` | 1 | 17 | 0.944 | 2 |
| `physics.observer.sheets.storeys` | `application` | 0 | 16 | 1.000 | 4 |
| `physics.observer.atoms.walkers.feynman_kac` | `application` | 2 | 15 | 0.882 | 5 |
| `physics.observer.dictionary.numbers` | `dictionary` | 1 | 15 | 0.938 | 3 |
| `physics.observer.pipeline` | `application` | 2 | 15 | 0.882 | 2 |
| `physics.observer.nuclei.nucleon_views` | `application` | 1 | 14 | 0.933 | 2 |
| `physics.observer.nuclei.nucleus_views` | `application` | 0 | 14 | 1.000 | 2 |
| `physics.observer.particles.anomalous_moment` | `application` | 1 | 14 | 0.933 | 4 |
