# Coupling Metrics per Side (`sims/run2795/coupling.json`)

- **Modules analyzed**: 293, **import edges**: 1511, **traced setting reads loaded**: True
- **Architectural ladder crossings (`math < machine < modem < space-time < observer < universe`)**: 0

## Per-Side Metrics (Physics Imports vs Combined with Traced Settings)

| Side | Modules | Ca (imp) | Ce (imp) | I (imp) | Ce (settings) | I (combined) |
|---|---:|---:|---:|---:|---:|---:|
| `bus` | 2 | 146 | 0 | 0.0000 | 0 | 0.0000 |
| `settings` | 1 | 73 | 3 | 0.0395 | 0 | 0.0395 |
| `math` | 22 | 189 | 0 | 0.0000 | 1 | 0.0053 |
| `machine` | 5 | 92 | 3 | 0.0316 | 2 | 0.0515 |
| `modem` | 77 | 74 | 20 | 0.2128 | 30 | 0.4032 |
| `space-time` | 25 | 24 | 19 | 0.4419 | 9 | 0.5385 |
| `dictionary` | 3 | 42 | 12 | 0.2222 | 3 | 0.2632 |
| `observer` | 1 | 5 | 4 | 0.4444 | 0 | 0.4444 |
| `universe` | 1 | 0 | 8 | 1.0000 | 0 | 1.0000 |
| `application` | 156 | 1 | 53 | 0.9815 | 80 | 0.9925 |

## Top 10 Most Afferently Coupled Modules (Highest Ca)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.cache` | `bus` | 142 | 1 | 0.007 | 0 |
| `physics.math.alphabet` | `math` | 127 | 2 | 0.016 | 1 |
| `physics.math.e8` | `math` | 124 | 1 | 0.008 | 0 |
| `physics.math.counts` | `math` | 81 | 1 | 0.012 | 0 |
| `physics.machine.tick` | `machine` | 78 | 3 | 0.037 | 2 |
| `physics.config` | `settings` | 74 | 3 | 0.039 | 0 |
| `physics.modem.kind` | `modem` | 56 | 3 | 0.051 | 0 |
| `physics.observer.dictionary` | `dictionary` | 33 | 2 | 0.057 | 0 |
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
