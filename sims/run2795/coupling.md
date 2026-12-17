# Coupling Metrics per Side (`sims/run2795/coupling.json`)

- **Modules analyzed**: 290, **import edges**: 1485, **traced setting reads loaded**: True
- **Architectural ladder crossings (`math < machine < modem < space-time < observer < universe`)**: 0

## Per-Side Metrics (Physics Imports vs Combined with Traced Settings)

| Side | Modules | Ca (imp) | Ce (imp) | I (imp) | Ce (settings) | I (combined) |
|---|---:|---:|---:|---:|---:|---:|
| `bus` | 2 | 131 | 0 | 0.0000 | 0 | 0.0000 |
| `settings` | 1 | 73 | 3 | 0.0395 | 0 | 0.0395 |
| `math` | 22 | 188 | 0 | 0.0000 | 1 | 0.0053 |
| `machine` | 5 | 90 | 3 | 0.0323 | 2 | 0.0526 |
| `modem` | 76 | 66 | 20 | 0.2326 | 30 | 0.4310 |
| `space-time` | 25 | 24 | 19 | 0.4419 | 5 | 0.5000 |
| `dictionary` | 1 | 42 | 16 | 0.2759 | 46 | 0.5962 |
| `observer` | 1 | 5 | 4 | 0.4444 | 0 | 0.4444 |
| `universe` | 1 | 0 | 8 | 1.0000 | 0 | 1.0000 |
| `application` | 156 | 1 | 53 | 0.9815 | 78 | 0.9924 |

## Top 10 Most Afferently Coupled Modules (Highest Ca)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.cache` | `bus` | 127 | 0 | 0.000 | 0 |
| `physics.math.alphabet` | `math` | 126 | 2 | 0.016 | 1 |
| `physics.math.e8` | `math` | 122 | 1 | 0.008 | 0 |
| `physics.math.counts` | `math` | 80 | 1 | 0.012 | 0 |
| `physics.machine.tick` | `machine` | 76 | 3 | 0.038 | 2 |
| `physics.config` | `settings` | 73 | 3 | 0.039 | 0 |
| `physics.math.kind` | `math` | 58 | 1 | 0.017 | 0 |
| `physics.observer.dictionary` | `dictionary` | 42 | 17 | 0.288 | 46 |
| `physics.modem.readout` | `modem` | 27 | 3 | 0.100 | 0 |
| `physics.modem.modulation` | `modem` | 25 | 5 | 0.167 | 0 |

## Top 10 Most Efferently Coupled Modules (Highest Ce)

| Module | Side | Ca | Ce | I | Settings read |
|---|---|---:|---:|---:|---:|
| `physics.observer.scoreboard` | `application` | 1 | 25 | 0.962 | 2 |
| `physics.observer.particles.neutrino_table` | `application` | 1 | 22 | 0.957 | 3 |
| `physics.observer.dictionary` | `dictionary` | 42 | 17 | 0.288 | 46 |
| `physics.observer.particles.colour_table` | `application` | 1 | 17 | 0.944 | 0 |
| `physics.observer.sheets.storeys` | `application` | 0 | 16 | 1.000 | 2 |
| `physics.observer.atoms.walkers.feynman_kac` | `application` | 2 | 15 | 0.882 | 5 |
| `physics.observer.pipeline` | `application` | 2 | 15 | 0.882 | 2 |
| `physics.observer.nuclei.nucleon_views` | `application` | 1 | 14 | 0.933 | 0 |
| `physics.observer.nuclei.nucleus_views` | `application` | 0 | 14 | 1.000 | 0 |
| `physics.observer.particles.anomalous_moment` | `application` | 1 | 14 | 0.933 | 2 |
