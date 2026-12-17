# Design Structure Matrix (`sims/run2795/dsm.json`)

- **Modules**: 291 in 278 SCCs across 17 topological bands
- **Edges**: 1479 lower-triangular (DAG), 13 upper-triangular (all inside cycles)
- **Import cycles (full AST)**: 8 (0 remaining under top-level-only imports)
- **Setting -> module edges**: 223 across 107 settings
- **Band histogram**: {'0': 30, '1': 25, '2': 3, '3': 7, '4': 30, '5': 25, '6': 20, '7': 20, '8': 27, '9': 26, '10': 20, '11': 14, '12': 14, '13': 13, '14': 8, '15': 5, '16': 4}

## Import Cycles (Strongly Connected Components of Size > 1)

### Cycle 1 (size 2)
- **Modules**: `physics.math.e8`, `physics.math.kind`
- **Reason**: math.kind imports math.e8 at top level; math.e8 lazily imports math.kind inside helper functions
  - `[lazy]` `physics.math.e8` -> `physics.math.kind`
  - `[top_level]` `physics.math.kind` -> `physics.math.e8`

### Cycle 2 (size 2)
- **Modules**: `physics.modem.projection.reading_point`, `physics.modem.translation.unification`
- **Reason**: unification imports reading_point at top level; reading_point lazily imports unification.unification_hinge
  - `[lazy]` `physics.modem.projection.reading_point` -> `physics.modem.translation.unification`
  - `[top_level]` `physics.modem.translation.unification` -> `physics.modem.projection.reading_point`

### Cycle 3 (size 2)
- **Modules**: `physics.observer.spacetime.echoes`, `physics.observer.spacetime.spinning`
- **Reason**: spinning imports echoes at top level; echoes lazily imports spinning inside helper
  - `[lazy]` `physics.observer.spacetime.echoes` -> `physics.observer.spacetime.spinning`
  - `[top_level]` `physics.observer.spacetime.spinning` -> `physics.observer.spacetime.echoes`

### Cycle 4 (size 2)
- **Modules**: `physics.observer.atoms.lamb`, `physics.observer.atoms.lamb_orders`
- **Reason**: both modules lazily import each other inside order-comparison helpers
  - `[lazy]` `physics.observer.atoms.lamb` -> `physics.observer.atoms.lamb_orders`
  - `[lazy]` `physics.observer.atoms.lamb_orders` -> `physics.observer.atoms.lamb`

### Cycle 5 (size 4)
- **Modules**: `physics.observer.atoms.on_the_net`, `physics.observer.atoms.recoil`, `physics.observer.atoms.walkers.feynman_kac`, `physics.observer.quantum.thread`
- **Reason**: feynman_kac <-> thread <-> on_the_net top-level cycle via thread/potential helpers; recoil lazily imported by on_the_net
  - `[lazy]` `physics.observer.atoms.on_the_net` -> `physics.observer.atoms.recoil`
  - `[top_level]` `physics.observer.atoms.recoil` -> `physics.observer.atoms.walkers.feynman_kac`
  - `[top_level]` `physics.observer.atoms.walkers.feynman_kac` -> `physics.observer.atoms.on_the_net`
  - `[top_level]` `physics.observer.atoms.walkers.feynman_kac` -> `physics.observer.quantum.thread`
  - `[top_level]` `physics.observer.quantum.thread` -> `physics.observer.atoms.on_the_net`

### Cycle 6 (size 5)
- **Modules**: `physics.observer.nuclei.few_body`, `physics.observer.nuclei.force.day_product`, `physics.observer.nuclei.seesaws`, `physics.observer.nuclei.spin_isospin`, `physics.observer.properties`
- **Reason**: properties lazily import seesaws, spin_isospin and few_body while seesaws lazily imports properties (hour_pair); the names (observer.dictionary) left this cycle on 18 Dec: they import only the mathematics
  - `[lazy]` `physics.observer.nuclei.few_body` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.nuclei.few_body` -> `physics.observer.nuclei.spin_isospin`
  - `[top_level]` `physics.observer.nuclei.force.day_product` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.nuclei.seesaws` -> `physics.observer.properties`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.force.day_product`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.properties` -> `physics.observer.nuclei.few_body`
  - `[lazy]` `physics.observer.properties` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.properties` -> `physics.observer.nuclei.spin_isospin`

### Cycle 7 (size 2)
- **Modules**: `physics.observer.atoms.many_electron`, `physics.observer.atoms.spin_orbit`
- **Reason**: both modules lazily import each other inside solver/audit functions
  - `[lazy]` `physics.observer.atoms.many_electron` -> `physics.observer.atoms.spin_orbit`
  - `[lazy]` `physics.observer.atoms.spin_orbit` -> `physics.observer.atoms.many_electron`

### Cycle 8 (size 2)
- **Modules**: `physics.observer.matter.thermo.ions`, `physics.observer.matter.thermo.superconductivity`
- **Reason**: ions imports superconductivity at top level; superconductivity lazily imports ions inside helper
  - `[top_level]` `physics.observer.matter.thermo.ions` -> `physics.observer.matter.thermo.superconductivity`
  - `[lazy]` `physics.observer.matter.thermo.superconductivity` -> `physics.observer.matter.thermo.ions`
