# Design Structure Matrix (`sims/run2795/dsm.json`)

- **Modules**: 290 in 276 SCCs across 21 topological bands
- **Edges**: 1467 lower-triangular (DAG), 18 upper-triangular (all inside cycles)
- **Import cycles (full AST)**: 8 (0 remaining under top-level-only imports)
- **Setting -> module edges**: 223 across 107 settings
- **Band histogram**: {'0': 30, '1': 25, '2': 3, '3': 7, '4': 29, '5': 20, '6': 14, '7': 10, '8': 12, '9': 10, '10': 8, '11': 16, '12': 17, '13': 21, '14': 26, '15': 15, '16': 5, '17': 9, '18': 8, '19': 4, '20': 1}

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

### Cycle 5 (size 6)
- **Modules**: `physics.observer.dictionary`, `physics.observer.nuclei.few_body`, `physics.observer.nuclei.force.day_product`, `physics.observer.nuclei.seesaws`, `physics.observer.nuclei.slots`, `physics.observer.nuclei.spin_isospin`
- **Reason**: dictionary imports spin_isospin at top level while seesaws/slots/few_body lazily import dictionary
  - `[lazy]` `physics.observer.dictionary` -> `physics.observer.nuclei.few_body`
  - `[lazy]` `physics.observer.dictionary` -> `physics.observer.nuclei.seesaws`
  - `[top_level]` `physics.observer.dictionary` -> `physics.observer.nuclei.spin_isospin`
  - `[lazy]` `physics.observer.nuclei.few_body` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.nuclei.few_body` -> `physics.observer.nuclei.slots`
  - `[lazy]` `physics.observer.nuclei.few_body` -> `physics.observer.nuclei.spin_isospin`
  - `[top_level]` `physics.observer.nuclei.force.day_product` -> `physics.observer.nuclei.seesaws`
  - `[top_level]` `physics.observer.nuclei.force.day_product` -> `physics.observer.nuclei.slots`
  - `[lazy]` `physics.observer.nuclei.seesaws` -> `physics.observer.dictionary`
  - `[top_level]` `physics.observer.nuclei.seesaws` -> `physics.observer.nuclei.slots`
  - `[lazy]` `physics.observer.nuclei.slots` -> `physics.observer.dictionary`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.force.day_product`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.seesaws`

### Cycle 6 (size 4)
- **Modules**: `physics.observer.atoms.on_the_net`, `physics.observer.atoms.recoil`, `physics.observer.atoms.walkers.feynman_kac`, `physics.observer.quantum.thread`
- **Reason**: feynman_kac <-> thread <-> on_the_net top-level cycle via thread/potential helpers; recoil lazily imported by on_the_net
  - `[lazy]` `physics.observer.atoms.on_the_net` -> `physics.observer.atoms.recoil`
  - `[top_level]` `physics.observer.atoms.recoil` -> `physics.observer.atoms.walkers.feynman_kac`
  - `[top_level]` `physics.observer.atoms.walkers.feynman_kac` -> `physics.observer.atoms.on_the_net`
  - `[top_level]` `physics.observer.atoms.walkers.feynman_kac` -> `physics.observer.quantum.thread`
  - `[top_level]` `physics.observer.quantum.thread` -> `physics.observer.atoms.on_the_net`

### Cycle 7 (size 2)
- **Modules**: `physics.observer.matter.thermo.ions`, `physics.observer.matter.thermo.superconductivity`
- **Reason**: ions imports superconductivity at top level; superconductivity lazily imports ions inside helper
  - `[top_level]` `physics.observer.matter.thermo.ions` -> `physics.observer.matter.thermo.superconductivity`
  - `[lazy]` `physics.observer.matter.thermo.superconductivity` -> `physics.observer.matter.thermo.ions`

### Cycle 8 (size 2)
- **Modules**: `physics.observer.atoms.many_electron`, `physics.observer.atoms.spin_orbit`
- **Reason**: both modules lazily import each other inside solver/audit functions
  - `[lazy]` `physics.observer.atoms.many_electron` -> `physics.observer.atoms.spin_orbit`
  - `[lazy]` `physics.observer.atoms.spin_orbit` -> `physics.observer.atoms.many_electron`
