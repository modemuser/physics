# Design Structure Matrix (`sims/run2795/dsm.json`)

- **Modules**: 295 in 281 SCCs across 21 topological bands
- **Edges**: 1502 lower-triangular (DAG), 15 upper-triangular (all inside cycles)
- **Import cycles (full AST)**: 8 (0 remaining under top-level-only imports)
- **Setting -> module edges**: 360 across 107 settings
- **Band histogram**: {'0': 30, '1': 24, '2': 3, '3': 8, '4': 30, '5': 24, '6': 15, '7': 15, '8': 16, '9': 17, '10': 20, '11': 17, '12': 12, '13': 12, '14': 13, '15': 11, '16': 8, '17': 8, '18': 7, '19': 4, '20': 1}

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

### Cycle 4 (size 6)
- **Modules**: `physics.observer.dictionary`, `physics.observer.dictionary.numbers`, `physics.observer.nuclei.force.day_product`, `physics.observer.nuclei.seesaws`, `physics.observer.nuclei.slots`, `physics.observer.nuclei.spin_isospin`
- **Reason**: the dictionary's numbers lazily import seesaws and spin_isospin (a body's roots, a nucleus's machine output) while seesaws, slots and day_product import the dictionary for names and hour_pair; the dictionary's names are in no cycle: they import only the mathematics
  - `[top_level]` `physics.observer.dictionary` -> `physics.observer.dictionary.numbers`
  - `[lazy]` `physics.observer.dictionary.numbers` -> `physics.observer.nuclei.seesaws`
  - `[lazy]` `physics.observer.dictionary.numbers` -> `physics.observer.nuclei.spin_isospin`
  - `[top_level]` `physics.observer.nuclei.force.day_product` -> `physics.observer.nuclei.seesaws`
  - `[top_level]` `physics.observer.nuclei.force.day_product` -> `physics.observer.nuclei.slots`
  - `[lazy]` `physics.observer.nuclei.seesaws` -> `physics.observer.dictionary`
  - `[top_level]` `physics.observer.nuclei.seesaws` -> `physics.observer.nuclei.slots`
  - `[lazy]` `physics.observer.nuclei.slots` -> `physics.observer.dictionary`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.force.day_product`
  - `[top_level]` `physics.observer.nuclei.spin_isospin` -> `physics.observer.nuclei.seesaws`

### Cycle 5 (size 2)
- **Modules**: `physics.observer.atoms.lamb`, `physics.observer.atoms.lamb_orders`
- **Reason**: both modules lazily import each other inside order-comparison helpers
  - `[lazy]` `physics.observer.atoms.lamb` -> `physics.observer.atoms.lamb_orders`
  - `[lazy]` `physics.observer.atoms.lamb_orders` -> `physics.observer.atoms.lamb`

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
