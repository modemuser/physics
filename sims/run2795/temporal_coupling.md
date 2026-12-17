# Temporal Coupling (`sims/run2795/temporal_coupling.json`)

Leads only — never acted on automatically.

- **Package git commits**: 606 total, 459 kept (`<= 25` files)
- **Significant package pairs**: 152 (`{'direct_import': 33, 'test_mirror': 72, 'transitive_import': 6, 'unlinked': 41}`)
- **Unlinked pairs (no import path in either direction)**: 41 total, 9 non-test library pairs
- **Unlinked clusters (coupling >= 0.5)**: 11
- **Repo cross-layer pairs (`shared >= 4, coupling >= 0.5`)**: 204
- **Registry co-citation pairs**: 10 across 59 multi-module records
- **Sensitivity to bulk cap**: {'max_15': {'commits_kept': 446, 'pairs': 114}, 'max_25': {'commits_kept': 459, 'pairs': 152}, 'max_50': {'commits_kept': 471, 'pairs': 316}}

## Top Unlinked Package Library Pairs (No Import Path)

| File A | File B | Shared | Coupling | Lift | p-value |
|---|---|---:|---:|---:|---:|
| `bus.py` | `machine/chronon.py` | 6 | 1.000 | 27.0 | 9.85e-10 |
| `observer/matter/thermo/kinematics.py` | `observer/sheets/cheatsheet.py` | 3 | 1.000 | 9.2 | 1.22e-03 |
| `observer/matter/thermo/temperature.py` | `observer/sheets/cheatsheet.py` | 3 | 1.000 | 9.2 | 1.22e-03 |
| `math/e8/lattice.py` | `observer/dictionary.py` | 3 | 0.750 | 20.2 | 1.66e-04 |
| `__init__.py` | `config.py` | 6 | 0.667 | 3.1 | 3.97e-03 |
| `machine/chronon.py` | `modem/modem.py` | 4 | 0.667 | 18.0 | 1.87e-05 |
| `machine/chronon.py` | `modem/screen/places.py` | 9 | 0.600 | 16.2 | 4.79e-11 |
| `machine/chronon.py` | `observer/universe.py` | 3 | 0.500 | 13.5 | 7.92e-04 |
| `math/cube.py` | `observer/si.py` | 4 | 0.444 | 18.5 | 2.14e-05 |

## Unlinked Clusters (`coupling >= 0.5`)

- Cluster 1 (9): `bus.py`, `machine/chronon.py`, `modem/modem.py`, `modem/screen/places.py`, `observer/universe.py`, `tests/laws/test_edge_cases.py`, `tests/machine/test_chronon.py`, `tests/modem/screen/test_places.py`, `tests/observer/test_universe.py`
- Cluster 2 (7): `tests/modem/test_modem.py`, `tests/modem/test_seesaw.py`, `tests/modem/translation/test_unification.py`, `tests/observer/atoms/test_alpha_from_the_hinge.py`, `tests/observer/atoms/test_binding.py`, `tests/observer/particles/test_measured.py`, `tests/observer/test_scoreboard.py`
- Cluster 3 (6): `observer/matter/thermo/kinematics.py`, `observer/matter/thermo/temperature.py`, `observer/sheets/cheatsheet.py`, `tests/math/e8/test_series_overview.py`, `tests/observer/matter/thermo/test_kinematics_stat.py`, `tests/observer/sheets/test_cheatsheet.py`
- Cluster 4 (5): `modem/demodulation/meeting.py`, `tests/test_ansatze.py`, `tests/test_config.py`, `tests/test_marks.py`, `tests/test_paper.py`
- Cluster 5 (3): `tests/observer/particles/test_hand_pairing.py`, `tests/observer/particles/test_mass_law_guesses.py`, `tests/observer/particles/test_quark_colour.py`
- Cluster 6 (2): `__init__.py`, `config.py`
- Cluster 7 (2): `math/e8/lattice.py`, `observer/dictionary.py`
- Cluster 8 (2): `observer/particles/hadrons.py`, `tests/math/kind/test_particles.py`
- Cluster 9 (2): `tests/observer/atoms/test_hydrogen.py`, `tests/observer/atoms/test_recoil.py`
- Cluster 10 (2): `tests/observer/spacetime/test_evaporation.py`, `tests/observer/spacetime/test_horizons.py`
- Cluster 11 (2): `tests/observer/test_si.py`, `tests/test_hypercube_page.py`

## Top Registry Co-Citation Pairs (Unlinked)

| Module A | Module B | Shared | Coupling | Relation |
|---|---|---:|---:|---|
| `physics.modem.screen.places` | `physics.modem.stack.size_two` | 2 | 1.000 | unlinked |
