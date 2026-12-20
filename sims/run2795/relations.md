# Ledger Relations (`sims/run2785/relations.md`)

## 1. Overlaps J(s, s') > 0.5 and Shared Structure

| Setting 1 | Setting 2 | J(s, s') | |F1 ∩ F2| / |F1 ∪ F2| | Shared functions / modules |
|---|---|---:|---:|---|
| `body_co_moving` | `body_one_sign` | 1.000 | 8/8 | modem.body |
| `observer_price_side` | `stream_temperature_side` | 1.000 | 1/1 | observer.matter.thermo.information.base_layer_statistics, observer.matter.thermo.information.consistency_table |
| `body_reads_own_field` | `moving_source_reading` | 0.857 | 6/7 | observer.spacetime.two_bodies.acceleration |
| `chart_count` | `chart_push` | 0.850 | 85/100 | observer.nuclei.chart |
| `chart_count` | `chart_pair` | 0.825 | 85/103 | observer.nuclei.chart |
| `chart_pair` | `chart_push` | 0.772 | 78/101 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_push` | 0.732 | 79/108 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_count` | 0.704 | 81/115 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_pair` | 0.667 | 76/114 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_layer` | 0.648 | 68/105 | observer.nuclei.chart |
| `chart_inner_range` | `chart_layer` | 0.613 | 49/80 | observer.nuclei.chart |
| `chart_closures` | `chart_layer` | 0.595 | 66/111 | observer.nuclei.chart |
| `chart_layer` | `chart_pair` | 0.571 | 60/105 | observer.nuclei.chart |
| `chart_count` | `chart_layer` | 0.569 | 62/109 | observer.nuclei.chart |
| `chart_layer` | `chart_push` | 0.558 | 58/104 | observer.nuclei.chart.cost |
| `entropic_constraint` | `proton_screen` | 0.538 | 7/13 | observer.matter.thermo.information.joint_phase_entropy |
| `chart_inner` | `chart_inner_range` | 0.532 | 33/62 | observer.nuclei.chart |
| `chart_inner` | `chart_odd` | 0.525 | 32/61 | observer.nuclei.chart.cost |
| `chart_inner_range` | `chart_odd` | 0.521 | 37/71 | observer.nuclei.chart |
| `chart_odd` | `chart_push` | 0.516 | 48/93 | observer.nuclei.chart.cost |

## 2. Setting Clusters (connected components at J > 0.5, plus J >= 0.25)

Clusters at J > 0.5 (61 components, 5 multi-setting):
- Cluster 1 (9): `chart_bit_positions`, `chart_closures`, `chart_count`, `chart_inner`, `chart_inner_range`, `chart_layer`, `chart_odd`, `chart_pair`, `chart_push`
- Cluster 2 (2): `body_co_moving`, `body_one_sign`
- Cluster 3 (2): `body_reads_own_field`, `moving_source_reading`
- Cluster 4 (2): `entropic_constraint`, `proton_screen`
- Cluster 5 (2): `observer_price_side`, `stream_temperature_side`

Coarser clusters at J >= 0.25 (47 components):
- Broad cluster 1 (10): `chart_bit_positions`, `chart_closures`, `chart_count`, `chart_inner`, `chart_inner_range`, `chart_layer`, `chart_left_out`, `chart_odd`, `chart_pair`, `chart_push`
- Broad cluster 2 (4): `boltzmann_day_period`, `boltzmann_measure`, `jaynes_1s_target`, `jaynes_2p_constraint`
- Broad cluster 3 (4): `gravity_full_turn`, `gravity_halvings`, `reading_share`, `weak_per_day`
- Broad cluster 4 (3): `a_B`, `g`, `mass_angle`
- Broad cluster 5 (3): `entropic_constraint`, `net_box_L`, `proton_screen`
- Broad cluster 6 (2): `body_co_moving`, `body_one_sign`
- Broad cluster 7 (2): `body_reads_own_field`, `moving_source_reading`
- Broad cluster 8 (2): `cut_and_project_radius`, `cut_and_project_window`
- Broad cluster 9 (2): `family_phase_unit`, `family_root_table`
- Broad cluster 10 (2): `observer_price_side`, `stream_temperature_side`
- Broad cluster 11 (2): `reflection_order`, `tick_element`
- Broad cluster 12 (2): `turn_inside_each_possibility`, `walk_turn_in_clock`

## 3. Transposed Test Clusters vs Spine Sections

Moved test modules (210 modules; 33 clusters at J > 0.5):
- Test cluster 1 (139): collision.test_raster_guards, laws.test_edge_cases, laws.test_established, laws.test_laws, laws.test_views_of_the_basics, machine.test_arrow, machine.test_bracket, machine.test_bulk_boundary_machine (+131 more) [sections: bell, body-and-light, census-of-e8, charges-as-counts, constants...]
- Test cluster 2 (19): machine.test_universe_count_machine, modem.demodulation.test_meeting_by_demodulation, modem.screen.test_screen_algebra, modem.stack.test_boosts, modem.test_first_numbers_modem, modem.test_honeycomb_in_e10_modem, modem.test_momentum_lens, modem.test_orders_modem (+11 more) [sections: body-and-light, coxeter-above-e8, crowd-temperature, dark-holes, frames-on-the-links...]
- Test cluster 3 (9): observer.matter.test_crust, observer.matter.test_star, observer.nuclei.test_chart, observer.nuclei.test_chart_shake, observer.nuclei.test_decays, observer.nuclei.test_end_of_table, observer.nuclei.test_established_nuclei, observer.nuclei.test_nucleus_views (+1 more) [sections: dark-holes, first-atom, nucleus-in-units-of-e8, ticks-and-events]
- Test cluster 4 (5): machine.test_two_coxeter_elements, modem.modulation.test_two_ticks, modem.test_turn_modem, modem.translation.test_trinification, test_config [sections: first-atom, one-e8-at-every-place, turn-three-clocks]
- Test cluster 5 (4): observer.particles.test_colour_table, observer.particles.test_koide_table, observer.particles.test_neutrino_table, observer.particles.test_phase_pairs [sections: lepton-masses]
- Test cluster 6 (2): machine.test_series_overview_machine, test_ansatze [sections: unmapped]
- Test cluster 7 (2): modem.test_cold_start, observer.spacetime.test_reheating [sections: cold-start, cosmology-targets, crowd-temperature, interactions]
- Test cluster 8 (2): observer.atoms.test_alpha_from_the_hinge, observer.particles.test_goldstones [sections: nucleus-in-units-of-e8]
- Test cluster 9 (2): observer.nuclei.test_deformation, observer.nuclei.test_rotor [sections: nucleus-in-units-of-e8]
- Test cluster 10 (2): observer.quantum.test_foundation_bounds, observer.quantum.test_real_vs_complex [sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets...]
- Test cluster 11 (2): observer.spacetime.test_echoes, observer.spacetime.test_spinning [sections: dark-holes]
- Test cluster 12 (1): collision.test_collision_labels [sections: interactions]
- Test cluster 13 (1): modem.screen.test_screen [sections: frames-on-the-links, nucleus-in-units-of-e8]
- Test cluster 14 (1): modem.test_body [sections: body-and-light, frames-on-the-links]
- Test cluster 15 (1): modem.test_coincidence [sections: body-and-light, frames-on-the-links, interactions]
- Test cluster 16 (1): modem.test_interaction [sections: body-and-light, frames-on-the-links, interactions]
- Test cluster 17 (1): observer.atoms.test_atom [sections: first-atom, one-e8-at-every-place, turn-three-clocks]
- Test cluster 18 (1): observer.atoms.test_element_views [sections: nucleus-in-units-of-e8]
- Test cluster 19 (1): observer.light.test_fock [sections: first-atom]
- Test cluster 20 (1): observer.matter.thermo.test_information [sections: unmapped]
- Test cluster 21 (1): observer.matter.thermo.test_ions_and_phonons [sections: unmapped]
- Test cluster 22 (1): observer.nuclei.test_bbn_targets [sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets...]
- Test cluster 23 (1): observer.nuclei.test_few_body [sections: negative-results, nucleus-in-units-of-e8]
- Test cluster 24 (1): observer.quantum.test_born [sections: first-atom, pauli-and-charge, quantum-equations, relatives-in-print]
- Test cluster 25 (1): observer.quantum.test_fermions [sections: first-atom, pauli-and-charge]

Disagreements between dynamical test clusters and spine chapters:
- Cross-chapter cluster 1 (139 modules) spans 35 spine sections: bell, body-and-light, census-of-e8, charges-as-counts, constants, cosmology-targets, coxeter-above-e8, dark-holes
- Cross-chapter cluster 2 (19 modules) spans 12 spine sections: body-and-light, coxeter-above-e8, crowd-temperature, dark-holes, frames-on-the-links, frames-stack, interactions, nucleus-in-units-of-e8
- Cross-chapter cluster 3 (9 modules) spans 4 spine sections: dark-holes, first-atom, nucleus-in-units-of-e8, ticks-and-events
- Cross-chapter cluster 4 (5 modules) spans 3 spine sections: first-atom, one-e8-at-every-place, turn-three-clocks
- Cross-chapter cluster 7 (2 modules) spans 4 spine sections: cold-start, cosmology-targets, crowd-temperature, interactions
- Cross-chapter cluster 10 (2 modules) spans 7 spine sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets, tests-of-gravity, the-hinge
- Split spine section `bell` appears in 4 separate clusters: [1, 10, 22, 27]
- Split spine section `body-and-light` appears in 7 separate clusters: [1, 2, 14, 15, 16, 28, 33]
- Split spine section `cosmology-targets` appears in 2 separate clusters: [1, 7]
- Split spine section `coxeter-above-e8` appears in 2 separate clusters: [1, 2]
- Split spine section `crowd-temperature` appears in 2 separate clusters: [2, 7]
- Split spine section `dark-holes` appears in 4 separate clusters: [1, 2, 3, 11]
- Split spine section `first-atom` appears in 8 separate clusters: [1, 3, 4, 17, 19, 24, 25, 31]
- Split spine section `frames-on-the-links` appears in 7 separate clusters: [1, 2, 13, 14, 15, 16, 28]
- Split spine section `frames-stack` appears in 2 separate clusters: [1, 2]
- Split spine section `higgs-and-neutrinos` appears in 3 separate clusters: [1, 10, 22]
- Split spine section `hypercharge` appears in 2 separate clusters: [1, 33]
- Split spine section `interactions` appears in 8 separate clusters: [1, 2, 7, 12, 15, 16, 28, 33]
- Split spine section `lepton-masses` appears in 2 separate clusters: [1, 5]
- Split spine section `lorentz` appears in 3 separate clusters: [1, 10, 22]
- Split spine section `negative-results` appears in 2 separate clusters: [1, 23]

## 4. Hidden Couplings (Response Outside `used_by`)

- `mass_angle` (put in): 1 modules outside `used_by`: test_cache
- `a_B` (numerics): 1 modules outside `used_by`: test_cache
- `reflection_order` (put in): 1 modules outside `used_by`: test_config
- `alpha_one_loop_budget` (numerics): 2 modules outside `used_by`: modem.projection.test_reading_point, observer.atoms.test_alpha_from_the_hinge
- `boltzmann_day_period` (numerics): 1 modules outside `used_by`: test_cache
- `boltzmann_measure` (interpretation): 1 modules outside `used_by`: test_cache
- `jaynes_1s_target` (numerics): 1 modules outside `used_by`: test_cache
- `jaynes_2p_constraint` (interpretation): 1 modules outside `used_by`: test_cache
- `chart_pair` (put in): 2 modules outside `used_by`: observer.test_labels, observer.test_scoreboard
- `chart_count` (put in): 2 modules outside `used_by`: observer.test_labels, observer.test_scoreboard
- `chart_push` (put in): 1 modules outside `used_by`: observer.test_labels
- `strong_per_day` (put in): 3 modules outside `used_by`: observer.particles.test_angle_guesses, observer.particles.test_hand_pairing, observer.particles.test_quark_angle
- `universe_combinations` (ansatz): 2 modules outside `used_by`: machine.test_series_overview_machine, test_ansatze

## 5. Slack (Static Reach Without Any Dynamic Response)

- `chronons_meeting` (put in): 33 statically reachable modules, 0 mark/assertion shifts
- `meeting_by_demodulation` (put in): 14 statically reachable modules, 0 mark/assertion shifts
- `meeting_weights` (put in): 14 statically reachable modules, 0 mark/assertion shifts
- `link_order` (put in): 38 statically reachable modules, 0 mark/assertion shifts
- `modem_placement` (put in): 18 statically reachable modules, 0 mark/assertion shifts
- `lens_plane` (put in): 212 statically reachable modules, 0 mark/assertion shifts
- `electron_screen` (interpretation): 56 statically reachable modules, 0 mark/assertion shifts
- `neutrino_screen` (interpretation): 56 statically reachable modules, 0 mark/assertion shifts
- `photon_screen` (interpretation): 60 statically reachable modules, 0 mark/assertion shifts
- `ecg_basis` (numerics): 0 statically reachable modules, 0 mark/assertion shifts
- `fk_box_L` (numerics): 11 statically reachable modules, 0 mark/assertion shifts
- `fk_sign_source` (interpretation): 11 statically reachable modules, 0 mark/assertion shifts
- `echo_surface_links` (put in): 4 statically reachable modules, 0 mark/assertion shifts
- `echo_reflectivity` (interpretation): 3 statically reachable modules, 0 mark/assertion shifts

## 6. Rank and Singular Values of Delta (asinh-scaled settings x assertions)

- Active settings with numeric Delta: 54
- Moved assertion sites: 777
- Numerical rank: 54 (99% energy rank: 29, 95% energy rank: 17)
- Top singular values: [278.0269, 195.275, 133.3948, 113.503, 96.6052, 96.0041, 95.8205, 90.2085, 85.498, 80.2555, 66.4653, 62.5491, 58.4911, 56.6052, 54.8888, 52.664, 46.4726, 37.2511, 33.7622, 29.7216, 28.9353, 27.9188, 24.6985, 23.4104, 22.8812, 22.6967, 20.0344, 19.8996, 19.1881, 16.0945]

## 7. Epistatic Pairs eps(s, s') = Delta(s, s') - Delta(s) - Delta(s')

- Noise filter: `|Delta| >= 0.01`, `|eps| >= 0.01` (raw sub-threshold pairs `<= 0.003` are `eigsh` ULP noise)
- Pairs tested: 0 (0 epistatic, 0 additive)
