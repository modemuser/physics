# Ledger Relations (`sims/run2785/relations.md`)

## 1. Overlaps J(s, s') > 0.5 and Shared Structure

| Setting 1 | Setting 2 | J(s, s') | |F1 ∩ F2| / |F1 ∪ F2| | Shared functions / modules |
|---|---|---:|---:|---|
| `body_co_moving` | `body_one_sign` | 1.000 | 8/8 | modem.body |
| `boltzmann_measure` | `jaynes_2p_constraint` | 1.000 | 2/2 | observer.matter.thermo.boltzmann |
| `observer_price_side` | `stream_temperature_side` | 1.000 | 1/1 | observer.matter.thermo.information.base_layer_statistics, observer.matter.thermo.information.consistency_table |
| `body_reads_own_field` | `moving_source_reading` | 0.857 | 6/7 | observer.spacetime.two_bodies.acceleration |
| `chart_count` | `chart_push` | 0.826 | 71/86 | observer.nuclei.chart |
| `chart_count` | `chart_pair` | 0.809 | 72/89 | observer.nuclei.chart |
| `least_moved` | `nothing_told_apart` | 0.800 | 4/5 | observer.particles.one_formula |
| `chart_bit_positions` | `chart_push` | 0.755 | 71/94 | observer.nuclei.chart |
| `chart_pair` | `chart_push` | 0.747 | 65/87 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_count` | 0.723 | 73/101 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_pair` | 0.673 | 68/101 | observer.nuclei.chart |
| `least_moved` | `stay_and_step_alike` | 0.667 | 4/6 | observer.particles.one_formula |
| `chart_inner_range` | `chart_layer` | 0.644 | 47/73 | observer.nuclei.chart |
| `chart_bit_positions` | `chart_layer` | 0.639 | 62/97 | observer.nuclei.chart |
| `entropic_constraint` | `proton_screen` | 0.636 | 7/11 | observer.matter.thermo.information.joint_phase_entropy |
| `chart_count` | `chart_layer` | 0.590 | 56/95 | observer.nuclei.chart |
| `chart_layer` | `chart_pair` | 0.587 | 54/92 | observer.nuclei.chart |
| `three_steps_plus` | `ticks_gathered` | 0.587 | 44/75 | observer.particles.one_formula, observer.particles.shift_order |
| `chart_layer` | `chart_push` | 0.578 | 52/90 | observer.nuclei.chart.cost |
| `chart_closures` | `chart_layer` | 0.571 | 60/105 | observer.nuclei.chart |
| `chart_inner` | `chart_inner_range` | 0.571 | 32/56 | observer.nuclei.chart |
| `nothing_told_apart` | `stay_and_step_alike` | 0.571 | 4/7 | observer.particles.one_formula |
| `chart_inner_range` | `chart_odd` | 0.540 | 34/63 | observer.nuclei.chart |
| `chart_inner` | `chart_left_out` | 0.532 | 25/47 | observer.nuclei.chart |
| `chart_inner` | `chart_odd` | 0.528 | 28/53 | observer.nuclei.chart.cost |
| `chart_layer` | `chart_left_out` | 0.507 | 35/69 | observer.nuclei.chart |
| `chart_odd` | `chart_push` | 0.506 | 40/79 | observer.nuclei.chart.cost |

## 2. Setting Clusters (connected components at J > 0.5, plus J >= 0.25)

Clusters at J > 0.5 (62 components, 8 multi-setting):
- Cluster 1 (10): `chart_bit_positions`, `chart_closures`, `chart_count`, `chart_inner`, `chart_inner_range`, `chart_layer`, `chart_left_out`, `chart_odd`, `chart_pair`, `chart_push`
- Cluster 2 (3): `least_moved`, `nothing_told_apart`, `stay_and_step_alike`
- Cluster 3 (2): `body_co_moving`, `body_one_sign`
- Cluster 4 (2): `body_reads_own_field`, `moving_source_reading`
- Cluster 5 (2): `boltzmann_measure`, `jaynes_2p_constraint`
- Cluster 6 (2): `entropic_constraint`, `proton_screen`
- Cluster 7 (2): `observer_price_side`, `stream_temperature_side`
- Cluster 8 (2): `three_steps_plus`, `ticks_gathered`

Coarser clusters at J >= 0.25 (47 components):
- Broad cluster 1 (10): `chart_bit_positions`, `chart_closures`, `chart_count`, `chart_inner`, `chart_inner_range`, `chart_layer`, `chart_left_out`, `chart_odd`, `chart_pair`, `chart_push`
- Broad cluster 2 (4): `boltzmann_day_period`, `boltzmann_measure`, `jaynes_1s_target`, `jaynes_2p_constraint`
- Broad cluster 3 (4): `gravity_full_turn`, `gravity_halvings`, `reading_share`, `weak_per_day`
- Broad cluster 4 (4): `least_moved`, `nothing_told_apart`, `quark_stretch_by_charge`, `stay_and_step_alike`
- Broad cluster 5 (3): `a_B`, `g`, `mass_angle`
- Broad cluster 6 (3): `down_quark_in_its_proton`, `three_steps_plus`, `ticks_gathered`
- Broad cluster 7 (3): `entropic_constraint`, `net_box_L`, `proton_screen`
- Broad cluster 8 (2): `alpha_one_loop_budget`, `alpha_reading`
- Broad cluster 9 (2): `body_co_moving`, `body_one_sign`
- Broad cluster 10 (2): `body_reads_own_field`, `moving_source_reading`
- Broad cluster 11 (2): `cut_and_project_radius`, `cut_and_project_window`
- Broad cluster 12 (2): `family_phase_unit`, `family_root_table`
- Broad cluster 13 (2): `observer_price_side`, `stream_temperature_side`
- Broad cluster 14 (2): `reflection_order`, `tick_element`
- Broad cluster 15 (2): `turn_inside_each_possibility`, `walk_turn_in_clock`

## 3. Transposed Test Clusters vs Spine Sections

Moved test modules (199 modules; 35 clusters at J > 0.5):
- Test cluster 1 (115): collision.test_raster_guards, laws.test_edge_cases, laws.test_laws, laws.test_views_of_the_basics, machine.test_arrow, machine.test_bracket, machine.test_chronon, machine.test_conservation (+107 more) [sections: bell, billiard-and-the-beginning, body-and-light, bridges-to-gravity, census-of-e8...]
- Test cluster 2 (17): observer.particles.test_by_the_clocks, observer.particles.test_day_and_height, observer.particles.test_fewest_turns, observer.particles.test_flipping_step, observer.particles.test_half_loop, observer.particles.test_keeps_hand, observer.particles.test_mass_in_ticks, observer.particles.test_mirror_both_ways (+9 more) [sections: constants, cosmology-targets, higgs-and-neutrinos, nucleus-in-units-of-e8, other-link-sets...]
- Test cluster 3 (14): math.e8.test_honeycomb_in_e10, modem.demodulation.test_meeting_by_demodulation, modem.modulation.test_loop, modem.screen.test_screen_algebra, modem.test_momentum_lens, modem.test_views, modem.translation.test_walk_spin, observer.matter.thermo.test_entropy (+6 more) [sections: body-and-light, coxeter-above-e8, crowd-temperature, e10-billiard, frames-stack...]
- Test cluster 4 (8): observer.matter.test_crust, observer.matter.test_star, observer.nuclei.test_chart, observer.nuclei.test_chart_shake, observer.nuclei.test_end_of_table, observer.nuclei.test_established_nuclei, observer.nuclei.test_nucleus_views, test_site_status [sections: cosmology-targets, dark-holes, einstein-beyond-rest, first-atom, nucleus-in-units-of-e8...]
- Test cluster 5 (6): machine.test_two_coxeter_elements, modem.modulation.test_two_ticks, modem.test_light, modem.translation.test_action, modem.translation.test_trinification, observer.light.test_views [sections: charged-body, generations-on-a-ring, interactions, light, lorentz...]
- Test cluster 6 (4): observer.particles.test_colour_table, observer.particles.test_koide_table, observer.particles.test_neutrino_table, observer.particles.test_phase_pairs [sections: day-end-counts, generations-on-a-ring, higgs-and-neutrinos, interactions, lepton-masses...]
- Test cluster 7 (2): math.kind.test_goldstones, observer.atoms.test_alpha_from_the_hinge [sections: constants, lepton-masses, nucleus-in-units-of-e8, the-hinge, what-a-mass-keeps]
- Test cluster 8 (2): modem.screen.test_meeting_fluid, modem.screen.test_screen [sections: crowd-temperature, frames-on-the-links, no-return, nucleus-in-units-of-e8, one-e8-at-every-place...]
- Test cluster 9 (2): modem.test_cold_start, observer.spacetime.test_reheating [sections: billiard-and-the-beginning, cold-start, constants, cosmology-targets, crowd-temperature...]
- Test cluster 10 (2): observer.nuclei.test_deformation, observer.nuclei.test_rotor [sections: nucleus-in-units-of-e8]
- Test cluster 11 (2): observer.quantum.test_foundation_bounds, observer.quantum.test_real_vs_complex [sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets...]
- Test cluster 12 (2): observer.spacetime.test_echoes, observer.spacetime.test_spinning [sections: dark-holes, einstein-beyond-rest, predictions-conditional]
- Test cluster 13 (1): collision.test_collision_labels [sections: census-of-e8, interactions, kind-of-a-root]
- Test cluster 14 (1): math.e8.test_series_overview [sections: e-series, ticks-and-events]
- Test cluster 15 (1): modem.stack.test_still_five [sections: other-link-sets]
- Test cluster 16 (1): modem.test_body [sections: body-and-light, constants, frames-on-the-links, frames-stack]
- Test cluster 17 (1): modem.test_coincidence [sections: body-and-light, frames-on-the-links, interactions, space-time]
- Test cluster 18 (1): modem.test_interaction [sections: body-and-light, frames-on-the-links, interactions, pauli-and-charge]
- Test cluster 19 (1): observer.atoms.test_atom [sections: first-atom, nucleus-in-units-of-e8, one-e8-at-every-place, put-ins, quantum-equations...]
- Test cluster 20 (1): observer.atoms.test_element_views [sections: nucleus-in-units-of-e8]
- Test cluster 21 (1): observer.light.test_fock [sections: first-atom, quantum-equations]
- Test cluster 22 (1): observer.matter.thermo.test_information [sections: crowd-temperature]
- Test cluster 23 (1): observer.nuclei.test_bbn_targets [sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets...]
- Test cluster 24 (1): observer.nuclei.test_few_body [sections: negative-results, nucleus-in-units-of-e8, what-a-mass-keeps]
- Test cluster 25 (1): observer.particles.test_a_third_of_colour [sections: other-link-sets]

Disagreements between dynamical test clusters and spine chapters:
- Cross-chapter cluster 1 (115 modules) spans 54 spine sections: bell, billiard-and-the-beginning, body-and-light, bridges-to-gravity, census-of-e8, charged-body, charges-as-counts, constants
- Cross-chapter cluster 2 (17 modules) spans 6 spine sections: constants, cosmology-targets, higgs-and-neutrinos, nucleus-in-units-of-e8, other-link-sets, what-the-stretch-is-not
- Cross-chapter cluster 3 (14 modules) spans 11 spine sections: body-and-light, coxeter-above-e8, crowd-temperature, e10-billiard, frames-stack, interactions, nucleus-in-units-of-e8, one-e8-at-every-place
- Cross-chapter cluster 4 (8 modules) spans 8 spine sections: cosmology-targets, dark-holes, einstein-beyond-rest, first-atom, nucleus-in-units-of-e8, pauli-and-charge, ticks-and-events, what-a-mass-keeps
- Cross-chapter cluster 5 (6 modules) spans 10 spine sections: charged-body, generations-on-a-ring, interactions, light, lorentz, nucleus-in-units-of-e8, pauli-and-charge, three-and-a-fourth
- Cross-chapter cluster 6 (4 modules) spans 7 spine sections: day-end-counts, generations-on-a-ring, higgs-and-neutrinos, interactions, lepton-masses, negative-results, nucleus-in-units-of-e8
- Cross-chapter cluster 7 (2 modules) spans 5 spine sections: constants, lepton-masses, nucleus-in-units-of-e8, the-hinge, what-a-mass-keeps
- Cross-chapter cluster 8 (2 modules) spans 6 spine sections: crowd-temperature, frames-on-the-links, no-return, nucleus-in-units-of-e8, one-e8-at-every-place, reversing-the-turn
- Cross-chapter cluster 9 (2 modules) spans 8 spine sections: billiard-and-the-beginning, cold-start, constants, cosmology-targets, crowd-temperature, interactions, space-time, what-the-stretch-is-not
- Cross-chapter cluster 11 (2 modules) spans 8 spine sections: bell, higgs-and-neutrinos, lorentz, nucleus-in-units-of-e8, other-link-sets, predictions-firm, tests-of-gravity, the-hinge
- Cross-chapter cluster 12 (2 modules) spans 3 spine sections: dark-holes, einstein-beyond-rest, predictions-conditional
- Split spine section `bell` appears in 5 separate clusters: [1, 11, 23, 27, 28]
- Split spine section `billiard-and-the-beginning` appears in 2 separate clusters: [1, 9]
- Split spine section `body-and-light` appears in 6 separate clusters: [1, 3, 16, 17, 18, 35]
- Split spine section `bridges-to-gravity` appears in 3 separate clusters: [1, 27, 32]
- Split spine section `census-of-e8` appears in 2 separate clusters: [1, 13]
- Split spine section `charged-body` appears in 2 separate clusters: [1, 5]
- Split spine section `constants` appears in 5 separate clusters: [1, 2, 7, 9, 16]
- Split spine section `cosmology-targets` appears in 5 separate clusters: [1, 2, 4, 9, 31]
- Split spine section `coxeter-above-e8` appears in 2 separate clusters: [1, 3]
- Split spine section `crowd-temperature` appears in 5 separate clusters: [1, 3, 8, 9, 22]
- Split spine section `cube-of-physics` appears in 2 separate clusters: [1, 35]
- Split spine section `dark-holes` appears in 5 separate clusters: [1, 4, 12, 28, 32]
- Split spine section `e-series` appears in 4 separate clusters: [1, 14, 29, 30]
- Split spine section `einstein-beyond-rest` appears in 3 separate clusters: [4, 12, 32]
- Split spine section `first-atom` appears in 6 separate clusters: [1, 4, 19, 21, 26, 33]

## 4. Hidden Couplings (Response Outside `used_by`)

- `mass_angle` (put in): 2 modules outside `used_by`: math.test_turn, test_cache [outside ALL static reach: physics.tests.math.test_turn]
- `a_B` (numerics): 1 modules outside `used_by`: test_cache
- `joins_keep` (put in): 1 modules outside `used_by`: test_config
- `reflection_order` (put in): 10 modules outside `used_by`: math.e8.test_bulk_boundary, math.e8.test_icosian, math.e8.test_orders, math.e8.test_series_overview, math.kind.test_particle_bounds, math.kind.test_particles, math.test_tick_and_bit, math.test_turn (+2 more) [outside ALL static reach: physics.tests.math.e8.test_bulk_boundary, physics.tests.math.e8.test_icosian, physics.tests.math.e8.test_orders, physics.tests.math.e8.test_series_overview, physics.tests.math.kind.test_particle_bounds, physics.tests.math.kind.test_particles, physics.tests.math.test_tick_and_bit, physics.tests.math.test_turn, physics.tests.observer.test_textbook_labels]
- `alpha_one_loop_budget` (numerics): 3 modules outside `used_by`: math.kind.test_goldstones, modem.projection.test_reading_point, observer.atoms.test_alpha_from_the_hinge [outside ALL static reach: physics.tests.math.kind.test_goldstones]
- `boltzmann_day_period` (numerics): 1 modules outside `used_by`: test_cache
- `boltzmann_measure` (interpretation): 1 modules outside `used_by`: test_cache
- `jaynes_1s_target` (numerics): 1 modules outside `used_by`: test_cache
- `jaynes_2p_constraint` (interpretation): 1 modules outside `used_by`: test_cache
- `chart_pair` (put in): 1 modules outside `used_by`: observer.test_scoreboard
- `chart_count` (put in): 1 modules outside `used_by`: observer.test_scoreboard
- `weak_per_day` (ansatz): 5 modules outside `used_by`: math.kind.test_goldstones, math.kind.test_particle_bounds, math.kind.test_particles, math.test_tick_and_bit, math.test_turn [outside ALL static reach: physics.tests.math.kind.test_goldstones, physics.tests.math.kind.test_particle_bounds, physics.tests.math.kind.test_particles, physics.tests.math.test_tick_and_bit, physics.tests.math.test_turn]
- `strong_per_day` (put in): 1 modules outside `used_by`: math.kind.test_particle_bounds [outside ALL static reach: physics.tests.math.kind.test_particle_bounds]
- `gravity_halvings` (ansatz): 2 modules outside `used_by`: math.e8.test_series_overview, math.test_tick_and_bit [outside ALL static reach: physics.tests.math.e8.test_series_overview, physics.tests.math.test_tick_and_bit]
- `reading_share` (ansatz): 5 modules outside `used_by`: math.e8.test_series_overview, math.kind.test_goldstones, math.kind.test_particle_bounds, math.kind.test_particles, math.test_tick_and_bit [outside ALL static reach: physics.tests.math.e8.test_series_overview, physics.tests.math.kind.test_goldstones, physics.tests.math.kind.test_particle_bounds, physics.tests.math.kind.test_particles, physics.tests.math.test_tick_and_bit]
- `universe_combinations` (ansatz): 2 modules outside `used_by`: math.e8.test_series_overview, test_ansatze [outside ALL static reach: physics.tests.math.e8.test_series_overview]
- `tick_element` (interpretation): 9 modules outside `used_by`: math.e8.test_bulk_boundary, math.e8.test_honeycomb_in_e10, math.e8.test_icosian, math.e8.test_orders, math.kind.test_particle_bounds, math.kind.test_particles, math.test_tick_and_bit, math.test_turn (+1 more) [outside ALL static reach: physics.tests.math.e8.test_bulk_boundary, physics.tests.math.e8.test_icosian, physics.tests.math.e8.test_orders, physics.tests.math.kind.test_particle_bounds, physics.tests.math.kind.test_particles, physics.tests.math.test_tick_and_bit, physics.tests.math.test_turn, physics.tests.observer.test_textbook_labels]
- `gravity_full_turn` (ansatz): 1 modules outside `used_by`: math.test_tick_and_bit [outside ALL static reach: physics.tests.math.test_tick_and_bit]
- `nothing_told_apart` (ansatz): 1 modules outside `used_by`: observer.sheets.test_layers_sheet
- `least_moved` (ansatz): 1 modules outside `used_by`: observer.sheets.test_layers_sheet
- `stay_and_step_alike` (ansatz): 1 modules outside `used_by`: observer.sheets.test_layers_sheet
- `three_steps_plus` (ansatz): 2 modules outside `used_by`: observer.particles.test_fewest_turns, observer.sheets.test_layers_sheet
- `ticks_gathered` (ansatz): 5 modules outside `used_by`: observer.particles.test_fewest_turns, observer.particles.test_pdg_views, observer.sheets.test_layers_sheet, observer.spacetime.test_freeze_out, test_site_status
- `down_quark_in_its_proton` (ansatz): 4 modules outside `used_by`: observer.particles.test_neutron_proton_step, observer.particles.test_pdg_views, observer.sheets.test_layers_sheet, test_site_status
- `quark_stretch_by_charge` (ansatz): 2 modules outside `used_by`: observer.particles.test_day_and_height, observer.sheets.test_layers_sheet

Dynamic out-of-union probe (`--probe-hidden` on fast <= 1.5s modules for 10 core settings; filtered at |Delta| >= 0.01):

- `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)`: probed 22 out-of-union modules -> 0 hits
- `tick_element=eight reflections`: probed 22 out-of-union modules -> 0 hits
- `bit_reading=cosine`: probed 55 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `meeting_rules=found`: probed 53 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `gravity_halvings=60`: probed 39 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `reading_share=1/3`: probed 48 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `ring_place_set_aside=1`: probed 38 out-of-union modules -> 0 hits
- `weak_per_day=0`: probed 39 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `strong_per_day=1`: probed 38 out-of-union modules -> 0 hits (1 ULP-only < 0.01)
- `mass_angle=OfTurn(1/12)`: probed 53 out-of-union modules -> 0 hits

## 5. Slack (Static Reach Without Any Dynamic Response)

- `chronons_meeting` (put in): 32 statically reachable modules, 0 mark/assertion shifts
- `meeting_by_demodulation` (put in): 16 statically reachable modules, 0 mark/assertion shifts
- `meeting_weights` (put in): 16 statically reachable modules, 0 mark/assertion shifts
- `link_order` (put in): 38 statically reachable modules, 0 mark/assertion shifts
- `modem_placement` (put in): 18 statically reachable modules, 0 mark/assertion shifts
- `lens_plane` (put in): 208 statically reachable modules, 0 mark/assertion shifts
- `electron_screen` (interpretation): 49 statically reachable modules, 0 mark/assertion shifts
- `neutrino_screen` (interpretation): 54 statically reachable modules, 0 mark/assertion shifts
- `photon_screen` (interpretation): 52 statically reachable modules, 0 mark/assertion shifts
- `ecg_basis` (numerics): 1 statically reachable modules, 0 mark/assertion shifts
- `fk_box_L` (numerics): 11 statically reachable modules, 0 mark/assertion shifts
- `fk_sign_source` (interpretation): 11 statically reachable modules, 0 mark/assertion shifts
- `place_order` (numerics): 22 statically reachable modules, 0 mark/assertion shifts
- `observer_directions_continuous` (ansatz): 3 statically reachable modules, 0 mark/assertion shifts
- `echo_surface_links` (put in): 4 statically reachable modules, 0 mark/assertion shifts
- `echo_reflectivity` (interpretation): 3 statically reachable modules, 0 mark/assertion shifts

## 6. Rank and Singular Values of Delta (asinh-scaled settings x assertions)

- Active settings with numeric Delta: 63
- Moved assertion sites: 790
- Numerical rank: 60 (99% energy rank: 34, 95% energy rank: 20)
- Top singular values: [277.96, 195.2579, 144.6557, 133.2702, 113.4691, 101.5811, 96.5909, 95.8205, 93.987, 86.1883, 80.2528, 69.477, 66.4654, 62.6359, 58.4911, 56.6052, 54.8882, 52.6375, 46.6623, 43.0569, 40.4816, 37.2508, 33.7622, 29.7216, 28.9352, 27.9188, 27.3407, 24.6975, 23.2983, 22.861]
- Near-collinear pairs (|cos| > 0.98):
  - `boltzmann_measure` ~ `jaynes_2p_constraint` (cos = 1.0)
  - `least_moved` ~ `nothing_told_apart` (cos = 1.0)
  - `least_moved` ~ `quark_stretch_by_charge` (cos = 1.0)
  - `nothing_told_apart` ~ `quark_stretch_by_charge` (cos = 1.0)

## 7. Epistatic Pairs eps(s, s') = Delta(s, s') - Delta(s) - Delta(s')

- Noise filter: `|Delta| >= 0.01`, `|eps| >= 0.01` (raw sub-threshold pairs `<= 0.003` are `eigsh` ULP noise)
- Pairs tested: 80 (22 epistatic, 58 additive)
- `label_reading=B` x `entropic_constraint=local_fibre`: max|eps|=442395961875453.8, nonzero=3
- `chart_pair=0.0` x `chart_count=0.0`: max|eps|=718261796136.255, nonzero=20; marks: rescued: physics.tests.observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses
- `chart_pair=0.0` x `chart_push=0`: max|eps|=702908903708.2837, nonzero=20; marks: rescued: physics.tests.observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses
- `chart_count=0.0` x `chart_push=0`: max|eps|=341331090240.4986, nonzero=20
- `chart_pair=0.0` x `chart_bit_positions=0`: max|eps|=275698995626.6207, nonzero=20; marks: rescued: physics.tests.observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses, rescued: physics.tests.observer.matter.test_crust::test_the_drip_is_where_the_baryon_potential_is_the_neutrons, rescued: physics.tests.observer.matter.test_star::test_target_the_end_nucleus_holds_at_the_stars_centre, rescued: physics.tests.observer.nuclei.test_end_of_table::test_what_sticks_to_the_last_nucleus
- `chart_push=0` x `chart_bit_positions=0`: max|eps|=13615228382.5099, nonzero=20; marks: rescued: physics.tests.observer.nuclei.test_chart_shake::test_closures_live_in_the_counts, rescued: physics.tests.observer.nuclei.test_end_of_table::test_prediction_q_alpha_jumps_across_184, rescued: physics.tests.observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end, rescued: physics.tests.observer.nuclei.test_established_nuclei::test_H106_the_gaps_sit_at_the_closures
- `chart_layer=0.5` x `chart_bit_positions=0`: max|eps|=13023305313.9972, nonzero=20
- `chart_push=0` x `chart_layer=0.5`: max|eps|=12971509887.1272, nonzero=20
- `chart_count=0.0` x `chart_bit_positions=0`: max|eps|=12405122395.1613, nonzero=20; marks: rescued: physics.tests.observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end
- `chart_layer=0.5` x `chart_closures=(0,)`: max|eps|=5934593897.5701, nonzero=20; marks: rescued: physics.tests.observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands, rescued: physics.tests.observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, rescued: physics.tests.observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose, rescued: physics.tests.observer.nuclei.test_chart_shake::test_closures_live_in_the_counts
- `chart_count=0.0` x `chart_layer=0.5`: max|eps|=5934593897.5701, nonzero=20
- `proton_screen={'kinds': ('ubar(u)', 'ubar(u)', 'dbar'), 'm': (-1, -1, -1, 0), 's_perp_quark': 1.632993161855452, 'colour_singlet': True, 'charge': 1, 'phase_shell': 'all'}` x `entropic_constraint=local_fibre`: max|eps|=3398145464.4836, nonzero=7
- `chart_pair=0.0` x `chart_layer=0.5`: max|eps|=1481433681.1487, nonzero=20; marks: rescued: physics.tests.observer.nuclei.test_established_nuclei::test_H106_the_gaps_sit_at_the_closures
- `chart_layer=0.5` x `chart_inner_range=(8, 50)`: max|eps|=583078272.4435, nonzero=20; marks: synergy_red: physics.tests.observer.nuclei.test_chart::test_direction_of_beta_decay
- `chart_inner=2` x `chart_odd=0`: max|eps|=252507113.8358, nonzero=18; marks: rescued: physics.tests.observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size
- `g=OfTurn(1/6)` x `net_potential=entropic`: max|eps|=766011.2522, nonzero=2
- `cut_and_project_window=2.0` x `cut_and_project_radius=8.0`: max|eps|=2.5806, nonzero=3
- `boltzmann_measure=walk_day_fwd` x `jaynes_2p_constraint=quadrupole`: max|eps|=1.0, nonzero=1
- `net_box_L=32` x `proton_screen={'kinds': ('ubar(u)', 'ubar(u)', 'dbar'), 'm': (-1, -1, -1, 0), 's_perp_quark': 1.632993161855452, 'colour_singlet': True, 'charge': 1, 'phase_shell': 'all'}`: max|eps|=0.3073, nonzero=5
- `phase_window_radius_sq=1` x `cut_and_project_radius=8.0`: max|eps|=0.0892, nonzero=1
- `phase_window_radius_sq=1` x `cut_and_project_window=2.0`: max|eps|=0.0892, nonzero=1
- `ring_place_set_aside=1` x `phase_window_radius_sq=1`: max|eps|=0.0892, nonzero=1
