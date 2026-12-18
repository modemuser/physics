# Pairwise Covering Array (`sims/run2796/covering_array.json`)

## 1. Covering Array Design (Pruned by Read Graph)

- **Load-bearing settings**: 70 (2415 total setting pairs)
- **Connected setting pairs (sharing >=1 physics test module)**: 724 (70.0% pruned as disconnected)
- **Value pairs required**: 4005 (Tier 1 non-hub: 3438, Tier 2 hub: 567)
- **Covering-array rows**: 130 (Tier 1: 92, Tier 2: 38; 100% coverage = 100.0%)
- **Total (row, module) jobs in full design**: 8689

## 2. Execution Within Budget

- **Rows executed**: 130/130 (6979 new row-module jobs this run)
- **Stage 2 exact 2-way localizations run**: 6576 / 17944 queued (6208 new jobs this run)
- **Stage 2 priority breakdown**: queued={'a_rescued': 999, 'b_cross_side': 10640, 'c_rest': 6305}, localized={'a_rescued': 991, 'b_cross_side': 5545, 'c_rest': 40}
- **Wall clock / CPU**: 34200.2s wall / 207068.8s CPU
- **Epistatic pairs confirmed**: 3344 total, **3218 missed by run 2785's top-80 Jaccard budget**
- **Rescues confirmed**: 257 test rescues across 163 (pair, alt, module) cells and 60 distinct setting pairs
- **Rescues by kind (distinct pairs / rescued tests)**: {'across_sides': 29, 'one_family': 45, 'same_side': 31, 'both_numerics': 4} / {'across_sides': 167, 'one_family': 154, 'same_side': 90, 'both_numerics': 12}

## 3. Rescuing Pairs

| Setting 1 | Setting 2 | Module | Kind | max|eps| | Rescued test(s) |
|---|---|---|---|---:|---|
| `entropic_constraint=local_fibre` | `net_box_L=32` | `observer.atoms.test_atom` | across_sides | 2.406e+17 | observer.atoms.test_atom::test_gap_entropic_predictions_measure_lattice_core |
| `entropic_constraint=local_fibre` | `mass_angle=OfTurn(1/12)` | `observer.atoms.test_atom` | across_sides | 1.769e+15 | observer.atoms.test_atom::test_gap_entropic_predictions_measure_lattice_core |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `tick_element=eight reflections` | `observer.test_turn_observer` | one_family, same_side | 7.597e+13 | observer.test_turn_observer::test_the_modems_continuous_power |
| `chart_pair=0.0` | `chart_push=0` | `observer.matter.test_crust` | one_family, same_side | 3.605e+09 | observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses |
| `chart_count=0.0` | `chart_pair=0.0` | `observer.matter.test_crust` | one_family, same_side | 3.597e+09 | observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses |
| `chart_bit_positions=0` | `chart_pair=0.0` | `observer.matter.test_crust` | one_family, same_side | 3.139e+09 | observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses, observer.matter.test_crust::test_the_drip_is_where_the_baryon_potential_is_the_neutrons |
| `chart_bit_positions=10` | `chart_pair=0.0` | `observer.matter.test_crust` | one_family, same_side | 1.177e+09 | observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses |
| `chart_bit_positions=10` | `chart_push=2` | `observer.matter.test_crust` | one_family, same_side | 1.012e+09 | observer.matter.test_crust::test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses |
| `chart_layer=0.5` | `chart_pair=5.5` | `observer.matter.test_crust` | one_family, same_side | 8.38e+08 | observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `chart_closures=(0,)` | `chart_left_out=2` | `observer.matter.test_crust` | one_family, across_sides | 4.335e+08 | observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `chart_layer=0.0` | `chart_left_out=2` | `observer.matter.test_crust` | one_family, same_side | 4.335e+08 | observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `chart_left_out=2` | `chart_pair=5.5` | `observer.matter.test_crust` | one_family, same_side | 3.573e+08 | observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `fk_alpha=0.5` | `fk_dtau=0.125` | `observer.atoms.test_feynman_kac` | both_numerics, one_family, same_side | 2.454e+08 | observer.atoms.test_feynman_kac::test_CRY_NEW_27_signed_2p_and_u2_comparison |
| `chart_closures=(0,)` | `chart_count=1.05` | `observer.matter.test_crust` | one_family, across_sides | 1.73e+08 | observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `tick_element=eight reflections` | `observer.quantum.test_thread` | one_family, same_side | 1.25e+08 | observer.quantum.test_thread::test_the_machines_step_is_read_at_the_quarter_turn |
| `mass_angle=OfTurn(1/6)` | `net_potential=electric` | `observer.atoms.test_atom` | one_family, across_sides | 1.098e+06 | observer.atoms.test_atom::test_net_atom_2p_within_four_percent_of_a_quarter |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `ring_place_set_aside=2` | `modem.translation.test_ring_scale` | across_sides | 1e+06 | modem.translation.test_ring_scale::test_frame_over_day_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_one_doublet_keeps_rho_with_the_ring_gauged_whole, modem.translation.test_ring_scale::test_phi_per_level_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_day_scale_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_frame_as_u_squared_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_frame_scale_keeps_rho_within_the_pdg (+7 more) |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `ring_place_set_aside=2` | `modem.translation.test_ring_scale` | across_sides | 1e+06 | modem.translation.test_ring_scale::test_frame_over_day_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_one_doublet_keeps_rho_with_the_ring_gauged_whole, modem.translation.test_ring_scale::test_phi_per_level_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_day_scale_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_frame_as_u_squared_puts_the_ring_above_the_floor, modem.translation.test_ring_scale::test_the_frame_scale_keeps_rho_within_the_pdg (+7 more) |
| `chart_pair=5.0` | `chart_push=2` | `observer.nuclei.test_chart` | one_family, same_side | 7.277e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `strong_per_day=5` | `weak_per_day=3` | `modem.translation.test_ring_scale` | one_family, same_side | 4.952e+05 | modem.translation.test_ring_scale::test_the_meetings_put_the_ring_above_the_floor_and_keep_rho |
| `chart_closures=(0,)` | `chart_layer=0.5` | `observer.nuclei.test_chart` | one_family, across_sides | 4.918e+05 | observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose |
| `chart_inner=0` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart` | one_family, across_sides | 4.913e+05 | observer.nuclei.test_chart::test_every_way_out_yes_or_no, observer.nuclei.test_chart::test_helium_4_does_not_belong_in_the_binding_rule, observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size, observer.nuclei.test_chart::test_per_nucleon_above_100, observer.nuclei.test_chart::test_the_chart_beside_weizsaecker_on_the_same_nuclides |
| `chart_closures=(0,)` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart` | one_family, same_side | 4.913e+05 | observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose |
| `chart_inner_range=(8, 50)` | `chart_layer=0.0` | `observer.nuclei.test_chart` | one_family, across_sides | 4.913e+05 | observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose |
| `chart_count=1.0` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart` | one_family, across_sides | 4.913e+05 | observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_inner_range=(8, 50)` | `chart_pair=5.5` | `observer.nuclei.test_chart` | one_family, across_sides | 4.913e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_inner_range=(8, 50)` | `chart_push=2` | `observer.nuclei.test_chart` | one_family, across_sides | 4.913e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_inner=2` | `chart_inner_range=(0, 0)` | `observer.nuclei.test_chart` | one_family, across_sides | 4.912e+05 | observer.nuclei.test_chart::test_direction_of_beta_decay, observer.nuclei.test_chart::test_every_way_out_yes_or_no, observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size, observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out, observer.nuclei.test_chart::test_the_measured_way_out_releases_energy |
| `chart_inner=2` | `chart_inner_range=(2, 20)` | `observer.nuclei.test_chart` | one_family, across_sides | 4.912e+05 | observer.nuclei.test_chart::test_direction_of_beta_decay, observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_inner=0` | `chart_layer=0.5` | `observer.nuclei.test_chart` | one_family, same_side | 4.912e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_inner_range=(0, 0)` | `chart_layer=0.5` | `observer.nuclei.test_chart` | one_family, across_sides | 4.912e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_inner_range=(8, 50)` | `chart_layer=0.125` | `observer.nuclei.test_chart` | one_family, across_sides | 4.911e+05 | observer.nuclei.test_chart::test_direction_of_beta_decay, observer.nuclei.test_chart::test_every_way_out_yes_or_no, observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size, observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose (+1 more) |
| `chart_inner_range=(0, 0)` | `chart_layer=0.125` | `observer.nuclei.test_chart` | one_family, across_sides | 4.906e+05 | observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_inner_range=(2, 20)` | `chart_pair=5.0` | `observer.nuclei.test_chart` | one_family, across_sides | 4.904e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_closures=(0,)` | `chart_pair=5.5` | `observer.nuclei.test_chart` | one_family, across_sides | 4.898e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_closures=(0,)` | `chart_push=2` | `observer.nuclei.test_chart` | one_family, across_sides | 4.898e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_layer=0.0` | `chart_push=2` | `observer.nuclei.test_chart` | one_family, same_side | 4.898e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_layer=0.0` | `observer.nuclei.test_chart` | one_family, across_sides | 1.936e+05 | observer.nuclei.test_chart::test_leaving_one_pair_out_beats_counting_all, observer.nuclei.test_chart::test_push_against_layers_and_odd_is_loose |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_count=1.05` | `observer.nuclei.test_chart` | one_family, across_sides | 1.936e+05 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_pair=5.0` | `observer.nuclei.test_chart` | one_family, across_sides | 1.936e+05 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_bit_positions=10` | `chart_pair=5.0` | `observer.nuclei.test_chart_shake` | one_family, same_side | 1.147e+05 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_bit_positions=24` | `chart_pair=5.5` | `observer.nuclei.test_chart_shake` | one_family, same_side | 6.559e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `mass_angle=OfTurn(1/4)` | `thread_krylov=15` | `observer.quantum.test_thread` | same_side | 5.22e+04 | observer.quantum.test_thread::test_the_observer_hears_the_window_from_its_second_half |
| `mass_angle=OfTurn(1/6)` | `thread_krylov=15` | `observer.quantum.test_thread` | same_side | 5.216e+04 | observer.quantum.test_thread::test_the_observer_hears_the_window_from_its_second_half |
| `chart_bit_positions=0` | `chart_push=0` | `observer.nuclei.test_chart_shake` | one_family, same_side | 4.565e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_bit_positions=10` | `chart_count=1.05` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.716e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_pair=5.5` | `chart_push=0` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.388e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_count=1.05` | `chart_layer=0.5` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.385e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_closures=(0,)` | `chart_count=1.0` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.382e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_bit_positions=30` | `chart_layer=0.5` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.376e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_count=1.05` | `chart_inner=2` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.368e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner=2` | `chart_inner_range=(2, 20)` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.368e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_closures=(0,)` | `chart_inner=2` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.368e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner=2` | `chart_inner_range=(0, 0)` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.368e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner=2` | `chart_layer=0.0` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.368e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner=2` | `chart_layer=0.125` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.367e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_count=1.05` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.366e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_bit_positions=30` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.364e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_closures=(0,)` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart_shake` | one_family, same_side | 2.359e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner=0` | `chart_inner_range=(8, 50)` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.359e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_inner_range=(8, 50)` | `chart_layer=0.0` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.359e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `chart_closures=(0,)` | `chart_layer=0.5` | `observer.nuclei.test_chart_shake` | one_family, across_sides | 2.311e+04 | observer.nuclei.test_chart_shake::test_closures_live_in_the_counts |
| `gravity_halvings=121` | `weak_per_day=2` | `laws.test_views_of_the_basics` | one_family, same_side | 2.292e+04 | laws.test_views_of_the_basics::test_alpha_G_in_einstein_is_half_the_schwarzschild_radius_over_the_compton_wavelength, laws.test_views_of_the_basics::test_alpha_G_in_newton_is_the_gravitational_force_in_units_of_hbar_c_over_r_squared, laws.test_views_of_the_basics::test_alpha_G_in_statistical_is_the_entropy_per_squared_proton_count, laws.test_views_of_the_basics::test_information_in_einstein_is_the_bekenstein_bound |
| `entropic_constraint=phase_only_K` | `mass_angle=OfTurn(1/4)` | `observer.atoms.test_atom` | across_sides | 2.184e+04 | observer.atoms.test_atom::test_gap_entropic_predictions_measure_lattice_core |
| `gravity_halvings=121` | `weak_per_day=2` | `observer.test_cosmos` | one_family, same_side | 1.507e+04 | observer.test_cosmos::test_the_hubble_constant_from_1920 |
| `entropic_constraint=phase_only_K` | `mass_angle=OfTurn(1/6)` | `observer.atoms.test_atom` | across_sides | 9284 | observer.atoms.test_atom::test_config_cascade_moves_net_atom_and_score |
| `chart_closures=(0,)` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, across_sides | 8367 | observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_closures=(0,)` | `chart_odd=2` | `observer.nuclei.test_chart` | one_family, across_sides | 7768 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_layer=0.0` | `chart_odd=2` | `observer.nuclei.test_chart` | one_family, same_side | 7768 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_inner=2` | `chart_odd=2` | `observer.nuclei.test_chart` | one_family, same_side | 7404 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_odd=2` | `observer.nuclei.test_chart` | one_family, across_sides | 7301 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_count=1.05` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, same_side | 7268 | observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, across_sides | 7043 | observer.nuclei.test_chart::test_last_neutron_pays_or_not, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_inner_range=(2, 20)` | `observer.nuclei.test_chart` | one_family, same_side | 6737 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_inner_range=(2, 20)` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, across_sides | 6737 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_inner=2` | `observer.nuclei.test_chart` | one_family, across_sides | 5669 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_inner=0` | `observer.nuclei.test_chart` | one_family, across_sides | 4172 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `chart_inner_range=(0, 0)` | `observer.nuclei.test_chart` | one_family, same_side | 4172 | observer.nuclei.test_chart::test_stable_nuclides_have_no_beta_way_out |
| `chart_inner=0` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, same_side | 3632 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `chart_inner_range=(0, 0)` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, across_sides | 3632 | observer.nuclei.test_chart::test_last_neutron_pays_or_not |
| `strong_per_day=4` | `weak_per_day=3` | `modem.translation.test_ring_scale` | one_family, same_side | 3623 | modem.translation.test_ring_scale::test_the_meetings_put_the_ring_above_the_floor_and_keep_rho |
| `entropic_constraint=phase_only_K` | `net_box_L=48` | `observer.atoms.test_atom` | across_sides | 276.1 | observer.atoms.test_atom::test_config_cascade_moves_net_atom_and_score |
| `chart_count=0.0` | `chart_push=2` | `observer.nuclei.test_end_of_table` | one_family, same_side | 101.7 | observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end |
| `a_B=6.0` | `mass_angle=OfTurn(1/12)` | `observer.atoms.test_hydrogen` | one_family, same_side | 74.43 | observer.atoms.test_hydrogen::test_CRY_NEW_22_top_down_carry_down_breaks_and_roundtrip |
| `a_B=8.0` | `mass_angle=OfTurn(1/12)` | `observer.atoms.test_hydrogen` | one_family, same_side | 74.43 | observer.atoms.test_hydrogen::test_CRY_NEW_22_top_down_carry_down_breaks_and_roundtrip |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `tick_element=eight reflections` | `modem.screen.test_reflect` | one_family, same_side | 64 | modem.screen.test_reflect::test_an_elastic_reflection_keeps_both_day_sums_and_turns_the_light |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `tick_element=eight reflections` | `modem.screen.test_reflect` | one_family, same_side | 64 | modem.screen.test_reflect::test_an_elastic_reflection_keeps_both_day_sums_and_turns_the_light |
| `a_B=2.0` | `g=OfTurn(1/12)` | `observer.molecules.test_water_views` | both_numerics, one_family, same_side | 34 | observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, observer.molecules.test_water_views::test_owed_water_at_the_lens, observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond, observer.molecules.test_water_views::test_owed_water_statistical_and_newtonian |
| `a_B=2.0` | `g=OfTurn(1/6)` | `observer.molecules.test_water_views` | both_numerics, one_family, same_side | 34 | observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, observer.molecules.test_water_views::test_owed_water_at_the_lens, observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond |
| `chart_bit_positions=0` | `chart_push=0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 22.24 | observer.nuclei.test_end_of_table::test_prediction_q_alpha_jumps_across_184, observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end |
| `chart_bit_positions=0` | `chart_count=0.0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 22.24 | observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end |
| `net_box_L=32` | `net_potential=entropic` | `observer.atoms.test_atom` | one_family, across_sides | 14.88 | observer.atoms.test_atom::test_net_atom_shells_one_then_one_plus_three |
| `net_box_L=48` | `net_potential=entropic` | `observer.atoms.test_atom` | one_family, across_sides | 11.1 | observer.atoms.test_atom::test_net_atom_2p_within_four_percent_of_a_quarter |
| `chart_bit_positions=0` | `chart_pair=0.0` | `observer.matter.test_star` | one_family, same_side | 9.219 | observer.matter.test_star::test_target_the_end_nucleus_holds_at_the_stars_centre |
| `g=OfTurn(1/12)` | `mass_angle=OfTurn(1/12)` | `observer.molecules.test_water_views` | one_family, same_side | 8.911 | observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, observer.molecules.test_water_views::test_owed_water_at_the_lens, observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond |
| `net_box_L=32` | `net_potential=gravity` | `observer.atoms.test_atom` | one_family, across_sides | 8.274 | observer.atoms.test_atom::test_net_atom_shells_one_then_one_plus_three |
| `gravity_halvings=121` | `weak_per_day=2` | `observer.spacetime.test_freeze_out` | one_family, same_side | 7.588 | observer.spacetime.test_freeze_out::test_textbook_weak_freeze_out_guard_with_codata_step_and_lifetime |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `tick_element=eight reflections` | `observer.test_dictionary` | one_family, same_side | 4.75 | observer.test_dictionary::test_every_atom_is_a_nucleus_and_electrons |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `tick_element=eight reflections` | `observer.test_dictionary` | one_family, same_side | 4.75 | observer.test_dictionary::test_every_atom_is_a_nucleus_and_electrons |
| `mass_angle=OfTurn(1/12)` | `net_box_L=48` | `observer.atoms.test_atom` | one_family, same_side | 3.453 | observer.atoms.test_atom::test_config_cascade_moves_net_atom_and_score |
| `g=OfTurn(1/6)` | `mass_angle=OfTurn(1/12)` | `observer.molecules.test_water_views` | one_family, same_side | 3.064 | observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, observer.molecules.test_water_views::test_owed_water_at_the_lens, observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond, observer.molecules.test_water_views::test_owed_water_statistical_and_newtonian |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `ring_place_set_aside=2` | `modem.screen.test_meeting` | across_sides | 2.618 | modem.screen.test_meeting::test_the_massive_part_of_the_plane_is_the_z_by_the_neutral_current |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `ring_place_set_aside=2` | `modem.screen.test_meeting` | across_sides | 2.618 | modem.screen.test_meeting::test_the_massive_part_of_the_plane_is_the_z_by_the_neutral_current |
| `a_B=8.0` | `mass_angle=OfTurn(1/12)` | `observer.molecules.test_water_views` | one_family, same_side | 2.283 | observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, observer.molecules.test_water_views::test_owed_water_at_the_lens, observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond |
| `chart_bit_positions=0` | `chart_pair=5.0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 1.384 | observer.nuclei.test_end_of_table::test_what_sticks_to_the_last_nucleus |
| `chart_bit_positions=0` | `chart_pair=0.0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 1.303 | observer.nuclei.test_end_of_table::test_what_sticks_to_the_last_nucleus |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `ring_place_set_aside=2` | `modem.translation.test_ring_heavy` | across_sides | 1 | modem.translation.test_ring_heavy::test_a_heavy_ring_raises_rho_above_one_through_mixing, modem.translation.test_ring_heavy::test_rho_is_one_with_the_whole_cartan, modem.translation.test_ring_heavy::test_the_photon_stays_massless_and_couples_as_q_with_the_whole_cartan, modem.translation.test_ring_heavy::test_the_tick_vacuum_puts_the_ring_above_the_z_prime_limits |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `ring_place_set_aside=2` | `modem.translation.test_ring_heavy` | across_sides | 1 | modem.translation.test_ring_heavy::test_a_heavy_ring_raises_rho_above_one_through_mixing, modem.translation.test_ring_heavy::test_rho_is_one_with_the_whole_cartan, modem.translation.test_ring_heavy::test_the_photon_stays_massless_and_couples_as_q_with_the_whole_cartan, modem.translation.test_ring_heavy::test_the_tick_vacuum_puts_the_ring_above_the_z_prime_limits |
| `a_B=8.0` | `cut_and_project_window=2.0` | `observer.atoms.test_hydrogen` | both_numerics, across_sides | 0.9058 | observer.atoms.test_hydrogen::test_CRY_NEW_22_top_down_carry_down_breaks_and_roundtrip |
| `chart_bit_positions=10` | `chart_push=0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 0.8583 | observer.nuclei.test_end_of_table::test_prediction_q_alpha_jumps_across_184, observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end |
| `chart_bit_positions=10` | `chart_count=0.0` | `observer.nuclei.test_end_of_table` | one_family, same_side | 0.825 | observer.nuclei.test_end_of_table::test_target_oganesson_294_is_inside_the_end |
| `chart_closures=(0,)` | `chart_left_out=2` | `observer.matter.test_star` | one_family, across_sides | 0.5764 | observer.matter.test_star::test_the_chart_never_chooses_the_end_nucleus_and_drips_at_tens_of_mev |
| `chart_layer=0.0` | `chart_left_out=2` | `observer.matter.test_star` | one_family, same_side | 0.5764 | observer.matter.test_star::test_the_chart_never_chooses_the_end_nucleus_and_drips_at_tens_of_mev |
| `a_B=6.0` | `cut_and_project_window=2.0` | `observer.atoms.test_hydrogen` | both_numerics, across_sides | 0.5693 | observer.atoms.test_hydrogen::test_CRY_NEW_22_top_down_carry_down_breaks_and_roundtrip |
| `bit_reading=sign` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `machine.test_cpt_findings` | across_sides | 0.5 | machine.test_cpt_findings::test_cp_of_radiation_is_broken_by_the_roots, machine.test_cpt_findings::test_the_cp_image_of_a_radiating_pair_is_the_pair_with_roles_swapped |
| `gravity_halvings=121` | `weak_per_day=2` | `observer.matter.thermo.test_modem_information` | one_family, same_side | 0.5 | observer.matter.thermo.test_modem_information::test_information_of_holons_adds_and_a_hole_of_their_mass_overtakes_past_n_star |
| `gravity_halvings=121` | `weak_per_day=2` | `observer.spacetime.test_horizons` | one_family, same_side | 0.5 | observer.spacetime.test_horizons::test_gibbons_hawking_de_sitter_against_the_count |
| `meeting_rules=found` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `modem.modulation.test_one_arrow` | across_sides | 0.5 | modem.modulation.test_one_arrow::test_target_the_wall_only_adds |
| `chart_bit_positions=10` | `chart_layer=0.5` | `observer.nuclei.test_end_of_table` | one_family, same_side | 0.4252 | observer.nuclei.test_end_of_table::test_prediction_q_alpha_jumps_across_184 |
| `chart_inner_range=(8, 50)` | `chart_odd=0` | `observer.nuclei.test_chart` | one_family, across_sides | 0.3465 | observer.nuclei.test_chart::test_helium_4_does_not_belong_in_the_binding_rule, observer.nuclei.test_chart::test_most_stable_nuclide_of_each_size |
| `meeting_rules=found` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `collision.test_raster_guards` | across_sides | 0.3462 | collision.test_raster_guards::test_a_hidden_chronon_does_not_move_and_a_single_fusion_wakes_whole_at_any_tick |
| `bit_reading=sign` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `machine.test_cpt_findings` | across_sides | 0.3333 | machine.test_cpt_findings::test_cp_of_radiation_is_broken_by_the_roots, machine.test_cpt_findings::test_the_cp_image_of_a_radiating_pair_is_the_pair_with_roles_swapped |
| `meeting_rules=found` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `machine.test_hidden_choices` | across_sides | 0.2778 | machine.test_hidden_choices::test_the_choice_is_seen_only_in_the_link_places_of_the_two_that_meet |
| `fk_alpha=0.125` | `mass_angle=OfTurn(1/12)` | `observer.atoms.test_feynman_kac` | same_side | 0.2261 | observer.atoms.test_feynman_kac::test_CRY_NEW_26_feynman_kac_1s_and_dmc |
| `family_root_table=gram` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.particles.test_koide_table` | across_sides | 0.07317 | observer.particles.test_koide_table::test_T4_the_order_with_the_states_on_the_families, observer.particles.test_koide_table::test_T5_the_down_quarks, observer.particles.test_koide_table::test_T6_the_up_quarks |
| `family_root_table=gram` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `observer.particles.test_koide_table` | across_sides | 0.07317 | observer.particles.test_koide_table::test_T4_the_order_with_the_states_on_the_families, observer.particles.test_koide_table::test_T5_the_down_quarks, observer.particles.test_koide_table::test_T6_the_up_quarks |
| `family_root_table=gram` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.particles.test_koide_table` | across_sides | 0.07317 | observer.particles.test_koide_table::test_T4_the_order_with_the_states_on_the_families, observer.particles.test_koide_table::test_T5_the_down_quarks, observer.particles.test_koide_table::test_T6_the_up_quarks |
| `family_root_table=gram` | `tick_element=eight reflections` | `observer.particles.test_koide_table` | across_sides | 0.07317 | observer.particles.test_koide_table::test_T4_the_order_with_the_states_on_the_families, observer.particles.test_koide_table::test_T5_the_down_quarks, observer.particles.test_koide_table::test_T6_the_up_quarks |
| `net_box_L=48` | `proton_screen={'kinds': ('ubar(u)', 'ubar(u)', 'dbar'), 'm': (-1, -1, -1, 0), 's_perp_quark': 1.632993161855452, 'colour_singlet': True, 'charge': 1, 'phase_shell': 'all'}` | `observer.atoms.test_atom` | across_sides | 0.04754 | observer.atoms.test_atom::test_config_cascade_moves_net_atom_and_score |
| `net_box_L=32` | `net_potential=coulomb` | `observer.atoms.test_atom` | one_family, across_sides | 0.03639 | observer.atoms.test_atom::test_net_atom_core_deepens_the_ground_by_half |
| `family_root_table=gram` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T1_the_splitting_ratio_for_normal_ordering, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `family_root_table=gram` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T1_the_splitting_ratio_for_normal_ordering, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `family_root_table=gram` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T1_the_splitting_ratio_for_normal_ordering, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `family_root_table=gram` | `tick_element=eight reflections` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T1_the_splitting_ratio_for_normal_ordering, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=0` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T3_route_a_ring_scale_seesaw_mass_bound, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=0` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T3_route_a_ring_scale_seesaw_mass_bound, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=0` | `observer.spacetime.test_freeze_out` | across_sides | 0 | observer.spacetime.test_freeze_out::test_nucleosynthesis_gives_the_light_elements, observer.spacetime.test_freeze_out::test_the_weak_meetings_freeze_at_about_a_second |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `weak_per_day=0` | `observer.spacetime.test_freeze_out` | across_sides | 0 | observer.spacetime.test_freeze_out::test_nucleosynthesis_gives_the_light_elements, observer.spacetime.test_freeze_out::test_the_weak_meetings_freeze_at_about_a_second |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=0` | `observer.spacetime.test_freeze_out` | across_sides | 0 | observer.spacetime.test_freeze_out::test_nucleosynthesis_gives_the_light_elements, observer.spacetime.test_freeze_out::test_the_weak_meetings_freeze_at_about_a_second |
| `tick_element=eight reflections` | `weak_per_day=0` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T3_route_a_ring_scale_seesaw_mass_bound, observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `tick_element=eight reflections` | `weak_per_day=0` | `observer.spacetime.test_freeze_out` | across_sides | 0 | observer.spacetime.test_freeze_out::test_nucleosynthesis_gives_the_light_elements, observer.spacetime.test_freeze_out::test_the_weak_meetings_freeze_at_about_a_second |
| `chart_bit_positions=24` | `chart_left_out=0` | `observer.nuclei.test_established_nuclei` | one_family, same_side | 0 | observer.nuclei.test_established_nuclei::test_H106_the_gaps_sit_at_the_closures |
| `chart_layer=0.5` | `chart_left_out=0` | `observer.nuclei.test_established_nuclei` | one_family, same_side | 0 | observer.nuclei.test_established_nuclei::test_H106_the_gaps_sit_at_the_closures |
| `gravity_halvings=121` | `weak_per_day=2` | `modem.test_twos` | one_family, same_side | 0 | modem.test_twos::test_the_mass_scales_half_is_the_horizons_dimension |
| `label_reading=B` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T5_route_c_ring_movers_mass_scale_and_splitting |
| `label_reading=B` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T5_route_c_ring_movers_mass_scale_and_splitting |
| `label_reading=B` | `weak_per_day=0` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T5_route_c_ring_movers_mass_scale_and_splitting |
| `mass_angle=OfTurn(1/6)` | `net_levels_k=6` | `observer.atoms.test_atom` | one_family, same_side | 0 | observer.atoms.test_atom::test_net_atom_shells_one_then_one_plus_three |
| `meeting_rules=found` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `modem.modulation.test_one_arrow` | across_sides | 0 | modem.modulation.test_one_arrow::test_a_high_start_has_no_arrow |
| `meeting_rules=found` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `modem.modulation.test_one_arrow` | across_sides | 0 | modem.modulation.test_one_arrow::test_target_the_wall_only_adds |
| `net_box_L=32` | `net_levels_k=12` | `observer.atoms.test_atom` | both_numerics, one_family, same_side | 0 | observer.atoms.test_atom::test_net_atom_shells_one_then_one_plus_three |
| `net_box_L=48` | `net_levels_k=6` | `observer.atoms.test_atom` | both_numerics, one_family, same_side | 0 | observer.atoms.test_atom::test_net_atom_shells_one_then_one_plus_three |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `tick_element=eight reflections` | `modem.test_turn_modem` | one_family, same_side | 0 | modem.test_turn_modem::test_the_counted_day_signs_included |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `weak_per_day=0` | `observer.nuclei.test_bbn_targets` | across_sides | 0 | observer.nuclei.test_bbn_targets::test_the_helium_share_from_the_packages_neutron_step_is_avers |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=0` | `observer.nuclei.test_bbn_targets` | across_sides | 0 | observer.nuclei.test_bbn_targets::test_the_helium_share_from_the_packages_neutron_step_is_avers |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=0` | `observer.nuclei.test_bbn_targets` | across_sides | 0 | observer.nuclei.test_bbn_targets::test_the_helium_share_from_the_packages_neutron_step_is_avers |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `weak_per_day=0` | `observer.particles.test_neutrino_table` | across_sides | 0 | observer.particles.test_neutrino_table::test_T4_route_b_dirac_variants_splitting_and_scale |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=0` | `observer.particles.test_particle_bounds` | across_sides | 0 | observer.particles.test_particle_bounds::test_the_proton_outlives_super_k_at_every_meeting |
| `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `weak_per_day=0` | `observer.particles.test_particle_bounds` | across_sides | 0 | observer.particles.test_particle_bounds::test_the_proton_outlives_super_k_at_every_meeting |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=0` | `observer.particles.test_particle_bounds` | across_sides | 0 | observer.particles.test_particle_bounds::test_the_proton_outlives_super_k_at_every_meeting |
| `tick_element=eight reflections` | `weak_per_day=0` | `modem.test_coincidence` | across_sides | 0 | modem.test_coincidence::test_target_the_creation_window_is_at_the_measured_epochs |
| `tick_element=eight reflections` | `weak_per_day=0` | `observer.nuclei.test_bbn_targets` | across_sides | 0 | observer.nuclei.test_bbn_targets::test_the_helium_share_from_the_packages_neutron_step_is_avers |
| `tick_element=eight reflections` | `weak_per_day=0` | `observer.particles.test_particle_bounds` | across_sides | 0 | observer.particles.test_particle_bounds::test_the_proton_outlives_super_k_at_every_meeting |

## 4. Top Epistatic Pairs (Missed by Run 2785's 80)

| Setting 1 | Setting 2 | Module | Kind | max|eps| | Mark interactions |
|---|---|---|---|---:|---|
| `gravity_halvings=240` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | one_family, same_side | 4.93e+48 | - |
| `tick_element=eight reflections` | `weak_per_day=3` | `modem.test_seesaw` | across_sides | 1.019e+45 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `tick_element=eight reflections` | `weak_per_day=2` | `modem.test_seesaw` | across_sides | 7.639e+44 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/4` | `tick_element=eight reflections` | `modem.test_seesaw` | across_sides | 3.82e+44 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/4` | `weak_per_day=0` | `modem.test_seesaw` | same_side | 3.82e+44 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/4` | `weak_per_day=2` | `modem.test_seesaw` | same_side | 1.91e+44 | - |
| `reading_share=3/10` | `tick_element=eight reflections` | `modem.test_seesaw` | across_sides | 1.773e+44 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=3/10` | `weak_per_day=0` | `modem.test_seesaw` | same_side | 1.773e+44 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/2` | `tick_element=eight reflections` | `modem.test_seesaw` | across_sides | 9.549e+43 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/3` | `tick_element=eight reflections` | `modem.test_seesaw` | across_sides | 8.355e+43 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/3` | `weak_per_day=0` | `modem.test_seesaw` | same_side | 8.355e+43 | masked_by_module_abort: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, masked_by_module_abort: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/3` | `weak_per_day=3` | `modem.test_seesaw` | same_side | 5.57e+43 | - |
| `reading_share=1/3` | `weak_per_day=2` | `modem.test_seesaw` | same_side | 4.178e+43 | - |
| `gravity_halvings=60` | `universe_combinations=240` | `observer.test_cosmos` | one_family, same_side | 8.906e+39 | - |
| `gravity_halvings=60` | `universe_combinations=1440` | `observer.test_cosmos` | one_family, same_side | 8.906e+39 | - |
| `gravity_halvings=60` | `universe_combinations=120` | `observer.test_cosmos` | one_family, same_side | 8.906e+39 | - |
| `mass_angle=OfTurn(1/4)` | `tick_element=eight reflections` | `observer.molecules.test_water_views` | across_sides | 1.225e+32 | masked_by_module_abort: physics.tests.observer.molecules.test_water_views::test_CRY_NEW_318_water_relativistic, masked_by_module_abort: physics.tests.observer.molecules.test_water_views::test_owed_water_at_the_lens, masked_by_module_abort: physics.tests.observer.molecules.test_water_views::test_owed_water_screen_dipole_and_hbond |
| `mass_angle=OfTurn(1/4)` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.molecules.test_water_views` | across_sides | 1.225e+32 | - |
| `mass_angle=OfTurn(1/4)` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.molecules.test_water_views` | across_sides | 1.225e+32 | - |
| `gravity_base_field={'force': 'gravity', 'unsigned': True, 'profile': 'harmonic_continuum', 'alpha': 0.5, 'omega': 0.5, 'source_strength': 0.2, 'window_ticks': 30}` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | across_sides | 1.211e+32 | - |
| `mass_angle=OfTurn(1/4)` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `observer.molecules.test_water_views` | across_sides | 1.188e+32 | - |
| `a_B=8.0` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | one_family, same_side | 1.152e+32 | - |
| `gravity_base_field={'force': 'gravity', 'unsigned': True, 'profile': 'flat', 'alpha': 0.625, 'omega': 0.375, 'source_strength': 0.0, 'window_ticks': 30}` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | across_sides | 1.127e+32 | - |
| `gravity_base_field={'force': 'gravity', 'unsigned': True, 'profile': 'harmonic_bcc', 'alpha': 0.5, 'omega': 0.5, 'source_strength': 0.2, 'window_ticks': 30}` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | across_sides | 1.059e+32 | - |
| `chart_layer=0.125` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | same_side | 1.026e+32 | - |
| `g=OfTurn(1/12)` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | one_family, same_side | 9.225e+31 | - |
| `entropic_constraint=phase_only_K` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | across_sides | 9.086e+31 | - |
| `entropic_constraint=local_fibre` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | across_sides | 6.823e+31 | - |
| `g=OfTurn(1/6)` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | one_family, same_side | 5.065e+31 | - |
| `tick_element=eight reflections` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | across_sides | 4.276e+30 | - |
| `reading_share=1/3` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | same_side | 3.404e+30 | - |
| `gravity_halvings=121` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | one_family, same_side | 1.771e+30 | - |
| `gravity_halvings=60` | `tick_element=eight reflections` | `observer.spacetime.test_gravity` | across_sides | 1.153e+30 | masked_by_module_abort: physics.tests.observer.spacetime.test_gravity::test_the_horizon_is_where_the_inversion_meets_itself |
| `bit_reading=cosine` | `gravity_halvings=60` | `observer.spacetime.test_gravity` | same_side | 1.153e+30 | - |
| `gravity_halvings=60` | `label_reading=B` | `observer.spacetime.test_gravity` | across_sides | 1.153e+30 | - |
| `gravity_halvings=60` | `proton_screen={'kinds': ('ubar(u)', 'ubar(u)', 'dbar'), 'm': (-1, -1, -1, 0), 's_perp_quark': 1.632993161855452, 'colour_singlet': True, 'charge': 1, 'phase_shell': 'all'}` | `observer.spacetime.test_gravity` | across_sides | 1.153e+30 | - |
| `gravity_halvings=60` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.spacetime.test_gravity` | across_sides | 1.153e+30 | - |
| `gravity_halvings=60` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.spacetime.test_gravity` | across_sides | 1.153e+30 | - |
| `gravity_halvings=60` | `reading_share=1/2` | `observer.spacetime.test_gravity` | same_side | 7.686e+28 | - |
| `reading_share=1/4` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `observer.particles.test_particle_bounds` | across_sides | 4.949e+28 | - |
| `reading_share=1/4` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `observer.particles.test_particle_bounds` | across_sides | 4.949e+28 | - |
| `reading_share=1/4` | `reflection_order=(0, 8, 7, 6, 1, 5, 3, 2, 4)` | `observer.particles.test_particle_bounds` | across_sides | 4.949e+28 | - |
| `reading_share=1/4` | `tick_element=eight reflections` | `observer.particles.test_particle_bounds` | across_sides | 4.949e+28 | - |
| `reading_share=1/4` | `weak_per_day=0` | `observer.particles.test_particle_bounds` | same_side | 4.949e+28 | - |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | across_sides | 2.474e+28 | - |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | across_sides | 1.548e+28 | - |
| `gravity_full_turn=OfTurn(1/2)` | `weak_per_day=3` | `modem.modulation.test_one_seesaw` | same_side | 1.393e+28 | - |
| `reading_share=3/10` | `strong_per_day=5` | `observer.particles.test_particle_bounds` | same_side | 8.204e+24 | - |
| `reading_share=1/4` | `strong_per_day=5` | `observer.particles.test_particle_bounds` | same_side | 8.204e+24 | - |
| `tick_element=eight reflections` | `weak_per_day=2` | `modem.modulation.test_one_seesaw` | across_sides | 1.986e+24 | - |
| `gravity_halvings=121` | `weak_per_day=2` | `modem.modulation.test_one_seesaw` | one_family, same_side | 8.225e+23 | - |
| `gravity_halvings=240` | `weak_per_day=3` | `observer.test_tick_and_bit_observer` | one_family, same_side | 4.9e+23 | - |
| `gravity_halvings=240` | `tick_element=eight reflections` | `modem.modulation.test_one_seesaw` | across_sides | 1.759e+23 | - |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `weak_per_day=2` | `modem.modulation.test_one_seesaw` | across_sides | 8.111e+21 | - |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `weak_per_day=2` | `modem.modulation.test_one_seesaw` | across_sides | 5.073e+21 | - |
| `gravity_full_turn=OfTurn(1/2)` | `gravity_halvings=240` | `observer.test_tick_and_bit_observer` | one_family, same_side | 1.408e+21 | - |
| `reading_share=3/10` | `strong_per_day=4` | `observer.particles.test_particle_bounds` | same_side | 4.179e+20 | - |
| `gravity_halvings=240` | `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `modem.modulation.test_one_seesaw` | across_sides | 3.817e+20 | - |
| `gravity_halvings=240` | `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `modem.modulation.test_one_seesaw` | across_sides | 2.387e+20 | - |
| `gravity_full_turn=OfTurn(1/2)` | `gravity_halvings=240` | `modem.modulation.test_one_seesaw` | one_family, same_side | 2.148e+20 | - |
| `reading_share=1/4` | `strong_reading=m_W` | `observer.particles.test_quark_colour` | across_sides | 5.671e+18 | - |
| `reading_share=1/4` | `strong_reading=2 m_t` | `observer.particles.test_quark_colour` | across_sides | 5.671e+18 | - |
| `reading_share=1/4` | `weak_per_day=0` | `observer.particles.test_quark_colour` | same_side | 5.671e+18 | - |
| `reading_share=1/4` | `strong_per_day=5` | `observer.particles.test_quark_colour` | same_side | 2.293e+18 | - |
| `gravity_halvings=60` | `tick_element=eight reflections` | `observer.matter.thermo.test_modem_information` | across_sides | 1.153e+18 | masked_by_module_abort: physics.tests.observer.matter.thermo.test_modem_information::test_information_of_holons_adds_and_a_hole_of_their_mass_overtakes_past_n_star |
| `gravity_halvings=60` | `reading_share=1/2` | `modem.projection.test_reading_point` | same_side | 1.153e+18 | - |
| `gravity_halvings=60` | `tick_element=eight reflections` | `observer.sheets.test_layers_sheet` | across_sides | 1.153e+18 | - |
| `gravity_halvings=60` | `universe_combinations=3840` | `observer.spacetime.test_horizons` | one_family, same_side | 1.153e+18 | - |
| `gravity_halvings=60` | `universe_combinations=240` | `observer.spacetime.test_horizons` | one_family, same_side | 1.153e+18 | - |
| `gravity_halvings=60` | `universe_combinations=1440` | `observer.spacetime.test_horizons` | one_family, same_side | 1.153e+18 | - |
| `gravity_halvings=60` | `universe_combinations=120` | `observer.spacetime.test_horizons` | one_family, same_side | 1.153e+18 | - |
| `reflection_order=(8, 7, 6, 5, 4, 3, 2, 1, 0)` | `tick_element=eight reflections` | `observer.nuclei.test_day_split` | one_family, same_side | 1.081e+18 | - |
| `reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)` | `tick_element=eight reflections` | `observer.nuclei.test_day_split` | one_family, same_side | 1.081e+18 | - |
| `tick_element=eight reflections` | `weak_per_day=0` | `observer.particles.test_particles_observer` | across_sides | 7.206e+17 | masked_by_module_abort: physics.tests.observer.particles.test_particles_observer::test_CRY_NEW_73_a_free_line_climbs_the_stack_at_its_hypercharge_rate, masked_by_module_abort: physics.tests.observer.particles.test_particles_observer::test_charges_textbook_and_the_drift, masked_by_module_abort: physics.tests.observer.particles.test_particles_observer::test_the_down_up_step_in_the_machine |
| `strong_per_day=5` | `strong_reading=2 m_t` | `observer.particles.test_quark_colour` | one_family, across_sides | 6.191e+17 | - |
| `strong_per_day=5` | `strong_reading=m_W` | `observer.particles.test_quark_colour` | one_family, across_sides | 6.191e+17 | - |
| `strong_per_day=5` | `weak_per_day=3` | `observer.particles.test_quark_colour` | one_family, same_side | 6.191e+17 | - |
| `strong_per_day=5` | `weak_per_day=2` | `observer.particles.test_quark_colour` | one_family, same_side | 6.191e+17 | - |
| `reading_share=1/4` | `strong_per_day=1` | `observer.particles.test_quark_colour` | same_side | 2.659e+17 | - |
| `reading_share=1/4` | `strong_per_day=2` | `observer.particles.test_quark_colour` | same_side | 2.502e+17 | - |
