# Pairwise Covering Array (`sims/run2795/covering_array.json`)

## 1. Covering Array Design (Pruned by Read Graph)

- **Load-bearing settings**: 70 (2415 total setting pairs)
- **Connected setting pairs (sharing >=1 physics test module)**: 724 (70.0% pruned as disconnected)
- **Value pairs required**: 4005 (Tier 1 non-hub: 3438, Tier 2 hub: 567)
- **Covering-array rows**: 130 (Tier 1: 92, Tier 2: 38; 100% coverage = 100.0%)
- **Total (row, module) jobs in full design**: 8665

## 2. Execution Within Budget

- **Rows executed**: 20/130 (1539 row-module jobs)
- **Stage 2 exact 2-way localizations run**: 368 (368 jobs)
- **Wall clock / CPU**: 7302.6s wall / 41702.4s CPU
- **Epistatic pairs confirmed**: 257 total, **247 missed by run 2785's top-80 Jaccard budget**

## 3. Newly Discovered Epistatic Pairs (Not in Run 2785's 80)

| Setting 1 | Setting 2 | Module | max|eps| | Mark interactions |
|---|---|---|---:|---|
| `reading_share=1/4` | `weak_per_day=2` | `modem.test_seesaw` | 1.91e+44 | - |
| `reading_share=3/10` | `weak_per_day=0` | `modem.test_seesaw` | 1.773e+44 | rescued: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, rescued: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/3` | `weak_per_day=0` | `modem.test_seesaw` | 8.355e+43 | rescued: physics.tests.modem.test_seesaw::test_G_looking_down_the_pi_free_coupling_is_a_power_of_two, rescued: physics.tests.modem.test_seesaw::test_owed_G_equal_one_in_the_holons_counts |
| `reading_share=1/3` | `weak_per_day=2` | `modem.test_seesaw` | 4.178e+43 | - |
| `gravity_base_field={'force': 'gravity', 'unsigned': True, 'profile': 'harmonic_continuum', 'alpha': 0.5, 'omega': 0.5, 'source_strength': 0.2, 'window_ticks': 30}` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | 1.211e+32 | - |
| `a_B=8.0` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | 1.158e+32 | rescued: physics.tests.observer.molecules.test_water_views::<module> |
| `gravity_base_field={'force': 'gravity', 'unsigned': True, 'profile': 'flat', 'alpha': 0.625, 'omega': 0.375, 'source_strength': 0.0, 'window_ticks': 30}` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | 1.127e+32 | - |
| `g=OfTurn(1/12)` | `mass_angle=OfTurn(1/4)` | `observer.molecules.test_water_views` | 9.225e+31 | - |
| `bit_reading=cosine` | `gravity_halvings=60` | `observer.spacetime.test_gravity` | 1.153e+30 | - |
| `gravity_full_turn=OfTurn(1/2)` | `gravity_halvings=240` | `observer.test_tick_and_bit_observer` | 1.408e+21 | - |
| `gravity_full_turn=OfTurn(1/2)` | `gravity_halvings=240` | `modem.modulation.test_one_seesaw` | 2.148e+20 | - |
| `gravity_halvings=60` | `universe_combinations=3840` | `observer.spacetime.test_horizons` | 1.153e+18 | - |
| `entropic_constraint=local_fibre` | `net_box_L=32` | `observer.atoms.test_atom` | 2.406e+17 | rescued: physics.tests.observer.atoms.test_atom::test_gap_entropic_predictions_measure_lattice_core |
| `entropic_constraint=local_fibre` | `mass_angle=OfTurn(1/12)` | `observer.atoms.test_atom` | 1.769e+15 | rescued: physics.tests.observer.atoms.test_atom::test_gap_entropic_predictions_measure_lattice_core |
| `a_B=2.0` | `mass_angle=OfTurn(1/6)` | `observer.light.test_fock` | 3.712e+14 | - |
| `a_B=8.0` | `mass_angle=OfTurn(1/4)` | `observer.light.test_fock` | 2.195e+14 | - |
| `gravity_halvings=60` | `weak_per_day=0` | `test_hypercube_page` | 9.555e+13 | rescued: physics.tests.test_hypercube_page::test_the_ladders_numbers_are_the_packages, rescued: physics.tests.test_hypercube_page::test_the_page_is_self_contained_and_its_script_parses, rescued: physics.tests.test_hypercube_page::test_the_sis_frame_constants_sit_on_their_roots_with_the_equations |
| `reading_share=3/10` | `strong_per_day=2` | `observer.particles.test_particle_bounds` | 2.917e+13 | - |
| `chart_bit_positions=24` | `chart_closures=(0, 2, 8, 20, 28, 50, 82, 126)` | `observer.nuclei.test_chart_shake` | 6.168e+12 | - |
| `reading_share=1/2` | `strong_reading=m_W` | `observer.particles.test_quark_colour` | 5.06e+12 | - |
| `reading_share=1/2` | `strong_per_day=1` | `observer.particles.test_quark_colour` | 4.731e+12 | - |
| `gravity_halvings=60` | `reading_share=1/3` | `test_hypercube_page` | 2.521e+12 | - |
| `gravity_full_turn=OfTurn(1/2)` | `reading_share=1/2` | `modem.projection.test_screening_targets` | 3.333e+11 | - |
| `gravity_full_turn=OfTurn(1/2)` | `weak_per_day=0` | `modem.projection.test_screening_targets` | 3.333e+11 | - |
| `gravity_full_turn=OfTurn(0)` | `gravity_halvings=60` | `test_hypercube_page` | 2.327e+11 | - |
| `one_i=False` | `reading_direction_is_hopf_image=a mirror at the far end` | `observer.quantum.test_singlet` | 2.135e+11 | - |
| `gravity_halvings=119` | `reading_share=3/10` | `observer.spacetime.test_gravity` | 1.04e+11 | - |
| `g=OfTurn(1/12)` | `mass_angle=OfTurn(1/12)` | `observer.molecules.test_water` | 6.929e+10 | rescued: physics.tests.observer.molecules.test_water::test_water_dimer_repels_on_coarse_net |
| `chart_bit_positions=10` | `chart_closures=(0,)` | `observer.matter.test_crust` | 1.091e+09 | - |
| `chart_closures=(0,)` | `chart_pair=0.0` | `observer.matter.test_crust` | 6.283e+08 | - |
| `chart_inner=2` | `chart_inner_range=(8, 50)` | `observer.matter.test_crust` | 5.172e+08 | - |
| `chart_layer=0.0` | `chart_left_out=2` | `observer.matter.test_crust` | 4.335e+08 | rescued: physics.tests.observer.matter.test_crust::test_target_the_neutron_drip_is_baym_pethick_sutherlands |
| `chart_closures=(0,)` | `chart_count=1.0` | `observer.matter.test_crust` | 3.975e+08 | - |
| `chart_inner_range=(8, 50)` | `chart_left_out=2` | `observer.matter.test_crust` | 3.938e+08 | - |
| `chart_inner=2` | `chart_layer=0.0` | `observer.matter.test_crust` | 2.632e+08 | - |
| `chart_inner=2` | `chart_left_out=2` | `observer.matter.test_crust` | 2.632e+08 | - |
| `fk_alpha=0.5` | `fk_dtau=0.125` | `observer.atoms.test_feynman_kac` | 2.454e+08 | rescued: physics.tests.observer.atoms.test_feynman_kac::test_CRY_NEW_27_signed_2p_and_u2_comparison |
| `strong_per_day=4` | `strong_reading=m_W` | `collision.test_collision_labels` | 1.124e+08 | - |
| `chart_inner_range=(2, 20)` | `chart_left_out=0` | `observer.matter.test_crust` | 8.851e+07 | - |
| `strong_per_day=2` | `strong_reading=m_W` | `collision.test_collision_labels` | 6.566e+07 | - |
