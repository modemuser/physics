"""run2143: print the key numbers of results.json (for the lab notes)."""
import json
r = json.load(open('results.json'))
b = r['basic']
print('B0', b['B0'])
print('reversible all:', all(v2['forward_120_ticks_and_back_returns_start'] and v2['each_third_twice_is_identity'] for v in b['B1_reversible'].values() for v2 in v.values()),
      'W:', [list(v.values())[0]['with_W_at_every_pixel_equals_W_t_of_run_without'] for v in b['B1_reversible'].values()])
for n, v in b['B2_freeze'].items():
    print('freeze', n, {L: (round(sum(e['changes_per_pixel_per_tick_last_100']) / 3, 3), e['least_changes_in_any_tick'], min(e['share_of_pixels_that_ever_change']), e['roots_in_use_at_end']) for L, e in v.items()})
for n, v in b['B3_recurrence']['periods'].items():
    print('recur', n, v)
d = r['damage']['D2_damage']
for n, v in d.items():
    print('SPAN', n, v['positive_span_of_acting_directions']['positive_span'])
    for L, e in v.items():
        if not L[0].isdigit(): continue
        print('  L', L, 'T', e['ticks'], 'exp ch/causal', e['growth_exponent_changed'], e['growth_exponent_causal'], 'share causal/hull', e['filled_share_of_causal_set'], e['filled_share_of_convex_hull'],
              'n/t^D', e['changed_over_t_to_the_D_last'], e['causal_over_t_to_the_D_last'], 'heal', e['ticks_with_no_difference'], e['least_changed_in_any_tick_after_3'], 'src', e['source_pixel_differs_share_of_ticks'])
    e = v[[L for L in v if L[0].isdigit()][-1]]
    print('  speeds ch', e['front_speed_changed']); print('  speeds causal', e['front_speed_causal']); print('  causal class0', e['causal_by_tick_class0'][:12])
    for k in ('support_function_moments_changed_m1_to_6', 'support_function_moments_causal_m1_to_6', 'causal_hull_polygon_class0', 'defects_D1_to_D4_changed_sites', 'defects_D1_to_D4_changed_hull_vertices', 'defects_D1_to_D4_causal_sites', 'defects_D1_to_D4_causal_hull_vertices'):
        if k in e: print('  ', k, e[k])
h = r['damage']['H3_hand']
for n, v in h.items():
    if n == 'orders_and_partitions': print(n, v); continue
    print('HAND', n, 'noise', v['split_half_distance_noise_floor'], 'causal syms', v['symmetries_of_the_causal_set_class0'] if len(v['symmetries_of_the_causal_set_class0']) < 9 else len(v['symmetries_of_the_causal_set_class0']))
    odd = v['odd_share_under_each_symmetry_last_tick_value_and_error']
    for k, x in odd.items():
        if n.startswith('BCC') and not (abs(x[0]) > 0.01 or 'mir s->[1, 3, 2, 4]' in k or 'rot s->[2, 3, 1, 4]' in k or 'rot s->[2, 1, 4, 3]' in k or 'mir s->[1, 2, 4, 3]' in k): continue
        print('    ', k, x, 'early', v['odd_share_under_each_symmetry_early'][k])
    print('   com last', v['centre_of_changed_weight_by_tick'][-1], v.get('phase_of_third_angular_moment_by_tick_turns'), v.get('size_of_angular_moments_m1_m2_m3_m4_m6_last'))
    if 'averaged_wake_last_tick_lattice_coordinates_x1_right_x2_up' in v and n in ('TRI123', 'SQ3b'):
        print('\n'.join(v['averaged_wake_last_tick_lattice_coordinates_x1_right_x2_up']))
for n, v in r['damage']['C5_classes'].items():
    print('CLASS', n, v['ticks'], v['overall_mean'], v['overall_sd'], v['largest_class_difference_in_standard_errors_and_in_pixels'], v['relative_difference'], v['by_product_new_old'].get('-2'))
c = r['carrier']
for n, v in c['C1_uniform_background'].items():
    print('C1', n, v['ticks'], {k: (x['roots'], x['differing_at_last_tick']) for k, x in v['by_product_with_background'].items()})
    print('    by class', {k: (x['kind'], x['differing_at_last_tick'], x['moved_per_tick']) for k, x in v['one_pixel_with_product_minus_1_by_start_phase_and_pixel_class'].items()})
print('C2', c['C2_reduced_rule'])
for n, v in c['C3_impulse_response'].items():
    if isinstance(v, list): print('C3', n, v); continue
    print('C3', n, 'T', v['ticks'], 'exp', v['growth_exponent_fit'], 'least', v['least_nonzero_after_tick_4'], 'syms', v.get('exact_symmetries_of_the_impulse_response_class0_last_tick'), 'counts', [x[:14] for x in v['nonzero_by_tick_per_source_class']])
for n, v in c['C4_other_backgrounds'].items():
    print('C4', n, v['ticks'])
    for k, x in v['backgrounds'].items(): print('    ', k, x)
g = r['glider']
for n, v in g['linear_search'].items():
    print('GL', n, v['patch'], 'any', v['any_glider_or_oscillator'], 'coincid', v['hits_to_tick_40_that_fail_on_the_plane_ticks'], 'wraps', v['torus_wraps_ticks_first_torus_only'], 'unres', v['unresolved_ticks'])
    for ph, e in v['by_start_phase'].items():
        if e['confirmed_count']:
            print('    ', ph, 'speeds', e['speeds'], 'dims', dict(list(e['dims_by_period_and_shift'].items())[:8]), 'late on both', e['of_these_also_on_second_torus'][:10], 'mult', len(e['of_these_multiples_of_a_confirmed_period']))
print('BF', g['brute_force_3x3'])
s = r['sq3b_carrier']
for k, v in s.items():
    if k == 'two_carriers_meet':
        for kk, x in v['table'].items(): print('MEET', kk, x)
    else: print('SQ3B', k, v)
