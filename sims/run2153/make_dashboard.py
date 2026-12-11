"""run2153: static dashboard from results.json (plain HTML, no scripts)."""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
r = json.load(open(os.path.join(HERE, 'results.json')))
AB, C, D, D2, E = r['AB'], r['C'], r['D'], r['D2'], r['E']
def table(rows, head):
    return '<table><tr>' + ''.join(f'<th>{html.escape(str(h))}</th>' for h in head) + '</tr>' + ''.join('<tr>' + ''.join(f'<td>{html.escape(str(c))}</td>' for c in row) + '</tr>' for row in rows) + '</table>'
out = ['<!doctype html><meta charset="utf-8"><title>run2153</title><style>body{font:14px/1.45 Georgia,serif;max-width:1100px;margin:2em auto;padding:0 1em}table{border-collapse:collapse;margin:.6em 0}td,th{border:1px solid #bbb;padding:3px 8px;text-align:left;vertical-align:top}th{background:#eee}h2{margin-top:1.6em}code,pre{font:12px Menlo,monospace}.k{color:#555}</style>',
       '<h1>run2153: places, movers and the links of the plate</h1><p class="k">Exact integers. Static page; numbers from results.json. Words: a place is one of a set of roots with product +1 two by two; a mover the difference of two places.</p>']
out.append('<h2>A. Inside one pixel</h2>')
out.append(table([[m, g['sets'], g['roots_that_can_join_one']] for m, g in AB['A_growth'].items()], ['places', 'sets holding the five', 'roots that can join one set: sets']))
out.append('<p>Sets of k roots with products +1 in all of E8: ' + ', '.join(f"k = {k}: {v['all']}" for k, v in AB['A_cliques_in_E8'].items()) + '.</p>')
s = AB['A_sorting_on_eight'][0]
out.append('<p>The 240 roots over the first set of eight (the second set: the same with sigma reversed):</p>' + table([[c, t['count'], t['day_sum_f'], t['sigma'], t['counts_EQ'], t['ring_length'], t['tick_sends_to_class_on_this_set']] for c, t in s.items()], ['class', 'roots', 'day sum f: roots', 'sigma: roots', '(E, Q): roots', 'ring length: roots', 'the tick sends them to']))
out.append(table([[k, v['roots_reached'], v['closed_threes'], v['C(k+1,3)']] for k, v in AB['A_closed_threes_on_k_places'].items()], ['k places', 'roots reached', 'closed threes', 'C(k+1, 3)']))
out.append('<h2>B. The pure tones against the movers</h2>')
b = AB['B']['set0']
out.append(table([[k, b[k]['count'], b[k]['day_sum_f'], b[k]['sigma'], b[k]['counts_EQ'], b[k]['ring_length'], b[k]['A_odd,B_even']] for k in ('within_five', 'within_three', 'between')], ['movers', 'roots', 'f', 'sigma', '(E, Q)', 'ring', '(A, B) of run 2139']))
out.append(table([[k, AB['B']['set0'][k], AB['B']['set1'][k]] for k in ('period5_roots_equal_movers_within_five', 'period3_roots_equal_movers_within_three', 'no_drift_26_equal_within_five_and_three', 'u2_class')] + [['same six within the three for both sets', AB['B']['same_six_within_three_for_both_sets'], '']], ['test', 'set 0', 'set 1']))
out.append('<h2>C. The four null links (form I - J)</h2>')
out.append('<p>The twelve n_i - n_j: norms ' + str(C['twelve_differences']['norms']) + ', root system A3; closed threes of roots among them: ' + str(C['closed_threes_of_roots_among_twelve']) + '.</p>')
out.append(table([[k, v['threes_with_two_links_and_their_difference'], v['threes_of_three_differences'], v['total']] for k, v in C['threes_on_k_links'].items() if k != 'note'], ['k links', 'threes (n_i, n_j, n_i - n_j): norms 0, 0, 2', 'threes of three differences: norms 2, 2, 2', 'total = C(k,2) + C(k,3)']))
for nrm, rows in C['sorting_by_products_with_links (|c_i| <= 2; sorted products: count)'].items():
    out.append(f'<p>norm {nrm}, |c_i| &le; 2, by sorted products with the four links:</p>' + table([[k, v] for k, v in rows.items()], ['products', 'vectors']))
out.append('<p>' + html.escape(C['by_hand']) + '</p>')
out.append('<h2>D. Places in E12 = E8 + M</h2>')
out.append(f"<p>Vectors of E12 in the box that can join a full set of eight: {D['eight_set0_can_be_joined_by']} and {D['eight_set1_can_be_joined_by']}.</p>")
out.append(table([[n, D[f'grow_from_{n}']['candidates'], D[f'grow_from_{n}']['largest'], D[f'grow_from_{n}']['search_complete'], D[f'grow_from_{n}']['maximal_sets_by_size (ordered search, each set once)']] for n in ('five', 'six', 'seven')], ['start', 'vectors that can join (box)', 'largest set', 'search complete', 'maximal sets in the box by size']))
out.append('<p>Eleven places (E8 part ; link part):</p><pre>' + '\n'.join(str(v[:8]) + ' ; ' + str(v[8:]) for v in D2['eleven_places']) + '</pre>')
out.append('<p>All norm-2 vectors of E12 whose products with the eleven are in {-1, 0, 1} (no box):</p>' + table([[k, v['count'], v['C(11,a)*C(11-a,b)']] for k, v in D2['all_norm2_vectors_of_E12_with_products_in_{-1,0,1}_with_the_eleven'].items()], ['class', 'vectors', 'patterns C(11,a) C(11-a,b)']))
out.append('<h2>E. The dynamic units</h2>')
t = E['E1_triangle']
out.append('<p>Run 2150\'s triangle as movers within the three added places (i, j) = r_i - r_j: ' + str(t['each_is_a_mover_within_the_three_added_places']) + '</p>' + table([[s['pixel_difference'], s['q'], s['T'], s['is_one_of_the_twelve']] for s in t['sides']], ['pixel difference', 'q', 'T', 'one of the twelve n_i - n_j']))
out.append(table([[k, v['period_of_relative_path (ticks; None = drifts)'], v['relative_displacement_after_60']] for k, v in E['E2']['plain_hop'].items() if isinstance(v, dict)], ['pair on two places (plain hop)', 'period of the relative path', 'relative displacement after 60']))
out.append(table([[k, o, v['difference_in_K'], v['difference_returns_at_tick'], v['largest_link_coordinate_of_the_difference (min, median, max) at tick']['60'], v['first_tick_an_E8_part_is_not_a_root']] for k, rows in E['E2']['full_hop'].items() if isinstance(rows, dict) for o, v in rows.items()], ['pair (full hop)', 'start', 'difference in K', 'difference equals start at', 'largest link coordinate of the difference at tick 60 (min, median, max)', 'first tick an E8 part is not a root: starts']))
e3 = E['E3']
out.append('<p>W_12 on the links:</p>' + table([[k, v[0], v[1]] for k, v in e3['W12_on_links'].items()], ['', 'E8 part', 'link part']) + f"<p>Characteristic polynomial: <code>{html.escape(e3['charpoly_W12'])}</code>. M &cap; W_12 M &cap; ... has dimensions {e3['dimension_of_M_cap_W12M_cap_W12^2M...']}. Rings of the links' turn: {e3['link_turn_rings']}.</p><p>{html.escape(e3['by_hand'])}</p>")
open(os.path.join(HERE, 'dashboard.html'), 'w').write('\n'.join(out))
print('written')
