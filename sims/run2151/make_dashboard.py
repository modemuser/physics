"""run2151: writes the static page dashboard.html from results.json."""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
r = json.load(open(os.path.join(HERE, 'results.json')))
P, S, B = r['pairs'], r['sets'], r['one_tick_as_a_map']['table']
E = lambda x: html.escape(str(x))
rows = []
def sec(t): rows.append(f"<tr><th colspan=2>{E(t)}</th></tr>")
def row(a, b): rows.append(f"<tr><td>{E(a)}</td><td>{E(b)}</td></tr>")
sec("Lonely chronons (240 roots, 600 ticks)")
L = P['lonely']
row("moved", L['moved']); row("period of the root under c", L['root_period']); row("roots whose drift class / counts / day sum are kept by c", f"{L['sigma_kept_roots']} / {L['counts_kept_roots']} / {L['day_sum_kept_roots']}")
row("roots fixed by c^10, by W^10", f"{L['c10_fixed_roots']}, {L['W10_fixed_roots']}")
sec("Version D: all 57,600 ordered pairs on one pixel, 600 ticks, by product (the same in all four phases)")
for key in ("e=-1,plus1=one,link=cycle,phase=0", "e=+1,plus1=one,link=cycle,phase=0", "e=+1,plus1=own,link=cycle,phase=0", "e=+1,plus1=one,link=fixed,phase=0"):
    d = P['D'][key]
    for pr in ('-1', '1', '0', '2', '-2'):
        o = d[pr]
        row(f"{key}; product {pr} ({o['pairs']} pairs)",
            f"ticks with a meeting {o['meetings']}; parted at tick {o['parted_at']}; ordered return {o['ordered_return']}; roots back as a set {o['unordered_root_return']}; "
            f"T after 4 / 60 / 600 ticks: a {o['at_tick_4']['T_a']} / {o['at_tick_60']['T_a']} / {o['at_tick_600']['T_a']}, b {o['at_tick_4']['T_b']} / {o['at_tick_60']['T_b']} / {o['at_tick_600']['T_b']}; "
            f"twice the space part at 4 / 60: {o['at_tick_4']['space2_a']} / {o['at_tick_60']['space2_a']}; plate at 4: {o['at_tick_4']['plate_a']}; "
            f"distinct outcomes over all drift classes and day sums: {o['distinct_outcomes']}; a-b and a+b rules failing: {o['diff_rule_fails']}, {o['sum_rule_fails']}")
sec("What a bound pair keeps (D, product -1, 30 ticks)"); row("", P['kept_bound_pair_D'])
sec("Pure-tone roots"); row("pairs of two period-3 / period-5 roots with product -1", P['pure_tones']['bound_pairs_within'])
sec("Version F from the pixel x = 0")
for k, v in P['F'].items():
    if isinstance(v, dict):
        row(k, f"-1: meetings {v['-1']['meetings']}, final x {v['-1']['final_x_a']}, final (n(a), n(b), <a,b>) {v['-1']['final_norms_a_b_ab']}; +1: meetings {v['1']['meetings']}, x_a {v['1']['final_x_a']}, x_b {v['1']['final_x_b']}; strict = loose: {v['strict_equals_loose']}; E12 norm kept: {v['-1']['E12_norm_kept']}")
    else: row(k, v)
sec("Version F from every pixel of the box {-3..3}^4, four phases")
for k, v in P['F_box'].items(): row(k, f"ticks with a meeting {v['meetings_distribution']}; still meeting at tick 600: {v['still_meeting_at_tick_600']}; the same for all 30 pairs: {v['same_for_all_30_pairs']}")
sec("Three on one pixel, all products -1 (2,240 threes x 4 phases; V3: x 6 orders)")
for k, v in S['threes_all_minus1'].items():
    row(k, v)
for K in (3, 4):
    sec(f"Random {K}s on one pixel (seed 2151): (groups on pixels, E8 parts that are roots, state at tick 120)")
    for k, v in S[f'random_{K}s_one_pixel'].items():
        row(k, f"{v['outcomes__groups_roots_state']}; three or more on one pixel still meeting: {v['three_or_more_on_one_pixel_still_meeting_at_120']}")
sec("A travelling pair meets a resting chronon (D, e = +1; 40 pairs x 240 roots); key = (<a,d>, <b,d>) at the meeting")
for k, v in S['pair_meets_resting_D']['table'].items(): row(k, v)
sec("Two pairs on neighbouring pixels (V0)")
for k, v in S['two_pairs_on_neighbouring_pixels']['table'].items(): row(k, v)
sec("Two pairs on one pixel (D)")
for k, v in S['two_pairs_on_one_pixel_D'].items(): row(k, v)
sec("Order independence: results that depend on the order of the chronons (of 300)")
for k, v in S['order_independence']['table'].items(): row(k, v['results_that_depend_on_the_order_of_the_chronons'])
sec("One tick as a map on two chronons 0, 1, 2 apart on link 1 (D)")
for k, v in B.items(): row(k, v)
open(os.path.join(HERE, 'dashboard.html'), 'w').write(
    "<!doctype html><meta charset='utf-8'><title>run2151</title><style>body{font:13px system-ui;margin:2em;max-width:1300px}"
    "td,th{padding:3px 8px;border-bottom:1px solid #ddd;vertical-align:top;text-align:left;word-break:break-word}th{background:#f3f3f3;padding-top:10px}</style>"
    "<h2>run2151: the ninth reflection only where two chronons share a pixel, in the root they make</h2>"
    "<p>A chronon's tick is c (the eight reflections) always. Two on one pixel with product -1 or +1 make the root r = a + b or a - b and are "
    "reflected in -n_j - e r: p = k S_j(x) - &lt;c a, e r&gt;, a &larr; c a + p e r, x_j &larr; x_j + p (k = 0: version D; k = 1: version F; e the sign of r). "
    "Exact integers. Explanations: lab_notes.md.</p><table>" + ''.join(rows) + "</table>")
print('written')
