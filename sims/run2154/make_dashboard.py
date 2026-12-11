"""static page from results.json"""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
r = json.load(open(os.path.join(HERE, 'results.json')))
A, D, F1, F2 = r['ABC'], r['DEG'], r['F1'], r['F2']
esc = lambda s: html.escape(str(s))
def table(head, rows):
    return '<table><tr>' + ''.join(f'<th>{esc(h)}</th>' for h in head) + '</tr>' + ''.join('<tr>' + ''.join(f'<td>{esc(c)}</td>' for c in row) + '</tr>' for row in rows) + '</table>'
out = ['<!doctype html><meta charset="utf-8"><title>run2154</title><style>body{font:14px/1.45 Georgia,serif;max-width:1050px;margin:2em auto;color:#222}table{border-collapse:collapse;margin:.6em 0}td,th{border:1px solid #bbb;padding:2px 8px;text-align:left;font-size:13px}code,pre{font:12px Menlo,monospace}h2{margin-top:1.6em}</style>',
       '<h1>run2154: pixels on E8\'s own lattice, steps along roots</h1><p>Exact integers and rationals. Static page. Details: lab_notes.md.</p>']
out.append('<h2>A. The tick as a linear map</h2><p>Characteristic polynomial: <code>%s</code>. W = P1 - P2 + (turn by a third on P3) + (turn by fifths on P5).</p>' % esc(A['charpoly']))
out.append(table(['eigenspace', 'rank', 'denominator of the projector', 'lattice cut out: det', 'roots in it', "|theta's part|^2"],
                 [[n, A['ranks'][k], A['denominators'][k], A['lattice_V' + k]['det'], A['lattice_V' + k]['roots'], A['C_theta_part_norms'][k]] for n, k in (('b fixed', '1'), ('u2 reversed', '2'), ('plane of thirds', '3'), ('four-space of fifths', '5'))]))
out.append('<p>Zb + A1 + A2 + A4 has index %s in E8\'s lattice. Classes over the eight places (set 0), as (f, sigma, |a_3|^2, |a_5|^2, &lt;a, K a&gt;) : roots</p>' % A['sum_of_four_index'])
out.append(table(['class', 'components : count'], [[k, v] for k, v in A['class_components (f, sigma, |a3|^2, |a5|^2, <a,Ka>)'].items() if k.startswith('set 0')]))
out.append('<h2>B. Lattices of movers</h2>' + table(['lattice', 'rank', 'det', 'roots'], [[k[2:], v['rank'], v['det'], v['roots']] for k, v in A.items() if k.startswith('B_') and isinstance(v, dict) and 'rank' in v and 'det' in v and 'roots' in v]))
out.append('<p>%s</p><p>Kept by the tick: %s</p><p>E8 / (A7 + Z w) = Z/%s; roots by grade: %s</p>' % (esc(A['B_same_lattices']), esc(A['B_tick_keeps']), A['B_E8_over_A7_plus_Zw_set0'][-1], esc(A['B_roots_by_grade_set0'])))
out.append('<h2>C. The affine tick on points</h2><p>%s</p><p>%s</p><p>Axis through %s (norm %s); no fixed point.</p><p>%s; %s</p><p>Norms of A^k 0, k = 0..30: %s</p>' % (
    esc(A['C_affine_tick']), esc(A['C_day']), esc(A['C_axis_point']), A['C_axis_norm'], esc(A['C_grade_step_set0']), esc(A['C_grade_step_set1']), A['C_path_norms']))
out.append('<h2>D. A chronon: displacement in a day</h2><p>D1: %s</p><p>D3: %s</p><p>D12: %s</p><p>D4: %s</p>' % (esc(D['D1']), esc(D['D3']), esc(D['D12']), esc(D['D4'])))
out.append('<p>D2 (hop along the own root): D(a) = (f^2/30) b + (15/2) sigma^2 u2 + 15 |a_3|^2 theta_3 + (15/2) |a_5|^2 theta_5 + (3/2) &lt;a, K a&gt; K theta. Twelve values:</p>')
out.append(table(['roots', '|f|', '|sigma|', '|a_3|^2', '|a_5|^2', '<a,Ka>', 'D', '|D|^2', '(speed / light)^2', '<D,b>', '<D,u2>', 'rings'],
                 [[c['n'], c['absf'], c['abssigma'], c['a3'], c['a5'], c['q'], c['D'], c['norm'], c['speed2_over_light'], c['D_b'], c['D_u2'], c['rings']] for c in D['D2_classes']]))
out.append('<p>Squared distance from the start, tick by tick (D2):</p>' + table(['root', 'bits', 'squared distance, t = 0..30'], [[k, v['bits_g'], v['norm_from_start']] for k, v in D['D_paths'].items()]))
out.append('<h2>E. Space and time</h2><p>Four-space b, u2, plane of thirds: Gram %s; its lattice points have det %s (the still A4 of CRY-975).</p><p>Per 60 ticks on (time, drift): %s</p><p>%s</p><p>%s</p>' % (
    D['E_four_space_gram'], D['E_four_space_saturated']['det'], esc(D['E_per_60_on_b_u2']), esc(D['E_linear_map_plate_to_D2']), esc(D['E_map_plate_to_D4'])))
out.append('<h2>F. Bodies</h2><p>No meeting rule, D2: pairs with equal D %s of %s. Triangles: %s. Closed threes of movers: %s. Closed fours: %s</p>' % (
    F1['pairs_equal_D'], F1['pairs_all'], esc(F1['triangles_run2150']), esc(F1['closed_threes_of_movers']), esc({k: v for k, v in F1['closed_fours'].items() if k != 'D_classes_of_nucleon_roots'})))
out.append('<p>With the either/or meeting (a put-in), all pairs on one pixel, 150 ticks:</p>' + table(['hop at a meeting', 'start product, outcome : pairs'], [[k, v] for k, v in F2['one_pixel_all_pairs_150_ticks (start product, outcome)'].items()]))
out.append('<p>Started one root apart (sample): %s</p>' % esc(F2['apart_by_one_root_sample_120_ticks']))
out.append('<h2>G. The day\'s image of the 240</h2><p>D2: %s</p><p>D12: %s</p><p>D4: %s; %s</p>' % (esc(D['G_D2_image']), esc(D['G_D12_image']), esc(D['G_D4_image']), esc(D['G_D4_isometry'])))
open(os.path.join(HERE, 'dashboard.html'), 'w').write('\n'.join(out))
print('written')
