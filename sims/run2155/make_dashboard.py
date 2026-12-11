"""run2155: a static, plain page from results.json."""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
r = json.load(open(os.path.join(HERE, 'results.json')))
B, C, D, E, X = r['B'], r['C'], r['D'], r['E'], r['X']
e = html.escape
def table(head, rows):
    return '<table><tr>' + ''.join('<th>%s</th>' % e(str(h)) for h in head) + '</tr>' + ''.join(
        '<tr>' + ''.join('<td>%s</td>' % e(str(c)) for c in row) + '</tr>' for row in rows) + '</table>'
P = []
P.append('<h1>run2155: E12\'s four null links against b, u2 and the plane of thirds</h1>')
P.append('<p>All numbers exact (integers, rationals, one use of &radic;3). M = the lattice of E12 orthogonal to E8, links n_1..n_4, form 1 - J. '
         'V4 = b + u2 + plane of thirds, basis (b, u2, r1, r2). q = c1 |P1 x|&sup2; + c2 |P2 x|&sup2; + c3 |P3 x|&sup2;.</p>')
P.append('<h2>A. Forms kept by the tick on V4</h2><p>Symmetric invariant forms: %d constants (all bilinear invariant forms: %d). Signature (3,1): c1 &lt; 0 &lt; c2, c3 (b time-like) or c2 &lt; 0 &lt; c1, c3 (u2 time-like).</p>'
         % (r['A']['dim_symmetric_invariant_forms'], r['A']['dim_all_invariant_bilinear_forms']))
P.append('<h2>B. Isometries of M with the tick\'s spectrum 1, -1, &omega;, &omega;&#772;</h2>')
la = B['lattice_automorphisms']
P.append(table(['isometry', 'fixed vector (norm)', 'reversed vector (norm)', 'integer', 'what it does to the links'], [
    ['g_tau (8 of them: 4 links x 2 senses)', 'tau (-12)', '4n_1 - tau (12), a cube diagonal', 'no', '; '.join(B['g_tau']['images_of_links'])],
    ['g_5 (lattice automorphism)', X['g_5']['fixed'] + ' (-6)', X['g_5']['reversed'] + ' (6)', 'yes', '; '.join(X['g_5']['images_of_links'])],
    ['g_Z (lattice automorphism)', B['g_Z']['fixed'] + ' (-2)', B['g_Z']['reversed'] + ' (2)', 'yes', '; '.join(B['g_Z']['images_of_links'])],
    ["g_delta' (the plate's drift axis reversed)", B['deltaprime_reversed']['example_fixed'] + ' (-4)', "delta' (4), a cube edge", 'no', 'entries in halves'],
    ['family b (8 in the cube\'s group with time reversed)', '4n_1 - tau (12)', 'tau (-12)', 'no', '; '.join(X['family_b_in_the_96']['images_of_links_example'])],
]))
P.append('<p>Among the 48 maps (permutation of links, times &plusmn;1): %d. With space inversion added (96): %d, all with tau reversed, each minus the cube\'s S6. '
         'Quarter turns (4-cycles of links) with tau fixed and delta\' reversed: %d. Integer isometries found with images of links in the box |x| &le; %d: %d, with the spectrum: %d, by (norm fixed, norm reversed): %s.</p>'
         % (B['perm_pm']['with_tick_spectrum_among_48'], B['perm_pm']['among_96_with_space_inversion'], B['perm_pm']['n_quarter'], la['box'],
            la['integer_isometries_in_box'], la['with_tick_spectrum'], e(str(la['classes_by_(norm fixed, norm reversed) of primitive vectors']))))
P.append('<p>With tau fixed a rational g needs an axis a with a.a = 3 k&sup2;: %s (sorted, entries up to 7). A cube edge: never with tau fixed.</p>' % e(', '.join(B['tau_fixed_rational_axes_up_to_7_sorted'])))
P.append('<h2>C. The maps Phi with Phi g = W Phi</h2>')
rows = []
for nm, d in (('Phi_5 (g_5)', X['Phi_5']), ('Phi_Z (g_Z)', C['Phi_Z']), ('Phi_tau (g_tau)', C['Phi_tau']), ('Phi_places (g_tau)', C['Phi_places'])):
    rows.append([nm, ' ; '.join(d['Phi_columns_(b,u2,r1,r2)']), ', '.join(d['isometry_for_(c1,c2,c3)']), d['Phi(tau)'], d["Phi(delta')"] if "Phi(delta')" in d else '',
                 ', '.join(k for k, v in d['into'].items() if v)])
P.append(table(['map', 'images of n_1..n_4 in (b, u2, r1, r2)', '(c1, c2, c3)', 'Phi(tau)', "Phi(delta')", 'carries M into'], rows))
P.append('<p>Every g: a 4-parameter family of intertwiners; every invertible one is an isometry for exactly one q. Run 2154\'s Phi on both tau and delta\' with an invertible rational intertwiner: none (needs &radic;3); over Q(&radic;3): (c1, c2, c3) = %s.</p>'
         % e(C['both_tau_and_deltaprime_as_run2154']['(c1,c2,c3)']))
f = C['still_five']
P.append('<p>The five weights of the still A4 in (b, u2, r1, r2): %s. Tick permutes them as %s. Phi_5: n_1, n_2, n_3 &rarr; c_1, c_2, c_3; n_4 &rarr; -c_4; image = all of P_V4(&Lambda;) (index %s).</p>'
         % (e(' ; '.join(f['weights_(b,u2,r1,r2)'])), f['tick_permutes_them_as'], X['Phi_5']['image_is_all_of_P_V4(Lambda)']))
P.append('<h2>D. E12\'s own tick</h2><p>Characteristic polynomial %s; the ten irreducible: %s; eigenvalue 1: %s, -1: %s. Real roots of the ten: %s.</p>'
         % (e(D['charpoly']), D['ten_irreducible'], D['eigenvalue_1'], D['eigenvalue_-1'], ', '.join(D['real_roots_of_ten'])))
P.append('<p>K = ker(W_12&sup2; + W_12 + 1): basis %s. E8 parts in the plane of thirds: %s (Gram %s); M parts %s (Gram %s), the plane orthogonal to links %s. Intertwiners E12 &rarr; V4: %d, all into the plane of thirds.</p>'
         % (e(' ; '.join(D['K_basis'])), D['K_E8_part_in_plane_of_thirds'], D['K_E8_Gram'], e(' ; '.join(D['K_M_part'])), D['K_M_Gram'], X['K']['M_plane_is_orthogonal_to_links'], D['dim_intertwiners_E12_to_V4']))
for ed, v in D['deformation'].items():
    P.append('<p><b>%s weakened to s</b>: at s = 0: %s. x&sup2;+x+1 a factor for every s: %s.</p>' % (ed, e(v['at_s=0']), v['x^2+x+1_divides_for_all_s']))
    P.append(table(['s', 'roots in the upper half: (modulus, angle / full turn), floats for display'], [[s_, l] for s_, l in v['roots_(modulus, angle/2pi)_upper_half_by_s'].items()]))
P.append('<h2>E. The hop D4 carried to M</h2>')
for nm in ('Phi_5', 'Phi_Z', 'Phi_tau'):
    d = E[nm]
    P.append('<h3>%s</h3><p>%s. Step vectors of ticks 0..5 (link coordinates): %s; their intervals %s; null: %s; all positions on M\'s lattice up to denominator %s. Kinds over the 240: %s. Faster than light (ticks as time): %s roots. Light per day: %s.</p>'
             % (nm, e(d['interval_formula']), e(' ; '.join(d['step_vectors_(link coords), ticks 0..5'])), d['step_q'][0], d['steps_null_for_E12s_form'],
                d['common_denominator_of_all_positions_(link coords)'], d['counts_by_kind'], d['roots_faster_than_light_(ticks as time)'], d['light_per_day']))
    P.append(table(['|f|', '|sigma|', '|a_3|^2', 'roots', 'interval per day', 'kind', '(speed/light)^2, ticks as time'],
                   [[c['|f|'], c['|sigma|'], c['|a3|^2'], c['roots'], c['interval_per_day'], c['kind'], c['speed_sq_over_light_sq_(ticks as time, own frame)']] for c in d['classes']]))
css = 'body{font-family:Georgia,serif;max-width:1100px;margin:2em auto;line-height:1.4}table{border-collapse:collapse;margin:.6em 0;font-size:.85em}td,th{border:1px solid #999;padding:3px 7px;text-align:left}h2{margin-top:1.6em}'
open(os.path.join(HERE, 'dashboard.html'), 'w').write('<!doctype html><meta charset="utf-8"><title>run2155</title><style>%s</style>%s' % (css, '\n'.join(P)))
print('written')
