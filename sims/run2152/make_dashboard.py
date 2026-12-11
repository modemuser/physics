"""run2152: static dashboard from results.json (plain HTML, no scripts)."""
import json, os, html
HERE = os.path.dirname(os.path.abspath(__file__))
f = os.path.join(HERE, 'results.json')
r = json.load(open(f))
if 'pairs_link_same' in r:                      # an interim save of pairs.py, a subset of 'pairs'
    del r['pairs_link_same']; json.dump(r, open(f, 'w'), indent=1)
E = lambda s: html.escape(str(s))
def table(head, rows):
    return '<table><tr>' + ''.join(f'<th>{E(h)}</th>' for h in head) + '</tr>' + ''.join('<tr>' + ''.join(f'<td>{E(c)}</td>' for c in row) + '</tr>' for row in rows) + '</table>'
d = lambda o: ', '.join(f'{k}: {v:,}' if isinstance(v, int) else f'{k}: {v}' for k, v in o.items())
H = ['<!doctype html><meta charset="utf-8"><title>run2152: both inputs on the plate</title>',
     '<style>body{font:14px/1.45 system-ui,sans-serif;max-width:1150px;margin:2em auto;padding:0 1em;color:#222}table{border-collapse:collapse;margin:.6em 0}td,th{border:1px solid #bbb;padding:3px 7px;vertical-align:top;font-size:13px}th{background:#eee}code,pre{font-family:ui-monospace,monospace;font-size:12.5px}pre{background:#f6f6f6;padding:.7em}h2{margin-top:1.6em}</style>',
     '<h1>run2152: theta and the root two chronons make, together</h1>',
     '<p>Exact integers. Static page written by <code>make_dashboard.py</code> from <code>results.json</code>. Full text: <code>lab_notes.md</code>.</p>',
     '<pre>free hop:  (x, a) -> (x + g n_j, W a),   g = &lt;W a, theta&gt;,   j = 1 + (t mod 4),   W = s_theta c\n'
     'meeting:   two on one pixel, r = a + b if &lt;a,b&gt; = -1, r = a - b if &lt;a,b&gt; = +1;  a -> s_r a, hop e &lt;a, r&gt; on link j\n'
     'A  : free hop of all, then the meeting.     A\': the meeting, then the free hop.\n'
     'B  : a chronon that meets (decided at the start of the tick) gets c and the meeting INSTEAD of the free hop.\n'
     'F  : the same with both reflections as full E12 reflections (position term S_j(x)).\n'
     'own / one: for product +1, each uses own minus other / one mirror for both.   V0: three on a pixel, nobody meets.   V4: only partners.</pre>']
P = r['pairs']
rows = []
for k, v in P.items():
    if not isinstance(v, dict) or '-1' not in v: continue
    sf = sum(v[p]['separation_is_the_free_pairs_at_every_tick'] for p in ('-2', '-1', '0', '1', '2') if p in v)
    rows.append([k, d(v['-1']['outcome']), d(v['1']['outcome']), d(v['0']['outcome']), f"{sf:,} of {v['starts']:,}", v['undecided_at_2400']])
H += ['<h2>1. Pairs: all 57,600 ordered pairs (600 ticks, undecided ones to 2,400)</h2>',
      '<p>"undecided" = stays near but never comes back to its start state (only with the one-mirror choice, where the start state has no past). In the link lattice the four link phases are one case (checked); on the plate phases 2, 3 are 0, 1 with the axes exchanged (checked).</p>',
      table(['run', 'product -1', 'product +1', 'product 0', 'separation = the free pair\'s at every tick', 'undecided'], rows)]
rows = []
for k, v in P.items():
    if not isinstance(v, dict): continue
    for p in ('-1', '1'):
        rm = v.get(p, {}).get('returned_with_meetings')
        if rm:
            rows.append([k, p, rm['starts'], d(rm['period']), rm['centre_travels_in_space'], max(float(s) for s in rm['centre_speed_in_space_light_is_0p5'])])
H += ['<h3>Pairs that come back with meetings (variant A): do they travel?</h3>', '<p>Speed of the centre in space (E12\'s space part of the link coordinates); light is 0.5.</p>',
      table(['run', 'product', 'starts', 'period: starts', 'centre travels', 'fastest'], rows)]
rows = []
for k, v in P.items():
    if not isinstance(v, dict): continue
    for p in ('-1', '1'):
        c = v.get(p, {}).get('captured_at_tick')
        if c: rows.append([k, p, v[p]['outcome'].get('captured', 0), c['min'], c['median'], c['max']])
H += ['<h3>Formation (variant B): two free chronons started one link apart</h3>', table(['run', 'product', 'captured', 'first', 'median tick', 'last'], rows),
      f"<p>A bound pair after 600 ticks (B, e = +1): {E(P['B_bound_pair_position_after_600_ticks'])}</p>"]
B = r['bijection']
rows = [[k, d({a: b for a, b in v['labelled'].items() if 'where' not in a}), d(v['unordered']) if 'unordered' in v else 'needs an order', d(v['labelled'].get('two_pasts_where', {}))] for k, v in B.items() if 'labelled' in v]
H += ['<h2>2. Is one tick a bijection? (two chronons on the line of the tick\'s link)</h2>', table(['variant', 'labelled states', 'unordered', 'where the states with two pasts are'], rows),
      f"<p>Three chronons, A, V0: {E(B['A_V0_three_chronons_two_different_states_one_image'])}</p>"]
F = r['full_forms']
rows = [[k, d(v['-1']['meetings']), d(v['-1']['last_meeting_tick']), d(v['1']['meetings']), max(int(t) for t in v['1']['last_meeting_tick']), v['-1']['E8_parts_roots_at_tick_50'] + v['1']['E8_parts_roots_at_tick_50'], round(v['stretch_per_tick'][-1], 4)] for k, v in F.items() if 'x0=0' in k]
H += ['<h2>3. The full forms F (from x = 0, 50 ticks)</h2>', table(['variant', '-1: meetings', '-1: last meeting at tick', '+1: meetings', '+1: last meeting', 'E8 parts still roots at 50', 'stretch a tick'], rows),
      table(['box {-2..2}^4 x 4 phases x 40 pairs', 'meetings', 'last meeting at tick'], [[k, d(v['meetings']), d(v['last_meeting_tick'])] for k, v in F.items() if 'box' in k]),
      f"<p>Full hop alone: {E(F['full_hop_alone'])}</p>"]
S = r['sets']
for key, title in (('threes_all_products_minus1', 'all 2,240 threes with all products -1, one pixel'), ('random_3_on_one_pixel', '2,000 random threes'), ('random_4_on_one_pixel', '2,000 random fours')):
    rows = [[k, d(v['bound_chronons_at_the_end']), v['returned_exactly'], v['returned_with_meetings'], v['within_20_links_at_the_end'], v['pairs_formed_total'], v['pairs_broken_total']] for k, v in S[key].items()]
    H += [f'<h2>4. Sets: {title} (600 ticks)</h2>', table(['run', 'chronons in a bound pair at the end: systems', 'returned exactly', '... with meetings', 'within 20 at the end', 'runs of meetings begun', 'ended'], rows)]
rows = [[k, d(v['outcome']), d(v['free_light_at_the_end'])] for k, v in S['light_on_a_bound_pair_B'].items()]
H += ['<h2>5. Light (+-u2) on a bound pair, variant B (6,720 pairs x 2, one pixel, 300 ticks)</h2>', table(['run', 'outcome', 'free +-u2 at the end: systems'], rows)]
for k, v in S['light_on_one_chronon'].items():
    H += [f'<h3>Light on one chronon, variant {k}</h3>', table(['start', 'outcome'], [[a, d(b)] for a, b in v.items()])]
H += ['<h2>6. A small plate: 36 random chronons, 6 seeds, 2,000 ticks</h2><p>Share of chronons meeting at a tick (every 100 ticks), mean of 6 seeds. Under B a meeting chronon is in a bound pair.</p>']
cols = ['#1f77b4', '#d62728', '#2ca02c', '#9467bd', '#ff7f0e', '#777']
for g in ('plate torus 12', 'link torus 4'):
    svg = ['<svg width="720" height="230" viewBox="0 0 720 230" style="border:1px solid #ccc"><text x="6" y="14" font-size="12">' + g + ': share meeting, 0 to 0.8</text>']
    i = 0; leg = []
    for k, v in S['small_plate'].items():
        if not k.startswith(g): continue
        pts = ' '.join(f"{40 + 660 * s['tick'] / 2000:.1f},{215 - 190 * s['share_meeting'] / 0.8:.1f}" for s in v['series'])
        svg.append(f'<polyline fill="none" stroke="{cols[i]}" stroke-width="1.6" points="{pts}"/>'); leg.append(f'<span style="color:{cols[i]}">&#9632; {E(k.split(",", 1)[1])}</span>'); i += 1
    svg.append('<line x1="40" y1="215" x2="700" y2="215" stroke="#888"/><line x1="40" y1="25" x2="40" y2="215" stroke="#888"/></svg>')
    H += [''.join(svg), '<p>' + ' &nbsp; '.join(leg) + '</p>']
rows = [[k, v['bound_at_the_end_per_seed'], v['pairs_formed_per_seed'], d(v['ended_meeting_runs']), round(v['series'][0]['light_all'], 2), round(v['series'][-1]['light_all'], 2), round(v['series'][0]['E_total'], 1), round(v['series'][-1]['E_total'], 1), round(v['series'][-1]['distinct_roots'], 1)] for k, v in S['small_plate'].items()]
H += [table(['run', 'in a pair bound 60+ ticks at the end, per seed', 'runs of meetings begun per seed', 'ended runs of meetings', '+-u2 at 100', 'at 2,000', 'sum of E at 100', 'at 2,000', 'different roots at 2,000'], rows)]
H += ['<h2>7. Order of the chronons (6 chronons, 6 ticks, list shuffled, 300 trials)</h2>', table(['variant', 'final states differ'], [[k, v['differ']] for k, v in S['order_of_the_chronons'].items()])]
T = S['thirds_and_fifths']
rows = [[k, v['pairs'], d(v['products'])] + [d({a: b for a, b in v[g].items() if a in ('bound', 'returned', 'parted')}) + '; periods ' + d(v[g]['periods']) for g in ('link,A', 'link,B', 'plate,A', 'plate,B')] for k, v in T.items() if isinstance(v, dict)]
H += ['<h2>8. Thirds and fifths (pairs on one pixel, 600 ticks, own mirrors)</h2>', table(['family', 'pairs', 'products', 'link, A', 'link, B', 'plate, A', 'plate, B'], rows),
      f"<p>{E({k: v for k, v in T.items() if not isinstance(v, dict)})}</p>", f"<h2>9. Slow check of the engine</h2><p>{E(r['slow_check'])}</p>"]
open(os.path.join(HERE, 'dashboard.html'), 'w').write('\n'.join(H))
print('dashboard written', len('\n'.join(H)))
