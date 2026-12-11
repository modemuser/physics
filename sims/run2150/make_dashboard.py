"""run2150: writes dashboard.html from progress.json and results.json (inlined; the page also re-reads progress.json when served)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
P = json.load(open(os.path.join(HERE, 'progress.json'))); R = json.load(open(os.path.join(HERE, 'results.json')))
tri = R['task5_plate_picture']['triangle_0']
small = dict(K=R['task1_K']['basis_a_x'], gram=R['task1_K']['gram'], gramE=R['task1_K']['gram_E8_part'], gramL=R['task1_K']['gram_link_part'],
             rel=tri['relative_plate_picture_first_13_ticks'], T=tri['centre_T_by_tick'],
             near=[[r['box'], r['min_abs_c_plus'], r['ticks_to_1_10_100_links_formula'][0]] for r in R['task4_near_misses']['same_root_two_pixels_by_box']],
             sizes=R['task2_norm2_vectors']['enumerations'])
html = """<!doctype html><meta charset='utf-8'><title>run2150: sets of chronons that hold together</title>
<style>body{font:14px system-ui;margin:2em;max-width:1100px}td,th{padding:2px 10px;border-bottom:1px solid #ddd;vertical-align:top;text-align:left}
svg{border:1px solid #ccc;margin:4px}h2{margin-top:1.4em}</style>
<h1>run2150: which sets of chronons hold together under E12's own tick</h1>
<p id=state></p><table id=prog></table>
<h2>K = ker(W<sub>12</sub><sup>2</sup> + W<sub>12</sub> + 1)</h2><pre id=K></pre>
<h2>The set of three on the plate, ticks 0 to 11 (relative to its first member), layouts (i), (ii), (iii)</h2><div id=plate></div>
<h2>Lattice time T of the set's centre, ticks 0 to 60 (log scale)</h2><div id=T></div>
<h2>Near misses: same root at two pixels, smallest |c+| in a box of half-side L</h2><table id=near></table>
<h2>Norm-2 vectors of E12's lattice by the size of the set they are in</h2><pre id=sizes></pre>
<script>
const P0 = __P__, S = __S__;
function show(P){document.getElementById('state').textContent = 'started ' + P.started + (P.done ? '; done' : '; running');
 document.getElementById('prog').innerHTML = '<tr><th>s</th><th>stage</th><th>what came out</th></tr>' + P.stages.map(s => `<tr><td>${s.secs}</td><td>${s.stage}</td><td>${s.info}</td></tr>`).join('');}
show(P0); fetch('progress.json').then(r => r.json()).then(show).catch(() => {});
document.getElementById('K').textContent = 'basis (a; x): ' + JSON.stringify(S.K) + '\\nGram ' + JSON.stringify(S.gram) + ' = E8 part ' + JSON.stringify(S.gramE) + ' + link part ' + JSON.stringify(S.gramL);
let h = '';
for (const L of ['i', 'ii', 'iii']) { h += `<div><b>(${L})</b> `;
 for (let t = 0; t < 12; t++) { const pts = S.rel[L][t]; let s = `<svg width=78 height=78 viewBox='-3.5 -3.5 7 7'>`;
  for (let a = -3; a <= 3; a++) for (let b = -3; b <= 3; b++) s += `<circle cx=${a} cy=${b} r=.06 fill='#bbb'/>`;
  s += `<polygon points='${pts.map(p => p[0] + ',' + (-p[1])).join(' ')}' fill='none' stroke='#888' stroke-width=.08 />`;
  pts.forEach((p, i) => s += `<circle cx=${p[0]} cy=${-p[1]} r=.32 fill='${['#c33', '#36c', '#393'][i]}'/>`);
  s += `<text x=-3.3 y=-2.6 font-size=.9>${t}</text></svg>`; h += s; }
 h += '</div>'; }
document.getElementById('plate').innerHTML = h;
let s = `<svg width=640 height=200 viewBox='0 0 640 200'>`; const mx = Math.log10(S.T[60]);
s += `<polyline fill='none' stroke='#36c' stroke-width=2 points='${S.T.map((v, t) => (10 + t * 10) + ',' + (190 - 180 * Math.max(0, Math.log10(Math.max(v, 1))) / mx)).join(' ')}'/></svg>`;
document.getElementById('T').innerHTML = s + ` T(60) = ${S.T[60].toExponential(3)}`;
document.getElementById('near').innerHTML = '<tr><th>L</th><th>min |c+|</th><th>ticks until the growing part is one link</th></tr>' + S.near.map(r => `<tr><td>${r[0]}</td><td>${r[1].toExponential(2)}</td><td>${r[2].toFixed(1)}</td></tr>`).join('');
document.getElementById('sizes').textContent = JSON.stringify(S.sizes, null, 1);
</script>"""
open(os.path.join(HERE, 'dashboard.html'), 'w').write(html.replace('__P__', json.dumps(P)).replace('__S__', json.dumps(small)))
print('dashboard written')
