"""tables for the lab notes from boost.json (EIH, D2, and the static metric without its time change, labelled 'static' in that file)
and boost_static2123.json (run2123's rule)."""
import json
rows = json.load(open('boost.json'))
for r in rows:
    if r['rule'] == 'static': r['rule'] = 'static_nodt'
rows += json.load(open('boost_static2123.json'))
print("| rule | eps | q | V | Delta/prec (+- noise) | Delta/(prec V^2) | max |rel_b - rel|/a | orbits |")
print("|---|---|---|---|---|---|---|---|")
for r in rows:
    if r.get('blew_up'): print(f"| {r['rule']} | {r['eps']} | {r['q']} | {r['V']} | blew up | | | {r['n_orbits']} |"); continue
    print(f"| {r['rule']} | {r['eps']} | {r['q']} | {r['V']} | {r['Delta_rel']:+.3e} (+- {r['Delta_noise']:.1e}) | {r['Delta_rel']/r['V']**2:+.2f} | {r['dev_rel_max']:.2e} | {r['n_orbits']} |")
