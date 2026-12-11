"""run2133 driver: arms x seeds; results.json, progress.json, dashboard.html."""
import json, sys, time, os
import numpy as np
from net import grow, write_progress, HERE
from analyse import measure

SMALL = '--small' in sys.argv
EXTRA = '--extra' in sys.argv
SEEDS = [1, 2, 3]
if EXTRA:
    ARMS = [('X2', 256, 0, 15000, 80), ('X2', 128, 64, 15000, 80)]
    SEEDS = [1]
elif SMALL:
    ARMS = [('X1', 8, 0, 400, 50), ('X1', 8, 4, 400, 50), ('X2', 8, 0, 400, 200), ('X2', 32, 8, 400, 200), ('X1m', 64, 0, 400, 50)]
    SEEDS = [1]
else:
    # (rule, free roots (each with its opposite), bodies of four, max events, max ticks)
    ARMS = [('X1', 8, 0, 14000, 60), ('X1', 8, 4, 14000, 60),
            ('X2', 8, 0, 3000, 400), ('X2', 64, 0, 14000, 220), ('X2', 32, 16, 14000, 220),
            ('X1m', 64, 0, 2000, 60)]
TAG = '_small' if SMALL else '_extra' if EXTRA else ''
OUT = f'{HERE}/results{TAG}.json'


def dashboard(res, started, done):
    rows = []
    for k, r in res.items():
        if 'error' in r:
            rows.append(f'<tr><td>{k}</td><td colspan=9>{r["error"]}</td></tr>'); continue
        mm = r.get('mm') or []
        mmd = ', '.join(f'{m["median_d"]:.2f} (n {m["n_range"][0]}-{m["n_range"][1]})' for m in mm)
        bF = r['balance'].get('F', {})
        def bl(lbl):
            x = bF.get(lbl)
            return ' / '.join(f'{v:.3f}' for v in x['mean']) + f' [{x["count"]}]' if x else '-'
        rows.append(f'<tr><td>{k}</td><td>{r["ticks"]}</td><td>{r["events"]}</td><td>{r["per_tick"][-1]["live"]}</td>'
                    f'<td>{r.get("meetings_growth_per_tick", float("nan")):.3f}</td>'
                    f'<td>{r.get("fit_power_exponent", float("nan")):.2f} / {r.get("fit_exp_rate", float("nan")):.3f}</td>'
                    f'<td>{mmd}</td><td>{bl("seeded")}</td><td>{bl("found")}</td><td>{bl("chi")}</td><td>{bl("random_links")}</td></tr>')
    try:
        prog = json.load(open(f'{HERE}/progress.json'))['arms']
    except Exception:
        prog = {}
    ptxt = ''.join(f'<li>{k}: {v}</li>' for k, v in prog.items())
    html = (f'<!doctype html><meta http-equiv=refresh content=15><title>run2133</title>'
            f'<style>body{{font:14px system-ui;margin:2em}}td,th{{padding:2px 8px;text-align:right;border-bottom:1px solid #ddd}}</style>'
            f'<h2>run2133: a net grown from meetings: density, balance, dimension, light</h2>'
            f'<p>elapsed {(time.time() - started) / 60:.1f} min {"— done" if done else "— running"}</p>'
            f'<table><tr><th>arm</th><th>ticks</th><th>events</th><th>live chi</th><th>meetings growth / tick</th>'
            f'<th>|I| vs L: power exp. / exp. rate</th><th>Myrheim-Meyer d (median)</th>'
            f'<th>F-map D1/D2/D3/D4 seeded bodies</th><th>found bodies</th><th>per chi</th><th>random 8 links</th></tr>'
            + ''.join(rows) + f'</table><h3>progress</h3><ul>{ptxt}</ul>')
    open(f'{HERE}/dashboard{TAG}.html', 'w').write(html)


if __name__ == '__main__':
    started = time.time()
    res = {}
    for (rule, roots, nb, mx, mt) in ARMS:
        for seed in SEEDS:
            key = f'{rule}_r{roots}_b{nb}_s{seed}'
            t0 = time.time()
            try:
                G = grow(rule, roots, nb, seed, mx, mt, key)
                r = measure(G, key, np.random.default_rng(100 + seed),
                            n_samples=150 if SMALL else 500, light_samples=300 if SMALL else 1500)
                r['secs'] = round(time.time() - t0, 1)
                r['grow_secs'] = round(G['grow_secs'], 2)
            except Exception as ex:
                import traceback; traceback.print_exc()
                r = {'error': repr(ex)}
            res[key] = r
            write_progress(key, dict(stage='done', secs=round(time.time() - t0, 1)))
            json.dump(res, open(OUT, 'w'), indent=1, default=float)
            dashboard(res, started, False)
            print(key, 'done in', round(time.time() - t0, 1), 's', flush=True)
    dashboard(res, started, True)
