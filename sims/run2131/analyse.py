import json, numpy as np, glob
A = json.load(open('resA.json'))
print('Part A orbits (e = 0.3, ell = 0.02 a unless said; adv = periastron advance per orbit, rad; 6pi = 6 pi M/(a(1-e^2)))')
for eps in (0.01, 0.005):
    rows = [r for r in A['orbits'] if r['eps'] == eps]
    ref = [r for r in rows if r['K'] == 'inf' and r['ell'] == 0.02][0]['adv']
    print(f'eps = {eps}: 6pi = {rows[0]["pred_6pi"]:.6f}')
    print('| K | K phi(a) | n peri | adv/6pi | sd/6pi | (adv - adv_inf)/6pi | E span | L span (rel) |')
    for r in rows:
        lab = ('point field' if r['point'] else f"inf, ell={r['ell']}a") if r['K'] == 'inf' else r['K']
        kp = '' if r['K'] == 'inf' else '%.1f' % (r['K'] * eps / 2)
        if r['adv'] is None: print(f'| {lab} | {kp} | 0 | (no periastron) | | | | |'); continue
        print(f"| {lab} | {kp} | {r['n_peri']} | {r['adv']/r['pred_6pi']:.5f} | {(r['adv_sd'] or 0)/r['pred_6pi']:.2e} | {(r['adv']-ref)/r['pred_6pi']:+.2e} | {r['E_span']:.2e} | {r['L_span_rel']:.2e} |")
print('\nNewton\'s fall r0 = a -> a/2 from rest (t_N = Newton\'s time)')
for f in A['fall']:
    print(f"eps={f['eps']} K={f['K']}{' point' if f['point'] else ''}: t/t_N = {f['t_fall']/f['t_newton']:.6f}")
B = []
for fn in glob.glob('resB_*.json'): B += json.load(open(fn))
if B:
    print('\nPart B orbits (e = 0.3)')
    print('| eps | q | rule | adv | adv/EIH | adv/D2 | c_eff | D_P (per orbit, mu v_N) |')
    for eps in (0.01, 0.005):
        for q in (0.25, 1.0):
            g = {r['rule']: r for r in B if r['eps'] == eps and r['q'] == q}
            for name in ('EIH', 'D2', 'Bu', 'Bphi', 'BphiN'):
                if name not in g: continue
                r = g[name]; ce = 2 * (r['adv'] - g['Bu']['adv']) / (g['D2']['adv'] - g['Bu']['adv']) if 'Bu' in g and 'D2' in g else float('nan')
                print(f"| {eps} | {q} | {name} | {r['adv']:.6f} | {r['adv']/g['EIH']['adv'] if 'EIH' in g else float('nan'):.4f} | {r['adv']/g['D2']['adv'] if 'D2' in g else float('nan'):.4f} | {ce:.3f} | {r['D_P']:.2e} |")
