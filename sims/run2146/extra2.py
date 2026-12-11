"""run2146, third part (after extra.py showed R3 pairs of class (0, 0) whose centre moves):
(1) R3: the centre of a bounded pair with meetings: displacement of x_a + x_b per 60 ticks, by class, against the free sum's.
(2) R3, layout (ii): threes and fours with UNEQUAL classes that return to themselves: what they are."""
import sys, os, json
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from collections import Counter
import run as m

o = {}
A, B = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
A, B = A.ravel(), B.ravel()
r0 = np.stack([A, B], 1)
x0 = np.zeros((len(A), 2, 2), np.int32)
for lay in ('ii', 'i'):
    cnt = Counter(); ex = {}
    for ph in range(4):
        S = m.run(m.new_state(x0, r0, ph), lay, 'R3', 600, acc=False)
        c0 = m.cls(r0, ph)
        pm = (S['ret'] > 0) & (S['nmeet_ret'] > 0)
        idx = np.nonzero(pm)[0]
        P = S['ret'][pm]; cd = S['cdisp_ret'][pm]
        for i, p, d, cl, n, mx in zip(idx.tolist(), P.tolist(), cd.tolist(), c0[pm].tolist(), S['nmeet_ret'][pm].tolist(), S['maxd'][pm].tolist()):
            per60 = (d[0] * 60 / p, d[1] * 60 / p)
            key = f"classes {tuple(cl)}: sum moves {per60} per 60 ticks (free: {(-15 * sum(cl),) * 2 if lay == 'ii' else (0, 0)})"
            cnt[key] += 1
            if key not in ex or (p, mx) < (ex[key]['period'], ex[key]['largest separation L1']):
                ex[key] = {'period': p, 'largest separation L1': mx, 'meetings per period': n, 'phase': ph,
                           'a': [int(v) for v in m.R[A[i]]], 'b': [int(v) for v in m.R[B[i]]], 'index': [int(A[i]), int(B[i])],
                           'day sums': [int(m.DAYSUM[A[i]]), int(m.DAYSUM[B[i]])]}
    o[f'R3 ({lay}) same pixel, periodic with meetings'] = {k: {'pairs': v, 'smallest': ex[k]} for k, v in sorted(cnt.items())}

rng = np.random.default_rng(21462)
for K, n in ((3, 40000), (4, 40000)):
    rr = rng.integers(0, 240, (n, K))
    for start in ('one pixel', 'block'):
        xx = np.zeros((n, K, 2), np.int32)
        if start == 'block':
            xx[:] = np.array([[0, 0], [1, 0], [0, 1], [1, 1]], np.int32)[:K]
        cases = []; tot = Counter()
        for ph in range(4):
            S = m.run(m.new_state(xx, rr, ph), 'ii', 'R3', 1200, acc=False)
            c0 = m.cls(rr, ph)
            hit = (S['ret'] > 0) & (S['fret'] == 0)
            tot['sets x phases'] += n; tot['returned'] += int((S['ret'] > 0).sum()); tot['free periodic'] += int((S['fret'] > 0).sum())
            tot['returned though the classes differ'] += int(hit.sum())
            for i in np.nonzero(hit)[0]:
                cases.append({'phase': ph, 'classes': c0[i].tolist(), 'period': int(S['ret'][i]), 'meetings per period': int(S['nmeet_ret'][i]),
                              'largest diameter L1': int(S['maxd'][i]), 'sum moved per period': S['cdisp_ret'][i].tolist(),
                              'roots': [[int(v) for v in m.R[j]] for j in rr[i]], 'index': rr[i].tolist(),
                              'products': [int(m.PROD[rr[i][p], rr[i][q]]) for p in range(K) for q in range(p + 1, K)]})
        tot['class patterns of those'] = dict(Counter(str(sorted(c['classes'])) for c in cases))
        o[f'R3 (ii), {K} random roots, {start}'] = {'counts': dict(tot), 'cases': sorted(cases, key=lambda c: (c['period'], c['largest diameter L1']))[:6]}
json.dump(o, open(os.path.join(HERE, 'results_extra2.json'), 'w'), indent=1)
for k, v in o.items():
    print(k)
    if 'counts' in v:
        print('  ', v['counts']); [print('    ', {kk: vv for kk, vv in c.items() if kk != 'roots'}) for c in v['cases'][:4]]
    else:
        for kk, vv in v.items():
            print('  ', kk, vv['pairs'], {a: b for a, b in vv['smallest'].items() if a in ('period', 'largest separation L1', 'meetings per period', 'index')})
