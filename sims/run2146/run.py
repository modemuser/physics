"""run2146: what holds a body together on the plate?  (CRY-1818; notes/PLATE-PLAN.md, the question marks.)

Exact integers.  An empty, unbounded plate Z^2; each chronon is a root of E8 at a pixel; run 2139's dots-only hop

    (x, a) -> (x + g(a) pi(n_j), W a),   g(a) = <W a, theta>,   j = 1 + (t mod 4),   layouts (i), (ii) of run 2139;

then, when EXACTLY two chronons are on one pixel, they meet, both at once (order hop, then meeting; none at the start:
the order of src/python/physics/engine.py, re-coded here on src/python/physics/).  Meeting rules (all PUT-INS of the discussion):
  R1  passing the bit: if <a,theta> = -<b,theta> = g = +-1 (a, b the roots after the hop), (a, b) -> (s_theta a, s_theta b)
      = (a - g theta, b + g theta).  Keeps a + b.
  R2  both reflected in a root c orthogonal to a + b: product +1: c = a - b, the exchange (same plate history as none);
      product -1: 27 candidates, none singled out: tabled, not run.
  R3  (a, b) -> (-b, -a) for product -1 (reflection in a + b).  Does not keep the sum.
Each trajectory carries a free copy (no meetings) of the same start, stepped beside it.
"""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from collections import Counter, defaultdict
from itertools import combinations
from physics import e8, tick

T0 = time.time()
RES = {}
PROG = {'started': time.strftime('%H:%M:%S'), 'stages': []}


def progress(stage, info, done=False):
    PROG['stages'].append({'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info})
    PROG['done'] = done
    json.dump(PROG, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
    rows = ''.join(f"<tr><td>{s['secs']}</td><td>{s['stage']}</td><td>{s['info']}</td></tr>" for s in PROG['stages'])
    html = (f"<!doctype html><meta charset='utf-8'>{'' if done else '<meta http-equiv=refresh content=2>'}"
            "<title>run2146: what holds a body together</title><style>body{font:14px system-ui;margin:2em}td{padding:2px 10px;"
            "border-bottom:1px solid #ddd;vertical-align:top}</style>"
            f"<h2>run2146: what holds a body together on the plate ({'finished' if done else 'running'})</h2>"
            f"<p>started {PROG['started']}; {round(time.time() - T0, 1)} s so far. The hop of run 2139 with meetings R1 "
            "(passing the bit), R3 (reflection in the sum) and no meeting, pairs, threes and fours. "
            "Details: lab_notes.md, results.json; the same rows are in progress.json.</p>"
            f"<table><tr><th>s</th><th>stage</th><th>what came out</th></tr>{rows}</table>")
    open(os.path.join(HERE, 'dashboard.html'), 'w').write(html)
    print(f"[{time.time() - T0:7.1f}s] {stage}: {info}", flush=True)


# ---- tables (as src/python/physics/engine.py, from physics/) ---------------------------------------------------------------------
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
Wm = tick.tick_matrix()
WPERM = np.array([e8.INDEX[tuple(int(v) for v in Wm @ R[i])] for i in range(240)], dtype=np.int16)
THETA = int(e8.INDEX[tuple(e8.THETA)])
PROD = (R @ C @ R.T).astype(np.int32)
BIT = PROD[:, THETA].copy()                                   # <a, theta>
HOP = BIT[WPERM].astype(np.int32)                             # g(a) = <W a, theta>
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
SIGMA = (R @ C @ U2).astype(np.int32)
NEG = np.array([e8.INDEX[tuple(int(-v) for v in r)] for r in R], dtype=np.int16)
STH = np.array([e8.INDEX[tuple(int(v) for v in R[a] - BIT[a] * R[THETA])] for a in range(240)], dtype=np.int16)  # s_theta
DAYSUM = np.array([tick.day_sum(r) for r in e8.ROOTS], dtype=np.int32)
LAYOUTS = {'i': np.array([[1, 0], [0, 1], [-1, 0], [0, -1]], dtype=np.int32),
           'ii': np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int32)}
assert (R[WPERM[np.nonzero((R == U2).all(1))[0][0]]] == -U2).all() and PROD[THETA].max() == 2
assert Counter(SIGMA.tolist()) == {0: 126, 1: 56, -1: 56, 2: 1, -2: 1}
z = np.load(os.path.join(HERE, '..', 'run2139', 'hop_paths.npz'))
RES['run2139_files'] = {k: list(z[k].shape) for k in z.files}


# ---- the simulator ---------------------------------------------------------------------------------------------------
def diam(x):
    K = x.shape[1]
    d = np.zeros(x.shape[0], dtype=np.int32)
    for i, j in combinations(range(K), 2):
        np.maximum(d, np.abs(x[:, i] - x[:, j]).sum(1), out=d)
    return d


def new_state(x, r, t0):
    x = np.ascontiguousarray(x, dtype=np.int32); r = np.ascontiguousarray(r, dtype=np.int16)
    N, K = r.shape
    return dict(x=x.copy(), r=r.copy(), xf=x.copy(), rf=r.copy(), t=t0, t0=t0, rel0=(x - x[:, :1]).copy(), r0=r.copy(),
                xs0=x.sum(1), ret=np.zeros(N, np.int32), fret=np.zeros(N, np.int32), nmeet=np.zeros(N, np.int32),
                nmeet_ret=np.zeros(N, np.int32), nsame=np.zeros(N, np.int32), maxd=diam(x), accd=np.zeros(N, np.int64),
                accf=np.zeros(N, np.int64), lastmeet=np.full(N, -1, np.int32), cbad=np.zeros(N, bool),
                T=np.zeros((N, K), np.int32), T_ret=np.zeros((N, K), np.int32), cdisp_ret=np.zeros((N, 2), np.int32),
                dprev=diam(x), dnow=diam(x), fmaxd=diam(x), id=np.arange(N))


def sub_state(S, keep):
    return {k: (v[keep] if isinstance(v, np.ndarray) else v) for k, v in S.items()}


def run(S, lay, rule, nticks, acc=True):
    L = LAYOUTS[lay]
    x, r, xf, rf = S['x'], S['r'], S['xf'], S['rf']
    N, K = r.shape
    pairs = list(combinations(range(K), 2))
    for _ in range(nticks):
        d = L[S['t'] % 4]
        g = HOP[r]
        x += g[:, :, None] * d
        S['T'] += g
        r = WPERM[r]
        xf += HOP[rf][:, :, None] * d
        rf = WPERM[rf]
        S['t'] += 1
        if rule != 'free':
            same = {p: (x[:, p[0]] == x[:, p[1]]).all(1) for p in pairs}
            if K > 2:
                occ = np.zeros((N, K), np.int8)
                for (i, j), s in same.items():
                    occ[:, i] += s; occ[:, j] += s
            old = r.copy()
            for (i, j), s in same.items():
                if K > 2:
                    s = s & (occ[:, i] == 1) & (occ[:, j] == 1)          # exactly two on the pixel
                if not s.any():
                    continue
                S['nsame'] += s
                a, b = old[:, i], old[:, j]
                if rule == 'R1':
                    m = s & (BIT[a] + BIT[b] == 0) & (np.abs(BIT[a]) == 1)
                    r[m, i], r[m, j] = STH[a[m]], STH[b[m]]
                elif rule == 'R3':
                    m = s & (PROD[a, b] == -1)
                    r[m, i], r[m, j] = NEG[b[m]], NEG[a[m]]
                S['nmeet'] += m
                S['lastmeet'][m] = S['t']
        dd = diam(x)
        np.maximum(S['maxd'], dd, out=S['maxd'])
        df = diam(xf)
        np.maximum(S['fmaxd'], df, out=S['fmaxd'])
        if acc:
            S['accd'] += dd; S['accf'] += df
        S['cbad'] |= (x.sum(1) != xf.sum(1)).any(1)
        if (S['t'] - S['t0']) % 4 == 0:
            eq = (S['ret'] == 0) & (r == S['r0']).all(1) & ((x - x[:, :1]) == S['rel0']).all((1, 2))
            if eq.any():
                S['ret'][eq] = S['t'] - S['t0']
                S['nmeet_ret'][eq] = S['nmeet'][eq]
                S['T_ret'][eq] = S['T'][eq]
                S['cdisp_ret'][eq] = x[eq].sum(1) - S['xs0'][eq]
            if S['t'] - S['t0'] == 60:
                S['fret'] = ((rf == S['r0']).all(1) & ((xf - xf[:, :1]) == S['rel0']).all((1, 2))).astype(np.int32) * 60
        if (S['t'] - S['t0']) % 60 == 0:
            S['dprev'], S['dnow'] = S['dnow'], dd.copy()
    S['x'], S['r'], S['xf'], S['rf'] = x, r, xf, rf
    return S


def cls(r, t):
    """Drift class: (-1)^t <root, u2>; the drift per 60 ticks in layout (ii) is -15 times it along (1, 1)."""
    s = SIGMA[r]
    return -s if t % 2 else s


def resolve(S, lay, rule, cap=6000):
    """After the first 600 ticks: 1 periodic (returned), 2 separating for good, 0 not decided by `cap` ticks."""
    N = len(S['ret'])
    out = np.zeros(N, np.int8); per = S['ret'].copy(); nm = S['nmeet_ret'].copy(); mx = S['maxd'].copy()
    Tret = S['T_ret'].copy(); cd = S['cdisp_ret'].copy(); endcls = np.zeros(S['r'].shape, np.int8)

    def mark(S):
        idx = S['id']
        retd = S['ret'] > 0
        out[idx[retd]] = 1; per[idx[retd]] = S['ret'][retd]; nm[idx[retd]] = S['nmeet_ret'][retd]
        Tret[idx[retd]] = S['T_ret'][retd]; cd[idx[retd]] = S['cdisp_ret'][retd]
        mx[idx] = S['maxd']
        c = cls(S['r'], S['t'])
        apart = (c.max(1) != c.min(1)) & (S['lastmeet'] < S['t'] - 300) & (S['dnow'] > S['dprev']) & (S['dprev'] > 40)
        if S['r'].shape[1] > 2:                                             # every pair of the set must be clear
            apart &= False
        esc = apart & ~retd
        out[idx[esc]] = 2
        endcls[idx[esc]] = c[esc]
        return ~retd & ~esc

    open_ = mark(S)
    while open_.any() and S['t'] - S['t0'] < cap:
        S = sub_state(S, open_)
        S = run(S, lay, rule, 600, acc=False)
        open_ = mark(S)
    return out, per, nm, mx, Tret, cd, endcls


# ---- 0. the rules on the roots (exact, static) -----------------------------------------------------------------------
def static_rules():
    o = {}
    # R1
    m = (BIT[:, None] + BIT[None, :] == 0) & (np.abs(BIT)[:, None] == 1)
    o['R1_ordered_pairs_that_turn'] = int(m.sum())
    o['R1_by_product'] = {int(k): int(v) for k, v in sorted(Counter(PROD[m].tolist()).items())}
    assert (STH[STH] == np.arange(240)).all()
    assert all((R[STH[a]] + R[STH[b]] == R[a] + R[b]).all() for a, b in zip(*np.nonzero(m)))
    assert (m[STH][:, STH] == m).all()                                  # same condition after: an involution
    ds = Counter()
    for a, b in zip(*np.nonzero(m)):
        ds[(int(SIGMA[a]), int(SIGMA[b]), int(SIGMA[STH[a]]), int(SIGMA[STH[b]]))] += 1
    o['R1_classes_in_out'] = {str(k): v for k, v in sorted(ds.items())}
    o['R1_change_of_class'] = 'sigma_a -> sigma_a - g, sigma_b -> sigma_b + g, g = <a,theta>; <theta,u2> = %d' % int(SIGMA[THETA])
    assert all(SIGMA[STH[a]] == SIGMA[a] - BIT[a] * SIGMA[THETA] for a in range(240))
    # R2, product +1: reflection in a - b is the exchange
    ok = True
    for a, b in zip(*np.nonzero(PROD == 1)):
        c = R[a] - R[b]
        assert int(c @ C @ (R[a] + R[b])) == 0 and int(c @ C @ c) == 2
        ok &= (R[a] - int(R[a] @ C @ c) * c == R[b]).all() and (R[b] - int(R[b] @ C @ c) * c == R[a]).all()
    o['R2_plus1_is_exchange'] = bool(ok); o['R2_plus1_ordered_pairs'] = int((PROD == 1).sum())
    # R2, product -1: candidates
    ncand = Counter(); th_in = 0; wth = Counter(); eq = Counter(); splits = Counter()
    for a, b in zip(*np.nonzero(PROD == -1)):
        s = e8.INDEX[tuple(int(v) for v in R[a] + R[b])]
        cand = np.nonzero((PROD[:, s] == 0) & (np.abs(PROD[:, a]) == 1))[0]
        assert (PROD[cand, b] == -PROD[cand, a]).all()
        ncand[len(cand)] += 1
        th_in += int(THETA in cand or NEG[THETA] in cand)
        outs = set()
        nequal = 0
        for c in cand[PROD[cand, a] == 1]:                              # one of each +-c
            a2 = e8.INDEX[tuple(int(v) for v in R[a] - R[c])]; b2 = e8.INDEX[tuple(int(v) for v in R[b] + R[c])]
            assert PROD[a2, b2] == -1 and (R[a2] + R[b2] == R[s]).all()
            outs.add(frozenset((a2, b2)))
            nequal += int(SIGMA[a2] == SIGMA[b2])
        splits[len(outs)] += 1
        eq[(int(SIGMA[a]), int(SIGMA[b]), nequal)] += 1
        cs = set(int(c) for c in cand)
        k = [kk for kk in range(30) if WPOWT[kk] in cs]
        wth[len(k)] += 1
    o['R2_minus1_ordered_pairs'] = int((PROD == -1).sum())
    o['R2_minus1_candidate_roots_c'] = {int(k): v for k, v in ncand.items()}
    o['R2_minus1_distinct_outcomes_up_to_sign_of_c'] = {int(k): v for k, v in splits.items()}
    o['R2_minus1_pairs_where_theta_is_a_candidate'] = th_in
    o['R2_minus1_number_of_tick_images_of_theta_among_candidates'] = {int(k): v for k, v in sorted(wth.items())}
    o['R2_minus1_(sigma_a,sigma_b,number of the 27 outcomes with equal classes)'] = {str(k): v for k, v in sorted(eq.items())}
    # splittings of a root into two roots
    o['ways_to_split_a_root_into_two_roots_unordered'] = int((PROD[:, 0] == 1).sum() // 2)
    # R3
    m3 = PROD == -1
    o['R3_ordered_pairs_that_turn'] = int(m3.sum())
    assert all(PROD[NEG[b], NEG[a]] == -1 for a, b in zip(*np.nonzero(m3)))
    # fours with all products -1
    n3 = sum(1 for a, b in zip(*np.nonzero(m3)) if a < b for c in np.nonzero(m3[a] & m3[b])[0] if c > b)
    n4 = sum(1 for a, b in zip(*np.nonzero(m3)) if a < b for c in np.nonzero(m3[a] & m3[b])[0] if c > b
             for d in np.nonzero(m3[a] & m3[b] & m3[c])[0])
    o['threes_all_products_minus1'] = n3; o['fours_all_products_minus1'] = n4
    return o


WPOWT = [THETA]
for _ in range(29):
    WPOWT.append(int(WPERM[WPOWT[-1]]))


# ---- 1. pairs --------------------------------------------------------------------------------------------------------
def pairs_stage():
    A, B = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
    A, B = A.ravel(), B.ravel()
    r0 = np.stack([A, B], 1)
    OFFS = [((0, 0), 'same'), ((1, 0), 'nbr'), ((0, 1), 'nbr')]
    tab = defaultdict(Counter)            # (rule, lay, offtype) -> Counter of (sa, sb, key)
    summ = defaultdict(Counter)
    perh = defaultdict(Counter); meeth = defaultdict(Counter); endc = defaultdict(Counter)
    bound_by = defaultdict(list); freed = defaultdict(list); best_meeting = defaultdict(list)
    attract = defaultdict(lambda: np.zeros(6))
    checks = Counter()
    for lay in ('i', 'ii'):
        for ph in range(4):
            for off, ot in OFFS:
                x0 = np.zeros((len(A), 2, 2), np.int32); x0[:, 1] = off
                c0 = cls(r0, ph)
                for rule in ('R1', 'R3'):
                    S = run(new_state(x0, r0, ph), lay, rule, 600)
                    accd, accf, nmeet600, cbad, fret, fmaxd = S['accd'], S['accf'], S['nmeet'].copy(), S['cbad'], S['fret'], S['fmaxd']
                    d600, f600 = diam(S['x']), diam(S['xf'])
                    out, per, nm, mx, Tret, cd, endcls = resolve(S, lay, rule)
                    key = (rule, lay, ot)
                    fper = fret > 0
                    # checks
                    checks[f'{rule}:centre differs from the free pair at some tick'] += int(cbad.sum())
                    checks[f'{rule}:trajectories'] += len(A)
                    checks[f'{lay}:free pairs periodic(60)'] += int(fper.sum()) if rule == 'R1' else 0
                    checks[f'{lay}:free pairs periodic(60) with equal classes'] += int((fper & (c0[:, 0] == c0[:, 1])).sum()) if rule == 'R1' else 0
                    checks[f'{lay}:free pairs with equal classes'] += int((c0[:, 0] == c0[:, 1]).sum()) if rule == 'R1' else 0
                    checks[f'{lay}:free bounded pairs, largest separation (L1)'] = max(checks[f'{lay}:free bounded pairs, largest separation (L1)'], int(fmaxd[fper].max()))
                    for nme, msk in (('periodic', out == 1), ('separating', out == 2), ('undecided', out == 0),
                                     ('free_periodic', fper), ('bound_by_meetings', (out == 1) & ~fper),
                                     ('freed_by_meetings', (out == 2) & fper), ('turned_in_600', nmeet600 > 0),
                                     ('periodic_with_meetings', (out == 1) & (nm > 0))):
                        summ[key][nme] += int(msk.sum())
                        u, cnt = np.unique(c0[msk] + 2, axis=0, return_counts=True)
                        for (sa, sb), n in zip(u, cnt):
                            tab[key][(int(sa) - 2, int(sb) - 2, nme)] += int(n)
                    summ[key]['all'] += len(A)
                    u, cnt = np.unique(c0 + 2, axis=0, return_counts=True)
                    for (sa, sb), n in zip(u, cnt):
                        tab[key][(int(sa) - 2, int(sb) - 2, 'all')] += int(n)
                    pm = (out == 1) & (nm > 0)
                    for p, n in zip(*np.unique(per[pm], return_counts=True)):
                        perh[key][int(p)] += int(n)
                    for p, n in zip(*np.unique(per[out == 1], return_counts=True)):
                        perh[key + ('all periodic',)][int(p)] += int(n)
                    for p, n in zip(*np.unique(nm[pm], return_counts=True)):
                        meeth[key][int(p)] += int(n)
                    e = out == 2
                    u, cnt = np.unique(np.concatenate([c0[e] + 2, endcls[e] + 2], 1), axis=0, return_counts=True)
                    for row, n in zip(u, cnt):
                        endc[key][str(tuple(int(v) - 2 for v in row))] += int(n)
                    # (b) the clock of a bounded pair with meetings
                    if pm.any():
                        P = per[pm]; a0, b0 = A[pm], B[pm]
                        fsum = DAYSUM[a0] + DAYSUM[b0]
                        checks[f'{rule}:{lay}:periodic with meetings'] += int(pm.sum())
                        checks[f'{rule}:{lay}:..period a multiple of 60'] += int((P % 60 == 0).sum())
                        Tp = Tret[pm].sum(1)
                        checks[f'{rule}:{lay}:..pair T per period = (P/60) 2 f(a+b)'] += int((Tp * 60 == P * 2 * fsum).sum())
                        checks[f'{rule}:{lay}:..each member T per period = (P/60) 2 f(own start root)'] += int(
                            ((Tret[pm][:, 0] * 60 == P * 2 * DAYSUM[a0]) & (Tret[pm][:, 1] * 60 == P * 2 * DAYSUM[b0])).sum())
                        sg = (c0[pm].sum(1))
                        want = (-15 * sg * P // 60) if lay == 'ii' else 0 * sg
                        checks[f'{rule}:{lay}:..centre moves per period as one stream of class sigma_a+sigma_b (x2)'] += int(
                            ((cd[pm][:, 0] == want) & (cd[pm][:, 1] == want)).sum())
                        for pr_, n in zip(*np.unique(PROD[a0, b0], return_counts=True)):
                            checks[f'{rule}:{lay}:..start product {int(pr_)}'] += int(n)
                        order = np.lexsort((mx[pm], P))[:5]
                        idx = np.nonzero(pm)[0][order]
                        best_meeting[(rule, lay)] += [(int(per[i]), int(mx[i]), int(nm[i]), ph, off, int(A[i]), int(B[i])) for i in idx]
                    for nme, msk, store in (('bound', (out == 1) & ~fper, bound_by), ('freed', (out == 2) & fper, freed)):
                        if msk.any():
                            idx = np.nonzero(msk)[0]
                            order = np.lexsort((mx[idx], per[idx]))[:5]
                            store[(rule, lay)] += [(int(per[i]), int(mx[i]), int(nm[i]), ph, off, int(A[i]), int(B[i])) for i in idx[order]]
                    # (d) attraction: pairs that turned at least once in 600 ticks; with and without meetings
                    t = nmeet600 > 0
                    for tag, msk in (('all', t), ('both bounded', t & (out == 1) & fper)):
                        v = attract[(rule, lay, tag)]
                        v += [msk.sum(), accd[msk].sum(), accf[msk].sum(), (accd[msk] < accf[msk]).sum(),
                              (accd[msk] > accf[msk]).sum(), (d600[msk].astype(np.int64) - f600[msk]).sum()]
            progress(f'pairs, layout ({lay}), phase {ph}',
                     '; '.join(f"{k[0]} {k[2]}: periodic {v['periodic']}, separating {v['separating']}, undecided {v['undecided']}, "
                               f"bound by meetings {v['bound_by_meetings']}, freed {v['freed_by_meetings']}"
                               for k, v in sorted(summ.items()) if k[1] == lay))
    o = {'summary': {str(k): dict(v) for k, v in sorted(summ.items())},
         'by_class': {str(k): {str(kk): vv for kk, vv in sorted(v.items())} for k, v in sorted(tab.items())},
         'periods_of_periodic_pairs_with_meetings': {str(k): dict(sorted(v.items())) for k, v in sorted(perh.items(), key=str)},
         'meetings_per_period': {str(k): dict(sorted(v.items())) for k, v in sorted(meeth.items())},
         'separating: (class a, class b at start, class a, class b at the end)': {str(k): dict(v) for k, v in sorted(endc.items())},
         'checks': dict(checks)}

    def describe(lst):
        lst = sorted(set(lst))[:6]
        return [{'period': p, 'largest separation L1': m, 'meetings per period': n, 'phase': ph, 'offset of b': list(off),
                 'a': [int(v) for v in R[a]], 'b': [int(v) for v in R[b]], 'product': int(PROD[a, b]),
                 'sigma': [int(SIGMA[a]), int(SIGMA[b])], 'class at start': [int(v) for v in cls(np.array([a, b]), ph)],
                 'a+b norm': int((R[a] + R[b]) @ C @ (R[a] + R[b])), 'day sums': [int(DAYSUM[a]), int(DAYSUM[b])],
                 'index': [a, b]} for p, m, n, ph, off, a, b in lst]
    o['smallest_bound_by_meetings'] = {str(k): describe(v) for k, v in bound_by.items()}
    o['smallest_freed_by_meetings'] = {str(k): describe(v) for k, v in freed.items()}
    o['smallest_periodic_with_meetings'] = {str(k): describe(v) for k, v in best_meeting.items()}
    o['attraction'] = {str(k): {'pairs': int(v[0]), 'mean separation over 600 ticks, with meetings': float(v[1] / max(v[0], 1) / 600),
                                'the same starts without meetings': float(v[2] / max(v[0], 1) / 600),
                                'pairs closer with meetings': int(v[3]), 'pairs farther with meetings': int(v[4]),
                                'mean (sep with - sep without) at tick 600': float(v[5] / max(v[0], 1))}
                       for k, v in sorted(attract.items())}
    return o


# ---- 2. threes and fours ---------------------------------------------------------------------------------------------
def cliques8():
    """Sets of 8 mutually meetable chronons: classes +-a (120) with every pair's product odd."""
    reps = [a for a in range(240) if a < NEG[a]]
    n = len(reps)
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and abs(PROD[reps[i], reps[j]]) == 1:
                adj[i] |= 1 << j
    counts = Counter(); found = []

    # count maximal cliques by size: a clique reached with no larger-index extension is maximal iff no vertex at all extends it
    def ext2(cl, cand, com):
        if com == 0:
            counts[len(cl)] += 1
            if len(cl) == 8:
                found.append(tuple(reps[v] for v in cl))
            return
        c = cand
        while c:
            v = (c & -c).bit_length() - 1
            c &= c - 1
            ext2(cl + [v], cand & adj[v] & ~((1 << (v + 1)) - 1), com & adj[v])
    ext2([], (1 << n) - 1, (1 << n) - 1)
    return counts, found


def sets_stage():
    rng = np.random.default_rng(2146)
    o = {}
    counts, found = cliques8()
    o['maximal sets of mutually meetable chronons (classes +-a), by size'] = {int(k): v for k, v in sorted(counts.items())}
    progress('sets of mutually meetable chronons', str(o['maximal sets of mutually meetable chronons (classes +-a), by size']))
    n = 2000
    sets = {}
    f = np.array(found)
    pick = f[rng.integers(0, len(f), n)]
    four = np.array([rng.permutation(row)[:4] for row in pick])
    sgn = rng.integers(0, 2, four.shape).astype(bool)
    sets['four of a set of 8 that all meet (signs at random)'] = np.where(sgn, NEG[four], four)
    perp = []
    while len(perp) < n:
        q = [int(rng.integers(240))]
        for _ in range(3):
            c = np.nonzero((PROD[:, q] == 0).all(1))[0]
            q.append(int(rng.choice(c)))
        perp.append(q)
    sets['four perpendicular roots (CRY-1619, one per link)'] = np.array(perp)
    sets['four random roots'] = rng.integers(0, 240, (n, 4))
    tri = [(a, b, int(NEG[e8.INDEX[tuple(int(v) for v in R[a] + R[b])]])) for a, b in zip(*np.nonzero(PROD == -1)) if a < b]
    tri = np.array(sorted(set(tuple(sorted(t)) for t in tri)))
    assert all(PROD[t[0], t[1]] == -1 and PROD[t[0], t[2]] == -1 and PROD[t[1], t[2]] == -1 for t in tri)
    o['threes with all products -1 (a + b + c = 0)'] = len(tri)
    sets['three with all products -1 (all %d)' % len(tri)] = tri
    sets['three random roots'] = rng.integers(0, 240, (n, 3))
    # equal-class random fours for contrast
    z0 = np.nonzero(SIGMA == 0)[0]
    sets['four random roots of class 0'] = rng.choice(z0, (n, 4))
    BLOCK = np.array([[0, 0], [1, 0], [0, 1], [1, 1]], np.int32)
    res = {}
    for name, rr in sets.items():
        K = rr.shape[1]
        for start in ('one pixel', 'block'):
            for lay in ('i', 'ii'):
                for rule in ('R1', 'R3'):
                    agg = Counter(); d1200 = []; dfree = []
                    for ph in range(4):
                        x0 = np.zeros((len(rr), K, 2), np.int32)
                        if start == 'block':
                            x0[:] = BLOCK[:K]
                        S = run(new_state(x0, rr, ph), lay, rule, 1200, acc=True)
                        c0 = cls(rr, ph)
                        eqc = c0.max(1) == c0.min(1)
                        fper = S['fret'] > 0
                        dd, df = diam(S['x']), diam(S['xf'])
                        agg['sets x phases'] += len(rr)
                        agg['all classes equal at start'] += int(eqc.sum())
                        agg['free: periodic (60)'] += int(fper.sum())
                        agg['returned to itself within 1200 ticks'] += int((S['ret'] > 0).sum())
                        agg['returned, with meetings in the period'] += int(((S['ret'] > 0) & (S['nmeet_ret'] > 0)).sum())
                        agg['returned though the free set flies apart'] += int(((S['ret'] > 0) & ~fper).sum())
                        agg['not returned though the free set is periodic'] += int(((S['ret'] == 0) & fper).sum())
                        agg['within 12 pixels at tick 1200'] += int((dd <= 12).sum())
                        agg['within 12 pixels at tick 1200, free'] += int((df <= 12).sum())
                        agg['some meeting turned'] += int((S['nmeet'] > 0).sum())
                        agg['turning meetings'] += int(S['nmeet'].sum())
                        agg['two alone on a pixel (ticks)'] += int(S['nsame'].sum())
                        agg['closer on average than free'] += int((S['accd'] < S['accf']).sum())
                        agg['farther on average than free'] += int((S['accd'] > S['accf']).sum())
                        agg['largest period seen'] = max(agg['largest period seen'], int(S['ret'].max()))
                        d1200 += dd.tolist(); dfree += df.tolist()
                    agg['median diameter at 1200'] = float(np.median(d1200)); agg['median diameter at 1200, free'] = float(np.median(dfree))
                    res[f'{name} | {start} | layout ({lay}) | {rule}'] = dict(agg)
        progress('sets: ' + name, '; '.join(
            f"{k.split('|', 1)[1].strip()}: returned {v['returned to itself within 1200 ticks']}/{v['sets x phases']} "
            f"(free periodic {v['free: periodic (60)']}), returned though free flies apart {v['returned though the free set flies apart']}"
            for k, v in res.items() if k.startswith(name) and 'layout (ii)' in k))
    o['runs'] = res
    return o


if __name__ == '__main__':
    progress('start', 'tables built; run 2139 files: ' + str(RES['run2139_files']))
    RES['rules_on_the_roots'] = static_rules()
    s = RES['rules_on_the_roots']
    progress('the rules on the roots (exact)',
             f"R1 turns {s['R1_ordered_pairs_that_turn']} ordered pairs, by product {s['R1_by_product']}; R2 with product +1 is the "
             f"exchange: {s['R2_plus1_is_exchange']}; R2 with product -1: candidate roots c {s['R2_minus1_candidate_roots_c']}, "
             f"theta among them for {s['R2_minus1_pairs_where_theta_is_a_candidate']} of {s['R2_minus1_ordered_pairs']}; "
             f"fours with all products -1: {s['fours_all_products_minus1']}, threes: {s['threes_all_products_minus1']}")
    json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    RES['pairs'] = pairs_stage()
    json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    RES['sets'] = sets_stage()
    RES['seconds'] = round(time.time() - T0, 1)
    json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    progress('done', f"{RES['seconds']} s", done=True)
