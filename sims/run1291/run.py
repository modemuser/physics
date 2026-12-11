"""run 1291: the tower's runs about 2/9 as an angle, redone, plus a scan over the observer's speed.
Usage: python run.py [part ...]  parts: 639 726 730 774 773 776 scan   (default: all)
Old code copied after reading (notes/tower-code/runs/run*.py); numpy and sympy only."""
import sys, json, math, random, statistics as S, os
from fractions import Fraction
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results.json')
res = json.load(open(OUT)) if os.path.exists(OUT) else {}
parts = sys.argv[1:] or ['639', '726', '730', '774', '773', '776', 'scan']
T = 2 / 9

def save():
    json.dump(res, open(OUT, 'w'), indent=1, default=str)

# ---------------------------------------------------------------- run 639
if '639' in parts:
    # old code: a ring of three, step s_i' = 1 - s_{i-1} (a NOR with ONE input is a NOT)
    s = (1, 1, 0); onf = [0, 0, 0]; seq = []
    step = lambda s: tuple(1 - s[(i - 1) % 3] for i in range(3))
    for t in range(6):
        seq.append(s); onf = [a + b for a, b in zip(onf, s)]; s = step(s)
    nor_on = [x / 6 for x in onf]
    # shift ring: the pattern 2 on, 1 off is put in as the start and only rotates
    s = (1, 1, 0); onf = [0, 0, 0]
    for t in range(3):
        onf = [a + b for a, b in zip(onf, s)]; s = (s[2], s[0], s[1])
    p = onf[0] / 3
    res['639'] = {'NOT_ring_sequence': seq, 'NOT_ring_on_share_each_node': nor_on,
                  'NOT_ring_p(1-p)': nor_on[0] * (1 - nor_on[0]),
                  'shift_ring_on_share_node0': p, 'shift_ring_p(1-p)': p * (1 - p),
                  'shift_ring_all_nodes_on_share': [x / 3 for x in onf]}
    print('639', res['639']); save()

# ---------------------------------------------------------------- run 726
def run726_quantities(v):
    g = 1 / math.sqrt(1 - v * v)
    c = {'rapidity artanh(v)': math.atanh(v), 'Wick angle arctan(v)': math.atan(v), 'arcsin(v)': math.asin(v),
         'gamma-1': g - 1, '1-1/gamma': 1 - 1 / g,
         'ln Doppler sqrt((1+v)/(1-v))': math.log(math.sqrt((1 + v) / (1 - v))),
         'Doppler-1': math.sqrt((1 + v) / (1 - v)) - 1,
         'aberration 90deg: arcsin(v)': math.asin(v),
         'Thomas-Wigner, two perpendicular boosts v (atan2 form)': math.atan2(g * g * v * v, (g + g)),
         'v(1-v)': v * (1 - v), '2v^2': 2 * v * v, 'rapidity^2*2': 2 * math.atanh(v) ** 2,
         '1-cos(arctan v)': 1 - math.cos(math.atan(v)),
         'rapidity * 2/3': math.atanh(v) * 2 / 3, 'arctan(v)*2/3': math.atan(v) * 2 / 3}
    c['Wigner perp exact atan(v^2 g^2/(2g))'] = math.atan(v * v * g * g / (g + g))
    return c

if '726' in parts:
    q = run726_quantities(1 / 3)
    rows = sorted(q.items(), key=lambda kv: abs(kv[1] / T - 1))
    table = [{'name': k, 'value': x, 'percent_off': 100 * (x / T - 1)} for k, x in rows]
    for r in table: print(f"{r['name']:55s} {r['value']:.5f} {r['percent_off']:+.2f}%")
    # new: at which speeds in (0,1) does each of the same quantities equal 2/9?
    vs = np.linspace(1e-6, 1 - 1e-6, 200001)
    roots = {}
    names = list(q.keys())
    vals = {n: np.array([run726_quantities(v)[n] for v in vs[::20]]) for n in names}  # coarse grid first
    cv = vs[::20]
    for n in names:
        f = vals[n] - T; r = []
        for i in range(len(cv) - 1):
            if f[i] == 0 or f[i] * f[i + 1] < 0:
                lo, hi = cv[i], cv[i + 1]
                for _ in range(80):
                    mid = (lo + hi) / 2
                    if (run726_quantities(lo)[n] - T) * (run726_quantities(mid)[n] - T) <= 0: hi = mid
                    else: lo = mid
                r.append((lo + hi) / 2)
        roots[n] = r
    res['726'] = {'n_entries_in_dict_literal': 15, 'n_keys_after_extra_line': len(q), 'at_v_one_third': table,
                  'speeds_in_(0,1)_where_each_equals_2/9': roots}
    for n, r in roots.items(): print('  2/9 reached at v =', [round(x, 6) for x in r], ' for', n)
    save()

# ---------------------------------------------------------------- run 730
def wheel(d):
    return sorted((1 + math.sqrt(2) * math.cos(d + 2 * math.pi * k / 3)) ** 2 for k in range(3))

if '730' in parts:
    out = {}
    for name, d in [('background det 2/9', 2 / 9), ('observer sqrt(2/9)', math.sqrt(2 / 9))]:
        m = wheel(d)
        # splitting ratio from the phase only (no measured values used here)
        rr = (m[2] ** 2 - m[0] ** 2) / (m[1] ** 2 - m[0] ** 2)
        out[name] = {'phase': d, 'wheel': m, 'ratio_mid_over_low': m[1] / m[0], 'ratio_top_over_mid': m[2] / m[1],
                     'splitting_ratio_(m2^2-m0^2)/(m1^2-m0^2)': rr}
        print('730', name, round(d, 5), 'ratios', round(m[1] / m[0], 3), round(m[2] / m[1], 3), 'splitting ratio', round(rr, 2))
    res['730'] = out
    res['730']['pointer_only'] = ('the old code also compares with measured lepton masses and neutrino splittings; '
                                  'not repeated here (no comparison with measurement)')
    save()

# ---------------------------------------------------------------- run 774 (copy of block 2)
def ring(n, off): return [[off + (i - 1) % n] for i in range(n)]

if '774' in parts:
    random.seed(49)
    def run774(N, starts=20, settle=600):
        win = 24 * N
        ins = ring(3, 0) + ring(N, 3); ins[0].append(3)
        n = len(ins); out = []
        for _ in range(starts):
            s = [random.randint(0, 1) for _ in range(n)]
            for _ in range(settle): s = [int(not any(s[j] for j in ins[i])) for i in range(n)]
            on = 0
            for _ in range(win):
                s = [int(not any(s[j] for j in ins[i])) for i in range(n)]; on += s[0]
            out.append(Fraction(on, win))
        return out
    rows = []
    for N in (9, 15, 21, 27, 33, 45, 51, 57):
        ps = run774(N); vals = sorted(set(ps)); p = S.mean(float(x) for x in ps)
        rows.append({'N': N, 'distinct': [str(v) for v in vals], 'mean_p': p, 'delta': p * (1 - p),
                     'single_start_deltas': sorted(set(round(float(x) * (1 - float(x)), 4) for x in ps))})
        print('774', N, rows[-1]['distinct'][:4], round(p, 4), round(p * (1 - p), 4))
    res['774'] = rows; save()

# ---------------------------------------------------------------- run 773 (copy)
if '773' in parts:
    random.seed(48)
    K = 12
    def build(heavy, m=5):
        ins = []
        for i in range(K): ins += ring(3, 3 * i)
        for i in range(K): ins[3 * i].append(3 * ((i - 1) % K) + 1)
        for h in range(heavy):
            o = len(ins); ins += ring(m, o); ins[0].append(o)
        return ins
    def run773(heavy, starts=60):
        ins = build(heavy); n = len(ins)
        def step(s): return [int(not any(s[j] for j in ins[i])) for i in range(n)]
        rates = [[] for _ in range(K)]
        for _ in range(starts):
            s = [random.randint(0, 1) for _ in range(n)]
            for _ in range(600): s = step(s)
            rise = [0] * K; prev = s
            for _ in range(1800):
                s = step(s)
                for i in range(K):
                    if s[3 * i] and not prev[3 * i]: rise[i] += 1
                prev = s
            for i in range(K): rates[i].append(rise[i] / 1800)
        return [S.mean(r) for r in rates]
    rows = []
    for heavy in (0, 1, 2, 3):
        r = run773(heavy)
        tp = [round(1 / r[i], 2) if r[i] else 'stopped' for i in (0, 1, 2, 3, 4, 5, 6)]
        rows.append({'busy_loops': heavy, 'ticks_per_beat_by_distance_0_to_6': tp, 'rates_all12': r})
        print('773 busy loops', heavy, tp)
    res['773'] = rows; save()

# ---------------------------------------------------------------- run 776 (copy; also covers 775's k = 0..9)
if '776' in parts:
    N = 57
    def run776(k, rng, starts=16):
        ins = ring(3, 0) + ring(N, 3)
        rd = [3 + (k * j) % N for j in range(3)]
        for j in range(3): ins[j].append(rd[j])
        n = len(ins); bpt = []; cross = []
        for _ in range(starts):
            s = [rng.randint(0, 1) for _ in range(n)]
            for _ in range(400): s = [int(not any(s[j] for j in ins[i])) for i in range(n)]
            W = 12 * N; beats = 0; flips = 0; prev = s
            for _ in range(W):
                s2 = [int(not any(prev[j] for j in ins[i])) for i in range(n)]
                if s2[0] and not prev[0]: beats += 1
                flips += sum(s2[r] != prev[r] for r in rd)
                prev = s2
            bpt.append(beats / W); cross.append(flips / beats if beats else float('inf'))
        return S.mean(bpt), S.mean(cross), bpt
    out = {}
    for seed in (51, 52):           # 51 is the old seed; 52 a second seed (one extra, not chased)
        rng = random.Random(seed)   # note: old code used the module-level random.seed(51); same stream
        rows = []
        for k in range(29):
            b, c, per = run776(k, rng)
            rows.append({'tilt': k, 'beats_per_tick': b, 'ticks_per_beat': (1 / b if b else None),
                         'flips_per_beat': c, 'per_start': per})
            print(f'776 seed {seed} tilt {k:2d}: beats/tick {b:.3f} ticks/beat {1/b if b else float("inf"):.2f} flips/beat {c:.2f}')
        pl = [r['beats_per_tick'] for r in rows if r['tilt'] >= 3]
        allstarts = [x for r in rows if r['tilt'] >= 3 for x in r['per_start']]
        out[str(seed)] = {'rows': rows, 'plateau_mean_tilt3_28': S.mean(pl), 'plateau_min': min(pl), 'plateau_max': max(pl),
                          'plateau_sd_of_tilt_means': S.pstdev(pl)}
        print('776 seed', seed, 'plateau mean', S.mean(pl), 'min', min(pl), 'max', max(pl), 'vs 2/9', T)
    res['776'] = out; save()

# ---------------------------------------------------------------- the scan: the observer's speed u
if 'scan' in parts:
    u = sp.symbols('u', real=True)
    al, om = (1 + u) / 2, (1 - u) / 2           # shares (1 -/+ u)/2, BOT-247/252: u = difference of shares
    cands = {
        'A  alpha*omega at the moving observer (1-u^2)/4 (BOT-252, BOT-126)': (al * om),
        'B  its root sqrt(alpha*omega) = sqrt(1-u^2)/2': sp.sqrt(al * om),
        'C  proper time a tick 2*sqrt(alpha*omega) = sqrt(1-u^2) (beats a tick, runs 777/778; BOD-069)': 2 * sp.sqrt(al * om),
        'D  product at rest, 1/4 (any u, held fixed)': sp.Rational(1, 4),
        'E  run 730 observer: sqrt(2/9), fixed': sp.sqrt(sp.Rational(2, 9)),
        'F  run 729 invariant L+ * L- (unnormalised), fixed 2/9': sp.Rational(2, 9),
    }
    k = sp.sqrt((1 + u) / (1 - u))
    a0, b0 = sp.Rational(1, 3) * k, sp.Rational(2, 3) / k
    cands['G  background shares (1/3, 2/3) as seen by an observer of speed u (Doppler k, k^-1), renormalised: ab/(a+b)^2'] = sp.simplify(a0 * b0 / (a0 + b0) ** 2)
    cands['H  its root'] = sp.sqrt(cands['G  background shares (1/3, 2/3) as seen by an observer of speed u (Doppler k, k^-1), renormalised: ab/(a+b)^2'])
    exact = {}
    for name, f in cands.items():
        if f.is_number:
            sol = 'all u' if sp.simplify(f - sp.Rational(2, 9)) == 0 else 'no u'
        else:
            sol = [sp.nsimplify(x) for x in sp.solve(sp.Eq(f, sp.Rational(2, 9)), u)]
            sol = [x for x in sol if x.is_real and -1 < x < 1]
        exact[name] = [str(x) for x in sol] if isinstance(sol, list) else sol
        print('scan', name, '-> 2/9 at u =', exact[name], [float(x) for x in sol] if isinstance(sol, list) else '')
    # table over speeds
    grid = [-0.9, -0.6, -1/3, 0, 0.2, 0.2188, 1/3, 0.5, 0.6, 0.8, 0.8958, 0.9, 0.975]
    table = []
    for x in grid:
        row = {'u': x}
        for name, f in cands.items():
            row[name[:1]] = float(f.subs(u, sp.nsimplify(x))) if not f.is_number else float(f)
        row['omega/alpha'] = (1 + x) / (1 - x)
        table.append(row)
    print('u      ' + '  '.join(f'{c:>8s}' for c in 'ABCDEFGH') + '   omega/alpha')
    for r in table:
        print(f"{r['u']:+.4f} " + '  '.join(f"{r[c]:8.5f}" for c in 'ABCDEFGH') + f"   {r['omega/alpha']:.4f}")
    # the angles of 726 as functions of u are in part '726' (roots); here also exact for rapidity etc.
    extra = {'rapidity = 2/9 at u': float(sp.tanh(sp.Rational(2, 9))), 'arctan u = 2/9 at u': float(sp.tan(sp.Rational(2, 9))),
             'arcsin u = 2/9 at u': float(sp.sin(sp.Rational(2, 9))), 'rapidity at u=1/3 (= ln2/2)': float(sp.atanh(sp.Rational(1, 3))),
             'ln2/2': math.log(2) / 2, 'derivative of A at u=1/3': float(sp.diff(cands[list(cands)[0]], u).subs(u, sp.Rational(1, 3)))}
    print(extra)
    res['scan'] = {'exact_speeds_where_each_equals_2/9': exact, 'table': table, 'extra': extra}
    save()

# ---------------------------------------------------------------- new: exact version of run 774 (all 2^n starts, no random seed)
if 'exact774' in parts:
    def exact774(N):
        n = 3 + N
        ins = ring(3, 0) + ring(N, 3); ins[0].append(3)
        cols = np.arange(2 ** n, dtype=np.int64)
        st = np.stack([(cols >> i) & 1 for i in range(n)], axis=1).astype(np.int8)
        def step(S_):
            out = np.empty_like(S_)
            for i in range(n):
                acc = S_[:, ins[i][0]].copy()
                for j in ins[i][1:]: acc |= S_[:, j]
                out[:, i] = 1 - acc
            return out
        for _ in range(600): st = step(st)
        # each start now sits on a cycle (transient shorter than 600; checked below by returning to itself)
        key = (st.astype(np.int64) << np.arange(n)).sum(axis=1)
        uniq, inv, cnt = np.unique(key, return_inverse=True, return_counts=True)
        cyc = []
        for u_, c_ in zip(uniq, cnt):
            s0 = np.array([[(int(u_) >> i) & 1 for i in range(n)]], dtype=np.int8)
            s = s0.copy(); on = 0; L = 0
            while True:
                on += int(s[0, 0]); s = step(s); L += 1
                if (s == s0).all() or L > 20000: break
            cyc.append((L, Fraction(on, L), int(c_)))
        tot = sum(c for _, _, c in cyc)
        p = sum(float(f) * c for _, f, c in cyc) / tot
        d = sum(float(f) * (1 - float(f)) * c for _, f, c in cyc) / tot
        shares = {}
        for L, f, c in cyc: shares[str(f)] = shares.get(str(f), 0) + c / tot
        return {'N': N, 'starts': tot, 'cycles': len(cyc), 'max_cycle_len': max(L for L, _, _ in cyc),
                'cycle_returned': all(L <= 20000 for L, _, _ in cyc),
                'basin_weighted_mean_p': p, 'basin_weighted_mean_p(1-p)': d,
                'share_of_starts_by_cycle_on_share': dict(sorted(shares.items(), key=lambda kv: -kv[1])[:8])}
    out = []
    for N in (9, 15):
        out.append(exact774(N)); print('exact774', out[-1])
    res['exact774'] = out; save()

# ---------------------------------------------------------------- new: one diagnostic on 776's plateau (same net, same windows)
if 'diag776' in parts:
    N = 57
    def diag(k, rng, starts=16):
        ins = ring(3, 0) + ring(N, 3)
        rd = [3 + (k * j) % N for j in range(3)]
        for j in range(3): ins[j].append(rd[j])
        n = len(ins); ps = []; rises = []
        for _ in range(starts):
            s = [rng.randint(0, 1) for _ in range(n)]
            for _ in range(400): s = [int(not any(s[j] for j in ins[i])) for i in range(n)]
            W = 12 * N; on = 0; beats = 0; prev = s
            for _ in range(W):
                s2 = [int(not any(prev[j] for j in ins[i])) for i in range(n)]
                on += s2[0]; beats += int(s2[0] and not prev[0]); prev = s2
            ps.append(on / W); rises.append(beats / W)
        return S.mean(ps), S.mean(rises)
    rng = random.Random(53); out = []
    for k in (3, 5, 8, 16, 25):
        p, r = diag(k, rng)
        out.append({'tilt': k, 'node0_on_share': p, 'rises_per_tick': r, 'p(1-p)': p * (1 - p)})
        print('diag776', out[-1])
    res['diag776'] = out; save()
