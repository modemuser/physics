"""run2148: question 6 (CRY-1823): observer against machine on the plate, in 1 + 1 (machine tick t, drift axis y).

Observers: chronons of the 126 roots with sigma = <a, u2> = 0 and the 112 with sigma = +-1 (dots-only hop of run 2139).
Signal: the plate's light, the roots +-u2 (1/2 pixel a tick along y, lattice time T = 0).
Units: y2 = 2 y (integers), ticks t (integers).  Light: |dy2| = dt.
Radar: t1 = last tick whose light does not arrive late at E; t2 = first tick at which E's light has arrived at O.
"""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from physics import e8, tick, labels

T0 = time.time()
RES = {}
PROG = {'started': time.strftime('%H:%M:%S'), 'stages': []}


def progress(stage, info):
    PROG['stages'].append({'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info})
    json.dump(PROG, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
    rows = ''.join(f"<tr><td>{s['secs']}</td><td>{s['stage']}</td><td>{s['info']}</td></tr>" for s in PROG['stages'])
    done = PROG.get('done', False)
    html = (f"<!doctype html><meta charset='utf-8'>{'' if done else '<meta http-equiv=refresh content=2>'}"
            "<title>run2148: observer against machine</title><style>body{font:14px system-ui;margin:2em}td{padding:2px 10px;"
            "border-bottom:1px solid #ddd;vertical-align:top}</style>"
            f"<h2>run2148: observer against machine, the order of events ({'finished' if done else 'running'})</h2>"
            f"<p>started {PROG['started']}; {round(time.time() - T0, 1)} s so far. Radar coordinates with the plate's light "
            "(+-u2) for observers riding sigma = 0, +-1. Details: lab_notes.md, results.json; rows also in progress.json.</p>"
            f"<table><tr><th>s</th><th>stage</th><th>result</th></tr>{rows}</table>")
    open(os.path.join(HERE, 'dashboard.html'), 'w').write(html)
    print(f"[{time.time() - T0:6.1f}s] {stage}: {info}", flush=True)


# ------------------------------------------------------------------------------------------------ data and the rule
Z = np.load(os.path.join(ROOT, 'sims', 'run2139', 'hop_paths.npz'))
R = Z['roots']
assert (R == np.array(e8.ROOTS)).all()
D = Z['D']
S2 = Z['space_parts_times_2']                  # 2 s_i
WPERM = Z['wperm']; WINV = np.argsort(WPERM)
GHOP = Z['g_hop']                              # g(a) = <W a, theta>
U2 = (1, 2, 2, 3, 2, 2, 1, 1)
SIG = np.array([e8.inner(r, U2) for r in e8.ROOTS])
assert sorted(Counter(SIG.tolist()).items()) == [(-2, 1), (-1, 56), (0, 126), (1, 56), (2, 1)]
SY = S2[:, 1]                                  # y part of 2 s_j: (1, -1, 1, -1)

TLO, THI = -900, 1100
NTT = THI - TLO + 1
TT = np.arange(TLO, THI + 1)


def worldlines():
    """y2[i, t], T[i, t], root[i, t] for t in [TLO, THI] by the rule, forward and by its inverse backward."""
    y2 = np.zeros((240, NTT), dtype=np.int64); T = np.zeros_like(y2); rt = np.zeros_like(y2)
    o = -TLO
    rt[:, o] = np.arange(240)
    for t in range(0, THI):                    # tick t -> t+1: hop g(a) on link j = t mod 4
        a = rt[:, o + t]
        y2[:, o + t + 1] = y2[:, o + t] + GHOP[a] * SY[t % 4]
        T[:, o + t + 1] = T[:, o + t] + GHOP[a]
        rt[:, o + t + 1] = WPERM[a]
    for t in range(0, TLO, -1):                # undo tick t-1 -> t
        a = rt[:, o + t]; b = WINV[a]
        y2[:, o + t - 1] = y2[:, o + t] - GHOP[b] * SY[(t - 1) % 4]
        T[:, o + t - 1] = T[:, o + t] - GHOP[b]
        rt[:, o + t - 1] = b
    return y2, T, rt


Y2, TL, RT = worldlines()
O0 = -TLO
Xd = D @ S2
assert (Y2[:, O0:O0 + 241] == Xd[:, :, 1]).all() and (TL[:, O0:O0 + 241] == D.sum(-1)).all()
F = TL[:, O0 + 60] // 2                        # the day sum f
assert (TL[:, O0 + 60] == 2 * F).all()
# period 60 plus drift, both ways, whole range
assert (Y2[:, 60:] - Y2[:, :-60] == -30 * SIG[:, None]).all()
assert (TL[:, 60:] - TL[:, :-60] == 2 * F[:, None]).all()
C2 = 2 * Y2 + TT[None, :] * SIG[:, None]       # 4 c(t) = 4 y + t sigma  (integers)
assert np.abs(C2).max() == 6                   # |c| <= 3/2
progress('rule', f'worldlines of all 240 roots for t in [{TLO}, {THI}] by the rule and its inverse; equal to run 2139 on t <= 240; '
         'y(t+60) = y(t) - 15 sigma and T(t+60) = T(t) + 2f at every t; |c| <= 3/2')

# ------------------------------------------------------------------------------------------------ light
iP = int(np.where(SIG == 2)[0][0]); iM = int(np.where(SIG == -2)[0][0])
assert WPERM[iP] == iM and WPERM[iM] == iP
light = {'root_plus_u2_index': iP, 'root_minus_u2_index': iM}
ok = True
for t0 in range(0, 60):
    for start in (iP, iM):
        a = start; y = 0; T = 0; ys = []; Ts = []; xs = []; zs = []; x = z = 0
        for t in range(t0, t0 + 240):
            g = GHOP[a]; y += g * SY[t % 4]; x += g * S2[t % 4, 0]; z += g * S2[t % 4, 2]; T += g; a = WPERM[a]
            ys.append(y); Ts.append(T); xs.append(x); zs.append(z)
        ys = np.array(ys); k = np.arange(1, 241)
        d = ys[0]
        ok &= abs(d) == 1 and (ys == d * k).all() and set(Ts) <= {0, d * (1 if Ts[0] == d else -1), Ts[0]} and max(map(abs, Ts)) == 1
        ok &= (np.array(xs[4:]) == np.array(xs[:-4])).all() and (np.array(zs[4:]) == np.array(zs[:-4])).all()
        # direction = -(-1)^t0 * sigma(start) / 2
        ok &= d == -(-1) ** t0 * SIG[start] // 2
assert ok
light['statement'] = ('released at any tick t0 in root +-u2: y2 = d (t - t0), d = -(-1)^t0 sigma/2 = +-1, exactly, 240 ticks; '
                      'no wobble along y; x, z have period 4; T in {0, +-1} with period 2 (0 at every second tick)')
light['T_values'] = sorted(set(TL[iP, O0:O0 + 240].tolist()))
RES['light'] = light
progress('light', 'both directions exist at every tick (the chronon in root (-1)^t (+-u2)); y = y0 +- (t - t0)/2 exactly, no wobble '
         'along y; wobble only in x, z (period 4) and T in {0, -+1} (period 2); released at each of 60 phases, both roots: checked')

# ------------------------------------------------------------------------------------------------ observers
OBS = np.where(np.abs(SIG) <= 1)[0]            # 238
jumps = np.abs(np.diff(Y2[OBS][:, O0:O0 + 60], axis=1))
RES['observers'] = {
    'count': {'rest': int((SIG == 0).sum()), 'moving_plus': int((SIG == 1).sum()), 'moving_minus': int((SIG == -1).sum())},
    'step_sizes_dy2_per_tick': {str(k): int(v) for k, v in sorted(Counter(jumps.ravel().tolist()).items())},
    'observers_with_a_step_of_2_(1_pixel_a_tick,_twice_light)': int((jumps.max(1) == 2).sum()),
    'observers_with_a_step_at_light_speed_or_more': int((jumps.max(1) >= 1).sum()),
}

# ------------------------------------------------------------------------------------------------ A ideal (fractions)
c = Fr(1, 2)


def radar_ideal(t, y, v):
    """Exact: observer y = v t, light speed c. Returns (t1, t2)."""
    d = y - v * t
    s = 1 if d >= 0 else -1
    t1 = (s * c * t - y) / (s * c - v)
    t2 = (s * c * t + y) / (s * c + v)
    return t1, t2


ideal_ok = True; interval_ok = True
for v in (Fr(0), Fr(1, 4), Fr(-1, 4)):
    g2 = 1 / (1 - v * v / (c * c))
    for t in range(-12, 13):
        for y2 in range(-25, 26):
            y = Fr(y2, 2)
            t1, t2 = radar_ideal(Fr(t), y, v)
            assert t1 <= t <= t2
            # check the two light conditions directly
            ideal_ok &= abs(y - v * t1) == c * (t - t1) and abs(y - v * t2) == c * (t2 - t)
            tau = (t1 + t2) / 2
            s = 1 if y - v * t >= 0 else -1
            rho = s * c * (t2 - t1) / 2
            ideal_ok &= tau == g2 * (t - v * y / (c * c)) and rho == g2 * (y - v * t)
            interval_ok &= c * c * tau * tau - rho * rho == g2 * (c * c * t * t - y * y)
assert ideal_ok and interval_ok


def boost_speed(u, v):                         # speed of a line y = u t in the radar chart of y = v t: rho / tau
    return (u - v) / (1 - u * v / (c * c))


speeds = [Fr(-1, 2), Fr(-1, 4), Fr(0), Fr(1, 4), Fr(1, 2)]
seen_by = {str(v / c): [str(boost_speed(u, v) / c) for u in speeds] for v in (Fr(0), Fr(1, 4), Fr(-1, 4))}
RES['A_ideal'] = {
    'formula': 'tau = gamma^2 (t - v y / c^2), rho = gamma^2 (y - v t); gamma^2 = 4/3 for v = +-1/4, 1 at rest; v = -sigma/4',
    'gamma_squared': {'rest': '1', 'moving': str(1 / (1 - Fr(1, 4)))},
    'interval': 'c^2 tau^2 - rho^2 = gamma^2 (c^2 t^2 - y^2): the interval is kept only up to gamma^2 = 4/3 in machine ticks',
    'checked': '3 observers x 25 ticks x 51 positions, fractions: light conditions, formula, interval: all exact',
    'speeds_over_c_of_the_five_classes_as_seen_by_observer_of_beta': seen_by,
}
progress('A ideal', 'exact (fractions): tau = gamma^2 (t - v y/c^2), rho = gamma^2 (y - v t), gamma^2 = 4/3 for the movers, 1 at rest; '
         'c^2 tau^2 - rho^2 = gamma^2 (c^2 t^2 - y^2); the five speeds (-1,-1/2,0,1/2,1)c are seen by a mover as '
         + ', '.join(seen_by['1/2']))

# ------------------------------------------------------------------------------------------------ A true: radar grid
TE = np.arange(0, 181)                         # event ticks
YE = np.arange(-262, 263)                      # event y2
NE_T, NE_Y = len(TE), len(YE)


def radar_true(i):
    """For observer root i: t1 (last tick with a(t) <= tE), t1_alt (first tick with a(t) >= tE),
    t2 (first tick with b(t) >= tE), t2_alt (last tick with b(t) <= tE);  a = t + |yE - Y(t)|, b = t - |yE - Y(t)|."""
    dist = np.abs(YE[:, None] - Y2[i][None, :])                # (NE_Y, NTT)
    a = TT[None, :] + dist
    b = TT[None, :] - dist
    a_sufmin = np.minimum.accumulate(a[:, ::-1], axis=1)[:, ::-1]
    a_premax = np.maximum.accumulate(a, axis=1)
    b_premax = np.maximum.accumulate(b, axis=1)
    b_sufmin = np.minimum.accumulate(b[:, ::-1], axis=1)[:, ::-1]
    t1 = np.empty((NE_Y, NE_T), dtype=np.int64); t1a = np.empty_like(t1); t2 = np.empty_like(t1); t2a = np.empty_like(t1)
    for k in range(NE_Y):
        t1[k] = np.searchsorted(a_sufmin[k], TE, side='right') - 1     # last index with sufmin <= tE
        t1a[k] = np.searchsorted(a_premax[k], TE, side='left')          # first index with premax >= tE
        t2[k] = np.searchsorted(b_premax[k], TE, side='left')
        t2a[k] = np.searchsorted(b_sufmin[k], TE, side='right') - 1
    assert t1.min() > 5 and t2.max() < NTT - 5 and t1a.max() < NTT - 5 and t2a.min() > 5
    return t1, t1a, t2, t2a                                    # indices into TT


# event pairs for (B)
E1_T = np.arange(0, 60, 5)                     # 12
E1_Y = np.array([-20, -9, 0, 7, 22])
DT = np.arange(0, 121)
DY = np.arange(-240, 241)
DTg, DYg = np.meshgrid(DT, DY, indexing='ij')  # (121, 481)
KIND = np.full(DTg.shape, -1)
KIND[(DTg == 0) & (DYg != 0)] = 0                              # machine-simultaneous
KIND[(DTg > 0) & (np.abs(DYg) <= DTg)] = 1                     # light can connect: |dy| <= c dt
KIND[(DTg > 0) & (np.abs(DYg) > DTg) & (np.abs(DYg) < 2 * DTg)] = 2    # c dt < |dy| < 2 c dt
KIND[(DTg > 0) & (np.abs(DYg) == 2 * DTg)] = 3                 # |dy| = 2 c dt
KIND[(DTg > 0) & (np.abs(DYg) > 2 * DTg)] = 4                  # |dy| > 2 c dt
KNAMES = {0: 'dt = 0, dy != 0 (simultaneous for the machine)', 1: '|dy| <= c dt (light can connect)',
          2: 'c dt < |dy| < 2 c dt', 3: '|dy| = 2 c dt', 4: '|dy| > 2 c dt'}
NPAIR = {k: int((KIND == k).sum()) * len(E1_T) * len(E1_Y) for k in KNAMES}

cls_of = {0: 'rest (sigma = 0)', 1: 'moving, sigma = +1 (v = -1/4)', -1: 'moving, sigma = -1 (v = +1/4)'}
order_true = {s: {k: np.zeros(3, dtype=np.int64) for k in KNAMES} for s in cls_of}     # [later, tie, earlier]
order_ideal = {s: {k: np.zeros(3, dtype=np.int64) for k in KNAMES} for s in cls_of}
order_T = {s: {k: np.zeros(3, dtype=np.int64) for k in KNAMES} for s in cls_of}
mismatch = {s: 0 for s in cls_of}; mismatch_margin = {s: Fr(0) for s in cls_of}
causal_contra_T_maxdt = 0
dev = {s: {'tau': 0.0, 'rho': 0.0, 'tau_c': 0.0, 'rho_c': 0.0} for s in cls_of}
dev_by_dist = defaultdict(lambda: [0.0, 0.0])
width = {s: Counter() for s in cls_of}
exact_hit = {s: [0, 0, 0] for s in cls_of}
collisions = {s: [] for s in cls_of}
worst_obs = {}
per_obs_rev = np.zeros((240, 5), dtype=np.int64)       # reversed counts by kind, per observer
anyrev = {k: np.zeros(DTg.shape + (len(E1_T), len(E1_Y)), dtype=bool) for k in ('rest', 'mov')}
alllater_rest = np.ones(DTg.shape + (len(E1_T), len(E1_Y)), dtype=bool)
# index helpers: event (tE, yE) -> grid indices
iy0 = {int(y): int(np.where(YE == y)[0][0]) for y in E1_Y}
TEg, YEg = np.meshgrid(TE, YE, indexing='ij')          # (NE_T, NE_Y)

t_start = time.time()
for n, i in enumerate(OBS):
    s = int(SIG[i]); v2 = -s                           # v = v2/4
    t1, t1a, t2, t2a = radar_true(i)                   # (NE_Y, NE_T) index arrays
    m1, m2 = TT[t1].T, TT[t2].T                        # machine ticks, (NE_T, NE_Y)
    w1 = (t1a - t1).T; w2 = (t2a - t2).T
    for arr in (w1, w2):
        u, cnt = np.unique(arr, return_counts=True)
        for a_, c_ in zip(u.tolist(), cnt.tolist()):
            width[s][a_] += c_
    hit1 = (TT[t1] + np.abs(YE[:, None] - Y2[i][t1])).T == TEg
    hit2 = (TT[t2] - np.abs(YE[:, None] - Y2[i][t2])).T == TEg
    exact_hit[s][0] += int(hit1.sum()); exact_hit[s][1] += int(hit2.sum()); exact_hit[s][2] += hit1.size
    tau2 = m1 + m2                                     # 2 tau (integer)
    side = np.sign(2 * YEg + s * TEg)                  # sign of y - v t (ideal line)
    rho4 = side * (m2 - m1)                            # 4 rho = 4 c (t2 - t1)/2 = (t2 - t1); rho in pixels = (t2 - t1)/4
    # ideal: tau = g2 (t + s y) (v/c^2 = -s), rho = g2 (y + s t/4); in integers: 2 tau_id = g2 (2t + s y2); 4 rho_id = g2 (2 y2 + s t)
    g2 = 4 / 3 if s else 1.0
    tau_id = g2 * (TEg + s * YEg / 2); rho_id = g2 * (YEg / 2 + s * TEg / 4)
    dtau = tau2 / 2 - tau_id; drho = rho4 / 4 - rho_id
    # the same with the observer's mean wobble taken off (line y = v t + cbar): shift y by cbar
    cbar = C2[i, O0:O0 + 60].mean() / 4
    tau_idc = g2 * (TEg + s * (YEg / 2 - cbar)); rho_idc = g2 * (YEg / 2 - cbar + s * TEg / 4)
    sidec = np.sign(YEg / 2 - cbar + s * TEg / 4)
    dtau_c = tau2 / 2 - tau_idc; drho_c = sidec * (m2 - m1) / 4 - rho_idc
    far = np.abs(YEg / 2 + s * TEg / 4) > 3            # away from the observer's own wobble (where the side is unambiguous)
    d = dev[s]
    d['tau'] = max(d['tau'], float(np.abs(dtau).max())); d['rho'] = max(d['rho'], float(np.abs(drho[far]).max()))
    d['tau_c'] = max(d['tau_c'], float(np.abs(dtau_c).max())); d['rho_c'] = max(d['rho_c'], float(np.abs(drho_c[far]).max()))
    worst_obs[int(i)] = [float(np.abs(dtau).max()), float(np.abs(drho[far]).max())]
    dist_bin = (np.abs(rho_id) // 20).astype(int)
    for b in range(0, 9):
        mm = dist_bin == b
        if mm.any():
            key = (abs(s), b)
            dev_by_dist[key][0] = max(dev_by_dist[key][0], float(np.abs(dtau[mm]).max()))
            dev_by_dist[key][1] = max(dev_by_dist[key][1], float(np.abs(drho[mm & far]).max()) if (mm & far).any() else 0.0)
    # injectivity of event -> (t1, t2)
    code = (m1.astype(np.int64) + 5000) * 20000 + (m2 + 5000)
    u, cnt = np.unique(code, return_counts=True)
    collisions[s].append((int(code.size - u.size), int(cnt.max())))
    # lattice-time clock
    f = int(F[i])
    tauT2 = (TL[i][t1] + TL[i][t2]).T * (1 if f >= 0 else -1)      # 2 tau in lattice time, oriented by the sign of f
    # ---- pairs
    for a_i, ta in enumerate(E1_T):
        for y_i, ya in enumerate(E1_Y):
            ky = iy0[int(ya)]
            sub = tau2[ta:ta + 121, ky - 240:ky + 241] - tau2[ta, ky]              # (121, 481): 2 (tau_2 - tau_1)
            sg = np.sign(sub)
            idl = np.sign(2 * DTg + s * DYg)                                       # sign of dt + s dy  (dy = DY/2)
            subT = tauT2[ta:ta + 121, ky - 240:ky + 241] - tauT2[ta, ky]
            sgT = np.sign(subT)
            for k in KNAMES:
                mk = KIND == k
                for j, val in enumerate((1, 0, -1)):
                    order_true[s][k][j] += int((sg[mk] == val).sum())
                    order_ideal[s][k][j] += int((idl[mk] == val).sum())
                    if f != 0:
                        order_T[s][k][j] += int((sgT[mk] == val).sum())
                per_obs_rev[i, k] += int((sg[mk] == -1).sum())
            mm = (sg != idl) & (KIND >= 0)
            mismatch[s] += int(mm.sum())
            if mm.any():
                mismatch_margin[s] = max(mismatch_margin[s], Fr(int(np.abs(2 * DTg + s * DYg)[mm].max()), 2))
            if f != 0:
                bad = (sgT == -1) & (KIND == 1)
                if bad.any():
                    causal_contra_T_maxdt = max(causal_contra_T_maxdt, int(DTg[bad].max()))
            if s == 0:
                anyrev['rest'][:, :, a_i, y_i] |= sg == -1
                alllater_rest[:, :, a_i, y_i] &= sg == 1
            else:
                anyrev['mov'][:, :, a_i, y_i] |= sg == -1
    if n % 20 == 19 or n == len(OBS) - 1:
        progress('A/B true', f'{n + 1} of {len(OBS)} observers done ({time.time() - t_start:.0f} s)')

# disagreement: pairs where every resting observer says "E2 later" and some mover says "E2 earlier"
dis = {}
for k in KNAMES:
    mk = KIND == k
    dis[KNAMES[k]] = {
        'pairs': NPAIR[k],
        'some mover reverses, every resting observer keeps the machine order': int((anyrev['mov'] & alllater_rest)[mk].sum()),
        'some mover reverses': int(anyrev['mov'][mk].sum()),
        'some resting observer reverses': int(anyrev['rest'][mk].sum()),
    }


def tab(o):
    return {cls_of[s]: {KNAMES[k]: {'later': int(v[0]), 'tie': int(v[1]), 'earlier (reversed)': int(v[2])} for k, v in o[s].items()}
            for s in o}


RES['B_order'] = {
    'grid': f'E1: t in {E1_T.tolist()}, y2 in {E1_Y.tolist()} (60 events); E2 = E1 + (dt, dy2), dt = 0..120, dy2 = -240..240; '
            'counts are (event pairs) x (observers of the class: 126, 56, 56); y = y2/2',
    'pairs_per_kind': {KNAMES[k]: NPAIR[k] for k in KNAMES},
    'criterion_ideal': 'tau_2 - tau_1 = gamma^2 (dt + sigma dy): at rest the machine order; a mover reverses iff sigma dy < -dt '
                       '(needs |dy| > dt = 2 c dt); simultaneous for the mover on dy = -sigma dt',
    'true_radar_machine_ticks': tab(order_true),
    'ideal': tab(order_ideal),
    'true_vs_ideal_sign_mismatches': {cls_of[s]: {'count': mismatch[s], 'largest |dt + sigma dy| among them': str(mismatch_margin[s])} for s in cls_of},
    'disagreement_between_classes_true': dis,
    'radar_in_lattice_time_T_O (observers with f != 0, oriented by sign f)': tab(order_T),
    'largest dt of a light-connectable pair whose order is reversed in lattice-time radar': causal_contra_T_maxdt,
    'most reversals of light-connectable pairs by any single observer (machine ticks)': int(per_obs_rev[:, 1].max()),
}
ct = order_true
progress('B order', 'light-connectable pairs reversed (machine-tick radar): rest %d, movers %d, %d; |dy| > 2c dt reversed: rest %d, movers %d, %d of %d each x observers; '
         'c dt < |dy| < 2c dt reversed: rest %d, movers %d, %d' % (
             ct[0][1][2], ct[1][1][2], ct[-1][1][2], ct[0][4][2], ct[1][4][2], ct[-1][4][2], NPAIR[4],
             ct[0][2][2], ct[1][2][2], ct[-1][2][2]))

RES['A_true'] = {
    'definition': 't1 = last tick t with t + |y2_E - y2_O(t)| <= t_E; t2 = first tick t with t - |y2_E - y2_O(t)| >= t_E; '
                  'tau = (t1 + t2)/2, rho = +-(t2 - t1)/4 pixels (c = 1/2); alternates: first tick not early / last tick not late',
    'event_grid': f't_E = 0..180, y2_E = -262..262 ({NE_T * NE_Y} events) for each of 238 observers',
    'exact_hits (light on the event to the tick)': {cls_of[s]: {'t1': exact_hit[s][0] / exact_hit[s][2], 't2': exact_hit[s][1] / exact_hit[s][2]} for s in cls_of},
    'bracket_width_ticks (alternate minus primary; t1 and t2 pooled)': {cls_of[s]: {str(k): v for k, v in sorted(width[s].items())} for s in cls_of},
    'event_to_(t1,t2)_collisions': {cls_of[s]: {'observers injective': sum(1 for a_, b_ in collisions[s] if a_ == 0),
                                                 'observers': len(collisions[s]),
                                                 'largest number of events lost by one observer': max(a_ for a_, b_ in collisions[s]),
                                                 'largest number of events with one reading': max(b_ for a_, b_ in collisions[s])} for s in cls_of},
}
RES['C_lorentz'] = {
    'ideal': 'radar coordinates of the mover in machine ticks = gamma x (Lorentz transform of the resting ones), beta = 1/2, gamma = 2/sqrt3; '
             'gamma^2 = 4/3 exact; Lorentz itself iff the mover\'s clock runs at sqrt3/2 of a tick',
    'max_departure_true_minus_ideal': {cls_of[s]: {'|tau| ticks': dev[s]['tau'], '|rho| pixels (events more than 3 pixels from the line)': dev[s]['rho'],
                                                   '|tau| ticks, mean wobble taken off': dev[s]['tau_c'], '|rho| pixels, mean wobble taken off': dev[s]['rho_c']} for s in cls_of},
    'by_distance (|rho_ideal| in bins of 20 pixels): [max |dtau|, max |drho|]': {('rest' if a_ == 0 else 'moving') + f' bin {b}': v for (a_, b), v in sorted(dev_by_dist.items())},
}
progress('C Lorentz', 'departure true - ideal: rest |tau| <= %.3f ticks, |rho| <= %.3f px; movers |tau| <= %.3f, |rho| <= %.3f; not growing with distance (see results.json)' % (
    dev[0]['tau'], dev[0]['rho'], max(dev[1]['tau'], dev[-1]['tau']), max(dev[1]['rho'], dev[-1]['rho'])))

# ------------------------------------------------------------------------------------------------ D lattice time
kinds = [labels.old_label(r).kind for r in e8.ROOTS]
cc = [tick.counts(r) for r in e8.ROOTS]
ring = Z['ring_of']
tabD = Counter((abs(int(F[i])), abs(int(SIG[i]))) for i in range(240))
tab_signed = Counter((int(F[i]), int(SIG[i])) for i in range(240))
by_kind = defaultdict(lambda: defaultdict(Counter))
by_class = defaultdict(lambda: defaultdict(Counter))
for i in range(240):
    by_kind[kinds[i]][abs(int(SIG[i]))][abs(int(F[i]))] += 1
    by_class[str(cc[i])][abs(int(SIG[i]))][abs(int(F[i]))] += 1
ring_sig = defaultdict(set); ring_f = defaultdict(set)
for i in range(240):
    ring_sig[int(ring[i])].add(abs(int(SIG[i]))); ring_f[int(ring[i])].add(int(F[i]))
rings_mixed = sum(1 for k in ring_sig if len(ring_sig[k]) > 1)
assert all(len(v) == 1 for v in ring_f.values())
ratios = sorted({Fr(fm, fr) for fm in (1, 3, 5) for fr in (2, 4, 6)})
target = 3 ** 0.5 / 2
near = min(ratios, key=lambda q: abs(float(q) - target))
# invariants: Q = 225 sigma^2 - 3 f^2 (E12's form on D_60); Minkowski with T as proper time needs f_m^2 / f_r^2 = 3/4
ks = {f'f_m={fm}, f_r={fr}': (str(Fr(225, 4 * (fm * fm - fr * fr))) if fm != fr and fm > fr else 'none (f_m <= f_r)')
      for fm in (1, 3, 5) for fr in (0, 2, 4, 6)}
kinds_both = {}
for kd, d in by_kind.items():
    rest = sorted(d.get(0, {})); mov = sorted(d.get(1, {}))
    kinds_both[kd] = {'rest |f|: count': {str(k): v for k, v in sorted(d.get(0, {}).items())},
                      'moving |f|: count': {str(k): v for k, v in sorted(d.get(1, {}).items())},
                      'light': {str(k): v for k, v in sorted(d.get(2, {}).items())},
                      'ratios moving/rest': sorted({str(Fr(a_, b_)) for a_ in mov for b_ in rest if b_ != 0})}
# T monotone?
bits_day = np.diff(TL[:, O0:O0 + 61], axis=1)          # g per tick over two... 60 ticks
mono = [(bits_day[i] >= 0).all() or (bits_day[i] <= 0).all() for i in range(240)]
mult = [max(Counter(TL[i, O0:O0 + 60].tolist()).values()) for i in range(240)]
lin_dev = np.abs(TL[:, O0:O0 + 60] - F[:, None] * np.arange(60)[None, :] / 30).max(1)
RES['D_lattice_time'] = {
    'rate': 'T advances by 2 f per 60 ticks: f/30 a tick; speed |sigma|/4 pixels a tick = |sigma|/2 of light',
    'table (|f|, |sigma|): roots': {f'|f|={a_}, |sigma|={b_}': v for (a_, b_), v in sorted(tabD.items())},
    'table (f, sigma) signed': {f'f={a_}, sigma={b_}': v for (a_, b_), v in sorted(tab_signed.items())},
    'light': f'T of +-u2 over 60 ticks: values {RES["light"]["T_values"]}, f = {int(F[iP])}: exactly 0 at every second tick, no advance',
    'rings with both resting and moving members': rings_mixed,
    'rings': len(ring_sig),
    'ratios f_moving / f_rest': [str(q) for q in ratios],
    'sqrt(3)/2': target,
    'nearest ratio': f'{near} = {float(near):.4f} (off by {abs(float(near) - target) / target * 100:.2f} per cent)',
    'any ratio equal to sqrt3/2': False,
    'why': 'the rates are rational; f_m^2 / f_r^2 = 3/4 has no solution in integers',
    'E12 form on D_60': 'Q_E = y^2 - (3/4) T^2 = 225 sigma^2 - 3 f^2 (in run 2139\'s units): rest -3 f^2 in {0, -12, -48, -108}; moving 222, 198, 150; light 900',
    'k with k (2f)^2 - y^2 equal for a mover f_m and a rester f_r (y = 15 sigma per 60 ticks)': ks,
    'by kind (old labels)': kinds_both,
    'by count class (E, Q)': {k: {('rest' if a_ == 0 else 'moving' if a_ == 1 else 'light'): {str(x): y for x, y in sorted(c_.items())} for a_, c_ in sorted(d.items())} for k, d in sorted(by_class.items())},
    'T monotone over a day (bits of one sign)': {'roots': int(sum(mono)), 'of which f = 0 (all bits 0)': int(sum(1 for i in range(240) if mono[i] and F[i] == 0 and (bits_day[i] == 0).all())),
                                                'by class': {cls: int(sum(1 for i in range(240) if mono[i] and abs(SIG[i]) == a_)) for cls, a_ in (('rest', 0), ('moving', 1), ('light', 2))}},
    'largest number of ticks in 60 with one value of T, per root (min, max over observers)': [int(min(mult[i] for i in OBS)), int(max(mult[i] for i in OBS))],
    'max |T(t) - f t / 30| over a day (max over roots)': float(lin_dev.max()),
}
progress('D lattice time', f'(|f|, |sigma|): {dict(sorted(tabD.items()))}; rings with resting and moving members: {rings_mixed} of {len(ring_sig)}; '
         f'ratios moving/rest: {[str(q) for q in ratios]}; nearest to 0.8660 is {near}; T monotone over a day for {sum(mono)} of 240 roots')

# ------------------------------------------------------------------------------------------------ E what an observer keeps
# (1) one view: positions of the chronons of one sigma class without the root: how many machine states per reading?
# (2) radar gives (t1, t2) only: the root at the event, x, z, T of the event's chronon never enter (by construction).
# (3) phase: is the tick t mod 60 (mod 4) fixed by an observer's own worldline shape? yes if it knows its y; a radar reading does not.
tm = {}
for s in (0, 1, -1):
    idx = np.where(SIG == s)[0]
    # distinct wobble tables: observers of one class whose worldlines coincide for ever (same y2 at all ticks)
    tm[cls_of[s]] = len({Y2[i, O0:O0 + 60].tobytes() for i in idx})
RES['E_observer'] = {
    'machine': 'the step (x, a) -> (x + g(a) n_j, W a) is a bijection with an exact inverse (run 2139; used here to run the worldlines backward)',
    'distinct y-worldlines per class (of 126, 56, 56 roots)': tm,
    'radar': 'a radar reading is (t1, t2); the event\'s root (240 values), its x, z and its lattice time T do not enter; '
             'events off the observer\'s y-line are never reached by +-u2 light, which moves along y only',
    'non-injective': RES['A_true']['event_to_(t1,t2)_collisions'],
    'clock': 'in lattice time T_O the reading of a tick is many-to-one (see D: ticks per value of T) and 28 roots (f = 0) have no advancing clock',
}
progress('E', f'distinct y-worldlines per class: {tm}; radar map event -> (t1, t2) collisions: see results.json')

PROG['done'] = True
RES['runtime_s'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
progress('done', f'{RES["runtime_s"]} s; results.json written')
