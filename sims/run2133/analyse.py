"""run2133: the four measures on a grown net (net.py).

(1) density: meetings and live chi per tick; Alexandrov intervals I(x,y) (events strictly between) against the longest chain L
    (DAG path length) and the tick separation dt; power law |I| ~ L^d against exponential |I| ~ e^(k L); stationarity
    (early half against late half); spread at fixed L (clumping).
(2) balance: the last eight links of each body (and of each chi with >= 8 links), directions by the maps on file
    (F: frame on the links, CRY-1512/1515/1611, root at frame zero; Ft: the same applied to the root at the meeting's
    tick; E3: the three products, CRY-1466/1467; L: the latch's (A, x, y), CRY-1435), defect per harmonic degree
    D_k = sqrt((1/n^2) sum_ij P_k(x_i . x_j)), zero iff the n directions are balanced at degree k; 8 random directions
    give about sqrt(1/8) = 0.354; the cube's eight corners give D_1 = D_2 = D_3 = 0, D_4 = 0.509.
(3) Myrheim-Meyer dimension from the ordering fraction r = R / C(n, 2) of intervals (endpoints included),
    r(d) = Gamma(d+1) Gamma(d/2) / (2 Gamma(3d/2)): r = 1 (d=1), 1/2 (d=2), 0.1 (d=4).
(4) light: chi-links (consecutive events of one chi) with dt >= 2: is the interval between them empty (a causal-set link:
    nothing between, null-like) and what is the longest chain between the two ends?
"""
import math, time
import numpy as np
from scipy.special import gammaln
from scipy.optimize import brentq
from net import ROOTS, CARTAN, WPOW, write_progress
import sys
sys.path.insert(0, '<local-path>')
from physics.tick import generation_day_sums, latch_parts

S_TET = [np.array(v, dtype=float) / 2 for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
VF = np.array([sum(generation_day_sums(r)[i] * S_TET[i] for i in range(4)) for r in ROOTS])
_A1 = np.array([np.sqrt(2), 0, 0]); _A3 = np.array([-1 / np.sqrt(2), np.sqrt(1.5), 0]); _A2 = np.array([0, 0, np.sqrt(2)])
_B = np.array([_A1, _A3, _A2])
def _e3(r):
    p = np.array(r) @ CARTAN
    return np.linalg.solve(_B, np.array([p[0], p[2], p[1]], dtype=float))
VE3 = np.array([_e3(r) for r in ROOTS])
VL = np.array([[float(x) for x in latch_parts(r)] for r in ROOTS])
MAPS = ('F', 'Ft', 'E3', 'L')


def legendre(k, x):
    return [np.ones_like(x), x, (3 * x ** 2 - 1) / 2, (5 * x ** 3 - 3 * x) / 2, (35 * x ** 4 - 30 * x ** 2 + 3) / 8][k]


def defects(vs):
    u = np.array([v / np.linalg.norm(v) for v in vs])
    G = np.clip(u @ u.T, -1, 1)
    return [math.sqrt(max(0.0, legendre(k, G).mean())) for k in (1, 2, 3, 4)]


def link_vec(mapname, rootidx, t):
    if mapname == 'F':
        return VF[rootidx]
    if mapname == 'Ft':
        return VF[WPOW[t % 30][rootidx]]
    if mapname == 'E3':
        return VE3[rootidx]
    return VL[rootidx]


def r_of_d(d):
    return math.exp(gammaln(d + 1) + gammaln(d / 2) - gammaln(3 * d / 2)) / 2


def mm_dim(r):
    if r >= 1:
        return 1.0
    if r <= r_of_d(30):
        return float('inf')
    return brentq(lambda d: r_of_d(d) - r, 0.5, 30)


def bits_to_idx(x, nbytes):
    a = np.frombuffer(x.to_bytes(nbytes, 'little'), dtype=np.uint8)
    return np.nonzero(np.unpackbits(a, bitorder='little'))[0]


def causal(G):
    ev_tick, ev_par = G['ev_tick'], G['ev_par']
    n = len(ev_tick)
    anc = [0] * n
    kids = [[] for _ in range(n)]
    for e in range(n):
        a = 0
        for p in ev_par[e]:
            a |= anc[p] | (1 << p)
            kids[p].append(e)
        anc[e] = a
    desc = [0] * n
    for e in range(n - 1, -1, -1):
        d = 0
        for c in kids[e]:
            d |= desc[c] | (1 << c)
        desc[e] = d
    return anc, desc, kids


def longest(x, y, I_idx, ev_par):
    """Longest DAG path x -> y through the interval (number of links)."""
    inset = set(int(i) for i in I_idx)
    L = {x: 0}
    for z in list(I_idx) + [y]:
        z = int(z)
        best = -1
        for p in ev_par[z]:
            if p in L:
                best = max(best, L[p])
        if best >= 0 and (z in inset or z == y):
            L[z] = best + 1
    return L.get(y, None)


def measure(G, key, rng, n_samples=500, mm_cap=2500, light_samples=1500):
    out = {}
    ev_tick = np.array(G['ev_tick']); ev_par = G['ev_par']
    n = len(ev_tick); nbytes = (n + 7) // 8
    T = int(ev_tick.max())
    pt = G['per_tick']
    out['events'] = n; out['ticks'] = T
    out['per_tick'] = pt
    # growth factor over the last half
    m = np.array([p['meetings'] for p in pt], dtype=float)
    live = np.array([p['live'] for p in pt], dtype=float)
    h = len(m) // 2
    if h >= 2 and (m[h:] > 0).all():
        out['meetings_growth_per_tick'] = float(np.exp(np.polyfit(np.arange(h, len(m)), np.log(m[h:]), 1)[0]))
    out['meetings_per_live_chi_last'] = float(m[-1] / max(live[-1], 1))
    out['meetings_per_live_chi_mean_late'] = float(np.mean(m[h:] / np.maximum(live[h:], 1))) if h else None
    out['distinct_roots_last'] = pt[-1]['distinct_roots']
    write_progress(key, dict(stage='causal closure', events=n))
    t0 = time.time()
    anc, desc, kids = causal(G)
    out['closure_secs'] = round(time.time() - t0, 2)
    # ---- intervals ----
    by_tick = {}
    for e, t in enumerate(ev_tick):
        by_tick.setdefault(int(t), []).append(e)
    samples = []
    dtmax = max(2, min(T - 1, 40))
    tries = 0
    while len(samples) < n_samples and tries < n_samples * 60:
        tries += 1
        dt = int(rng.integers(1, dtmax + 1))
        ty = int(rng.integers(dt + 0, T + 1))
        if ty - dt < 1 or ty not in by_tick or (ty - dt) not in by_tick:
            continue
        y = int(rng.choice(by_tick[ty])); x = int(rng.choice(by_tick[ty - dt]))
        if not (anc[y] >> x) & 1:
            continue
        I = anc[y] & desc[x]
        sz = I.bit_count()
        rec = dict(dt=dt, size=sz, ty=ty)
        if sz <= mm_cap:
            idx = bits_to_idx(I, nbytes) if sz else np.array([], dtype=int)
            rec['L'] = longest(x, y, idx, ev_par)
            Rin = sum((anc[int(z)] & I).bit_count() for z in idx)
            ntot = sz + 2
            Rtot = Rin + 2 * sz + 1
            rec['n'] = ntot; rec['r'] = Rtot / (ntot * (ntot - 1) / 2)
        samples.append(rec)
        if len(samples) % 100 == 0:
            write_progress(key, dict(stage='intervals', done=len(samples), of=n_samples))
    out['n_intervals'] = len(samples)
    # density table by L
    byL = {}
    for s in samples:
        if 'L' in s and s['L'] is not None:
            byL.setdefault(s['L'], []).append(s['size'])
    tab = []
    for L in sorted(byL):
        v = np.array(byL[L], dtype=float)
        tab.append(dict(L=L, count=len(v), mean_size=float(v.mean()), cv=float(v.std() / v.mean()) if v.mean() > 0 else None))
    out['size_by_L'] = tab
    Ls = np.array([t['L'] for t in tab if t['count'] >= 3 and t['mean_size'] > 0 and t['L'] >= 2], dtype=float)
    Ss = np.array([t['mean_size'] for t in tab if t['count'] >= 3 and t['mean_size'] > 0 and t['L'] >= 2])
    if len(Ls) >= 3:
        pw = np.polyfit(np.log(Ls), np.log(Ss), 1); ex = np.polyfit(Ls, np.log(Ss), 1)
        res_pw = np.sum((np.log(Ss) - np.polyval(pw, np.log(Ls))) ** 2); res_ex = np.sum((np.log(Ss) - np.polyval(ex, Ls)) ** 2)
        out['fit_power_exponent'] = float(pw[0]); out['fit_exp_rate'] = float(ex[0])
        out['fit_resid_power'] = float(res_pw); out['fit_resid_exp'] = float(res_ex)
    # stationarity: early vs late intervals at the same L
    half = T / 2
    st = []
    for L in sorted(byL):
        e_ = [s['size'] for s in samples if s.get('L') == L and s['ty'] <= half]
        l_ = [s['size'] for s in samples if s.get('L') == L and s['ty'] > half]
        if len(e_) >= 3 and len(l_) >= 3:
            st.append(dict(L=L, early=float(np.mean(e_)), late=float(np.mean(l_))))
    out['stationarity'] = st
    # dt vs L
    dl = [(s['dt'], s['L']) for s in samples if s.get('L') is not None]
    out['L_over_dt_mean'] = float(np.mean([l / d for d, l in dl])) if dl else None
    # MM
    mm = []
    for s in samples:
        if 'r' in s and s['n'] >= 20:
            mm.append((s['n'], s['r'], mm_dim(s['r'])))
    bins = [(20, 60), (60, 200), (200, 800), (800, 100000)]
    mmt = []
    for lo, hi in bins:
        v = [d for nn, r, d in mm if lo <= nn < hi]
        rr = [r for nn, r, d in mm if lo <= nn < hi]
        if v:
            mmt.append(dict(n_range=[lo, hi], count=len(v), median_d=float(np.median(v)),
                            d_of_mean_r=mm_dim(float(np.mean(rr))), q25=float(np.percentile(v, 25)), q75=float(np.percentile(v, 75))))
    out['mm'] = mmt
    # ---- light ----
    write_progress(key, dict(stage='light'))
    clinks = []
    for evs in G['chi_events']:
        for e1, e2 in zip(evs[:-1], evs[1:]):
            clinks.append((e1, e2, int(ev_tick[e2] - ev_tick[e1])))
    dts = np.array([c[2] for c in clinks])
    out['chi_link_dt_hist'] = {int(k): int(v) for k, v in zip(*np.unique(dts, return_counts=True))}
    long_ = [c for c in clinks if c[2] >= 2 and ev_tick[c[0]] > 0]
    pick = rng.permutation(len(long_))[:light_samples]
    lt = {}
    for i in pick:
        e1, e2, dt = long_[i]
        I = anc[e2] & desc[e1]
        sz = I.bit_count()
        if sz == 0:
            Lc = 1
        elif sz <= mm_cap:
            Lc = longest(e1, e2, bits_to_idx(I, nbytes), ev_par)
        else:
            Lc = None
        b = min(dt, 12)
        d = lt.setdefault(b, dict(n=0, empty=0, Lsum=0, Ln=0, sizes=[]))
        d['n'] += 1; d['empty'] += int(sz == 0); d['sizes'].append(sz)
        if Lc is not None:
            d['Lsum'] += Lc; d['Ln'] += 1
    out['light'] = [dict(dt=k if k < 12 else '>=12', n=v['n'], share_empty=v['empty'] / v['n'],
                         mean_longest_chain=(v['Lsum'] / v['Ln']) if v['Ln'] else None,
                         median_between=float(np.median(v['sizes']))) for k, v in sorted(lt.items())]
    # reference: all related pairs at dt (from the interval samples): share that are causal-set links
    ref = {}
    for s in samples:
        ref.setdefault(min(s['dt'], 12), []).append(s['size'] == 0)
    out['light_ref_all_pairs_share_empty'] = {str(k): float(np.mean(v)) for k, v in sorted(ref.items())}
    # ---- balance ----
    write_progress(key, dict(stage='balance'))
    log = G['log']
    Tl = log[-1][0] if log else 0
    inc = {}   # chi -> list of (t, link root)
    for (t, e, a, b, la, lb, p) in log:
        inc.setdefault(a, []).append((t, la)); inc.setdefault(b, []).append((t, lb))
    # bodies: seeded, and found (pairs that met >= 2 times in the last 30 ticks; components >= 4)
    pc = {}
    for (t, e, a, b, la, lb, p) in log:
        if t > Tl - 30:
            k = (min(a, b), max(a, b)); pc[k] = pc.get(k, 0) + 1
    parent = {}
    def f(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for (a, b), c in pc.items():
        if c >= 2:
            parent[f(a)] = f(b)
    comps = {}
    for x in list(parent):
        comps.setdefault(f(x), []).append(x)
    found = [sorted(v) for v in comps.values() if len(v) >= 4]
    out['bodies_found'] = len(found)
    out['bodies_found_sizes'] = sorted([len(v) for v in found], reverse=True)[:20]
    seeded = G['bodies']
    # seeded bodies still meeting inside in the last 30 ticks
    still = 0
    for mem in seeded:
        ms = set(mem)
        cnt = sum(1 for (t, e, a, b, la, lb, p) in log if t > Tl - 30 and a in ms and b in ms)
        still += int(cnt > 0)
    out['seeded_bodies'] = len(seeded); out['seeded_still_meeting_inside_last_day'] = still

    def body_links(members, mapname):
        ev = []
        for c in members:
            for (t, lr) in inc.get(c, []):
                v = link_vec(mapname, lr, t)
                if np.linalg.norm(v) > 1e-12:
                    ev.append((t, v))
        ev.sort(key=lambda z: z[0])
        return [v for t, v in ev[-8:]]
    bal = {}
    for mapname in MAPS:
        res = {}
        for label, groups in (('seeded', seeded), ('found', found),
                              ('chi', [[c] for c in inc if len(inc[c]) >= 8])):
            D = []
            for g in groups[:400]:
                vs = body_links(g, mapname)
                if len(vs) == 8:
                    D.append(defects(vs))
            if D:
                D = np.array(D)
                res[label] = dict(count=len(D), mean=[float(x) for x in D.mean(0)],
                                  share_D1_zero=float(np.mean(D[:, 0] < 1e-9)),
                                  share_D12_zero=float(np.mean((D[:, 0] < 1e-9) & (D[:, 1] < 1e-9))),
                                  share_D123_zero=float(np.mean((D[:, :3] < 1e-9).all(1))),
                                  share_D1234_zero=float(np.mean((D < 1e-9).all(1))))
        # null: eight links drawn at random from all links of this net
        allv = []
        for (t, e, a, b, la, lb, p) in log:
            for lr in (la, lb):
                v = link_vec(mapname, lr, t)
                if np.linalg.norm(v) > 1e-12:
                    allv.append(v)
        if len(allv) >= 8:
            D = np.array([defects([allv[i] for i in rng.choice(len(allv), 8, replace=False)]) for _ in range(800)])
            res['random_links'] = dict(count=800, mean=[float(x) for x in D.mean(0)],
                                       share_D12_zero=float(np.mean((D[:, :2] < 1e-9).all(1))),
                                       share_D123_zero=float(np.mean((D[:, :3] < 1e-9).all(1))))
        nz = sum(1 for (t, e, a, b, la, lb, p) in log for lr in (la, lb) if np.linalg.norm(link_vec(mapname, lr, t)) < 1e-12)
        res['share_links_without_direction'] = nz / max(1, 2 * len(log))
        bal[mapname] = res
    out['balance'] = bal
    # occupancy (clumping in root space and in meetings per chi)
    mc = np.array([len(v) for v in inc.values()], dtype=float)
    out['meetings_per_chi_cv'] = float(mc.std() / mc.mean()) if len(mc) else None
    return out
