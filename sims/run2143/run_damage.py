"""run2143, measures (2), (3), (5): damage from a one-pixel change; the hand; dependence on the changed root's class.
Random plates are uniform over roots^N, which the tick (a bijection) keeps, so no warm-up is needed.
Kinds: causal sets are EXACT (they depend on the schedule alone); changed sets are COMPUTED (seeds)."""
from plate import *
from scipy.spatial import ConvexHull
import itertools, math
RES = {}


def sources(A):
    """one source per parity class: the sites of the block [0,2)^D (2D: 4; BCC: the 16 sites of a 2x2x2 block of cubes)."""
    if A.kind != 'BCC':
        return [int(A.index(np.array(c))) for c in itertools.product((0, 1), repeat=2)]
    out = []
    for c in itertools.product((0, 1), repeat=3):
        out.append(int(A.index(2 * np.array(c)))); out.append(int(A.index(2 * np.array(c) + 1)))
    return out


def testdirs(A):
    if A.kind == 'SQ':
        return {'+e1': (1, 0), '-e1': (-1, 0), '+e2': (0, 1), '-e2': (0, -1), '+e1+e2': (S3 ** -1 * 1.2247449, S3 ** -1 * 1.2247449), '-e1-e2': (-.70710678, -.70710678),
                '+e1-e2': (.70710678, -.70710678), '-e1+e2': (-.70710678, .70710678)}
    if A.kind == 'TRI':
        d = A.rdirs
        return {'+d1': d[0], '-d1': -d[0], '+d2': d[1], '-d2': -d[1], '+d3': d[2], '-d3': -d[2]}
    d = A.rdirs / np.linalg.norm(A.rdirs[0])
    out = {}
    for i in range(4):
        out[f'+s{i+1}'] = d[i]; out[f'-s{i+1}'] = -d[i]
    for i, n in enumerate('xyz'):
        e = np.zeros(3); e[i] = 1
        out['+' + n] = e; out['-' + n] = -e
    return out


def Tmax(A):
    if A.sched == 'one':
        return A.L - 6
    return A.L // 2 - 2 if A.kind != 'BCC' else A.L // 2 - 1


def legendre(k, x):
    return [np.ones_like(x), x, (3 * x ** 2 - 1) / 2, (5 * x ** 3 - 3 * x) / 2, (35 * x ** 4 - 30 * x ** 2 + 3) / 8][k]


def defects(vs):
    """D_k = sqrt(mean_ij P_k(x_i . x_j)) as sims/run2133/analyse.py; 0 iff balanced at degree k."""
    vs = vs[np.linalg.norm(vs, axis=1) > 0]
    if len(vs) > 3000:
        vs = vs[np.random.default_rng(0).choice(len(vs), 3000, replace=False)]
    u = vs / np.linalg.norm(vs, axis=1)[:, None]
    G = np.clip(u @ u.T, -1, 1)
    return [round(math.sqrt(max(0.0, float(legendre(k, G).mean()))), 4) for k in (1, 2, 3, 4)]


def moments2d(pts):
    """support function h(theta) = max <r, u(theta)>; |c_m| / c_0 for m = 1..6 and the phase of c_3."""
    th = np.linspace(0, 2 * np.pi, 360, endpoint=False)
    u = np.stack([np.cos(th), np.sin(th)], 1)
    h = (pts @ u.T).max(0)
    c = np.fft.rfft(h) / len(th)
    return [round(float(abs(c[m]) / abs(c[0])), 4) for m in range(1, 7)], h


def hull_stats(A, pts):
    try:
        H = ConvexHull(pts)
    except Exception:
        return None
    return dict(hull_measure_in_sites=float(H.volume / A.cell), hull_vertices=int(len(H.vertices)),
                share_of_hull=float(len(pts) / (H.volume / A.cell)))


def causal(A, src, t0, T):
    Rb = np.zeros(A.N, dtype=bool); Rb[src] = True
    out = []
    for t in range(t0, t0 + T):
        A.reach(Rb, t); out.append(Rb.copy())
    return out


def damage(A, ns, seed, T, new=None, track_P=False):
    """ns plates at once; source i = class i mod nclasses, start tick t0 = i mod period (run separately per t0)."""
    srcs = sources(A)
    r2 = np.random.default_rng(seed)
    TD = testdirs(A); U = np.array(list(TD.values()), dtype=float)
    res = dict(n=np.zeros((T, ns)), nc=np.zeros((T, ns)), ext=np.full((T, ns, len(U)), np.nan), extc=np.zeros((T, ns, len(U))),
               origin=np.zeros((T, ns), dtype=bool), olds=[], news=[], D_last=[None] * ns, src=[None] * ns, C_last=[None] * ns)
    P = np.zeros((T, A.N)) if track_P else None
    for t0 in range(A.period):
        ids = [i for i in range(ns) if i % A.period == t0]
        if not ids:
            continue
        S = r2.integers(0, 240, size=(len(ids), A.N))
        S2 = S.copy()
        ss = [srcs[(i // A.period) % len(srcs)] for i in ids]
        rels = {s: A.relreal(s) for s in set(ss)}
        relidx = {s: A.index(A.coords - A.coords[s]) for s in set(ss)}
        caus = {s: causal(A, s, t0, T) for s in set(ss)}
        for j, (i, s) in enumerate(zip(ids, ss)):
            old = int(S[j, s])
            nw = int(r2.integers(0, 239)); nw += nw >= old
            S2[j, s] = nw
            res['olds'].append(old); res['news'].append(nw); res['src'][i] = s
        for tt in range(T):
            A.tick(S, t0 + tt); A.tick(S2, t0 + tt)
            Dm = S != S2
            for j, (i, s) in enumerate(zip(ids, ss)):
                w = np.nonzero(Dm[j])[0]
                res['n'][tt, i] = len(w)
                res['origin'][tt, i] = Dm[j, s]
                if len(w):
                    res['ext'][tt, i] = (rels[s][w] @ U.T).max(0)
                c = caus[s][tt]
                res['nc'][tt, i] = c.sum()
                res['extc'][tt, i] = (rels[s][c] @ U.T).max(0)
                if track_P:
                    np.add.at(P[tt], relidx[s][w], 1)
                if tt == T - 1:
                    res['D_last'][i] = rels[s][w]; res['C_last'][i] = rels[s][c]
                    assert np.abs(A.rel(s)[c]).max() < A.M // 2, 'the causal set wrapped'
    res['P'] = P
    res['dirs'] = list(TD.keys())
    return res


def fit_exp(n, lo, hi):
    t = np.arange(1, len(n) + 1)
    m = (t >= lo) & (t <= hi) & (n > 0)
    return float(np.polyfit(np.log(t[m]), np.log(n[m]), 1)[0])


def cone_test(A):
    """positive span of the acting directions -d_k actually used: is 0 in the interior of their hull (all directions)?"""
    used = sorted(set(k for t in range(A.period) for k in A.dirs_of_tick(t)))
    V = -A.rdirs[used]
    try:
        H = ConvexHull(V)
        inside = bool((H.equations[:, -1] < -1e-9).all())
    except Exception:
        inside = False
    # a pointed cone: is there a w with <w, v> > 0 for all v?  (scan)
    rr = np.random.default_rng(1).normal(size=(20000, V.shape[1]))
    pointed = bool(((rr @ V.T) > 1e-9).all(1).any())
    halfspace = bool(((rr @ V.T) > -1e-9).all(1).any()) and not pointed
    return dict(directions_a_change_moves_along=[[round(float(x), 3) for x in v] for v in V],
                positive_span=('all directions' if inside else ('a pointed cone' if pointed else 'a half space (closed)')))


D2 = {}
for name in ARMS2D + ARMS3D:
    kind = make(name, 8).kind
    sizes = SIZES[kind] + ((32,) if kind == 'BCC' and name in ('BCC3', 'BCC4c', 'BCC4p') else ())
    row = {'positive_span_of_acting_directions': cone_test(make(name, 8))}
    for L in sizes:
        A = make(name, L)
        T = Tmax(A)
        ns = 16 if kind != 'BCC' else (16 if L <= 16 else 8)
        r = damage(A, ns, 500 + L, T)
        n = r['n'].mean(1); nc = r['nc'].mean(1)
        lo, hi = max(2, T // 2), T
        h = max(1, T // 2)
        sp = {d: round(float(np.nanmean(r['ext'][T - 1, :, k] - r['ext'][h - 1, :, k]) / (T - h)), 3) for k, d in enumerate(r['dirs'])}
        spc = {d: round(float(np.mean(r['extc'][T - 1, :, k] - r['extc'][h - 1, :, k]) / (T - h)), 3) for k, d in enumerate(r['dirs'])}
        extT = {d: round(float(np.nanmean(r['ext'][T - 1, :, k])), 2) for k, d in enumerate(r['dirs'])}
        extcT = {d: round(float(np.max(r['extc'][T - 1, :, k])), 2) for k, d in enumerate(r['dirs'])}
        hs = [hull_stats(A, p) for p in r['D_last'] if p is not None and len(p) > A.D + 1]
        hs = [x for x in hs if x]
        hc = hull_stats(A, r['C_last'][0])
        entry = dict(ticks=T, plates=ns, changed_by_tick_mean=[round(float(v), 1) for v in n], causal_by_tick_mean=[round(float(v), 1) for v in nc],
                     causal_by_tick_class0=[int(v) for v in r['nc'][:, 0]],
                     growth_exponent_changed=round(fit_exp(n, lo, hi), 3), growth_exponent_causal=round(fit_exp(nc, lo, hi), 3), fit_window=[lo, hi],
                     changed_over_t_to_the_D_last=round(float(n[-1] / T ** A.D), 4), causal_over_t_to_the_D_last=round(float(nc[-1] / T ** A.D), 4),
                     filled_share_of_causal_set=round(float(n[-1] / nc[-1]), 3),
                     filled_share_of_convex_hull=round(float(np.mean([x['share_of_hull'] for x in hs])), 3) if hs else None,
                     causal_set_share_of_its_hull=round(hc['share_of_hull'], 3) if hc else None, causal_hull_vertices=hc['hull_vertices'] if hc else None,
                     front_speed_changed=sp, front_speed_causal=spc, extent_changed_last=extT, extent_causal_last=extcT,
                     ticks_with_no_difference=int((r['n'] == 0).sum()), least_changed_in_any_tick_after_3=int(r['n'][3:].min()) if T > 3 else None,
                     source_pixel_differs_share_of_ticks=round(float(r['origin'].mean()), 3))
        if A.D == 2:
            mm = np.mean([moments2d(p)[0] for p in r['D_last'] if p is not None and len(p)], 0)
            entry['support_function_moments_changed_m1_to_6'] = [round(float(v), 4) for v in mm]
            entry['support_function_moments_causal_m1_to_6'] = moments2d(r['C_last'][0])[0]
            H = ConvexHull(r['C_last'][0])
            entry['causal_hull_polygon_class0'] = [[round(float(x), 2) for x in r['C_last'][0][v]] for v in H.vertices]
        else:
            allp = np.concatenate([p for p in r['D_last'] if p is not None and len(p)])
            entry['defects_D1_to_D4_changed_sites'] = defects(allp)
            hv = []
            for p in r['D_last']:
                if p is not None and len(p) > 4:
                    try: hv.append(p[ConvexHull(p).vertices])
                    except Exception: pass
            entry['defects_D1_to_D4_changed_hull_vertices'] = defects(np.concatenate(hv)) if hv else None
            entry['defects_D1_to_D4_causal_sites'] = defects(r['C_last'][0])
            try:
                entry['defects_D1_to_D4_causal_hull_vertices'] = defects(r['C_last'][0][ConvexHull(r['C_last'][0]).vertices])
            except Exception:
                entry['defects_D1_to_D4_causal_hull_vertices'] = None
        row[str(L)] = entry
    D2[name] = row
    Lk = str(sizes[-1]); e = row[Lk]
    progress('damage', name, f"span: {row['positive_span_of_acting_directions']['positive_span']}; L={Lk}, {e['ticks']} ticks: changed {e['changed_by_tick_mean'][-1]} of causal {e['causal_by_tick_mean'][-1]} "
             f"(share {e['filled_share_of_causal_set']}); exponent changed {e['growth_exponent_changed']} causal {e['growth_exponent_causal']}; speeds changed {e['front_speed_changed']}; causal {e['front_speed_causal']}; "
             f"no-difference ticks {e['ticks_with_no_difference']}; source differs {e['source_pixel_differs_share_of_ticks']}"
             + (f"; moments {e['support_function_moments_changed_m1_to_6']}; causal hull vertices {e['causal_hull_vertices']}" if 'support_function_moments_changed_m1_to_6' in e else f"; defects changed {e['defects_D1_to_D4_changed_sites']} causal {e['defects_D1_to_D4_causal_sites']}"))
RES['D2_damage'] = D2
save('damage', RES)


# ---- (3) the hand: the averaged wake P(x) (share of plates in which pixel x differs) and its symmetries
def group(kind):
    if kind == 'SQ':
        g = []
        for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            g.append((f'rot e1->({a},{b})', np.array([[a, -b], [b, a]])))
            g.append((f'mir e1->({a},{b})', np.array([[a, b], [b, -a]])))
        return g
    if kind == 'TRI':                                   # lattice coordinates (x1, x2) on d1, d2; d3 = -d1 - d2
        d = [np.array((1, 0)), np.array((0, 1)), np.array((-1, -1))]
        g = []
        for perm in itertools.permutations(range(3)):
            for sgn in (1, -1):
                Mx = np.stack([sgn * d[perm[0]], sgn * d[perm[1]]], 1)   # columns: images of d1, d2
                even = perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
                g.append((('rot' if even else 'mir') + f" d->{'-' if sgn < 0 else ''}{[p + 1 for p in perm]}", Mx))
        return g
    g = []                                              # BCC: permutations of the four links, with or without inversion
    s = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)])
    for perm in itertools.permutations(range(4)):
        Mx = np.linalg.solve(s[:3].astype(float), s[list(perm)][:3].astype(float)).T
        Mi = np.rint(Mx).astype(int)
        assert (Mi @ s.T == s[list(perm)].T).all()
        par = sum(1 for i in range(4) for j in range(i) if perm[j] > perm[i]) % 2
        for sgn in (1, -1):
            cls = ('rot' if par == 0 else 'mir') if sgn == 1 else ('inv-rot' if par == 0 else 'inv-mir')
            g.append((f"{cls} s->{'-' if sgn < 0 else ''}{[p + 1 for p in perm]}", sgn * Mi))
    return g


def gdist(A, P, Q, Mx):
    """sum |P(x) - Q(g x)| / (sum P + sum Q): 0 = Q is the image of P, 1 = disjoint."""
    idx = A.index((A.rel(0) @ Mx.T))
    return float(np.abs(P - Q[idx]).sum() / (P.sum() + Q.sum()))


def pmap(A, ns, seed, T):
    """the averaged wake: P[t, x] = share of plates in which the pixel at displacement x from the changed one differs."""
    srcs = sources(A); r2 = np.random.default_rng(seed)
    P = np.zeros((T, A.N)); tot = 0
    for t0 in range(A.period):
        for s in srcs:
            g = max(1, ns // (A.period * len(srcs)))
            S = r2.integers(0, 240, size=(g, A.N)); S2 = S.copy()
            S2[:, s] = (S[:, s] + r2.integers(1, 240, size=g)) % 240
            ri = A.index(A.coords - A.coords[s])
            for tt in range(T):
                A.tick(S, t0 + tt); A.tick(S2, t0 + tt)
                P[tt, ri] += (S != S2).sum(0)
            tot += g
    return P / tot


def cross_stat(A, Q, Mx):
    """share of the wake's squared weight that is odd under g, from independent quarters (unbiased; 0 = no hand)."""
    idx = A.index((A.rel(0) @ Mx.T))
    vals = []
    for i in range(len(Q)):
        for j in range(i):
            Ai = Q[i] - Q[i][idx]; Aj = Q[j] - Q[j][idx]
            vals.append(float((Ai * Aj).sum() / (2 * (Q[i] * Q[j]).sum())))
    return round(float(np.mean(vals)), 5), round(float(np.std(vals) / len(vals) ** 0.5), 5)


H3 = {}
PM = {}
for name in ARMS2D + ['BCC3', 'BCC4c', 'BCC4p']:
    kind = make(name, 8).kind
    L = 32 if kind != 'BCC' else 16
    A = make(name, L); T = Tmax(A)
    if name == 'Q2': T = 26
    nq = 1024 if kind != 'BCC' else 256
    Q = [pmap(A, nq, 31 + q, T) for q in range(4)]
    P = sum(Q) / 4
    PM[name] = P
    noise = float(np.abs(Q[0][-1] + Q[1][-1] - Q[2][-1] - Q[3][-1]).sum() / (4 * P[-1].sum()))
    G = group(kind)
    dl = {lab: round(gdist(A, P[-1], P[-1], Mx), 4) for lab, Mx in G}
    odd = {lab: cross_stat(A, [q[-1] for q in Q], Mx) for lab, Mx in G}
    tm = max(1, T // 3)
    odd_early = {lab: cross_stat(A, [q[tm - 1] for q in Q], Mx) for lab, Mx in G}
    cl = causal(A, 0, 0, T)[-1].astype(float)
    cs = [lab for lab, Mx in G if gdist(A, cl, cl, Mx) == 0]
    rr = A.relreal(0)
    com = [[round(float(x), 3) for x in (P[tt][:, None] * rr).sum(0) / P[tt].sum()] for tt in range(T)]
    ent = dict(plates=4 * nq, ticks=T, L=L, split_half_distance_noise_floor=round(noise, 4), distance_to_own_image_last_tick=dl,
               odd_share_under_each_symmetry_last_tick_value_and_error=odd, odd_share_at_tick=tm, odd_share_under_each_symmetry_early=odd_early,
               symmetries_of_the_causal_set_class0=cs, centre_of_changed_weight_by_tick=com)
    if kind != 'BCC':
        th = np.arctan2(rr[:, 1], rr[:, 0])
        ent['phase_of_third_angular_moment_by_tick_turns'] = [round(float(np.angle((P[tt] * np.exp(3j * th)).sum()) / (2 * np.pi)), 3) for tt in range(T)]
        ent['size_of_angular_moments_m1_m2_m3_m4_m6_last'] = [round(float(abs((P[-1] * np.exp(1j * m * th)).sum()) / P[-1].sum()), 4) for m in (1, 2, 3, 4, 6)]
        Lh = 12
        pic = []
        for b2 in range(Lh, -Lh - 1, -1):
            row = ''
            for a1 in range(-Lh, Lh + 1):
                v = P[-1][A.index(np.array((a1, b2)))]
                row += '#' if v > 0.75 else ('+' if v > 0.5 else ('-' if v > 0.25 else ('.' if v > 0.02 else ' ')))
            pic.append(row)
        ent['averaged_wake_last_tick_lattice_coordinates_x1_right_x2_up'] = pic
    H3[name] = ent
    sm = [(k, v) for k, v in odd.items() if abs(v[0]) < 3 * v[1] + 2e-4]
    progress('hand', name, f"{4 * nq} plates, tick {T}: noise floor {noise:.4f}; images with no odd part within error: {[k for k, v in sm]}; "
             f"odd share under the others: {min([v[0] for k, v in odd.items() if (k, v) not in sm], default=None)} to {max([v[0] for k, v in odd.items() if (k, v) not in sm], default=None)}; "
             f"causal set symmetries (class 0) {cs if len(cs) < 8 else len(cs)}; centre at last tick {com[-1]}")
# the two orders and the two partitions against each other
A = make('TRI123', 32); G = group('TRI')
cross = {}
for a, b in (('TRI123', 'TRI132'), ('TRI123', 'TRI132B'), ('TRI123', 'TRI123B'), ('TRI132', 'TRI123B')):
    dd = {lab: round(gdist(A, PM[a][-1], PM[b][-1], Mx), 4) for lab, Mx in G}
    cross[f"{a}_vs_{b}"] = dict(sorted(dd.items(), key=lambda kv: kv[1])[:4])
# exact: is run (132, B) the mirror image of run (123, A) plate by plate?
Aa = make('TRI123', 16); Ab = make('TRI132B', 16)
Mx = [m for lab, m in G if lab == 'mir d->[1, 3, 2]'][0]
idx = Aa.index(Aa.coords @ Mx.T)                      # site x -> site g x
S = np.random.default_rng(5).integers(0, 240, size=Aa.N); Sm = np.zeros_like(S); Sm[idx] = S
ok = True
for t in range(40):
    Aa.tick(S, t); Ab.tick(Sm, t); ok &= bool((Sm[idx] == S).all())
Ac = make('TRI132', 16); Sc = np.zeros_like(S); S = np.random.default_rng(5).integers(0, 240, size=Aa.N); Sc[idx] = S; S1 = S.copy()
okc = True
for t in range(40):
    Aa.tick(S1, t); Ac.tick(Sc, t); okc &= bool((Sc[idx] == S1).all())
# is there ANY lattice symmetry (point group x translations of the parity classes) taking TRI123 to TRI132, same partition?
anyiso = []
for lab, Mg in G:
    for sh in itertools.product((0, 1), repeat=2):
        idg = Aa.index(Aa.coords @ Mg.T + np.array(sh))
        for dt in (0, 1):
            S1 = np.random.default_rng(6).integers(0, 240, size=Aa.N); Sg = np.zeros_like(S1); Sg[idg] = S1
            good = True
            for t in range(6):
                Aa.tick(S1, t); Ac.tick(Sg, t + dt)
                if not (Sg[idg] == S1).all():
                    good = False; break
            if good: anyiso.append((lab, sh, dt))
H3['orders_and_partitions'] = dict(averaged_wakes_closest_images=cross, run_132_B_is_exact_mirror_image_of_run_123_A_40_ticks=bool(ok),
                                   run_132_A_is_exact_mirror_image_of_run_123_A=bool(okc),
                                   lattice_symmetries_taking_123A_to_132A=[str(x) for x in anyiso])
progress('hand', 'orders', f"(132,B) = mirror of (123,A) exactly: {ok}; (132,A) = that mirror of (123,A): {okc}; any symmetry taking (123,A) to (132,A): {anyiso}; averaged wakes: {cross}")
RES['H3_hand'] = H3
save('damage', RES)

# ---- (5) dependence on the changed root's class
C5 = {}
for name, L, trials in (('Q2', 32, 3072), ('SQ3a', 32, 3072), ('SQ3b', 32, 3072), ('TRI123', 32, 3072), ('BCC3', 12, 3072), ('BCC4c', 12, 3072)):
    A = make(name, L); T = Tmax(A) if name != 'Q2' else 24
    T = min(T, 10)if name != 'Q2' else T
    r = damage(A, trials, 9000, T)
    nfin = r['n'][-1]
    # olds/news were appended in the order of the t0 groups: rebuild the per-plate order
    order = [i for t0 in range(A.period) for i in range(trials) if i % A.period == t0]
    old = np.zeros(trials, dtype=int); new = np.zeros(trials, dtype=int)
    old[order] = r['olds']; new[order] = r['news']
    def summ(lab):
        out = {}
        for v in sorted(set(lab.tolist())):
            x = nfin[lab == v]
            out[str(v)] = dict(trials=int(len(x)), mean=round(float(x.mean()), 2), sem=round(float(x.std() / max(1, len(x)) ** 0.5), 2))
        gm = nfin.mean()
        eta2 = float(sum((nfin[lab == v].mean() - gm) ** 2 * (lab == v).sum() for v in set(lab.tolist())) / ((nfin - gm) ** 2).sum())
        return out, round(eta2, 5)
    keep = PR[new, old] != -2
    def zmax(lab):
        """largest difference between the means of the classes -1, 0, 1 in units of its standard error (opposite-root trials left out)."""
        best = 0.0; diff = 0.0
        for u in (-1, 0, 1):
            for v in (-1, 0, 1):
                if u < v:
                    x = nfin[keep & (lab == u)]; y = nfin[keep & (lab == v)]
                    se = (x.var() / len(x) + y.var() / len(y)) ** 0.5
                    z = abs(x.mean() - y.mean()) / se
                    if z > best: best, diff = float(z), float(x.mean() - y.mean())
        return round(best, 2), round(diff, 2)
    u, eu = summ(U2P[new]); b, eb = summ(G1[new]); p, ep = summ(PR[new, old])
    zu, zb, zp = zmax(U2P[new]), zmax(G1[new]), zmax(PR[new, old])
    C5[name] = dict(L=L, ticks=T, trials=trials, overall_mean=round(float(nfin.mean()), 2), overall_sd=round(float(nfin.std()), 2),
                    by_u2_of_new_root=u, by_bit_W_new_theta=b, by_product_new_old=p,
                    largest_class_difference_in_standard_errors_and_in_pixels=dict(u2_class=zu, bit=zb, product_new_old=zp),
                    relative_difference=dict(u2_class=round(zu[1] / float(nfin.mean()), 4), bit=round(zb[1] / float(nfin.mean()), 4)))
    progress('classes', name, f"changed after {T} ticks: mean {nfin.mean():.1f} sd {nfin.std():.1f}; largest difference between classes -1, 0, 1 (standard errors, pixels): "
             f"<new,u2> {zu}, bit {zb}, <new,old> {zp}; <new,old> = -2: {p.get('-2', {}).get('mean')}")
RES['C5_classes'] = C5
save('damage', RES)
