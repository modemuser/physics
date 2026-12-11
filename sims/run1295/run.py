"""Run 1295: a quarter-turn tick and the mirrored rule only in a REGION (exploring, not adopted). See lab_notes.md.
Line walk of run 1234 / run 1287 (coin (cos th, -i sin th), then A one place up, B one place down), ring of 6001 places."""
import numpy as np, json, itertools, sys
OUT = '<local-path>'
X = 3000; x = np.arange(-X, X + 1); n = len(x)

def tick(A, B, th, fA=None, fB=None):
    c, s = np.cos(th), np.sin(th)
    A2 = np.roll(c * A - 1j * s * B, 1); B2 = np.roll(-1j * s * A + c * B, -1)
    if fA is not None: A2 = A2 * fA
    if fB is not None: B2 = B2 * fB
    return A2, B2
def Rrev(A, B): return np.roll(B, 1), np.roll(A, -1)
def dens(A, B): return abs(A) ** 2 + abs(B) ** 2
def written(A, B): return 2 * (np.conj(A) * B).real
def vec(A, B): return np.concatenate([A, B])
def ov(u, v):
    nu, nv = np.linalg.norm(u), np.linalg.norm(v)
    return float(abs(np.vdot(u, v)) / (nu * nv)) if nu > 1e-12 and nv > 1e-12 else float('nan')
def width(A, B):
    e = dens(A, B); t = e.sum(); m = (e * x).sum() / t; return float(np.sqrt((e * (x - m) ** 2).sum() / t)), float(m)

def bloch_vec(th, k0):
    c, s = np.cos(th), np.sin(th)
    def eig(k):
        Mk = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]]); return np.linalg.eig(Mk)
    w, V = eig(k0); ph = np.angle(w); out = []
    for j in range(2):
        h = 1e-5
        def eph(k):
            ww, VV = eig(k); jj = np.argmin(abs(np.angle(ww * np.exp(-1j * ph[j])))); return np.angle(ww[jj])
        v = -(eph(k0 + h) - eph(k0 - h)) / (2 * h); out.append((v, V[:, j]))
    out.sort(key=lambda t: -t[0]); return out[0]
def packet(th, sigma, xc, k0):
    g = np.exp(-(x - xc) ** 2 / (4 * sigma ** 2)).astype(complex)
    if k0 == 0: A = g.copy(); B = g.copy()
    else:
        v, vc = bloch_vec(th, k0); ph = np.exp(1j * k0 * x); A = g * ph * vc[0]; B = g * ph * vc[1]
    nr = np.sqrt(dens(A, B).sum()); return A / nr, B / nr

def evolve_plain(A, B, th, T):
    for _ in range(T): A, B = tick(A, B, th)
    return A, B
def stage2(A, B, th, ins, T, record=False, quarter=True):
    """one tick with pi/2 inside (th outside) if quarter, then T ticks with -th inside (th outside)"""
    fq = np.where(ins, np.pi / 2, th); fm = np.where(ins, -th, th)
    rec = []
    if quarter:
        A, B = tick(A, B, fq)
    if record: rec.append((A, B))
    for _ in range(T):
        A, B = tick(A, B, fm)
        if record: rec.append((A, B))
    return A, B, rec
def region(c, w):
    a = c - w // 2; b = a + w - 1; return a, b, (x >= a) & (x <= b)
def near(ia, ib, k): return (abs(x - ia) <= k) | (abs(x - ib) <= k)
def tv(e1, e2): return float(0.5 * abs(e1 - e2).sum())

# ---------- (a)
def part_a(th, sigma, k0, w, T, edge_d=None):
    A0, B0 = packet(th, sigma, 0, k0)
    AT, BT = evolve_plain(A0, B0, th, T)
    wd, c = width(AT, BT); c = int(round(c))
    if edge_d is None:
        a, b, ins = region(c // 2, w)      # centred on the middle of the trajectory (start 0 .. switch c)
    else:                                   # one edge at distance edge_d left of the switch centre, the other far away
        a = c - edge_d; b = a + 1599; ins = (x >= a) & (x <= b)
    eT = dens(AT, BT)
    sh = {'outside_region': float(eT[~ins].sum()), 'within_3_of_edges': float(eT[near(a, b, 3)].sum()), 'within_10': float(eT[near(a, b, 10)].sum()),
          'within_T+2': float(eT[near(a, b, T + 2) | ~ins].sum())}
    Af, Bf, rec = stage2(AT, BT, th, ins, T, record=False)
    ra, rb = Rrev(A0, B0); refA, refB = -1j * ra, -1j * rb; ref = vec(refA, refB); fin = vec(Af, Bf)
    o = ov(ref, fin); er = dens(refA, refB); ef = dens(Af, Bf); e0 = dens(A0, B0)
    # uniform (no region) check: exact replay
    Au, Bu, recu = stage2(AT, BT, th, np.ones(n, bool), T, record=True)
    uni = float(np.abs(vec(Au, Bu) - ref).max())
    # the exact trajectory (uniform replay) as seen by the region: weight outside the region, weight on the edge places, at each tick of stage 2
    outs = [float(dens(*s)[~ins].sum()) for s in recu]; edg = [float(dens(*s)[near(a, b, 1)].sum()) for s in recu]
    traj = {'max_ref_weight_outside_region_over_stage2': max(outs), 'sum_ref_weight_on_edge_places_(|x-edge|<=1)': float(sum(edg))}
    err_max = float(np.abs(fin - ref).max())
    # cut test
    cutm = near(a, b, T + 2) | ~ins
    AC, BC = np.where(cutm, 0, AT), np.where(cutm, 0, BT)
    Ac, Bc, _ = stage2(AC, BC, th, ins, T); Acu, Bcu, _ = stage2(AC, BC, th, np.ones(n, bool), T)
    cut_diff = float(np.abs(vec(Ac, Bc) - vec(Acu, Bcu)).max()); cut_norm2 = float(dens(AC, BC).sum())
    # mismatch decomposition
    d = fin - ref; dA, dB = d[:n], d[n:]; ed = dens(dA, dB)
    # leak: weight outside the region at the end, and 50 ticks later (same region rule)
    out_end = float(ef[~ins].sum())
    # evolve further 50 ticks mirrored/outside
    fm = np.where(ins, -th, th); A2, B2 = Af, Bf
    for _ in range(50): A2, B2 = tick(A2, B2, fm)
    e2 = dens(A2, B2)
    dist = lambda e: float((e[~ins] * np.minimum(abs(x[~ins] - a), abs(x[~ins] - b))).sum() / max(e[~ins].sum(), 1e-300))
    return {'T': T, 'centre': c, 'width_at_switch': wd, 'edges': [int(a), int(b)], 'shares_at_switch': sh,
            'overlap': o, 'miss_1_minus_overlap2': 1 - o * o, 'max_amount_error_vs_ref': err_max, 'trajectory': traj, 'norm_dist_sq': float(ed.sum()),
            'tv_density_vs_ref(-iR psi0)': tv(ef, er), 'tv_density_vs_start': tv(ef, e0), 'tv_ref_vs_start': tv(er, e0),
            'uniform_replay_max_err': uni, 'cut_test_max_diff_vs_uniform': cut_diff, 'cut_test_core_weight': cut_norm2,
            'mismatch_weight_inside_region': float(ed[ins].sum()), 'mismatch_weight_outside': float(ed[~ins].sum()),
            'final_weight_outside_region': out_end, 'ref_weight_outside_region': float(er[~ins].sum()),
            'outside_weight_plus50': float(e2[~ins].sum()), 'mean_dist_of_outside_part_from_edge_end': dist(ef), 'mean_dist_plus50': dist(e2),
            'norm_kept': float(abs(ef.sum() - 1))}

# ---------- (b)
def static_rule(rule, th, ins):
    S = ins; Sp = np.roll(S, -1); Sm = np.roll(S, 1)
    Bin, Bout = S & ~Sp, ~S & Sp; Ain, Aout = S & ~Sm, ~S & Sm
    fA = np.ones(n, complex); fB = np.ones(n, complex)
    f = np.where(S, -th, th) if rule in ('R1',) else np.full(n, th)
    if rule == 'R2': fB[Bin | Bout] = -1
    if rule == 'R3a': fB[Bin] = 1j; fB[Bout] = -1j
    if rule == 'R3b': fB[Bin] = 1j; fB[Bout] = -1j; fA[Ain] = 1j; fA[Aout] = -1j
    return f, fA, fB
def part_b(th, sigma, k0, T):
    uni_ins_all = np.ones(n, bool)
    xc0 = 0
    A0, B0 = packet(th, sigma, 0, k0); At, Bt = evolve_plain(A0, B0, th, T); c = int(round(width(At, Bt)[1]))
    A0, B0 = packet(th, sigma, -c, k0); AT, BT = evolve_plain(A0, B0, th, T)
    ins = (x >= 0) & (x < 800); e = dens(AT, BT)
    out = {'T': T, 'centre_at_switch': width(AT, BT)[1], 'weight_inside_at_switch': float(e[ins].sum()), 'weight_outside_at_switch': float(e[~ins].sum())}
    ra, rb = Rrev(A0, B0); ref = vec(-1j * ra, -1j * rb); eref = dens(-1j * ra, -1j * rb)
    Af, Bf, rec = stage2(AT, BT, th, ins, T, record=True); fin = vec(Af, Bf); ef = dens(Af, Bf)
    # plain all the way 2T+1
    Ap, Bp = evolve_plain(A0, B0, th, 2 * T + 1); ep = dens(Ap, Bp)
    out['overlap_total_with_ref'] = ov(ref, fin)
    out['inside_part_overlap_with_ref_inside'] = ov(np.where(np.tile(ins, 2), ref, 0), np.where(np.tile(ins, 2), fin, 0))
    out['outside_part_overlap_with_ref_outside'] = ov(np.where(np.tile(ins, 2), 0, ref), np.where(np.tile(ins, 2), 0, fin))
    out['outside_part_overlap_with_plain_all_outside'] = ov(np.where(np.tile(ins, 2), 0, vec(Ap, Bp)), np.where(np.tile(ins, 2), 0, fin))
    out['weights_end'] = {'inside_region': float(ef[ins].sum()), 'outside_region': float(ef[~ins].sum()), 'ref_inside': float(eref[ins].sum()), 'ref_outside': float(eref[~ins].sum()),
                          'plain_all_inside': float(ep[ins].sum()), 'plain_all_outside': float(ep[~ins].sum())}
    out['tv_end_vs_ref'] = tv(ef, eref); out['tv_end_vs_plain_all'] = tv(ef, ep)
    # static rules from the switch (no quarter tick)
    tvs = {}; peaks = {}
    series = {}
    for rule in ('R0', 'R1', 'R2', 'R3a', 'R3b'):
        f, fA, fB = static_rule(rule, th, ins); A, B = AT.copy(), BT.copy(); mx = 0
        for t in range(T + 1):
            A, B = tick(A, B, f, fA, fB)
            if t == 0:
                pass
        series[rule] = (A, B)
        tvs[rule] = tv(dens(A, B), ef)
    # more informative: the same comparison at each tick of stage 2: the region run has T+1 ticks (quarter + T), static rules T+1 ticks too
    maxtv = {r: 0.0 for r in series}
    stat_state = {}
    for rule in series:
        f, fA, fB = static_rule(rule, th, ins); A, B = AT.copy(), BT.copy(); stat_state[rule] = (f, fA, fB, A, B)
    for t in range(T + 1):
        Ar, Br = rec[t]; er = dens(Ar, Br)
        for rule in stat_state:
            f, fA, fB, A, B = stat_state[rule]; A, B = tick(A, B, f, fA, fB); stat_state[rule] = (f, fA, fB, A, B)
            maxtv[rule] = max(maxtv[rule], tv(dens(A, B), er))
    out['tv_end_region_vs_static_rules(R1=mirrored)'] = tvs; out['max_tv_over_stage2_region_vs_static_rules'] = maxtv
    # the static rules among themselves at the end
    out['tv_end_R1_vs_R2'] = tv(dens(*series['R1']), dens(*series['R2'])); out['tv_end_R1_vs_R0'] = tv(dens(*series['R1']), dens(*series['R0']))
    # written amount 2Re(conj A B): totals per stage, inside / outside / at the edge (|x|<=2)
    ed = np.abs(x) <= 2
    uni_ins = np.ones(n, bool)
    Au, Bu, recu = stage2(AT, BT, th, uni_ins, T, record=True)
    Wr = {'in': 0.0, 'out': 0.0, 'edge': 0.0}; Wu = dict(Wr); Wp = dict(Wr)
    Aq, Bq = AT.copy(), BT.copy()
    for t in range(T + 1):
        w1 = written(*rec[t]); w2 = written(*recu[t])
        Wr['in'] += float(w1[ins].sum()); Wr['out'] += float(w1[~ins].sum()); Wr['edge'] += float(w1[ed].sum())
        Wu['in'] += float(w2[ins].sum()); Wu['out'] += float(w2[~ins].sum()); Wu['edge'] += float(w2[ed].sum())
        Aq, Bq = tick(Aq, Bq, th); w3 = written(Aq, Bq)
        Wp['in'] += float(w3[ins].sum()); Wp['out'] += float(w3[~ins].sum()); Wp['edge'] += float(w3[ed].sum())
    out['written_stage2_sums'] = {'region_run': Wr, 'uniform_replay(-iR exact)': Wu, 'plain_continuation': Wp}
    # first-T written (stage 1) for reference: what the forward run wrote
    A, B = A0.copy(), B0.copy(); W1 = {'in': 0.0, 'out': 0.0}
    for t in range(T):
        A, B = tick(A, B, th); w1 = written(A, B); W1['in'] += float(w1[ins].sum()); W1['out'] += float(w1[~ins].sum())
    out['written_stage1_sums_forward'] = W1
    # the clean split: psi_T = psi_in + psi_out (places); U linear. Piece-wise references: exact replay of each piece (uniform rule) and plain continuation.
    msk = np.tile(ins, 2); psiT = vec(AT, BT)
    parts = {}
    for name, sel in (('inside_half', msk), ('outside_half', ~msk)):
        pa = np.where(sel, psiT, 0); pA, pB = pa[:n], pa[n:]; w0 = float(np.linalg.norm(pa) ** 2)
        fA_, fB_, _ = stage2(pA, pB, th, ins, T); uA, uB, _ = stage2(pA, pB, th, uni_ins_all, T)
        cA, cB = pA, pB
        for _ in range(T + 1): cA, cB = tick(cA, cB, th)
        Ureg = vec(fA_, fB_); Uuni = vec(uA, uB); Cpl = vec(cA, cB)
        parts[name] = {'weight': w0, 'overlap_with_own_exact_replay': ov(Ureg, Uuni), 'norm_dist_sq_to_own_replay_over_weight': float(np.linalg.norm(Ureg - Uuni) ** 2 / w0),
                       'overlap_with_plain_continuation': ov(Ureg, Cpl), 'norm_dist_sq_to_plain_continuation_over_weight': float(np.linalg.norm(Ureg - Cpl) ** 2 / w0),
                       'weight_left_in_region_end': float(dens(fA_, fB_)[ins].sum() / w0), 'own_replay_weight_in_region_end': float(dens(uA, uB)[ins].sum() / w0),
                       'plain_continuation_weight_in_region_end': float(dens(cA, cB)[ins].sum() / w0)}
    out['split_pieces'] = parts
    return out

# ---------- (c)
def build_net(kind, seed=1295):
    if kind == 'ring':
        N = 31; src = []; dst = []
        for i in range(N): src.append(i); dst.append((i + 1) % N)
        for i in range(N): src.append((i + 1) % N); dst.append(i)
        rev = [N + i for i in range(N)] + [i for i in range(N)]; P = N
    else:
        rng = np.random.default_rng(seed); P = 20
        while True:
            stubs = np.repeat(np.arange(P), 4); rng.shuffle(stubs); es = set(); ok = True
            for i in range(0, len(stubs), 2):
                u, v = int(stubs[i]), int(stubs[i + 1])
                if u == v or (min(u, v), max(u, v)) in es: ok = False; break
                es.add((min(u, v), max(u, v)))
            if ok: break
        es = sorted(es); src = []; dst = []; rev = []
        m = len(es)
        for (u, v) in es: src.append(u); dst.append(v)
        for (u, v) in es: src.append(v); dst.append(u)
        rev = [m + i for i in range(m)] + [i for i in range(m)]
    src = np.array(src); dst = np.array(dst); rev = np.array(rev); L = len(src)
    q = np.array([(dst == p).sum() for p in range(P)], float)
    return src, dst, rev, q, L
def step_matrix(net, theta):
    src, dst, rev, q, L = net; th = np.broadcast_to(theta, (len(q),)) if np.ndim(theta) == 0 else theta
    S = np.zeros((L, L), complex)
    for l in range(L):
        p = src[l]; S[l, dst == p] += 2 * np.cos(th[p]) / q[p]; S[l, rev[l]] -= np.exp(1j * th[p])
    return S
def Rmat(net):
    src, dst, rev, q, L = net; R = np.zeros((L, L)); R[np.arange(L), rev] = 1; return R
def best_phase_dist(M, R):
    t = np.trace(R.T @ M); phi = np.angle(t); L = M.shape[0]
    return float(np.linalg.norm(M - np.exp(1j * phi) * R) / np.sqrt(L)), float(phi), float(np.linalg.norm(M + 1j * R) / np.sqrt(L))
def part_c():
    res = {}
    for kind in ('ring', 'random4'):
        net = build_net(kind); R = Rmat(net); L = net[4]; r = {}
        # sanity: the quarter tick is -iR
        r['step(pi/2)+iR_max'] = float(np.abs(step_matrix(net, np.pi / 2) + 1j * R).max())
        r['unitarity_step(pi/4)'] = float(np.linalg.norm(step_matrix(net, np.pi / 4).conj().T @ step_matrix(net, np.pi / 4) - np.eye(L)))
        rows = {}
        for nn in range(1, 7):
            S = step_matrix(net, np.pi / (2 * nn)); M = np.linalg.matrix_power(S, nn)
            bd, phi, d_miI = best_phase_dist(M, R)
            # best fit: M = U R with U diag? report: how much of M's weight is on the reversed link (diagonal of R M^T)
            frac = float((np.abs(M[np.arange(L), net[2]]) ** 2).sum() / (np.abs(M) ** 2).sum())
            rows[nn] = {'dist_to_-iR': d_miI, 'dist_to_best_phase_R': bd, 'best_phase_rad': phi, 'weight_of_M_on_reversed_link_entries': frac,
                        'unitary_defect': float(np.linalg.norm(M.conj().T @ M - np.eye(L)))}
        r['n_ticks_at_pi/(2n)'] = rows
        S = step_matrix(net, np.pi / 4); S2 = S @ S
        r['S(pi/4)^2_structure'] = {'dist_to_-iR': float(np.linalg.norm(S2 + 1j * R) / np.sqrt(L)), 'rank_of_(S2+iR)': int(np.linalg.matrix_rank(S2 + 1j * R, tol=1e-9)),
                                    'nonzero_entries_of_S2_per_row_max': int(max((np.abs(S2) > 1e-12).sum(1))), 'nonzero_entries_of_R_per_row': 1}
        # S2 acts on a start: overlap with -iR psi for random starts, and for a localized start (one link)
        rng = np.random.default_rng(7); ovs = []
        for _ in range(5):
            psi = rng.normal(size=L) + 1j * rng.normal(size=L); psi /= np.linalg.norm(psi); ovs.append(float(abs(np.vdot(-1j * R @ psi, S2 @ psi))))
        r['S2_psi_vs_-iR_psi_overlap_random_starts'] = ovs
        psi = np.zeros(L, complex); psi[0] = 1; r['S2_on_one_link_overlap_with_-iR'] = float(abs(np.vdot(-1j * R @ psi, S2 @ psi)))
        # n=2: replay with the pi/4 tick twice? two ticks at pi/4, then two at -pi/4 is the identity?
        Sm = step_matrix(net, -np.pi / 4); r['step(-pi/4)^2 step(pi/4)^2 vs R S^-2 R S^2 identity (WAL-169)'] = float(np.linalg.norm(Sm @ Sm @ S2 - R @ np.linalg.matrix_power(np.linalg.inv(S), 2) @ R @ S2) / np.sqrt(L))
        # a field varying from place to place, n = 1: the quarter tick is -iR
        res[kind] = r
    # ring in Fourier space: S2 - (-iR) eigenvalue sets
    net = build_net('ring'); R = Rmat(net); S = step_matrix(net, np.pi / 4)
    ev = np.sort(np.angle(np.linalg.eigvals(S @ S))); res['ring_S2_phases_range'] = [float(ev.min()), float(ev.max())]
    res['ring_-iR_eigenvalues'] = sorted(set(np.round(np.angle(np.linalg.eigvals(-1j * R)), 9).tolist()))
    return res

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'b':
    res = json.load(open(OUT + 'results.json')); B = {}
    for th, sigma, k0, T in itertools.product((0.3, 0.8), (4, 30), (0, 0.7), (100, 400)):
        B[f'th{th}_s{sigma}_k{k0}_T{T}'] = part_b(th, sigma, k0, T)
    res['b'] = B; json.dump(res, open(OUT + 'results.json', 'w'), indent=1, default=float); print('b done')
elif __name__ == '__main__':
    res = {}
    print('(c) first'); res['c'] = part_c()
    for kind in ('ring', 'random4'):
        print(kind, {k: (round(v['dist_to_-iR'], 4), round(v['dist_to_best_phase_R'], 4)) for k, v in res['c'][kind]['n_ticks_at_pi/(2n)'].items()}, res['c'][kind]['S(pi/4)^2_structure'])
    json.dump(res, open(OUT + 'results.json', 'w'), indent=1, default=float)
    A = {}
    print('(a) th sigma k0 w T | overlap miss err_max | s_out near3 near10 near_T+2 | Mout(ref traj) sum_edge | outEnd +50')
    for th, sigma, k0, w, T in itertools.product((0.3, 0.8), (4, 30), (0, 0.7), (50, 200, 800), (100, 400)):
        o = part_a(th, sigma, k0, w, T); A[f'th{th}_s{sigma}_k{k0}_w{w}_T{T}'] = o; s = o['shares_at_switch']; tr = o['trajectory']
        print(f"{th} {sigma:2d} {k0:3} {w:3d} {T:3d} | {o['overlap']:.5f} {o['miss_1_minus_overlap2']:.2e} {o['max_amount_error_vs_ref']:.1e} | {s['outside_region']:.4f} {s['within_3_of_edges']:.4f} {s['within_10']:.4f} {s['within_T+2']:.4f} | {tr['max_ref_weight_outside_region_over_stage2']:.4f} {tr['sum_ref_weight_on_edge_places_(|x-edge|<=1)']:.4f} | cut {o['cut_test_max_diff_vs_uniform']:.1e}(core {o['cut_test_core_weight']:.2f}) | out_end {o['final_weight_outside_region']:.4f} +50: {o['outside_weight_plus50']:.4f}", flush=True)
    res['a'] = A
    SC = {}
    print('(a2) one edge at distance d left of the switch centre: th sigma k0 T d | miss err_max | s_out within10 within_T+2 | Mout sum_edge | outEnd')
    for th, sigma, k0, T in itertools.product((0.3, 0.8), (4, 30), (0, 0.7), (100, 400)):
        for d in (3, 10, 20, 40, 80, 120, 160, 200, 300, 400, 500, 600):
            o = part_a(th, sigma, k0, 0, T, edge_d=d); SC[f'th{th}_s{sigma}_k{k0}_T{T}_d{d}'] = o; s = o['shares_at_switch']; tr = o['trajectory']
            print(f"{th} {sigma:2d} {k0:3} {T:3d} {d:3d} | {o['miss_1_minus_overlap2']:.2e} {o['max_amount_error_vs_ref']:.1e} | {s['outside_region']:.2e} {s['within_10']:.2e} {s['within_T+2']:.3f} | {tr['max_ref_weight_outside_region_over_stage2']:.2e} {tr['sum_ref_weight_on_edge_places_(|x-edge|<=1)']:.2e} | {o['final_weight_outside_region']:.2e}", flush=True)
    res['a2_edge_distance_scan'] = SC
    json.dump(res, open(OUT + 'results.json', 'w'), indent=1, default=float)
    B = {}
    print('(b)')
    for th, sigma, k0, T in itertools.product((0.3, 0.8), (4, 30), (0, 0.7), (100, 400)):
        o = part_b(th, sigma, k0, T); B[f'th{th}_s{sigma}_k{k0}_T{T}'] = o
        print(th, sigma, k0, T, {k: (round(v, 3) if isinstance(v, float) else v) for k, v in o.items() if k.startswith(('overlap', 'inside', 'outside', 'tv_end_vs', 'weights'))}, flush=True)
    res['b'] = B
    json.dump(res, open(OUT + 'results.json', 'w'), indent=1, default=float)
