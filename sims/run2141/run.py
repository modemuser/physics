"""run2141: the plate, phase 3: the parallax test (notes/PLATE-PLAN.md).  Exact integers where possible.

Plate dynamics: the hop of run 2139 (arm "dots only"): root a at x -> W a at x + g(a) n_j, j = 1 + (t mod 4).
No kernel K_theta is on file (run 2140): every view rule below is a PUT-IN candidate.
T1 information; T2 rays by the frame map (K1); T3 K-free rank-one test and the two-source triangulation;
T4 Mercator classes (K2).  Writes results.json, progress.json, dashboard.html, run.out.
"""
import sys, os, json, time, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from physics import e8, tick, frame as cframe

T0 = time.time()
RES = {}
PROG = {'started': time.strftime('%H:%M:%S'), 'stages': [], 'done': False}


def progress(stage, info):
    PROG['stages'].append({'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info})
    json.dump(PROG, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
    rows = ''.join(f"<tr><td>{s['secs']}</td><td>{s['stage']}</td><td>{s['info']}</td></tr>" for s in PROG['stages'])
    done = PROG['done']
    html = (f"<!doctype html><meta charset='utf-8'>{'' if done else '<meta http-equiv=refresh content=2>'}"
            "<title>run2141: the plate, phase 3 (parallax)</title><style>body{font:14px system-ui;margin:2em;max-width:1100px}"
            "td{padding:3px 10px;border-bottom:1px solid #ddd;vertical-align:top}</style>"
            f"<h2>run2141: the plate, phase 3: the parallax test ({'finished' if done else 'running'})</h2>"
            f"<p>started {PROG['started']}; {round(time.time() - T0, 1)} s so far. The same rows are in progress.json; "
            "details in lab_notes.md and results.json. Every view rule is a put-in candidate (no K_theta on file).</p>"
            f"<table><tr><th>s</th><th>stage</th><th>result</th></tr>{rows}</table>")
    open(os.path.join(HERE, 'dashboard.html'), 'w').write(html)
    print(f"[{time.time() - T0:6.1f}s] {stage}: {info}", flush=True)


# ---------------------------------------------------------------------------------------------- data
npz = np.load(os.path.join(ROOT, 'sims', 'run2139', 'hop_paths.npz'))
R = npz['roots']
assert (R == np.array(e8.ROOTS)).all()
WPERM = npz['wperm']
SPACE2 = npz['space_parts_times_2']                  # 2 s_i
LAY = {'i': npz['layouts'][0], 'ii': npz['layouts'][1], 'iii': npz['layouts'][2]}
C = e8.CARTAN
INDEX = e8.INDEX
NEG = np.array([INDEX[tuple(-v for v in r)] for r in e8.ROOTS])
BITS = np.array([tick.bits(r) for r in e8.ROOTS], dtype=np.int64)      # g_s = <W^s a, theta>
NT = 960
GT = BITS[:, np.arange(NT + 1) % 30]
D = np.zeros((240, NT + 1, 4), dtype=np.int64)       # recomputed with run 2139's rule, to t = 960
for t in range(NT):
    D[:, t + 1] = D[:, t]
    D[:, t + 1, t % 4] += GT[:, t + 1]
assert (D[:, :241] == npz['D']).all()                # the same paths as run 2139's file
WPOW = np.zeros((NT + 1, 240), dtype=np.int64)       # WPOW[t, i] = index of W^t a_i
WPOW[0] = np.arange(240)
for t in range(NT):
    WPOW[t + 1] = WPERM[WPOW[t]]
assert (WPOW[:241].T == npz['root_index']).all()
U2 = np.array([1, 2, 2, 3, 2, 2, 1, 1])
PU2 = R @ C @ U2                                     # <a, u2>
A, B = npz['A_odd'], npz['B_even']
assert (A - B == -15 * PU2).all()
assert (PU2[WPERM] == -PU2).all()
TLAT = D.sum(-1)                                     # lattice time T
XYZ2 = D @ SPACE2                                    # 2 (x, y, z)
assert (D[NEG] == -D).all()                          # displacements are odd in the root
progress('data', f"paths recomputed to t = {NT}, equal to run 2139's file on t <= 240; A - B = -15 <a,u2> and <W a,u2> = -<a,u2> hold; D(-a) = -D(a)")

# ---------------------------------------------------------------------------------------------- T1 information
AX = 'xyz'
T1 = {}
for name, L in LAY.items():
    # kernel of pi: pairs of links sent to opposite plate directions
    ker = [(a, b) for a in range(4) for b in range(a + 1, 4) if (L[a] == -L[b]).all()]
    kv = []
    for a, b in ker:
        c = np.zeros(4, dtype=np.int64); c[a] = c[b] = 1
        kv.append(dict(links=f"n{a+1}+n{b+1}", T=int(c.sum()), xyz=[Fr(int(v), 2).__str__() for v in c @ SPACE2]))
    kmat = np.array([[1 if k in pr else 0 for k in range(4)] for pr in ker])
    sp = kmat @ SPACE2
    dropped = [AX[k] for k in range(3) if sp[:, k].any()]
    assert len(dropped) == 1
    dk = AX.index(dropped[0])
    kept = [k for k in range(3) if k != dk]
    # plate coordinates as combinations of kept space coordinates: p = D @ L; solve p = (2 xyz)[kept] @ Mx / 2
    P = D @ L
    X = XYZ2[..., kept].reshape(-1, 2).astype(float); Y = P.reshape(-1, 2).astype(float)
    Mx = np.linalg.lstsq(X, Y, rcond=None)[0]
    assert np.abs(X @ Mx - Y).max() < 1e-9
    T1[name] = dict(kernel=kv, drops=f"lattice time T and the space direction {dropped[0]}", dropped_axis=dropped[0],
                    plate_from_kept=f"p = (2{AX[kept[0]]}, 2{AX[kept[1]]}) @ {np.round(Mx, 6).tolist()} (so p1, p2 are sums and differences of the kept axes)")
    # (a) two point sources, same root, same pixel, lost coordinates differing by any kernel vector
    rng = np.random.default_rng(1)
    same = True
    for _ in range(50):
        c0 = rng.integers(-9, 10, size=4)
        k = rng.integers(-9, 10, size=2) @ kmat
        same &= bool(((c0 + D) @ L == (c0 + k + D) @ L).all())
    T1[name]['a_plate_states_identical_all_ticks_all_roots'] = same
    # (b), (c): flat start; functions of what?
    depth2 = XYZ2[..., dk]                                # twice the depth (dropped space coordinate)
    lev = -TLAT                                           # the level: increment -g_(t+1) = -(hop)
    cur = WPOW.T                                          # cur[i, t] = current root index
    tt = np.broadcast_to(np.arange(NT + 1), (240, NT + 1))

    def is_function(keys, vals):
        """per current root: is vals a function of keys?  returns the number of current roots for which it is."""
        seen = defaultdict(dict); bad = set()
        kk = [np.asarray(k).reshape(240 * (NT + 1), -1) for k in keys]
        K = np.concatenate(kk, axis=1); V = np.asarray(vals).reshape(240 * (NT + 1), -1); Cc = cur.reshape(-1)
        for n in range(K.shape[0]):
            d = seen[int(Cc[n])]; k = tuple(K[n].tolist()); v = tuple(V[n].tolist())
            if d.setdefault(k, v) != v:
                bad.add(int(Cc[n]))
        return 240 - len(bad), sorted(bad)

    full = D.reshape(240, NT + 1, 4)
    nb, _ = is_function([tt], full)
    n0, _ = is_function([np.zeros_like(tt)], full)
    n60, bad60 = is_function([tt % 60], full)
    n_lev_T, _ = is_function([lev], TLAT)
    n_lev_t, badt = is_function([lev], tt)
    n_lev_depth, badd = is_function([lev], depth2)
    n_lev_pix_depth, _ = is_function([lev, P], depth2)
    n_pix_depth, _ = is_function([P], depth2)
    n_root_depth, _ = is_function([np.zeros_like(tt)], depth2)
    n_pix_T, _ = is_function([P], TLAT)
    n_lev_full, _ = is_function([lev], full)
    fday = BITS.sum(1)
    T1[name].update(
        b_M_position_function_of_current_root_and_t=f"{nb} of 240 roots",
        b_function_of_current_root_alone=f"{n0} of 240",
        b_function_of_current_root_and_t_mod_60=f"{n60} of 240 (the roots with D_60 = 0: {int(((A == 0) & (B == 0)).sum())})",
        c_T_function_of_root_and_level=f"{n_lev_T} of 240",
        c_tick_t_function_of_root_and_level=f"{n_lev_t} of 240; fails only where f = 0: {bool(all(fday[b] == 0 for b in badt))}; roots with f = 0: {int((fday == 0).sum())}",
        c_depth_function_of_root_alone=f"{n_root_depth} of 240",
        c_depth_function_of_root_and_plate_pixel=f"{n_pix_depth} of 240",
        c_depth_function_of_root_and_level=f"{n_lev_depth} of 240; the failing roots all have f = 0: {bool(all(fday[b] == 0 for b in badd))}",
        c_depth_function_of_root_level_and_pixel=f"{n_lev_pix_depth} of 240",
        c_T_function_of_root_and_plate_pixel=f"{n_pix_T} of 240",
        c_whole_M_position_function_of_root_and_level=f"{n_lev_full} of 240")
    progress(f'T1 layout ({name})', f"drops T and {dropped[0]}; (a) identical: {same}; (b) fn of (root,t) {nb}, of root alone {n0}, of (root, t mod 60) {n60}; "
             f"(c) from (root, level): T {n_lev_T}, tick {n_lev_t}, depth {n_lev_depth}; depth from root alone {n_root_depth}, from (root, pixel) {n_pix_depth} (of 240, flat start, t <= {NT})")
# the level: exact check against core's stack level
lev_ok = all(tick.stack_level_after(e8.ROOTS[i], t) == -int(TLAT[i, t]) for i in range(0, 240, 7) for t in (1, 2, 3, 7, 29, 30, 31, 59, 60, 61, 119))
lev_step = bool((np.diff(-TLAT, axis=1) == -GT[:, 1:]).all())
y2 = XYZ2[..., 1]
alt = np.cumsum(np.concatenate([np.zeros((240, 1), dtype=np.int64), ((-1) ** np.arange(NT)) * GT[:, 1:]], axis=1), axis=1)
T1['level'] = dict(level_equals_minus_T_core_stack_level=lev_ok, level_step_is_minus_hop_every_tick=lev_step,
                   y_is_half_alternating_sum="y(t) = (1/2) sum_(s<t) (-1)^s g_(s+1): " + str(bool((y2 == alt).all())))
RES['T1'] = T1
progress('T1 level', f"level = -T (core's stack level, sampled): {lev_ok}; level step = -hop at every tick, all roots: {lev_step}; y = (1/2) alternating sum of the hops: {bool((y2 == alt).all())}")

# ---------------------------------------------------------------------------------------------- T2 rays (K1)
FRAME = np.array([cframe.frame(r) for r in e8.ROOTS], dtype=np.int64)       # (f(C4^i a))_i
S2 = FRAME @ SPACE2                                                         # 2 s(a)
assert (FRAME[NEG] == -FRAME).all()
PAIRS = [(i, int(NEG[i])) for i in range(240) if i < NEG[i]]
rng = np.random.default_rng(2)


def r2_all(P, q, mask):
    """P (240, T, 2) displacements, q (240, T, 2) or (240, 2) predicted directions per chronon (per tick).
    One depth Z(t) per tick by least squares.  Returns explained share per tick and overall (about zero)."""
    if q.ndim == 2:
        q = np.broadcast_to(q[:, None, :], P.shape)
    m = mask[:, None, None] if mask.ndim == 1 else mask[..., None]
    Pm = np.where(m, P, 0.0); qm = np.where(m, q, 0.0)
    num = (Pm * qm).sum((0, 2)) ** 2
    den = (qm * qm).sum((0, 2))
    sst = (Pm * Pm).sum((0, 2))
    expl = np.where(den > 0, num / np.where(den > 0, den, 1), 0.0)
    return expl / np.where(sst > 0, sst, 1), expl.sum() / sst.sum(), (Pm * qm).sum((0, 2)) / np.where(den > 0, den, 1)


def shuffle_perm(pairs_kept):
    if not pairs_kept:
        return rng.permutation(240)
    perm = np.zeros(240, dtype=np.int64)
    order = rng.permutation(120)
    for k, (i, j) in enumerate(PAIRS):
        a, b = PAIRS[order[k]]
        if rng.random() < 0.5:
            a, b = b, a
        perm[i], perm[j] = a, b
    return perm


T2 = {}
TT = 240
for name, L in LAY.items():
    dk = AX.index(T1[name]['dropped_axis'])
    P = (D[:, 1:TT + 1] @ L).astype(float)
    inpl = (FRAME @ L).astype(float)                       # in-plane part of s, in plate coordinates
    nrm = S2[:, dk].astype(float) / 2                      # normal part
    out = {}
    for rule in ('perspective: p = -Z (in-plane)/(normal)', 'simple: p = Z (in-plane)'):
        persp = rule.startswith('persp')
        mask0 = (nrm != 0) if persp else np.ones(240, dtype=bool)
        q0 = np.where(mask0[:, None], -inpl / np.where(nrm != 0, nrm, 1)[:, None], 0.0) if persp else inpl
        for conv in ('current root', 'starting root'):
            def build(perm):
                qq = q0[perm]; mm = mask0[perm]
                if conv == 'current root':
                    idx = WPOW[1:TT + 1].T                # (240, T)
                    return qq[idx], mm[idx]
                return qq, mm
            q, m = build(np.arange(240))
            per_t, overall, Z = r2_all(P, q, m)
            ctl = {}
            for kind, keep in (('plain shuffle', False), ('shuffle keeping opposite roots opposite', True)):
                vals = []
                for _ in range(200):
                    qs, ms = build(shuffle_perm(keep))
                    vals.append(r2_all(P, qs, ms)[1])
                vals = np.array(vals)
                ctl[kind] = dict(mean=float(vals.mean()), sd=float(vals.std()), max=float(vals.max()),
                                 z=float((overall - vals.mean()) / vals.std()), shuffles_at_or_above=int((vals >= overall).sum()))
            out[f"{rule} | {conv}"] = dict(overall_explained=float(overall), per_tick_max=float(per_tick_max := per_t.max()),
                                           per_tick_median=float(np.median(per_t)), tick_of_max=int(per_t.argmax() + 1),
                                           chronons_used=int(mask0.sum()), control=ctl,
                                           Z_at_60_120_180_240=[float(Z[k - 1]) for k in (60, 120, 180, 240)])
    T2[name] = out
    best = max(out.items(), key=lambda kv: kv[1]['overall_explained'])
    zs = [v['control']['shuffle keeping opposite roots opposite']['z'] for v in out.values()]
    progress(f'T2 rays, layout ({name})', "overall explained share (z against 200 pair-keeping shuffles): " +
             "; ".join(f"{k.split(':')[0]}/{k.split('|')[1].strip()}: {v['overall_explained']:.4f} (z {v['control']['shuffle keeping opposite roots opposite']['z']:+.1f})" for k, v in out.items()))
RES['T2'] = T2

# ---------------------------------------------------------------------------------------------- T3 K-free
T3 = {}


def rank_one(M):
    s = np.linalg.svd(M, compute_uv=False)
    return s


def als(P3, idx, starts=4, iters=60):
    """Model B by alternating least squares: P3[i, t, :] ~ tau[idx[i, t], :] Z[t].  Returns best explained share."""
    best = 0.0
    sst = (P3 ** 2).sum()
    n, T, _ = P3.shape
    r = np.random.default_rng(5)
    flat_idx = idx.reshape(-1)
    for _ in range(starts):
        Z = r.normal(size=T)
        for _ in range(iters):
            w = np.broadcast_to(Z[None, :], (n, T)).reshape(-1)
            tau = np.zeros((240, 2))
            den = np.bincount(flat_idx, weights=w * w, minlength=240)
            for c in range(2):
                tau[:, c] = np.bincount(flat_idx, weights=w * P3[..., c].reshape(-1), minlength=240) / np.where(den > 0, den, 1)
            tq = tau[idx]                                   # (n, T, 2)
            Z = (P3 * tq).sum((0, 2)) / np.maximum((tq * tq).sum((0, 2)), 1e-300)
        fit = tau[idx] * Z[None, :, None]
        best = max(best, 1 - ((P3 - fit) ** 2).sum() / sst)
    return float(best)


for name, L in LAY.items():
    out = {}
    for T in (60, 240, 960):
        P = (D[:, 1:T + 1] @ L).astype(float)             # (240, T, 2)
        MA = P.transpose(0, 2, 1).reshape(480, T)         # rows (alpha_0, component)
        idx = WPOW[1:T + 1].T                             # current root
        Q = np.zeros_like(P)
        for t in range(T):
            Q[idx[:, t], t] = P[:, t]
        MB = Q.transpose(0, 2, 1).reshape(480, T)
        sA = rank_one(MA); sB = rank_one(MB)
        UA, sv, VA = np.linalg.svd(MA, full_matrices=False)
        tauA = UA[:, 0].reshape(240, 2); ZA = VA[0]
        tt = np.arange(1, T + 1)
        d = np.array([1, 1]) if name == 'ii' else np.array([1, -1])
        pred_tau = PU2[:, None] * d[None, :]
        c_tau = float(abs((tauA * pred_tau).sum()) / np.sqrt((tauA ** 2).sum() * (pred_tau ** 2).sum()))
        c_Z = float(abs(ZA @ tt) / np.sqrt((ZA @ ZA) * (tt @ tt)))
        # the by-hand form itself: p = -(t/4) <a0,u2> d
        fit = -(tt[None, :, None] / 4.0) * pred_tau[:, None, :]
        byhand = 1 - ((P - fit) ** 2).sum() / (P ** 2).sum()
        out[str(T)] = dict(model_A_top_share=float(sA[0] ** 2 / (sA ** 2).sum()),
                           model_A_spectrum_shares_top6=[float(x) for x in (sA[:6] ** 2 / (sA ** 2).sum())],
                           model_A_rank=int((sA > 1e-9 * sA[0]).sum()),
                           model_B_top_share=float(sB[0] ** 2 / (sB ** 2).sum()),
                           model_B_spectrum_shares_top6=[float(x) for x in (sB[:6] ** 2 / (sB ** 2).sum())],
                           model_B_ALS_4_starts=als(P, idx) if T <= 240 else 'not run (the singular values give the optimum)',
                           cos_tauA_with_u2_times_diagonal=c_tau, cos_ZA_with_t=c_Z,
                           share_explained_by_minus_t_over_4_times_u2_product_times_diagonal=float(byhand))
    T3[name] = out
    progress(f'T3 table, layout ({name})', "; ".join(
        f"T={T}: A {out[str(T)]['model_A_top_share']:.4f}, B {out[str(T)]['model_B_top_share']:.4f}, by-hand form {out[str(T)]['share_explained_by_minus_t_over_4_times_u2_product_times_diagonal']:.4f}, "
        f"cos(tau, u2) {out[str(T)]['cos_tauA_with_u2_times_diagonal']:.3f}, cos(Z, t) {out[str(T)]['cos_ZA_with_t']:.3f}" for T in (60, 240, 960)))

# exact form of the table: p(a, t) = -(t/4) <a,u2> d + c(a, t mod 60), in M: only y drifts
resid_y2 = 2 * XYZ2[..., 1] + np.arange(NT + 1)[None, :] * PU2[:, None]          # 4 y + t <a,u2>
per60 = bool((resid_y2[:, 60:] == resid_y2[:, :-60]).all())
xz_per60 = bool((XYZ2[:, 60:, [0, 2]] == XYZ2[:, :-60, [0, 2]]).all())
T3['exact_form_on_M'] = dict(
    y="y(a, t) = -(t/4) <a,u2> + c_y(a, t mod 60), exactly: " + str(per60),
    max_abs_c_y=str(Fr(int(np.abs(resid_y2).max()), 4)),
    x_and_z_are_60_periodic=xz_per60, max_abs_x=str(Fr(int(np.abs(XYZ2[..., 0]).max()), 2)), max_abs_z=str(Fr(int(np.abs(XYZ2[..., 2]).max()), 2)),
    y_speed_links="|<a,u2>|/4 per tick in y: 0 (126 roots), 1/4 (112), 1/2 (2); one link has y part 1/2; "
                  "lattice time rate dT/dt = f/30, |f| <= 6",
    u2_itself="for a = +-u2: y = -+t/2 exactly at every tick: " + str(bool((XYZ2[PU2 == 2, :, 1] == -np.arange(NT + 1)).all())),
    views=dict(Counter(int(v) for v in PU2)))
progress('T3 exact form', f"y = -(t/4)<a,u2> + 60-periodic part: {per60} (|part| <= {T3['exact_form_on_M']['max_abs_c_y']}); x, z 60-periodic: {xz_per60}; "
         f"for u2: y = -t/2 at every tick: {T3['exact_form_on_M']['u2_itself'].split(': ')[1]}")


# ---- two sources -------------------------------------------------------------------------------------------
def paths_from(t1, age):
    """link-coordinate displacement of every starting root emitted at tick t1 after `age` ticks: hop of tick s along link s mod 4."""
    return np.roll(D[:, age], t1 % 4, axis=1)            # content of link k = content of link (k - t1) mod 4 of the t1 = 0 path


chk = np.zeros((240, 4), dtype=np.int64)                  # direct check of the roll rule, t1 = 7, age 50
for s in range(7, 57):
    chk[:, s % 4] += GT[:, s - 7 + 1]
assert (chk == paths_from(7, 50)).all()


def pictures(sources, tv, L, label):
    """the five view pictures at tick tv: dict view -> Counter(pixel -> count).  label: 'sigma', 'current', 'start'."""
    pic = {v: Counter() for v in (-2, -1, 0, 1, 2)}
    for (x0, t1) in sources:
        age = tv - t1
        P = paths_from(t1, age) @ L + np.array(x0)
        curr = WPOW[age]
        for i in range(240):
            if label == 'start':
                v = int(PU2[i])
            elif label == 'current':
                v = int(PU2[curr[i]])
            else:
                v = int((-1) ** (tv % 2) * PU2[curr[i]])
            pic[v][(int(P[i, 0]), int(P[i, 1]))] += 1
    return pic


def centroid(cn):
    n = sum(cn.values())
    return (Fr(sum(k[0] * v for k, v in cn.items()), n), Fr(sum(k[1] * v for k, v in cn.items()), n))


TWO = {}
for name in ('ii', 'iii', 'i'):
    L = LAY[name]
    d = np.array([1, 1]) if name == 'ii' else np.array([1, -1])
    cases = []
    for (src, tv) in [(([(0, 0), 0], [(40, -25), 100]), 300), (([(3, 7), 17], [(-60, 11), 222]), 401),
                      (([(0, 0), 0], [(10, 10), 60]), 180), (([(5, 5), 1], [(5, 5), 131]), 500)]:
        src = [(tuple(s[0]), s[1]) for s in src]
        case = dict(sources=[dict(pixel=list(s[0]), emitted=s[1], age=tv - s[1]) for s in src], viewed_at=tv)
        # which label gives one drift law?  class centroids of each single source against -(v age/4) d
        lab = {}
        for label in ('sigma', 'current', 'start'):
            ok = True; worst = Fr(0)
            for s in src:
                pic = pictures([s], tv, L, label)
                for v in (-2, -1, 0, 1, 2):
                    c = centroid(pic[v])
                    off = (c[0] - s[0][0] + Fr(v * (tv - s[1]), 4) * int(d[0]), c[1] - s[0][1] + Fr(v * (tv - s[1]), 4) * int(d[1]))
                    worst = max(worst, abs(off[0]), abs(off[1]))
            lab[label] = str(worst)
        case['largest_offset_of_a_class_centroid_from_x0_minus_v_age_over_4_d'] = lab
        # triangulation from the pictures alone (label sigma), knowing the rule and the viewing tick
        pic = pictures(src, tv, L, 'sigma')
        plus, minus = list(pic[2].elements()), list(pic[-2].elements())
        # table of the sigma = +2 chronon's displacement for every age (emission tick tv - a, root fixed by sigma)
        scenes = []
        for pp in plus:
            for pm in minus:
                for a in range(0, NT + 1):
                    t1 = tv - a
                    # which starting root has sigma = +2 at the viewing tick
                    i_p = [i for i in range(240) if (-1) ** (tv % 2) * PU2[WPOW[a][i]] == 2][0]
                    i_m = int(NEG[i_p])
                    dp = paths_from(t1, a)[i_p] @ L; dm = paths_from(t1, a)[i_m] @ L
                    x0 = (pp[0] - dp[0], pp[1] - dp[1])
                    if (pm[0] - dm[0], pm[1] - dm[1]) == (int(x0[0]), int(x0[1])):
                        scenes.append(((int(x0[0]), int(x0[1])), t1))
        # scenes: candidate single sources consistent with one +2 point and one -2 point; keep the sets of two that give all five pictures
        good = []
        for s1, s2 in itertools.combinations_with_replacement(sorted(set(scenes)), 2):
            if pictures([s1, s2], tv, L, 'sigma') == pic:
                good.append([dict(pixel=list(s1[0]), emitted=s1[1]), dict(pixel=list(s2[0]), emitted=s2[1])])
        truth = sorted(src)
        case.update(points_in_view_plus2=[list(p) for p in plus], points_in_view_minus2=[list(p) for p in minus],
                    candidate_single_sources_from_the_two_outer_views=len(set(scenes)),
                    scenes_of_two_reproducing_all_five_pictures=len(good),
                    recovered_exactly=bool(len(good) == 1 and sorted([(tuple(g['pixel']), g['emitted']) for g in good[0]]) == truth),
                    shift_between_outer_views_L1={f"age {tv - s[1]}": int(np.abs(np.array(centroid(pictures([s], tv, L, 'sigma')[2])) - np.array(centroid(pictures([s], tv, L, 'sigma')[-2]))).sum()) for s in src},
                    shift_between_views_plus1_minus1_L1={f"age {tv - s[1]}": str(sum(abs(a_ - b_) for a_, b_ in zip(centroid(pictures([s], tv, L, 'sigma')[1]), centroid(pictures([s], tv, L, 'sigma')[-1])))) for s in src})
        cases.append(case)
    TWO[name] = cases
    progress(f'T3 two sources, layout ({name})', "; ".join(
        f"ages {[s['age'] for s in c['sources']]}: outer-view shift (L1) {list(c['shift_between_outer_views_L1'].values())}, "
        f"scenes found {c['scenes_of_two_reproducing_all_five_pictures']}, recovered exactly {c['recovered_exactly']}, "
        f"centroid offset from the drift law sigma/current/start: {c['largest_offset_of_a_class_centroid_from_x0_minus_v_age_over_4_d']['sigma']}/"
        f"{c['largest_offset_of_a_class_centroid_from_x0_minus_v_age_over_4_d']['current']}/{c['largest_offset_of_a_class_centroid_from_x0_minus_v_age_over_4_d']['start']}" for c in cases))
T3['two_sources'] = TWO
RES['T3'] = T3

# ---------------------------------------------------------------------------------------------- T4 Mercator classes (K2)
UQ = [Fr(tick.counts(r)[1] - tick.counts(r)[0], 30) for r in e8.ROOTS]
classes = sorted(set(UQ))
T4 = {}
for name, L in LAY.items():
    P = D @ L
    worst = 0; spread = {}
    for label, idx in (('starting root', np.broadcast_to(np.arange(240)[:, None], (240, NT + 1))), ('current root', WPOW.T)):
        for u in classes:
            m = np.array([UQ[k] == u for k in range(240)])[idx]              # (240, NT+1)
            cen = (P * m[..., None]).sum(0)                                   # class sum of displacements per tick
            worst = max(worst, int(np.abs(cen).max()))
            if label == 'starting root':
                spread[str(u)] = float(((P.astype(float) ** 2) * m[..., None]).sum() / m.sum())
    T4[name] = dict(largest_abs_class_sum_of_displacements_any_class_any_tick_both_conventions=worst,
                    mean_square_displacement_by_class=spread)
T4['classes_u'] = [str(u) for u in classes]
T4['class_closed_under_minus'] = bool(all(UQ[i] == UQ[int(NEG[i])] for i in range(240)))
RES['T4'] = T4
progress('T4 Mercator classes', f"7 classes, each closed under a -> -a: {T4['class_closed_under_minus']}; largest |sum of class displacements| over all classes, ticks <= {NT}, "
         f"both conventions: " + ", ".join(f"({n}) {T4[n]['largest_abs_class_sum_of_displacements_any_class_any_tick_both_conventions']}" for n in LAY))

RES['runtime_seconds'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
PROG['done'] = True
progress('done', f"{RES['runtime_seconds']} s; results.json written")
