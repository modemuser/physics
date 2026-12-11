"""run2138: the plate (notes/PLATE-PLAN.md), phases 1 and 3.

A periodic L x L plate of pixels (Z^2, four links each). Each pixel holds K chronons (E8 roots, exact integers,
src/python/physics/e8.py). Every tick, at every pixel at once: (a) the tick T (nine reflections of affine E8; on frame-zero
representatives a permutation of the 240 roots, src/python/physics/tick.py); (b) four sub-steps, one per link class
(direction 1 or 2, even or odd), in which every linked pair of pixels holds one event across its link.
Couplings M_e, from the records only:
  X2     run2133's reflection: chronons a at x, b at x+e with <a,b> = +-1 meet: a -> s_b a, b -> s_a b; both stay.
  X2s    the same, and the two exchange pixels (a meeting passes each across the link): the only transport.
  LIN    the adopted event of two (25 Nov) on amplitudes psi(x) in R^240: (psi_x, psi_y) -> ((psi_x+psi_y)/r2, (psi_x-psi_y)/r2).
Run's choices (not the structure's): K, L, the random start, the deterministic greedy matching across a link
(chronons taken in slot order), the order of the four sub-steps, and in X2s the exchange.
Phase 3 candidate (NOT in the records; phase 2 found no K_theta): a chronon's direction in space is the spatial part of
its frame-map vector v(a) = sum_i f(C4^i a) n_i (CRY-1512), s(a) = sum_i f_i t_i with t_i the tetrahedron
(|t|^2 = 3/4, t_i.t_j = -1/4, from E12's form: s_i = n_i - w/4). The plate's plane in that 3D is a further put-in.
"""
import sys, json
import numpy as np
sys.path.insert(0, '<local-path>')
from physics.e8 import ROOTS, CARTAN, INDEX
from physics.tick import tick_matrix, generation_day_sums

HERE = '<local-path>'
R = np.array(ROOTS, dtype=np.int64)
P = R @ CARTAN @ R.T
REFL = np.full((240, 240), -1, dtype=np.int64)
for i in range(240):
    for j in range(240):
        t = tuple(int(x) for x in R[i] - P[i, j] * R[j])
        REFL[i, j] = INDEX.get(t, -1)
W = tick_matrix()
WPERM = np.array([INDEX[tuple(int(x) for x in W @ R[i])] for i in range(240)])
TET = 0.5 * np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float)
FR = np.array([generation_day_sums(tuple(int(x) for x in r)) for r in R], float)
S = FR @ TET                                   # spatial vector of each root, candidate only


def exact_checks():
    out = {}
    # tick is a permutation of the roots and keeps every product
    out['tick_perm'] = bool(len(set(WPERM)) == 240)
    out['tick_keeps_products'] = bool((P[WPERM][:, WPERM] == P).all())
    # X2 on one ordered pair: injective?
    ins, outs = 0, set()
    for a in range(240):
        for b in range(240):
            if abs(P[a, b]) == 1:
                ins += 1
                outs.add((REFL[a, b], REFL[b, a]))
    out['X2_pairs_in'] = ins
    out['X2_pairs_out_distinct'] = len(outs)
    out['X2_after_product'] = sorted(set(int(P[REFL[a, b], REFL[b, a]]) for a in range(240) for b in range(240) if abs(P[a, b]) == 1))
    # X1 (CRY-1579) makes one chronon a meeting: count kept? no, +1 per meeting (by definition)
    out['S_distinct_dirs'] = len(set(map(tuple, np.round(S, 9))))
    out['S_zero'] = int((np.abs(S).sum(1) < 1e-12).sum())
    out['S_sum'] = S.sum(0).round(12).tolist()
    return out


def links(L, d, p):
    xs = np.arange(p, L, 2)
    A, B = [], []
    for x in xs:
        for y in range(L):
            a = (x, y) if d == 0 else (y, x)
            b = ((x + 1) % L, y) if d == 0 else (y, (x + 1) % L)
            A.append(a); B.append(b)
    return A, B


def step_particles(st, pos, L, K, swap, counters):
    """st: root of chronon c; pos: pixel (x, y) of chronon c. One tick."""
    st[:] = WPERM[st]
    for d in (0, 1):
        for p in (0, 1):
            A, B = links(L, d, p)
            occ = {}
            for c in range(len(st)):
                occ.setdefault((int(pos[c, 0]), int(pos[c, 1])), []).append(c)
            for a, b in zip(A, B):
                ca, cb = occ.get(a, []), occ.get(b, [])
                used = set()
                for i in ca:
                    for j in cb:
                        if j in used:
                            continue
                        if abs(P[st[i], st[j]]) == 1:
                            si, sj = REFL[st[i], st[j]], REFL[st[j], st[i]]
                            st[i], st[j] = si, sj
                            used.add(j)
                            counters['meet'] += 1
                            if swap:
                                pos[i], pos[j] = pos[j].copy(), pos[i].copy()
                                counters['disp'][i] += np.array(b) - np.array(a)
                                counters['disp'][j] += np.array(a) - np.array(b)
                            break


def ray_test(st, pos, disp, tag, rng, plane=np.eye(3)):
    """Correlation between a tagged chronon's displacement on the plate and its root's direction in the plane."""
    s = S[st[tag]] @ plane.T                 # rotate 3D so the plate is the first two axes
    d = disp[tag].astype(float)
    keep = (np.linalg.norm(d, axis=1) > 0) & (np.linalg.norm(s[:, :2], axis=1) > 1e-9)
    if keep.sum() < 5:
        return None
    du = d[keep] / np.linalg.norm(d[keep], axis=1)[:, None]
    su = s[keep, :2] / np.linalg.norm(s[keep, :2], axis=1)[:, None]
    c = float(np.mean((du * su).sum(1)))
    ctrl = []
    for _ in range(200):
        ctrl.append(float(np.mean((du * su[rng.permutation(len(su))]).sum(1))))
    return {'n': int(keep.sum()), 'corr': c, 'ctrl_mean': float(np.mean(ctrl)), 'ctrl_sd': float(np.std(ctrl))}


def ray_intersect(points, dirs):
    """Least-squares point nearest to all rays; mean perpendicular distance."""
    dirs = dirs / np.linalg.norm(dirs, axis=1)[:, None]
    A = np.zeros((3, 3)); b = np.zeros(3)
    for p, u in zip(points, dirs):
        M = np.eye(3) - np.outer(u, u); A += M; b += M @ p
    q = np.linalg.lstsq(A, b, rcond=None)[0]
    r = [np.linalg.norm((np.eye(3) - np.outer(u, u)) @ (q - p)) for p, u in zip(points, dirs)]
    return q, float(np.mean(r))


def run_particles(L, K, T, swap, seed):
    rng = np.random.default_rng(seed)
    N = L * L * K
    st = rng.integers(0, 240, N)
    pos = np.array([(x, y) for x in range(L) for y in range(L) for _ in range(K)])
    tag = np.array([c for c in range(N) if tuple(pos[c]) == (L // 2, L // 2)])
    counters = {'meet': 0, 'disp': np.zeros((N, 2), int)}
    st0 = st.copy()
    hist = []
    for t in range(T):
        step_particles(st, pos, L, K, swap, counters)
        if t in (T // 4, T // 2, T - 1):
            msd = float((counters['disp'] ** 2).sum(1).mean())
            hist.append({'t': t + 1, 'msd': msd, 'roots_in_use': int(len(set(st))),
                         'meet_per_chi_tick': counters['meet'] / N / (t + 1)})
    res = {'L': L, 'K': K, 'T': T, 'swap': swap, 'seed': seed, 'count_kept': int(len(st)) == N, 'hist': hist}
    # ray test over all chronons (each relative to its own start pixel), several plate planes
    allc = np.arange(N)
    planes = [np.eye(3)] + [np.linalg.qr(rng.normal(size=(3, 3)))[0] for _ in range(4)]
    res['ray_corr'] = [ray_test(st, pos, counters['disp'], allc, rng, pl) for pl in planes]
    # ray intersection of the tagged chronons (plate in z = 0), vs shuffled roots
    if swap and len(tag) >= 3:
        pts = np.c_[pos[tag].astype(float), np.zeros(len(tag))]
        dirs = S[st[tag]]
        ok = np.linalg.norm(dirs, axis=1) > 1e-9
        q, r = ray_intersect(pts[ok], dirs[ok])
        NZ = np.nonzero(np.linalg.norm(S, axis=1) > 1e-9)[0]
        rc = [ray_intersect(pts[ok], S[rng.choice(NZ, ok.sum())])[1] for _ in range(100)]
        res['tag_intersect'] = {'point': q.tolist(), 'mean_perp': r, 'ctrl_mean': float(np.mean(rc)), 'ctrl_sd': float(np.std(rc))}
    return res


def run_linear(L, T, seed):
    rng = np.random.default_rng(seed)
    psi = np.zeros((L, L, 240)); x0 = L // 2
    psi[x0, x0] = rng.normal(size=240)
    psi0 = psi.copy(); r2 = np.sqrt(2)
    def fwd(psi):
        psi = psi[:, :, np.argsort(WPERM)]            # psi'_{W r} = psi_r
        for d in (0, 1):
            for p in (0, 1):
                psi = ev(psi, d, p)
        return psi
    def bwd(psi):
        for d in (1, 0):
            for p in (1, 0):
                psi = ev(psi, d, p)
        return psi[:, :, WPERM]
    def ev(psi, d, p):
        psi = psi.copy()
        A, B = links(L, d, p)
        A = np.array(A); B = np.array(B)
        a = psi[A[:, 0], A[:, 1]].copy(); b = psi[B[:, 0], B[:, 1]].copy()
        psi[A[:, 0], A[:, 1]] = (a + b) / r2; psi[B[:, 0], B[:, 1]] = (a - b) / r2
        return psi
    for _ in range(T):
        psi = fwd(psi)
    norm = float((psi ** 2).sum() / (psi0 ** 2).sum())
    back = psi.copy()
    for _ in range(T):
        back = bwd(back)
    rev = float(np.abs(back - psi0).max())
    # channel mix: is the root content the same (up to the tick's permutation) at every pixel?
    w = (psi ** 2)
    tot = w.sum((0, 1)); prof = w.sum(2)
    sep = float(np.abs(w - np.einsum('xy,r->xyr', prof, tot / tot.sum())).max() / w.max())
    # rays: mean direction per pixel weighted by |psi|^2
    dirs = np.einsum('xyr,rk->xyk', w, S)
    big = prof > 1e-3 * prof.max()
    dn = dirs[big] / np.linalg.norm(dirs[big], axis=1)[:, None]
    spread = float(1 - np.linalg.norm(dn.mean(0)))
    return {'L': L, 'T': T, 'norm_ratio': norm, 'reverse_maxerr': rev, 'separable_maxdev': sep,
            'ray_dir_spread': spread, 'pixels_lit': int(big.sum())}


if __name__ == '__main__':
    out = {'exact': exact_checks()}
    print(json.dumps(out['exact']), flush=True)
    out['LIN'] = [run_linear(16, 6, s) for s in (1, 2)]
    print(json.dumps(out['LIN']), flush=True)
    out['X2'] = []; out['X2s'] = []
    for L, K in ((8, 4), (16, 4), (32, 4)):
        for s in (1, 2):
            out['X2'].append(run_particles(L, K, 40, False, s))
            r = run_particles(L, K, 40, True, s)
            out['X2s'].append(r)
            print(L, K, s, json.dumps({k: r[k] for k in ('hist', 'ray_corr', 'tag_intersect') if k in r})[:900], flush=True)
    json.dump(out, open(f'{HERE}/results.json', 'w'), indent=1)
