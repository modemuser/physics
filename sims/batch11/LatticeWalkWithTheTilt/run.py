"""B1 LatticeWalkWithTheTilt: E12 real-root walk with the tilt kept (T_j r instead of W alpha + phase)."""
import collections
import json
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Setup E12 simple and split coordinates (from run 1842 / lib_batch9)
C12 = ln9.C12
C8 = ln9.C8
B12 = ln9.BASIS_MAT12          # rows: e_1..e_8, n_1..n_4 in simple-root coords
B12_inv = ln9.BASIS_INV12      # v_split = v_simple @ B12_inv (row vector)
# Verify: v_split @ B12 = v_simple
assert (B12_inv @ B12 == np.eye(12, dtype=np.int64)).all()
G_SPLIT = np.zeros((12, 12), dtype=np.int64)
G_SPLIT[:8, :8] = C8
G_SPLIT[8:, 8:] = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
assert (B12 @ C12 @ B12.T == G_SPLIT).all()

C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64)
th12[:8] = ln9.THETA8
# T_j in simple-root coords (column-acting matrices)
T_simple = [ln9.refl12_root(-ln9.LINKS_INT[j] - th12) @ C8o for j in range(4)]
T_split = [np.rint(B12_inv.T @ M @ B12.T).astype(np.int64) for M in T_simple]
# Verify T_split[j] * v_split = (T_simple[j] * v_simple) in split coords:
for j in range(4):
    assert (T_split[j].T @ G_SPLIT @ T_split[j] == G_SPLIT).all()
T_split_inv = [np.rint(np.linalg.inv(M.astype(float))).astype(np.int64) for M in T_split]
for j in range(4):
    assert (T_split[j] @ T_split_inv[j] == np.eye(12, dtype=np.int64)).all()

# Reflections s_1..s_12 in simple-root coords (acting on row/tuple vectors)
S_simple = [ln9.refl12_simple(k + 1) for k in range(12)]
ROOTS8_SET = set(ln9.ROOTS)

def ip12_simple(r):
    return int(np.asarray(r, dtype=np.int64) @ C12 @ np.asarray(r, dtype=np.int64))

# 2. Generate all positive real roots of E12 by height BFS up to target window [10^4, 10^5]
say("== 1. Generating real roots of E12 by simple-root height |h| <= H ==")
pos_roots = set()
frontier = set()
for k in range(12):
    e = tuple(1 if i == k else 0 for i in range(12))
    pos_roots.add(e)
    frontier.add(e)

height_counts = {1: len(frontier)}
H_chosen = None
all_by_h = {1: list(frontier)}
for h in range(1, 100):
    # Generate all positive roots reachable from current frontier that may have higher height
    # Better: keep priority / height-by-height exact BFS!
    # Wait: s_k can jump height by more than 1 (e.g. if <r, alpha_k> = -2), so collect into buckets!
    break

# Exact height-bucket BFS:
buckets = collections.defaultdict(set)
for k in range(12):
    e = tuple(1 if i == k else 0 for i in range(12))
    buckets[1].add(e)

seen_pos = set()
cum_counts = {}
H_MAX_SCAN = 120
for h in range(1, H_MAX_SCAN + 1):
    cur = buckets.get(h, set())
    new_at_h = [r for r in cur if r not in seen_pos]
    for r in new_at_h:
        seen_pos.add(r)
        rv = np.array(r, dtype=np.int64)
        for k in range(12):
            # pairing <r, alpha_k> = (C12 @ rv)[k]
            pair_k = int((C12 @ rv)[k])
            if pair_k < 0:
                nr = rv.copy()
                nr[k] -= pair_k
                nh = int(nr.sum())
                if nh <= H_MAX_SCAN:
                    t_nr = tuple(int(x) for x in nr)
                    if t_nr not in seen_pos:
                        buckets[nh].add(t_nr)
    cum_counts[h] = 2 * len(seen_pos)
    if H_chosen is None and 2 * len(seen_pos) >= 20000:
        H_chosen = h
    if 2 * len(seen_pos) > 95000:
        break

if H_chosen is None:
    H_chosen = max(cum_counts.keys())
say(f"Height scan up to {max(cum_counts.keys())}: total real roots at selected H={H_chosen} is {cum_counts[H_chosen]}")
for hh in [1, 5, 10, 15, 20, 25, 29, 30, 35, 40, H_chosen]:
    if hh in cum_counts:
        say(f"  |h| <= {hh}: {cum_counts[hh]} real roots")

# Build exact window S for |h| <= H_chosen
pos_in_win = sorted([r for r in seen_pos if sum(r) <= H_chosen])
neg_in_win = [tuple(-x for x in r) for r in pos_in_win]
S_roots = pos_in_win + neg_in_win
N_S = len(S_roots)
S_idx = {r: i for i, r in enumerate(S_roots)}
assert N_S == cum_counts[H_chosen] and 10000 <= N_S <= 100000
say(f"Window |h| <= {H_chosen}: |S| = {N_S} real roots (dim 4*|S| = {4 * N_S})")

# Verify norm 2 on all S_roots and convert to split coords
S_arr = np.array(S_roots, dtype=np.int64)
S_split = S_arr @ B12_inv
# Check E8 roots are all in S_roots (max height of E8 root is 29)
e8_in_S = sum(1 for r in ln9.ROOTS if (r + (0, 0, 0, 0)) in S_idx)
say(f"All 240 E8 roots in window S (max E8 height 29 <= {H_chosen}): {e8_in_S}/240")

# 3. Orbit structure of T_1..T_4 on S
say("\n== 2. Orbit structure of T_1..T_4 on window S ==")
T_simple_T = [M.T for M in T_simple]
img_idx = np.full((4, N_S), -1, dtype=np.int64)
inv_idx = np.full((4, N_S), -1, dtype=np.int64)
dh_stats = []
escapes = 0
for j in range(4):
    imgs = S_arr @ T_simple_T[j]
    invs = S_arr @ (np.rint(np.linalg.inv(T_simple[j].astype(float))).astype(np.int64)).T
    dhs = imgs.sum(axis=1) - S_arr.sum(axis=1)
    dh_stats.append((int(dhs.min()), int(dhs.max()), float(np.mean(np.abs(dhs)))))
    for i in range(N_S):
        ti = tuple(int(x) for x in imgs[i])
        idx_i = S_idx.get(ti, -1)
        img_idx[j, i] = idx_i
        if idx_i < 0:
            escapes += 1
        tv = tuple(int(x) for x in invs[i])
        inv_idx[j, i] = S_idx.get(tv, -1)

escape_frac = escapes / (4.0 * N_S)
say(f"Height shifts h(T_j r) - h(r) (min, max, mean|dh|): {dh_stats}")
say(f"Boundary escape fraction per tick (T_j r not in S): {escapes} / {4 * N_S} = {escape_frac:.6f}")

# Check closed core (invariant subset under all T_j and T_j^-1)
alive = np.ones(N_S, dtype=bool)
peel_iters = 0
while True:
    bad = np.zeros(N_S, dtype=bool)
    for j in range(4):
        bad |= alive & ((img_idx[j] < 0) | (~alive[np.maximum(img_idx[j], 0)]))
        bad |= alive & ((inv_idx[j] < 0) | (~alive[np.maximum(inv_idx[j], 0)]))
    if not bad.any():
        break
    alive[bad] = False
    peel_iters += 1
closed_core_size = int(alive.sum())
say(f"Closed core under all T_j^{{+-1}} inside S: {closed_core_size} roots (peel iters {peel_iters})")

# Connected components inside S under edges r <-> T_j r (staying inside S)
visited = np.zeros(N_S, dtype=bool)
comp_sizes = []
largest_comp = []
for start in range(N_S):
    if visited[start]:
        continue
    q = collections.deque([start])
    visited[start] = True
    comp = []
    while q:
        u = q.popleft()
        comp.append(u)
        for j in range(4):
            v1 = int(img_idx[j, u])
            if v1 >= 0 and not visited[v1]:
                visited[v1] = True
                q.append(v1)
            v2 = int(inv_idx[j, u])
            if v2 >= 0 and not visited[v2]:
                visited[v2] = True
                q.append(v2)
    comp_sizes.append(len(comp))
    if len(comp) > len(largest_comp):
        largest_comp = comp

comp_sizes.sort(reverse=True)
say(f"Connected components inside S: count = {len(comp_sizes)}, top 10 sizes = {comp_sizes[:10]}")
# Check if any E8 root has g = 0 along its entire W-orbit (would be a 0-leakage closed orbit)
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
gv = T_split[0][8, :8].copy()
GAIN = [int(gv @ np.array(r)) for r in ln9.ROOTS]
zero_gain_orbits = []
seen8 = set()
for i in range(240):
    if i in seen8: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen8 |= set(o)
    if all(GAIN[x] == 0 for x in o):
        zero_gain_orbits.append(len(o))
say(f"E8 W-orbits with g(alpha)=0 identically along the orbit: {zero_gain_orbits}")

# 4. Sparse U on window S (and largest component): spectrum & norm loss
say("\n== 3. Sparse walk operator U on window S ==")
C_coin = 0.5 * np.ones((4, 4)) - np.eye(4)
# Build sparse 4*N_S x 4*N_S matrix U_win:
# psi'(r', j) = sum_k C_{jk} psi(T_j^{-1} r', k) => column (r, k) maps to row (T_j r, j) with weight C_{jk}
rows_u = []
cols_u = []
vals_u = []
idx_all = np.arange(N_S, dtype=np.int64)
for j in range(4):
    dst = img_idx[j]
    valid = dst >= 0
    src_v = idx_all[valid]
    dst_v = dst[valid]
    for k in range(4):
        rows_u.append(4 * dst_v + j)
        cols_u.append(4 * src_v + k)
        vals_u.append(np.full(len(src_v), C_coin[j, k]))
U_win = sp.csr_matrix(
    (np.concatenate(vals_u), (np.concatenate(rows_u), np.concatenate(cols_u))),
    shape=(4 * N_S, 4 * N_S), dtype=np.float64
)
say(f"Built sparse U_win ({4*N_S} x {4*N_S}, nnz = {U_win.nnz})")

# Restrict to largest connected component in S
lc_set = set(largest_comp)
lc_idx = np.array(sorted(largest_comp), dtype=np.int64)
lc_dof = np.concatenate([4 * lc_idx[:, None] + np.arange(4)[None, :]]).ravel()
U_lc = U_win[lc_dof, :][:, lc_dof]
eigs_largest, vecs_largest = spla.eigs(U_lc, k=16, which='LM')
mags_largest = np.sort(np.abs(eigs_largest))[::-1]
say(f"Largest component in S (size {len(lc_idx)}, {4*len(lc_idx)} states): top 16 |eig(U_lc)| = {np.round(mags_largest, 6).tolist()}")

# Also check E8-projected spectral density via boundary-free time-series <psi_0 | U^t | psi_0>
# and compare U_win spectrum projected onto E8 place 0:
e8_place0_indices = np.array([S_idx[r + (0, 0, 0, 0)] for r in ln9.ROOTS], dtype=np.int64)
e8_place0_dofs = (4 * e8_place0_indices[:, None] + np.arange(4)[None, :]).ravel()
# Compute local density of states on a few representative E8 roots via truncated window U_win^t and exact boundary-free t
# First, let's do exact boundary-free sparse evolution from selected E8 roots!
say("\n== 4. Boundary-free evolution: E8-root sector leakage (1 tick, 1 day = 30 ticks, and window 30 days = 900 ticks) ==")

def step_boundary_free(state_dict):
    """Exact unitary step on dict {(r_split_tuple, j): amp} -> new dict."""
    nxt = collections.defaultdict(float)
    # Group by r_split to apply C_coin once per root
    by_r = collections.defaultdict(lambda: np.zeros(4, dtype=np.float64))
    for (r, j), amp in state_dict.items():
        by_r[r][j] += amp
    for r, vec4 in by_r.items():
        out4 = C_coin @ vec4
        rv = np.array(r, dtype=np.int64)
        for j in range(4):
            val = float(out4[j])
            if abs(val) > 1e-15:
                nr = tuple(int(x) for x in (T_split[j] @ rv))
                nxt[(nr, j)] += val
    return nxt

def analyze_state(state_dict):
    tot_p = 0.0
    p_place0_e8 = 0.0
    p_anyplace_e8 = 0.0
    p_anyplace_e8_or_0 = 0.0
    by_r = collections.defaultdict(float)
    for (r, j), amp in state_dict.items():
        p = amp * amp
        tot_p += p
        by_r[r] += p
    for r, p in by_r.items():
        e8 = r[:8]
        l = r[8:]
        in_e8 = (e8 in ROOTS8_SET)
        if in_e8 and l == (0, 0, 0, 0):
            p_place0_e8 += p
        if in_e8:
            p_anyplace_e8 += p
        if in_e8 or e8 == (0, 0, 0, 0, 0, 0, 0, 0):
            p_anyplace_e8_or_0 += p
    return dict(norm2=tot_p, n_roots=len(by_r), place0_e8=p_place0_e8, anyplace_e8=p_anyplace_e8, anyplace_e8_or_0=p_anyplace_e8_or_0)

# Pick representative roots from different ring types:
# Find ring 22 (L=2, alternating +1, -1), ring 0 (L=30, quark), ring 8 (L=5, e^c), and an L=5 f=0 ring
rings = []
seen8 = set()
for i in range(240):
    if i in seen8: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen8 |= set(o)
    rings.append(o)

rep_rings = {}
for ri, o in enumerate(rings):
    if len(o) == 2:
        rep_rings["ring22_W"] = (ri, o[0])
    elif len(o) == 30 and "ring0_Q" not in rep_rings:
        rep_rings["ring0_Q"] = (ri, o[0])
    elif len(o) == 5 and sum(GAIN[x] for x in o) != 0 and "ring_e" not in rep_rings:
        rep_rings["ring_e"] = (ri, o[0])
    elif len(o) == 5 and sum(GAIN[x] for x in o) == 0 and "ring_f0" not in rep_rings:
        rep_rings["ring_f0"] = (ri, o[0])

bf_results = {}
for label, (ri, r0_idx) in rep_rings.items():
    r0_split = tuple(ln9.ROOTS[r0_idx]) + (0, 0, 0, 0)
    # Initial state: uniform over 4 links (N-eigenstate of C, +1) AND single link j=0
    for init_name, init_vec in [("uniform_N", [0.5, 0.5, 0.5, 0.5]), ("link0", [1.0, 0.0, 0.0, 0.0])]:
        st = {(r0_split, j): init_vec[j] for j in range(4) if init_vec[j] != 0.0}
        hist = []
        max_ticks_exact = 15  # check growth up to 15-30 ticks
        for t in range(1, 31):
            st = step_boundary_free(st)
            info = analyze_state(st)
            if t in (1, 2, 5, 10, 15, 20, 30):
                hist.append((t, info))
            if info["n_roots"] > 120000:
                say(f"  {label} ({init_name}) stopped exact BFS at tick {t} (n_roots={info['n_roots']})")
                break
        key = f"{label}_{init_name}"
        bf_results[key] = hist
        last_t, last_info = hist[-1]
        say(f"  BF {key}: tick 1 -> anyplace_e8={hist[0][1]['anyplace_e8']:.6f}, tick {last_t} -> n_roots={last_info['n_roots']}, place0={last_info['place0_e8']:.6f}, anyplace_e8={last_info['anyplace_e8']:.6f}, norm2={last_info['norm2']:.12f}")

# Now test ring22 and others for 1 day (30 ticks) and 30 days (900 ticks) on window S AND on a larger dynamic height window!
# Wait: on window S, let's track norm survival and conditional E8 share (prob in E8 / surviving norm2) for 1 day and 30 days,
# PLUS let's run exact boundary-free for 30 ticks on ring 22 if its support stays manageable (check! Maybe ring 22 grows slowly or fast?).
# Wait: for ring22 we already printed up to t=30 above if n_roots <= 120000! Let's also track L-coordinates and isotropy on ring 22!

# 5. Window S evolution for 1 day (30 ticks) and 30 days (900 ticks)
say("\n== 5. Window S evolution (30 ticks and 900 ticks) & spectral return <psi_0|U^t|psi_0> ==")
# Precompute mask of S_roots whose e8 part is in ROOTS8_SET
e8_mask_roots = np.array([tuple(int(x) for x in r[:8]) in ROOTS8_SET for r in S_split], dtype=bool)
e8_place0_mask = np.array([tuple(int(x) for x in r[:8]) in ROOTS8_SET and tuple(int(x) for x in r[8:]) == (0, 0, 0, 0) for r in S_split], dtype=bool)
e8_mask_dof = np.repeat(e8_mask_roots, 4)
e8_p0_dof = np.repeat(e8_place0_mask, 4)

win_evol = {}
for label, (ri, r0_idx) in rep_rings.items():
    r0_s = ln9.ROOTS[r0_idx] + (0, 0, 0, 0)
    idx0 = S_idx[r0_s]
    psi = np.zeros(4 * N_S, dtype=np.float64)
    psi[4 * idx0 : 4 * idx0 + 4] = 0.5
    ret_series = [1.0]
    psi0 = psi.copy()
    stats = {}
    for t in range(1, 901):
        psi = U_win @ psi
        ret_series.append(float(np.dot(psi0, psi)))
        if t in (1, 2, 10, 30, 60, 300, 900):
            p_tot = float(np.dot(psi, psi))
            p_e8 = float(np.dot(psi[e8_mask_dof], psi[e8_mask_dof]))
            p_p0 = float(np.dot(psi[e8_p0_dof], psi[e8_p0_dof]))
            stats[t] = dict(
                norm2=p_tot,
                e8_raw=p_e8,
                e8_cond=(p_e8 / p_tot if p_tot > 1e-15 else 0.0),
                p0_raw=p_p0,
                p0_cond=(p_p0 / p_tot if p_tot > 1e-15 else 0.0),
            )
    win_evol[label] = stats
    say(f"  Window S {label}: t=1 norm2={stats[1]['norm2']:.4f} e8_cond={stats[1]['e8_cond']:.4f} | t=30 norm2={stats[30]['norm2']:.4f} e8_cond={stats[30]['e8_cond']:.4f} | t=900 norm2={stats[900]['norm2']:.2e} e8_cond={stats[900]['e8_cond']:.4f}")

# 6. Ring 22 isotropy with the tilt kept (boundary-free if feasible, else up to max_t where norm2=1)
say("\n== 6. Ring 22 (+-gamma-like, kind W in A, Higgs_10_6 in B) isotropy with the tilt ==")
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
ri22, r22_idx = rep_rings["ring22_W"]
r22_split = tuple(ln9.ROOTS[r22_idx]) + (0, 0, 0, 0)
iso_results = {}
for init_name, init_vec in [("uniform_N", [0.5, 0.5, 0.5, 0.5]), ("link0", [1.0, 0.0, 0.0, 0.0]), ("antisym_space", [0.5, -0.5, 0.5, -0.5])]:
    st = {(r22_split, j): init_vec[j] for j in range(4) if init_vec[j] != 0.0}
    tick_iso = {}
    for t in range(1, 31):
        st = step_boundary_free(st)
        # Compute spatial position x = sum l_j s_j, proper time tau = sum l_j, and E8 norm2
        probs = collections.defaultdict(float)
        for (r, j), amp in st.items():
            probs[r] += amp * amp
        if len(probs) > 150000:
            say(f"  ring22 {init_name} stopped at t={t} (roots={len(probs)})")
            break
        xs = np.zeros((len(probs), 3))
        taus = np.zeros(len(probs))
        e8_norms = np.zeros(len(probs))
        ps = np.zeros(len(probs))
        in_e8_root = 0.0
        for idx_p, (r, p) in enumerate(probs.items()):
            l = np.array(r[8:], dtype=float)
            e8 = np.array(r[:8], dtype=np.int64)
            xs[idx_p] = l @ sv
            taus[idx_p] = l.sum()
            e8_norms[idx_p] = float(e8 @ C8 @ e8)
            ps[idx_p] = p
            if tuple(int(z) for z in e8) in ROOTS8_SET:
                in_e8_root += p
        mean_x = (ps[:, None] * xs).sum(axis=0)
        dx = xs - mean_x
        cov_x = (ps[:, None, None] * (dx[:, :, None] * dx[:, None, :])).sum(axis=0)
        eig_cov = np.sort(np.linalg.eigvalsh(cov_x))
        mean_e8_norm = float((ps * e8_norms).sum())
        if t in (1, 2, 3, 4, 5, 10, 15, 20, 30):
            tick_iso[t] = dict(
                n_roots=len(probs),
                in_e8_root=in_e8_root,
                mean_e8_norm=mean_e8_norm,
                mean_x=mean_x.tolist(),
                cov_eigs=eig_cov.tolist(),
                diag_vars=np.diag(cov_x).tolist(),
                mean_tau=float((ps * taus).sum()),
                var_tau=float((ps * (taus - (ps * taus).sum())**2).sum()),
            )
    iso_results[init_name] = tick_iso
    last_t = max(tick_iso.keys())
    ti = tick_iso[last_t]
    say(f"  ring22 ({init_name}) t={last_t}: n_roots={ti['n_roots']}, in_e8_root={ti['in_e8_root']:.6f}, mean_<e8,e8>={ti['mean_e8_norm']:.4f}, cov_eigs={np.round(ti['cov_eigs'], 5).tolist()}, diag_vars={np.round(ti['diag_vars'], 5).tolist()}")

# 7. Check exact 2-tick expansion on ring 22 by hand verification
say("\n== 7. Exact 2-tick verification on ring 22 ==")
r0 = np.array(r22_split, dtype=np.int64)
g0 = int(gv @ r0[:8])
r1_s = [T_split[j] @ r0 for j in range(4)]
g1 = int(gv @ r1_s[0][:8])
say(f"ring22 root0 g={g0}, after W g={g1}; T_j(r0) = W r0 + g0 n_j")
same_back = [bool((T_split[j] @ r1_s[j] == r0).all()) for j in range(4)]
cross_diff = [tuple((T_split[k] @ r1_s[j] - r0).tolist()) for j in range(4) for k in range(4) if k != j]
say(f"T_j(T_j r0) == r0 (all 4): {all(same_back)}")
say(f"T_k(T_j r0) - r0 (k != j) sample: {cross_diff[0]} (notice theta + n_j! norm of e8 part = {int((r0[:8] + ln9.THETA8) @ C8 @ (r0[:8] + ln9.THETA8))})")

RES = dict(
    H=H_chosen,
    N_S=N_S,
    cum_counts=cum_counts,
    dh_stats=dh_stats,
    escape_frac=escape_frac,
    closed_core_size=closed_core_size,
    top_comp_sizes=comp_sizes[:15],
    zero_gain_orbits=zero_gain_orbits,
    top_16_eig_mags_lc=mags_largest.tolist(),
    boundary_free=bf_results,
    window_evol=win_evol,
    ring22_isotropy=iso_results,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(OUT if False else lines) + "\n")
say("DONE B1.")
