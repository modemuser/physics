"""Quick check on B1's 8 |eig|=1.0 modes in largest component and place-0 projected spectral measure."""
import json, os, sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

# Reconstruct S for H=51 cleanly
C12 = ln9.C12; B12_inv = ln9.BASIS_INV12
C8o = ln9.word12(ln9.OUT_ORDER_8); th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
T_simple = [ln9.refl12_root(-ln9.LINKS_INT[j] - th12) @ C8o for j in range(4)]

import collections
buckets = collections.defaultdict(set)
for k in range(12): buckets[1].add(tuple(1 if i == k else 0 for i in range(12)))
seen_pos = set()
for h in range(1, 52):
    for r in [x for x in buckets.get(h, ()) if x not in seen_pos]:
        seen_pos.add(r); rv = np.array(r, dtype=np.int64)
        for k in range(12):
            pk = int((C12 @ rv)[k])
            if pk < 0:
                nr = rv.copy(); nr[k] -= pk; nh = int(nr.sum())
                if nh <= 51:
                    t = tuple(int(x) for x in nr)
                    if t not in seen_pos: buckets[nh].add(t)

S_roots = sorted(seen_pos) + [tuple(-x for x in r) for r in sorted(seen_pos)]
N_S = len(S_roots); S_idx = {r: i for i, r in enumerate(S_roots)}
S_arr = np.array(S_roots, dtype=np.int64)
img_idx = np.full((4, N_S), -1, dtype=np.int64)
inv_idx = np.full((4, N_S), -1, dtype=np.int64)
for j in range(4):
    imgs = S_arr @ T_simple[j].T
    invs = S_arr @ (np.rint(np.linalg.inv(T_simple[j].astype(float))).astype(np.int64)).T
    for i in range(N_S):
        img_idx[j, i] = S_idx.get(tuple(int(x) for x in imgs[i]), -1)
        inv_idx[j, i] = S_idx.get(tuple(int(x) for x in invs[i]), -1)

visited = np.zeros(N_S, dtype=bool); largest_comp = []
for start in range(N_S):
    if visited[start]: continue
    q = collections.deque([start]); visited[start] = True; comp = []
    while q:
        u = q.popleft(); comp.append(u)
        for j in range(4):
            for v in (int(img_idx[j, u]), int(inv_idx[j, u])):
                if v >= 0 and not visited[v]: visited[v] = True; q.append(v)
    if len(comp) > len(largest_comp): largest_comp = comp

C_coin = 0.5 * np.ones((4, 4)) - np.eye(4)
rows_u, cols_u, vals_u = [], [], []
idx_all = np.arange(N_S, dtype=np.int64)
for j in range(4):
    dst = img_idx[j]; valid = dst >= 0
    for k in range(4):
        rows_u.append(4 * dst[valid] + j); cols_u.append(4 * idx_all[valid] + k)
        vals_u.append(np.full(valid.sum(), C_coin[j, k]))
U_win = sp.csr_matrix((np.concatenate(vals_u), (np.concatenate(rows_u), np.concatenate(cols_u))), shape=(4*N_S, 4*N_S))
lc_idx = np.array(sorted(largest_comp), dtype=np.int64)
lc_dof = (4 * lc_idx[:, None] + np.arange(4)[None, :]).ravel()
U_lc = U_win[lc_dof, :][:, lc_dof]
eigs, vecs = spla.eigs(U_lc, k=16, which='LM')
unit_idx = [i for i, e in enumerate(eigs) if abs(abs(e) - 1.0) < 1e-6]
print("Unit-magnitude eigenvalues in U_lc:", [(round(abs(eigs[i]), 6), round(float(np.angle(eigs[i])), 6)) for i in unit_idx])
for idx_u in unit_idx[:4]:
    v = vecs[:, idx_u]
    nz = np.where(np.abs(v) > 1e-3)[0]
    roots_sup = sorted(set(int(lc_idx[z // 4]) for z in nz))
    print(f"  mode {idx_u} (eig={eigs[idx_u]:.4f}): support size = {len(roots_sup)} roots, sample heights = {[int(S_arr[r].sum()) for r in roots_sup[:6]]}, e8_root_count = {sum(1 for r in roots_sup if tuple(S_arr[r, 8:]) == (0,0,0,0))}")
    # Check if all T_j from these roots with nonzero wire amplitude stay inside lc_idx!
    print(f"    sample (root_split, wire4):", [(tuple(int(x) for x in (S_arr[r] @ B12_inv)), [round(float(abs(v[4*np.where(lc_idx==r)[0][0] + j])), 3) for j in range(4)]) for r in roots_sup[:4]])

# Also check E8 place-0 projected spectral density for ring22, ring0, ring_f0 via Chebyshev / FFT of <psi0|U_win^t|psi0>
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
rings = []; seen8 = set()
for i in range(240):
    if i in seen8: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen8 |= set(o); rings.append(o)
rep = {"ring0_Q": rings[0][0], "ring22_W": [o[0] for o in rings if len(o)==2][0], "ring_f0": [o[0] for o in rings if len(o)==5 and sum(int((np.rint(B12_inv.T @ T_simple[0] @ ln9.BASIS_MAT12.T))[8,:8] @ np.array(ln9.ROOTS[x])) for x in o)==0][0]}
for nm, r0i in rep.items():
    idx0 = S_idx[ln9.ROOTS[r0i] + (0,0,0,0)]
    psi0 = np.zeros(4*N_S); psi0[4*idx0:4*idx0+4] = 0.5
    psi = psi0.copy(); c_t = [1.0]
    for t in range(1, 61):
        psi = U_win @ psi
        c_t.append(float(np.dot(psi0, psi)))
    print(f"Projected return <psi0|U_win^t|psi0> for {nm}: t=1..6 = {[round(x, 5) for x in c_t[1:7]]}, t=30={c_t[30]:.6f}, sum |c_t|^2 = {sum(x*x for x in c_t):.6f}")
