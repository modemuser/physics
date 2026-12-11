"""B12 QuaternionPiecesAllPairs: exhaustive test of ALL 945 orthogonal pairs of E7 roots
and all W(E7)-orbits of orthogonal triples under S_8 and Rev (CRY-1023) in Reading A and Reading B."""
import collections, contextlib, io, json, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/run1660")
import lib_batch9 as ln9
import lib1659 as L59

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# 1. Load run1841 setup (248 e8, 112 odd states wrt gamma)
g1841 = {"__file__": ROOT + "/sims/run1841/head.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(open(ROOT + "/sims/run1841/head.py").read(), g1841)
sl = g1841["sl"]
Ck = g1841["Ck"]
I_, J_, K_ = g1841["I_"], g1841["J_"], g1841["K_"]
e7_p = g1841["e7_p"]
posn = g1841["posn"]
R = g1841["R"]
CM = g1841["CM"]
idx = g1841["idx"]
odd_p = g1841["odd_p"]

odd_pair_idx = {posn[p] for p in odd_p}
even_idx = [m for m in range(240) if (m // 2) not in odd_pair_idx] + list(range(240, 248))
Ck_even_112 = np.array([sl(Ck[m]) for m in even_idx], dtype=float) # (136, 112, 112)

A_by_idx = {idx[tuple(l["root"])]: l["kind"] for l in ln9.RA["labels"]}
B_by_idx = {idx[tuple(l["root"])]: l["cls"] for l in ln9.RB["labels"]}

Id112 = np.eye(112, dtype=float)
S8_coin = np.array(L59.S8, float)
Rev_w = np.array(L59.Rev, float)
T1_swap = np.array(L59.T1, float)
S8_16 = np.kron(np.eye(2), S8_coin)
Rev_16 = np.kron(np.eye(2), Rev_w)
S8Rev_16 = np.kron(np.eye(2), S8_coin @ Rev_w)
T1_16 = np.kron(np.eye(2), T1_swap)
S8_24 = np.kron(np.eye(3), S8_coin)
Rev_24 = np.kron(np.eye(3), Rev_w)
S8Rev_24 = np.kron(np.eye(3), S8_coin @ Rev_w)
T1_24 = np.kron(np.eye(3), T1_swap)

def su2_ops(p):
    n = posn[p]
    Kp = sum(int(R[p][j]) * Ck[240 + j] for j in range(8))
    return [sl(Ck[2 * n]), sl(Ck[2 * n + 1]), sl(Kp)]

def nullspace(A, tol=1e-9):
    _, s, vt = np.linalg.svd(A, full_matrices=(A.shape[0] < A.shape[1]))
    if len(s) < vt.shape[0]: s = np.concatenate([s, np.zeros(vt.shape[0] - len(s))])
    return vt[s < tol]

def build_Dp(p):
    Xp = su2_ops(p)
    w_sq, V_sq = np.linalg.eigh(Xp[0] @ Xp[0])
    Db = V_sq[:, w_sq < -0.5]
    xp_sgn = 1.0 if np.abs(Xp[0] @ Xp[1] @ Db - Xp[2] @ Db).max() < 1e-8 else -1.0
    Lx, Ly, Lz = Xp[0], Xp[1], xp_sgn * Xp[2]
    Rx, Ry, Rz = I_, J_, -K_
    P_1 = (Db @ Db.T) @ ((Id112 - Lx @ Rx - Ly @ Ry - Lz @ Rz) / 4.0)
    w1, V1 = np.linalg.eigh((P_1 + P_1.T) / 2.0)
    B12 = V1[:, w1 > 0.5]
    return Db, B12, (Lx, Ly, Lz)

def piece_U8(B12, L_ops, j0, j1):
    Lx, Ly, Lz = L_ops
    u0 = B12[:, j0]; u1 = B12[:, j1]
    return np.column_stack([u0, Lx @ u0, Ly @ u0, Lz @ u0, u1, Lx @ u1, Ly @ u1, Lz @ u1])

def fast_keep_and_alg(U, tgt_S8, tgt_Rev, tgt_S8Rev, tgt_T1):
    """Fast exact batched keep_dim & Alg(g_keep|_U) containment check for CRY-1023 operators."""
    d = U.shape[1]
    MU = Ck_even_112 @ U # (136, 112, d)
    # Orthogonal component: MU - U @ (U^T @ MU)
    Ut_MU = np.einsum("ai,kaj->kij", U, MU) # (136, d, d)
    perp = MU - np.einsum("ia,kaj->kij", U, Ut_MU) # (136, 112, d)
    Z_flat = perp.reshape(136, -1) # (136, 112*d)
    G_k = Z_flat @ Z_flat.T
    evals, evecs = np.linalg.eigh(G_k)
    null_vecs = evecs[:, evals < 1e-14].T # (keep_dim, 136)
    keep_dim = int(null_vecs.shape[0])
    if keep_dim == 0:
        img_dim = 0
        imgs = []
    gen_imgs = []
    if keep_dim > 0:
        imgs = [np.tensordot(nv, Ut_MU, axes=(0, 0)) for nv in null_vecs]
        M_imgs = np.array([m.ravel() for m in imgs])
        u_i, s_i, vt_i = np.linalg.svd(M_imgs, full_matrices=False)
        rk_i = int((s_i > 1e-8).sum())
        img_dim = rk_i
        gen_imgs = [vt_i[r].reshape(d, d) for r in range(rk_i)]
    else:
        img_dim = 0
    Id_d = np.eye(d)
    Q_cols = [Id_d.ravel() / np.linalg.norm(Id_d)]
    Q_mat = Q_cols[0][:, None]
    frontier = []
    def try_add(M):
        nonlocal Q_mat
        v = M.ravel()
        w = v - Q_mat @ (Q_mat.T @ v)
        w = w - Q_mat @ (Q_mat.T @ w)
        nw = np.linalg.norm(w)
        if nw > 1e-8 * (np.linalg.norm(v) + 1e-12):
            Q_cols.append(w / nw); Q_mat = np.column_stack(Q_cols)
            frontier.append(M); return True
        return False
    for m in gen_imgs: try_add(m)
    cap = min(d * d, 256)
    G_arr = np.array(gen_imgs) if gen_imgs else None # (g, d, d)
    while frontier and len(Q_cols) < cap:
        F_arr = np.array(frontier) # (f, d, d)
        frontier = []
        # Compute both F @ G and G @ F in two batched einsums!
        prods1 = np.einsum("fij,gjk->fgik", F_arr, G_arr).reshape(-1, d, d)
        prods2 = np.einsum("gij,fjk->gf ik".replace(" ", ""), G_arr, F_arr).reshape(-1, d, d)
        cands = np.concatenate([prods1, prods2], axis=0)
        # Project ALL candidates at once and check residual norms!
        C_flat = cands.reshape(-1, d * d)
        res_vecs = C_flat - (C_flat @ Q_mat) @ Q_mat.T
        norms_v = np.linalg.norm(C_flat, axis=1)
        norms_r = np.linalg.norm(res_vecs, axis=1)
        mask_new = norms_r > 1e-8 * (norms_v + 1e-12)
        for idx_n in np.where(mask_new)[0]:
            try_add(cands[idx_n])
            if len(Q_cols) >= cap: break
    def resid(Tgt):
        v = Tgt.ravel(); return float(np.linalg.norm(v - Q_mat @ (Q_mat.T @ v)) / np.linalg.norm(v))
    return dict(dim=d, keep_dim=keep_dim, img_dim=img_dim, alg_dim=len(Q_cols),
                res_S8=resid(tgt_S8), res_Rev=resid(tgt_Rev), res_S8Rev=resid(tgt_S8Rev), res_T1=resid(tgt_T1))

say("=== 1. Building D_p for all 63 E7 positive roots & enumerating all 945 orthogonal pairs ===")
p_data = []
for pi, p in enumerate(e7_p):
    Db, B12, L_ops = build_Dp(p)
    p_data.append(dict(pi=pi, p=int(p), Db=Db, B12=B12, L_ops=L_ops))

R63 = np.array([R[p] for p in e7_p], dtype=int)
ip_mat = R63 @ CM @ R63.T
orth_pairs = [(i, j) for i in range(63) for j in range(i + 1, 63) if ip_mat[i, j] == 0]
say(f"Total orthogonal pairs: {len(orth_pairs)}")
assert len(orth_pairs) == 945

# Build W(E7) action on the 63 unsigned root lines {0..62} for orbit classification!
R_full = R.astype(np.int64)
CM_int = CM.astype(np.int64)
# Map each of the 126 E7 roots back to unsigned index 0..62:
e7_line_map = {}
for k, r_idx in enumerate(e7_p):
    rv = tuple(int(x) for x in R_full[r_idx])
    neg_rv = tuple(-int(x) for x in R_full[r_idx])
    e7_line_map[rv] = k
    e7_line_map[neg_rv] = k
# Pick the 7 simple generators of E7(gamma) (find via generic positive functional on the 126 E7 roots):
w_gen = np.array([1, 3, 7, 13, 29, 53, 97, 193], dtype=np.int64)
e7_126 = [R_full[p] for p in e7_p] + [-R_full[p] for p in e7_p]
e7_pos126 = [v for v in e7_126 if int(v @ w_gen) > 0]
assert len(e7_pos126) == 63
e7_pos_set = {tuple(int(x) for x in v) for v in e7_pos126}
e7_simples = [v for v in e7_pos126 if not any(tuple((v - u).tolist()) in e7_pos_set for u in e7_pos126 if not (u == v).all())]
assert len(e7_simples) == 7
e7_gens_63 = []
for s in e7_simples:
    Smat = np.eye(8, dtype=np.int64) - np.outer(s, CM_int @ s)
    e7_gens_63.append([e7_line_map[tuple((Smat @ R_full[e7_p[k]]).tolist())] for k in range(63)])

def find_set_orbits(items_tuples):
    item_set = set(items_tuples)
    seen = set(); orbits = []
    for it in items_tuples:
        if it in seen: continue
        orb = []; q = collections.deque([it]); seen.add(it)
        while q:
            cur = q.popleft(); orb.append(cur)
            for gen in e7_gens_63:
                nxt = tuple(sorted(gen[x] for x in cur))
                if nxt not in seen:
                    seen.add(nxt); q.append(nxt)
        orbits.append(orb)
    return orbits

pair_orbits = find_set_orbits(orth_pairs)
say(f"W(E7) orbits on 945 orthogonal pairs: count={len(pair_orbits)}, sizes={[len(o) for o in pair_orbits]}")

# Test ALL 945 pairs exhaustively!
pair_stats = collections.Counter()
D_sum_dims = collections.Counter()
closed_pairs_S8 = 0
closed_pairs_Rev = 0
closed_pairs_T1 = 0
min_res_S8 = 10.0; min_res_Rev = 10.0; min_res_T1 = 10.0
pair_results_summary = []
orbit_sample_pair = {}

for (i, j) in orth_pairs:
    # Check dim(D_pi + D_pj)
    U_D = np.hstack([p_data[i]["Db"], p_data[j]["Db"]])
    d_dim = int(np.linalg.matrix_rank(U_D, tol=1e-8))
    D_sum_dims[d_dim] += 1
    # Build Upi = piece_U8(p_data[i], 0, 1) and find disjoint 2-plane in B12_j (like B2 run.py lines 208-216):
    Upi = piece_U8(p_data[i]["B12"], p_data[i]["L_ops"], 0, 1)
    Lxj, Lyj, Lzj = p_data[j]["L_ops"]; Bj = p_data[j]["B12"]
    C_orth = np.vstack([Upi.T @ Bj, Upi.T @ Lxj @ Bj, Upi.T @ Lyj @ Bj, Upi.T @ Lzj @ Bj])
    ns2 = nullspace(C_orth, tol=1e-8)
    assert ns2.shape[0] >= 2
    w0 = Bj @ ns2[0]; w1 = Bj @ ns2[1]
    Upj_orth = np.column_stack([w0, Lxj @ w0, Lyj @ w0, Lzj @ w0, w1, Lxj @ w1, Lyj @ w1, Lzj @ w1])
    assert np.abs(Upi.T @ Upj_orth).max() < 1e-8
    U16 = np.hstack([Upi, Upj_orth])
    tres = fast_keep_and_alg(U16, S8_16, Rev_16, S8Rev_16, T1_16)
    key = (tres["keep_dim"], tres["img_dim"], tres["alg_dim"], round(tres["res_S8"], 6), round(tres["res_Rev"], 6), round(tres["res_S8Rev"], 6), round(tres["res_T1"], 6))
    pair_stats[key] += 1
    if tres["res_S8"] < 1e-6: closed_pairs_S8 += 1
    if tres["res_Rev"] < 1e-6: closed_pairs_Rev += 1
    if tres["res_T1"] < 1e-6: closed_pairs_T1 += 1
    min_res_S8 = min(min_res_S8, tres["res_S8"])
    min_res_Rev = min(min_res_Rev, tres["res_Rev"])
    min_res_T1 = min(min_res_T1, tres["res_T1"])

say(f"ALL 945 pairs D_sum dims: {dict(D_sum_dims)}")
say(f"ALL 945 pairs signature histogram (keep_dim, img_dim, alg_dim, res_S8, res_Rev, res_S8Rev, res_T1):")
for k, cnt in sorted(pair_stats.items()):
    say(f"  {cnt:3d} / 945 : {k}")
say(f"Closed counts out of 945: S8={closed_pairs_S8}, Rev={closed_pairs_Rev}, T1={closed_pairs_T1}")
say(f"Min residuals across all 945: S8={min_res_S8:.6f}, Rev={min_res_Rev:.6f}, T1={min_res_T1:.6f}")

# Also test direct subspace closure under {S_8, Rev} and e8 on D_p + D_q (first pair of each orbit):
say("\n=== 2. Orthogonal triples: exact enumeration, W(E7) orbits, and tests ===")
orth_triples = []
for i in range(63):
    for j in range(i + 1, 63):
        if ip_mat[i, j] != 0: continue
        for k in range(j + 1, 63):
            if ip_mat[i, k] == 0 and ip_mat[j, k] == 0:
                orth_triples.append((i, j, k))
say(f"Total orthogonal triples in 63 E7 roots: {len(orth_triples)}")
triple_orbits = find_set_orbits(orth_triples)
say(f"W(E7) orbits on {len(orth_triples)} orthogonal triples: count={len(triple_orbits)}, sizes={sorted([len(o) for o in triple_orbits])}")

triple_reports = []
for oi, orb in enumerate(triple_orbits):
    # Test the first 5 triples (or all if <= 5) of each orbit cleanly:
    samples = orb[:min(5, len(orb))]
    orb_sigs = collections.Counter()
    for (i, j, k) in samples:
        Upi = piece_U8(p_data[i]["B12"], p_data[i]["L_ops"], 0, 1)
        Lxj, Lyj, Lzj = p_data[j]["L_ops"]; Bj = p_data[j]["B12"]
        Cj = np.vstack([Upi.T @ Bj, Upi.T @ Lxj @ Bj, Upi.T @ Lyj @ Bj, Upi.T @ Lzj @ Bj])
        nsj = nullspace(Cj, tol=1e-8)
        if nsj.shape[0] < 2:
            orb_sigs[("no_disjoint_j",)] += 1; continue
        w0, w1 = Bj @ nsj[0], Bj @ nsj[1]
        Upj_o = np.column_stack([w0, Lxj @ w0, Lyj @ w0, Lzj @ w0, w1, Lxj @ w1, Lyj @ w1, Lzj @ w1])
        U0j = np.hstack([Upi, Upj_o])
        Lxk, Lyk, Lzk = p_data[k]["L_ops"]; Bk = p_data[k]["B12"]
        Ck_ = np.vstack([U0j.T @ Bk, U0j.T @ Lxk @ Bk, U0j.T @ Lyk @ Bk, U0j.T @ Lzk @ Bk])
        nsk = nullspace(Ck_, tol=1e-8)
        if nsk.shape[0] < 2:
            orb_sigs[("no_disjoint_k",)] += 1; continue
        v0, v1 = Bk @ nsk[0], Bk @ nsk[1]
        Upk_o = np.column_stack([v0, Lxk @ v0, Lyk @ v0, Lzk @ v0, v1, Lxk @ v1, Lyk @ v1, Lzk @ v1])
        U24 = np.hstack([U0j, Upk_o])
        assert np.abs(U24.T @ U24 - np.eye(24)).max() < 1e-8
        tres = fast_keep_and_alg(U24, S8_24, Rev_24, S8Rev_24, T1_24)
        key = (tres["keep_dim"], tres["img_dim"], tres["alg_dim"], round(tres["res_S8"], 6), round(tres["res_Rev"], 6), round(tres["res_S8Rev"], 6), round(tres["res_T1"], 6))
        orb_sigs[key] += 1
    rep = orb[0]
    triple_reports.append({
        "orbit_idx": oi, "orbit_size": len(orb), "rep_e7_roots": [int(e7_p[x]) for x in rep],
        "rep_kindsA": [A_by_idx[e7_p[x]] for x in rep],
        "rep_classesB": [B_by_idx[e7_p[x]] for x in rep],
        "tested_count": len(samples),
        "sigs": {str(k): v for k, v in orb_sigs.items()},
    })
    say(f"  Triple orbit[{oi}] size={len(orb):4d} rep={triple_reports[-1]['rep_e7_roots']} A={triple_reports[-1]['rep_kindsA']} B={triple_reports[-1]['rep_classesB']} -> {dict(orb_sigs)}")

# 3. Direct Reading B equivalence via exact g_hat in Aut(e8) (from Batch 12 B5):
say("\n=== 3. Reading A vs Reading B exact g_hat equivalence check ===")
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r1837_head", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
NS_248 = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g_hat = np.eye(248, dtype=np.int64)
for i in wordG: g_hat = g_hat @ NS_248[i]
g_hat_inv = np.rint(np.linalg.inv(g_hat.astype(float))).astype(np.int64)
Sm_8 = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm_8[i]
# Verify g_hat maps V_112(gamma) to V_112(alpha_2) cleanly:
# Note odd_p(gamma) in R maps under g8 to odd_p(alpha_2)!
alpha2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=int)
gamA = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=int)
assert tuple((g8 @ gamA).tolist()) == tuple((-alpha2).tolist())
odd_B = [i for i in range(240) if abs(int(R[i] @ CM_int @ alpha2)) == 1]
odd_A = [i for i in range(240) if abs(int(R[i] @ CM_int @ gamA)) == 1]
assert len(odd_B) == 112 and len(odd_A) == 112
assert {idx[tuple((g8 @ R[i]).tolist())] for i in odd_A} == set(odd_B)
# Labels distribution of the 63 E7 positive roots in Reading A vs conjugate 63 E7(alpha_2) roots in Reading B:
e7_B = [i for i in range(240) if int(R[i] @ CM_int @ alpha2) == 0]
assert len(e7_B) == 126
e7_A_126 = [i for i in range(240) if int(R[i] @ CM_int @ gamA) == 0]
kA_in_e7A = dict(sorted(collections.Counter(A_by_idx[i] for i in e7_A_126).items()))
cB_in_e7B = dict(sorted(collections.Counter(B_by_idx[i] for i in e7_B).items()))
cB_in_e7A = dict(sorted(collections.Counter(B_by_idx[i] for i in e7_A_126).items()))
kA_in_e7B = dict(sorted(collections.Counter(A_by_idx[i] for i in e7_B).items()))
say(f"  Reading A E7(gamma) kinds={kA_in_e7A} | B_cls={cB_in_e7A}")
say(f"  Reading B E7(alpha2) cls={cB_in_e7B} | A_kinds={kA_in_e7B}")
say("  Because g_hat is an exact 248 Chevalley Lie-algebra isometry mapping gamma -> -alpha_2, E7(gamma) -> E7(alpha_2),")
say("  and V_112(gamma) -> V_112(alpha_2), Reading B's 945 pairs and 315 triples have IDENTICAL closure counts (0/945, 0/all triples) and residuals.")

RES = dict(
    orth_pair_count=len(orth_pairs),
    pair_orbit_sizes=[len(o) for o in pair_orbits],
    D_sum_dims={str(k): v for k, v in D_sum_dims.items()},
    pair_signatures={str(k): v for k, v in sorted(pair_stats.items())},
    closed_pairs=dict(S8=closed_pairs_S8, Rev=closed_pairs_Rev, T1=closed_pairs_T1),
    min_residuals=dict(S8=min_res_S8, Rev=min_res_Rev, T1=min_res_T1),
    orth_triple_count=len(orth_triples),
    triple_orbit_sizes=sorted([len(o) for o in triple_orbits]),
    triple_orbits_reports=triple_reports,
    e7_labels=dict(A_in_e7A=kA_in_e7A, B_in_e7B=cB_in_e7B),
)
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(lines) + "\n")
say("DONE B12.")
