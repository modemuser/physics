"""B2 QuaternionPiecesWithSharedSwap: relaxed sums of orthogonal pairs, triples, and 4-copy pieces in V_112."""
import itertools, json, os, sys, time
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/run1660")
import lib_batch9 as ln9
import lib1659 as l59

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Load run 1841 setup (248 e8, 112 odd states) and Frame A / B labels
g1841 = {"__file__": ROOT + "/sims/run1841/head.py"}
exec(open(ROOT + "/sims/run1841/head.py").read(), g1841)
sl = g1841["sl"]
Ck = g1841["Ck"]
I_, J_, K_ = g1841["I_"], g1841["J_"], g1841["K_"]
e7_p = g1841["e7_p"]        # 63 positive roots of E7
posn = g1841["posn"]
R = g1841["R"]
CM = g1841["CM"]
idx = g1841["idx"]
neg = g1841["neg"]
ROOTS = g1841["ROOTS"]
planeroot = [p for p in sorted(g1841["odd_p"], key=lambda p: posn[p])]  # 56 odd positive roots (dim 112 = 56*2)

odd_pair_idx = {posn[p] for p in g1841["odd_p"]}
even_idx = [m for m in range(240) if (m // 2) not in odd_pair_idx] + list(range(240, 248))
Ck_even_112 = [sl(Ck[m]) for m in even_idx]
e7_root_112 = [sl(Ck[2 * posn[p]]) for p in e7_p] + [sl(Ck[2 * posn[p] + 1]) for p in e7_p]
gv_int = g1841["gv"]
h_comm = [sum(float(c[j]) * sl(Ck[240 + j]) for j in range(8))
          for c in np.linalg.svd((gv_int @ CM)[None, :], full_matrices=True)[2][1:]]
e7_112_gens = e7_root_112 + h_comm
assert len(e7_112_gens) == 133

A_by_idx = {idx[tuple(l["root"])]: l["kind"] for l in ln9.RA["labels"]}
B_by_idx = {idx[tuple(l["root"])]: l["cls"] for l in ln9.RB["labels"]}

Id112 = np.eye(112, dtype=float)
S8_coin = np.array(l59.S8, float)
Rev_w = np.array(l59.Rev, float)
S8_Rev = S8_coin @ Rev_w
T1_swap = np.array(l59.T1, float)
Lw = [np.array(x, float) for x in l59.L]
Rw = [np.array(x, float) for x in l59.R]
I4 = np.eye(4); Z4 = np.zeros((4, 4)); I8 = np.eye(8)
dg = lambda M: np.block([[M, Z4], [Z4, M]])
U8_L = [dg(M) for M in Lw]
U8_R = [dg(M) for M in Rw]

def su2_ops(p):
    n = posn[p]
    Kp = sum(int(R[p][j]) * Ck[240 + j] for j in range(8))
    return [sl(Ck[2 * n]), sl(Ck[2 * n + 1]), sl(Kp)]

def nullspace(A, tol=1e-9):
    _, s, vt = np.linalg.svd(A, full_matrices=(A.shape[0] < A.shape[1]))
    if len(s) < vt.shape[0]: s = np.concatenate([s, np.zeros(vt.shape[0] - len(s))])
    return vt[s < tol]

# 2. Check irreducibility of V_112 under e7 (and e7 + su(2)_gamma) directly
# Pick any single 8-dim piece U0 = piece(p0, coord_01) and close it under e7_112_gens!
def subspace_closure(B0, ops, tol=1e-9):
    """Smallest subspace of R^112 containing span(B0) invariant under all ops."""
    Q, _ = np.linalg.qr(B0)
    cur = Q
    while cur.shape[1] < 112:
        imgs = [M @ cur for M in ops]
        Mstack = np.hstack([cur] + imgs)
        u, s, _ = np.linalg.svd(Mstack, full_matrices=False)
        rk = int((s > tol).sum())
        if rk <= cur.shape[1]:
            return cur
        cur = u[:, :rk]
    return cur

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
    return Db, B12, (Lx, Ly, Lz), (Rx, Ry, Rz)

def piece_U8(B12, L_ops, j0, j1):
    Lx, Ly, Lz = L_ops
    u0 = B12[:, j0]; u1 = B12[:, j1]
    return np.column_stack([u0, Lx @ u0, Ly @ u0, Lz @ u0, u1, Lx @ u1, Ly @ u1, Lz @ u1])

# Build D_p for all 63 roots and classify orthogonality pairs in E7
p_data = []
for pi, p in enumerate(e7_p):
    Db, B12, L_ops, R_ops = build_Dp(p)
    p_data.append(dict(pi=pi, p=int(p), Db=Db, B12=B12, L_ops=L_ops, R_ops=R_ops))

# Closure under e7 alone from single piece U0:
U0_first = piece_U8(p_data[0]["B12"], p_data[0]["L_ops"], 0, 1)
cl_e7 = subspace_closure(U0_first, e7_112_gens)
cl_gam_1 = subspace_closure(U0_first[:, :4], [I_, J_, K_])
say(f"Closure of 8-dim U0 under e7 (133 gens): dim = {cl_e7.shape[1]} (of 112); closure of single H-line under su2_gamma: dim = {cl_gam_1.shape[1]}")

# 3. Orthogonality structure of the 63 E7 roots & intersections D_p cap D_q:
# Compute <p_i, p_j> = R[p_i] @ CM @ R[p_j]:
R63 = np.array([R[p] for p in e7_p], dtype=int)
ip_mat = R63 @ CM @ R63.T
orth_pairs = [(i, j) for i in range(63) for j in range(i+1, 63) if ip_mat[i, j] == 0]
say(f"Total pairs in 63: {63*62//2}, orthogonal pairs (<p, q> = 0): {len(orth_pairs)}")

# Sample orthogonal pairs & check D_p + D_q dim, intersection dim, and whether sum U = U_p + U_q carries shared S8 and Rev!
def span_basis(cols_list, tol=1e-9):
    M = np.hstack(cols_list)
    u, s, _ = np.linalg.svd(M, full_matrices=False)
    rk = int((s > tol).sum())
    return u[:, :rk]

def test_subspace_shared(U, shared_S8, shared_Rev, shared_T1):
    """Test exact e8_even stabiliser on U, associative algebra, and residuals of shared S8, Rev, T1."""
    d = U.shape[1]
    PP = Id112 - U @ U.T
    Z_keep = np.vstack([(PP @ M @ U).ravel() for M in Ck_even_112]).T
    null_k = nullspace(Z_keep)
    keep_dim = int(null_k.shape[0])
    imgs = [U.T @ sum(c * M for c, M in zip(v, Ck_even_112) if abs(c) > 1e-13) @ U for v in null_k]
    img_dim = int(np.linalg.matrix_rank(np.array([m.ravel() for m in imgs]), tol=1e-8)) if imgs else 0
    # Generate associative algebra on U using incremental Gram-Schmidt (fast O(k * d^2)):
    Id_d = np.eye(d)
    alg_B = [Id_d]
    v0 = Id_d.ravel()
    Q_cols = [v0 / np.linalg.norm(v0)]
    Q_mat = Q_cols[0][:, None]
    def add_alg(M):
        nonlocal Q_mat
        v = M.ravel()
        # Two passes of CGS for numerical stability
        w = v - Q_mat @ (Q_mat.T @ v)
        w = w - Q_mat @ (Q_mat.T @ w)
        nw = np.linalg.norm(w)
        if nw > 1e-8 * (np.linalg.norm(v) + 1e-12):
            alg_B.append(M)
            q = w / nw
            Q_cols.append(q)
            Q_mat = np.column_stack(Q_cols)
            return True
        return False
    for m in imgs: add_alg(m)
    cap = min(d*d, 256)
    idx_a = 0
    while idx_a < len(alg_B) and len(alg_B) < cap:
        a = alg_B[idx_a]
        for b in list(alg_B):
            add_alg(a @ b)
            add_alg(b @ a)
            if len(alg_B) >= cap: break
        idx_a += 1
    def resid(Tgt):
        v = Tgt.ravel()
        proj = Q_mat @ (Q_mat.T @ v)
        return float(np.linalg.norm(v - proj) / np.linalg.norm(v))
    return dict(dim=d, keep_dim=keep_dim, img_dim=img_dim, alg_dim=len(alg_B),
                res_S8=resid(shared_S8), res_Rev=resid(shared_Rev), res_S8Rev=resid(shared_S8 @ shared_Rev), res_T1=resid(shared_T1))

# Inspect strongly vs weakly orthogonal pairs (all 63 pairs for pi=0, plus intersection dims)
p0_orth = [j for j in range(1, 63) if ip_mat[0, j] == 0]
say(f"p[0] ({A_by_idx[e7_p[0]]} / {B_by_idx[e7_p[0]]}) has {len(p0_orth)} orthogonal partners in E7.")
pair_dims = Counter()
for j in p0_orth:
    U_pair = span_basis([p_data[0]["Db"], p_data[j]["Db"]])
    pair_dims[U_pair.shape[1]] += 1
say(f"  dim(D_p0 + D_pj) histogram over {len(p0_orth)} orthogonal partners:", dict(pair_dims))

# Check orthogonal triples with pairwise <p_i, p_j> = 0 (like D4 orthogonal triads inside E7):
triples_res = []
orth_adj = {i: set(j for j in range(63) if i != j and ip_mat[i, j] == 0) for i in range(63)}
# Pick representative orthogonal pairs & triples with minimal/maximal intersection
# Find disjoint 8-dim pieces U_p (dim 8) + U_q (dim 8) => dim 16 or < 16!
# Check ALL orthogonal pairs with p0 (i=0) taking piece coord_01 on p0 and coord_01 on pj:
say("\n== Testing sums of 2 orthogonal pieces U = U(p0, 01) + U(pj, 01) (plus orthogonal complement inside pj) ==")
pair_tests = []
for j in p0_orth[:15]:
    Up0 = U0_first
    # Find orthonormal part of U(pj, 01) or find pairs with U(pj) orthogonal to Up0!
    Upj = piece_U8(p_data[j]["B12"], p_data[j]["L_ops"], 0, 1)
    # Check overlap svd(Up0.T @ Upj):
    ov = np.linalg.svd(Up0.T @ Upj, compute_uv=False)
    Usum = span_basis([Up0, Upj])
    if Usum.shape[1] == 16:
        # Orthogonalize Upj against Up0 via Gram-Schmidt quaternionic (preserve su(2)_gamma!) or pick B12 cols of pj orth to Up0!
        # Find 2 vectors in B12_j orthogonal to Up0:
        M_ov = Up0.T @ p_data[j]["B12"]  # 8 x 12
        ns_j = nullspace(M_ov, tol=1e-8)
        if ns_j.shape[0] >= 2:
            # Make 2 orthonormal vectors in R^12 whose H_j orbit is ALSO orth to Up0:
            # Project out Up0 from H_j(B12_j): check full 4x8=32 constraints on R^12 vector w:
            # C_j w = [Up0^T (v), Up0^T (Lx_j v), Up0^T (Ly_j v), Up0^T (Lz_j v)] = 0 (32 eqs in 12 vars -> wait might have >=2 sols!)
            Lxj, Lyj, Lzj = p_data[j]["L_ops"]
            Bj = p_data[j]["B12"]
            C_orth = np.vstack([Up0.T @ Bj, Up0.T @ Lxj @ Bj, Up0.T @ Lyj @ Bj, Up0.T @ Lzj @ Bj])
            ns2 = nullspace(C_orth, tol=1e-8)
            if ns2.shape[0] >= 2:
                w0 = Bj @ ns2[0]; w1 = Bj @ ns2[1]
                Upj_orth = np.column_stack([w0, Lxj@w0, Lyj@w0, Lzj@w0, w1, Lxj@w1, Lyj@w1, Lzj@w1])
                assert np.abs(Up0.T @ Upj_orth).max() < 1e-8
                U16 = np.hstack([Up0, Upj_orth])
                S8_16 = np.block([[S8_coin, np.zeros((8,8))], [np.zeros((8,8)), S8_coin]])
                Rev_16 = np.block([[Rev_w, np.zeros((8,8))], [np.zeros((8,8)), Rev_w]])
                T1_16 = np.block([[T1_swap, np.zeros((8,8))], [np.zeros((8,8)), T1_swap]])
                tres = test_subspace_shared(U16, S8_16, Rev_16, T1_16)
                tres.update(pj=int(e7_p[j]), kindA=A_by_idx[e7_p[j]], kindB=B_by_idx[e7_p[j]], disjoint_orth_dim=int(ns2.shape[0]))
                pair_tests.append(tres)
                if len(pair_tests) <= 6:
                    say(f"  pair (p0={e7_p[0]}[{A_by_idx[e7_p[0]]}/{B_by_idx[e7_p[0]]}], p={e7_p[j]}[{A_by_idx[e7_p[j]]}/{B_by_idx[e7_p[j]]}]): keep_dim={tres['keep_dim']}, img_dim={tres['img_dim']}, alg_dim={tres['alg_dim']}, res=(S8:{tres['res_S8']:.4f}, Rev:{tres['res_Rev']:.4f}, S8Rev:{tres['res_S8Rev']:.4f}, T1:{tres['res_T1']:.4f})")

# Also test sum of 2 pieces INSIDE ONE D_p (dim 16: 4 planes of R^12 -> H x R^4 subset H x R^12!):
say("\n== Testing multi-plane subspaces inside D_p0 (k=2 -> dim 16, k=3 -> dim 24, full D_p0 -> dim 48) ==")
in_Dp_tests = []
for k_planes, tag in [(2, "D_p0_pair_planes(16)"), (3, "D_p0_triple_planes(24)"), (6, "D_p0_full(48)")]:
    cols = []
    S8_k = np.kron(np.eye(k_planes), S8_coin)
    Rev_k = np.kron(np.eye(k_planes), Rev_w)
    T1_k = np.kron(np.eye(k_planes), T1_swap)
    for kk in range(k_planes):
        cols.append(piece_U8(p_data[0]["B12"], p_data[0]["L_ops"], 2*kk, 2*kk+1))
    Uk = np.hstack(cols)
    resk = test_subspace_shared(Uk, S8_k, Rev_k, T1_k)
    resk["tag"] = tag
    in_Dp_tests.append(resk)
    say(f"  {tag}: keep_dim={resk['keep_dim']}, img_dim={resk['img_dim']}, alg_dim={resk['alg_dim']}, res=(S8:{resk['res_S8']:.4f}, Rev:{resk['res_Rev']:.4f}, S8Rev:{resk['res_S8Rev']:.4f}, T1:{resk['res_T1']:.4f})")

# Also test ALL 4-copy subspaces (Reading B's four copies, AND Reading A's 4 pieces/lines)!
# Wait: in V_112, every pair (r, -r) of the 56 odd positive roots corresponds to one 2D real plane!
# Look at which of the 56 odd planes lie in Reading B's copy1..copy4!
#Wait: odd roots are those with <r, gamma> = +-1 (and gamma is NOT in copy1..4 or IS in? Let's check!).
say("\n== Testing Reading B four-copy odd-root pieces and Reading A particle-kind odd pieces ==")
# Map 56 odd positive planes (idx_r = planeroot[m]) to Frame A kind and Frame B cls + copy index!
# Build copy index for Reading B from Hypercharge/lib_hinge:
sys.path.insert(0, ROOT + "/sims/batch7")
import lib_hinge as LH
copy_map_B = {}
for ci, cp in LH.COPIES.items():
    for rr in cp:
        copy_map_B[idx[tuple(rr)]] = ci
        copy_map_B[int(neg[idx[tuple(rr)]])] = -ci

odd_planes_A = Counter(); odd_planes_B = Counter(); odd_copies_B = Counter()
copy_plane_lists = {1: [], 2: [], 3: [], 4: [], "other": []}
kindA_plane_lists = {}
for m, pr in enumerate(planeroot):
    kA = A_by_idx[pr]; kB = B_by_idx[pr]; cb = copy_map_B.get(pr, 0)
    odd_planes_A[kA] += 1; odd_planes_B[kB] += 1; odd_copies_B[cb] += 1
    kindA_plane_lists.setdefault(kA, []).append(m)
    if abs(cb) in (1, 2, 3, 4):
        copy_plane_lists[abs(cb)].append(m)
    else:
        copy_plane_lists["other"].append(m)
say("56 odd planes in Frame A:", dict(odd_planes_A))
say("56 odd planes in Frame B cls:", dict(odd_planes_B), "copy assignment (0=non-copy):", dict(odd_copies_B))
say("Planes per copy (abs):", {k: len(v) for k, v in copy_plane_lists.items()})

# Test closure of any 1 copy's odd planes, or all 4 copies' odd planes, under {e8_even_136} (e7) AND under {I_, J_, K_} + random orthogonal pair!
copy_closures = {}
for cname, plist in copy_plane_lists.items():
    if not plist: continue
    Bsub = np.zeros((112, 2 * len(plist)))
    for k, pl_idx in enumerate(plist):
        Bsub[2 * pl_idx, 2 * k] = 1.0
        Bsub[2 * pl_idx + 1, 2 * k + 1] = 1.0
    # Check if Bsub is I,J,K-invariant and what is its e7 closure and e8_even stabiliser!
    cl_gam = subspace_closure(Bsub, [I_, J_, K_])
    cl_e7_c = subspace_closure(Bsub, e7_112_gens)
    # Keep dim in Ck_even_112:
    PP = Id112 - Bsub @ Bsub.T
    Zk = np.vstack([(PP @ M @ Bsub).ravel() for M in Ck_even_112]).T
    nk = nullspace(Zk).shape[0]
    copy_closures[str(cname)] = dict(planes=len(plist), real_dim=2*len(plist), closure_su2gam=cl_gam.shape[1], closure_e7=cl_e7_c.shape[1], keep_dim_e8even=int(nk))
    say(f"  Reading B copy {cname}: dim={2*len(plist)}, su2_gamma closure={cl_gam.shape[1]}, e7 closure={cl_e7_c.shape[1]}, e8_even stabiliser dim={nk}")

# Same for Frame A particle kinds!
kindA_closures = {}
for kA, plist in kindA_plane_lists.items():
    Bsub = np.zeros((112, 2 * len(plist)))
    for k, pl_idx in enumerate(plist):
        Bsub[2 * pl_idx, 2 * k] = 1.0
        Bsub[2 * pl_idx + 1, 2 * k + 1] = 1.0
    cl_gam = subspace_closure(Bsub, [I_, J_, K_])
    cl_e7_k = subspace_closure(Bsub, e7_112_gens)
    PP = Id112 - Bsub @ Bsub.T
    Zk = np.vstack([(PP @ M @ Bsub).ravel() for M in Ck_even_112]).T
    nk = nullspace(Zk).shape[0]
    kindA_closures[kA] = dict(planes=len(plist), real_dim=2*len(plist), closure_su2gam=cl_gam.shape[1], closure_e7=cl_e7_k.shape[1], keep_dim_e8even=int(nk))
    say(f"  Frame A kind {kA}: dim={2*len(plist)}, su2_gamma closure={cl_gam.shape[1]}, e7 closure={cl_e7_k.shape[1]}, e8_even stabiliser dim={nk}")

# 4. Orthogonal triple test (pairwise <p_i, p_j> = 0, disjoint 8-dim pieces -> dim 24)
# Find 3 mutually orthogonal E7 roots p0, pj, pk whose pieces are mutually orthogonal:
triple_test = None
for j in p0_orth:
    ks = [k for k in p0_orth if k > j and ip_mat[j, k] == 0]
    if ks:
        # Check D_p0, D_pj, D_pk joint orthogonal 8-dim pieces if possible:
        Up0 = U0_first
        Lxj, Lyj, Lzj = p_data[j]["L_ops"]; Bj = p_data[j]["B12"]
        Cj = np.vstack([Up0.T @ Bj, Up0.T @ Lxj @ Bj, Up0.T @ Lyj @ Bj, Up0.T @ Lzj @ Bj])
        nsj = nullspace(Cj, tol=1e-8)
        if nsj.shape[0] >= 2:
            w0, w1 = Bj @ nsj[0], Bj @ nsj[1]
            Upj_o = np.column_stack([w0, Lxj@w0, Lyj@w0, Lzj@w0, w1, Lxj@w1, Lyj@w1, Lzj@w1])
            U0j = np.hstack([Up0, Upj_o])
            for k in ks[:10]:
                Lxk, Lyk, Lzk = p_data[k]["L_ops"]; Bk = p_data[k]["B12"]
                Ck_ = np.vstack([U0j.T @ Bk, U0j.T @ Lxk @ Bk, U0j.T @ Lyk @ Bk, U0j.T @ Lzk @ Bk])
                nsk = nullspace(Ck_, tol=1e-8)
                if nsk.shape[0] >= 2:
                    v0, v1 = Bk @ nsk[0], Bk @ nsk[1]
                    Upk_o = np.column_stack([v0, Lxk@v0, Lyk@v0, Lzk@v0, v1, Lxk@v1, Lyk@v1, Lzk@v1])
                    U24 = np.hstack([U0j, Upk_o])
                    triple_test = test_subspace_shared(U24, np.kron(np.eye(3), S8_coin), np.kron(np.eye(3), Rev_w), np.kron(np.eye(3), T1_swap))
                    triple_test["roots"] = [int(e7_p[0]), int(e7_p[j]), int(e7_p[k])]
                    triple_test["kindsA"] = [A_by_idx[e7_p[x]] for x in (0, j, k)]
                    triple_test["kindsB"] = [B_by_idx[e7_p[x]] for x in (0, j, k)]
                    say(f"\nTriple ({e7_p[0]}, {e7_p[j]}, {e7_p[k]}) dim=24: keep_dim={triple_test['keep_dim']}, img_dim={triple_test['img_dim']}, alg_dim={triple_test['alg_dim']}, res=(S8:{triple_test['res_S8']:.4f}, Rev:{triple_test['res_Rev']:.4f}, S8Rev:{triple_test['res_S8Rev']:.4f}, T1:{triple_test['res_T1']:.4f})")
                    break
        if triple_test: break

# 5. Direct test of smallest subspace containing a piece and invariant under BOTH shared S_8 / Rev (extended to V_112) and e8:
# Even stronger: test exact closure under {I_, J_, K_} + ANY single root E_alpha in e7:
# We already showed cl_e7 = 112 (so ALL of V_112)! What about under {I_,J_,K_, Lx, Ly, Lz} + S8 + Rev?
# An 8-dim piece U0 is already invariant under S8 and Rev by construction when U0 = R^8, UNLESS S8 and Rev are NOT in Alg(g_keep|_U)!
# Wait: what is the smallest subspace W >= U0 invariant under e8's stabiliser of ANY U_sum? For pairs (dim 16) and triples (dim 24), img_dim = 0 or small -> NO S8 or Rev inside Alg(g_keep|_U)!
# And closing U0 under {g_keep} vs full e7 gives either U0 itself (which fails S8/Rev) or ALL of V_112 (dim 112)!

RES = dict(
    closure_U0_under_e7=int(cl_e7.shape[1]),
    closure_line_under_gamma=int(cl_gam_1.shape[1]),
    orth_pair_count=len(orth_pairs),
    p0_orth_D_sum_dims=dict(pair_dims),
    orth_pair_tests=pair_tests,
    in_Dp0_tests=in_Dp_tests,
    triple_test=triple_test,
    copy_closures_B=copy_closures,
    kind_closures_A=kindA_closures,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B2.")
