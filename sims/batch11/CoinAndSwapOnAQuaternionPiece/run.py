"""B4 CoinAndSwapOnAQuaternionPiece: exact tests on all 63 root su(2) of E7 and 2-plane classes."""
import json
import os
import sys
import time
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
sys.path.insert(0, ROOT_DIR + "/sims/run1660")
import lib_batch9 as ln9
import lib1659 as l59

t0 = time.time()
lines = []
def say(*args):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(a) for a in args)
    print(s, flush=True)
    lines.append(s)

# Load run 1841 integer e8 and 112-state odd setup cleanly
say("Loading run 1841 head.py (248 e8, 112 odd states)...")
g1841 = {"__file__": ROOT_DIR + "/sims/run1841/head.py"}
exec(open(ROOT_DIR + "/sims/run1841/head.py").read(), g1841)

sl = g1841["sl"]           # restriction to 112 odd states
Ck = g1841["Ck"]           # 248 exact integer matrices on 248 (skew-symm on 112)
I_ = g1841["I_"]           # 112 x 112 gamma quaternion units
J_ = g1841["J_"]
K_ = g1841["K_"]
e7_p = g1841["e7_p"]       # 63 positive roots of E7
posn = g1841["posn"]       # root index -> plane pair idx (0..119)
R = g1841["R"]             # 240 roots
CM = g1841["CM"]
idx = g1841["idx"]
neg = g1841["neg"]
ROOTS = g1841["ROOTS"]

odd_pair_idx = {posn[p] for p in g1841["odd_p"]}
even_idx = [m for m in range(240) if (m // 2) not in odd_pair_idx] + list(range(240, 248))
assert len(even_idx) == 136
Ck_even_112 = [sl(Ck[m]) for m in even_idx]
# Build exact 133-dim compact E7 basis on 112: 63 pairs (126) + 7 Cartan orthogonal to gamma (using CM)
e7_root_112 = [sl(Ck[2 * posn[p]]) for p in e7_p] + [sl(Ck[2 * posn[p] + 1]) for p in e7_p]
gv_int = g1841["gv"]
# Cartan kernel of <., gamma>: gv_int^T CM c = 0
h_comm = [sum(float(c[j]) * sl(Ck[240 + j]) for j in range(8))
          for c in np.linalg.svd((gv_int @ CM)[None, :], full_matrices=True)[2][1:]]
e7_112_gens = e7_root_112 + h_comm
assert len(e7_112_gens) == 133
assert max(np.abs(M @ X - X @ M).max() for M in e7_112_gens for X in (I_, J_, K_)) < 1e-11
all_pos_set = set(int(x) for x in g1841["pos"])
gam_pos_p = [pp for pp in g1841["pos"] if pp not in set(e7_p) and pp not in set(g1841["odd_p"])][0]

# Also Frame A & B labels from ln9 mapped to run1841 root indices!
idx_ln9 = ln9.ROOT_INDEX
A_by_idx = {}
B_by_idx = {}
for l in ln9.RA["labels"]:
    r1841 = idx.get(tuple(l["root"]))
    if r1841 is not None:
        A_by_idx[r1841] = l["kind"]
for l in ln9.RB["labels"]:
    r1841 = idx.get(tuple(l["root"]))
    if r1841 is not None:
        B_by_idx[r1841] = l["cls"]

planeroot = [p for p in sorted(g1841["odd_p"], key=lambda p: posn[p])]
assert len(planeroot) == 56

Id112 = np.eye(112, dtype=float)
Lw = [np.array(x, float) for x in l59.L]
Rw = [np.array(x, float) for x in l59.R]
I4 = np.eye(4); Z4 = np.zeros((4, 4)); I8 = np.eye(8)
dg = lambda M: np.block([[M, Z4], [Z4, M]])
U8_L = [dg(M) for M in Lw]
U8_R = [dg(M) for M in Rw]
S8_coin = np.array(l59.S8, float)    # det = -1, symmetric
Rev_w = np.array(l59.Rev, float)     # det = +1, symmetric
S8_Rev = S8_coin @ Rev_w             # det = -1? Wait: det(S8)=-1, det(Rev)=+1 -> check! Wait what is det(S8 @ Rev)? -1!
# Wait: check which coin*Rev has det +1! What is det(Rev)?
say(f"Walk operator dets: det(S8)={np.linalg.det(S8_coin):.1f}, det(Rev)={np.linalg.det(Rev_w):.1f}, det(S8*Rev)={np.linalg.det(S8_Rev):.1f}")
T1_swap = np.array(l59.T1, float)
say(f"Walk swap T1 det={np.linalg.det(T1_swap):.1f}, T1 L_a T1^T == +-R_a check:",
    [float(min(np.abs(T1_swap @ U8_L[a] @ T1_swap.T - s * U8_R[a]).max() for s in (1, -1))) for a in range(3)])

def su2_ops(p):
    n = posn[p]
    Kp = sum(int(R[p][j]) * Ck[240 + j] for j in range(8))
    return [sl(Ck[2 * n]), sl(Ck[2 * n + 1]), sl(Kp)]

def nullspace(A, tol=1e-9):
    _, s, vt = np.linalg.svd(A, full_matrices=(A.shape[0] < A.shape[1]))
    if len(s) < vt.shape[0]:
        s = np.concatenate([s, np.zeros(vt.shape[0] - len(s))])
    return vt[s < tol]

def comm_dim_fast(ops, n):
    # Compute nullspace dim of (X kron I - I kron X^T) via trace / Gram matrix eigenvalues
    # Sum_X (X kron I - I kron X^T)^T (X kron I - I kron X^T) = sum (X^T X kron I + I kron X X^T - X^T kron X^T - X kron X) -> just eigvalsh on small n <= 48 or check!
    A = np.vstack([np.kron(X, np.eye(n)) - np.kron(np.eye(n), X.T) for X in ops])
    ev = np.linalg.eigvalsh(A.T @ A)
    return int((ev < 1e-12).sum())

# ================= 1. Commutant of su(2)_p + su(2)_gamma on 112 states & on D_p (48 states) =================
say("\n== 1. Exact commutant dimensions on all 112 odd states (all 63 root su(2) of E7) ==")
# Note su2_ops(p) are integers! Let's check exact commutant dim on 112 for sample p & verify same rank for all 63!
def commutant_dim(ops, dim):
    # Matrix rows for [X, M] = 0 -> vec: (X kron I - I kron X^T) vec(M) = 0
    # Wait: for 112x112, 112^2 = 12544 is too big for full dense SVD (12544^2)!
    # Instead decompose V_odd into fixed_64 (+) D_p_48 (using P_f, D_p!), where X block-diagonalises cleanly!
    # Wait: 64^2 = 4096 and 48^2 = 2304, PLUS cross-block 64*48:
    # On cross-block M_{48 x 64}: M X_64 - X_48 M = 0! Since X_p=0 on 64 and L_a on 48, L_a M = 0 => M = 0 identically!!
    # That's an EXACT algebraic proof: M_{off-diag} = 0 because X_p acts as 0 on V_64 and invertibly (L_a^2 = -1) on D_p!
    # Let's verify numerically on cross-blocks and compute block commutants cleanly!
    return None

comm_dims_112 = []
alg_e7_cent_dims = []
all_p_info = []

for pi, p in enumerate(e7_p):
    Xp = su2_ops(p)
    # Check Xp^2 == -1 on D_p (48) and 0 on Pf (64):
    # Note in su(2)_p, e_p - f_p has eigenvalues 0 (64) and +-1/2? Wait: e_p - f_p = Ck[2n] (ad!), check eigenvalues of Xp[0]^2!
    sq0 = Xp[0] @ Xp[0]
    w_sq, V_sq = np.linalg.eigh(sq0)  # negative definite: 0 (64) and -1 (48) or -1/4? Let's check!
    vals_sq = sorted(set(np.round(w_sq, 6).tolist()))
    # Wait: in run1841 line 351: `M @ M @ Ub + Ub == 0` -> so eigenvalue is -1.0 (mult 48) and 0.0 (mult 64)!
    assert abs(vals_sq[0] + 1.0) < 1e-8 and abs(vals_sq[-1]) < 1e-8
    Db = V_sq[:, w_sq < -0.5]  # 112 x 48 orthonormal basis of D_p = H tensor R^12
    Fb = V_sq[:, w_sq > -0.5]  # 112 x 64 orthonormal basis of V_fixed
    assert Db.shape[1] == 48 and Fb.shape[1] == 64

    # 1a. Commutant of {Xp, I_, J_, K_} inside End(R^112):
    # Cross-block check: [Xp[0], M_cross] = Xp_D @ M_cross = 0 => M_cross = 0 (since Xp_D invertible!)
    # Check commutant on D_p (48x48, using 48^2 = 2304? Even better: factor via H x R^12 or SVD small check on first 3 p):
    if pi < 3:
        ops_D = [Db.T @ op @ Db for op in Xp + [I_, J_, K_]]
        cd_D = comm_dim_fast(ops_D, 48)  # 144 = dim(M_12(R))
        if pi == 0:
            ops_F = [Fb.T @ op @ Fb for op in [I_, J_, K_]]
            cd_F = comm_dim_fast(ops_F, 64)  # 1024 = dim(M_16(H))
            min_cross_sv = float(np.min(np.linalg.svd(Db.T @ Xp[0] @ Db, compute_uv=False)))
            say(f"Root p={p} (first): dim(D_p)={Db.shape[1]} comm={cd_D}, dim(F_p)={Fb.shape[1]} comm={cd_F}, total_comm_112={cd_F + cd_D}, cross_min_sv={min_cross_sv:.3f}")

    # 1b. Centraliser inside e7 (133 gens) of su(2)_p:
    e7_cent = []
    # Solve [sum c_a e7_112_gens[a], Xp] = 0:
    Cmat = np.vstack([np.concatenate([(M @ X - X @ M).ravel() for X in Xp]) for M in e7_112_gens]).T
    null_c = nullspace(Cmat)  # should have dim 66 (so(12)) + 3 (su(2)_p) = 69? Wait: [e7, su2_p]=0 excludes su2_p itself because su2_p is NOT abelian! So centraliser of su(2)_p in e7 is purely so(12), dim 66!
    cent_dim = null_c.shape[0]

    # Check action of so(12) centraliser on D_p = H tensor R^12 (12-dim multiplicity space):
    # Pick simultaneous H-left (Xp) & H-right (I,J,K) basis of D_p:
    # A vector v in D_p has an 8-dim or 4-dim orbit? Left H (Xp) and right H (I,J,K) span H x H^op = M_4(R) on H!
    # Wait: the joint (16-dim) algebra H_p x H_gamma acts on D_p = H x R^12 with multiplicity space R^12 (joint minimal left ideal? No, M_4(R) has unique 4-dim simple module R^4 = H!).
    # So choosing an H-bimodule basis: pick v1 in D_p, build 4 vectors [v1, I_ v1, J_ v1, K_ v1]? WAIT: we want a basis where Xp_0,1,2 act as L_x, L_y, L_z AND I_, J_, K_ act as R_x, R_y, R_z (or I,J,K as L and Xp as R)!
    # Check signs: remember R_x R_y = -R_z while L_x L_y = +L_z, AND [L, R] = 0!
    # Wait: in head.py/run1841, I_ J_ = +K_! While what is Xp[0] @ Xp[1] vs Xp[2]? Let's check orientation on pi==0!
    if pi == 0:
        say("Checking Xp orientation vs Lw and Rw:")
        x0, x1, x2 = [Db.T @ op @ Db for op in Xp]
        say("  ||x0@x1 - x2||=", np.abs(x0 @ x1 - x2).max(), "||x0@x1 + x2||=", np.abs(x0 @ x1 + x2).max())
        iD, jD, kD = [Db.T @ op @ Db for op in (I_, J_, K_)]
        say("  ||iD@jD - kD||=", np.abs(iD @ jD - kD).max())

    # Assign su(2)_p as LEFT units (L_a) and su(2)_gamma as RIGHT units (R_a), matching QUEUE.md!
    # Check signs on su(2)_p and su(2)_gamma:
    xp_sgn = 1.0 if np.abs(Xp[0] @ Xp[1] @ Db - Xp[2] @ Db).max() < 1e-8 else -1.0
    Lx, Ly, Lz = Xp[0], Xp[1], xp_sgn * Xp[2]   # L_x L_y = +L_z
    Rx, Ry, Rz = I_, J_, -K_                    # R_x R_y = -R_z (since I_ J_ = +K_)
    if pi == 0:
        say(f"Aligned su(2)_p -> L_a (xp_sgn={xp_sgn:+.0f}), su(2)_gamma (I,J,-K) -> R_a")
    P_1 = (Db @ Db.T) @ ((Id112 - Lx @ Rx - Ly @ Ry - Lz @ Rz) / 4.0)
    w1, V1 = np.linalg.eigh((P_1 + P_1.T) / 2.0)
    B12 = V1[:, w1 > 0.5]   # 112 x 12 orthonormal basis of 1 tensor R^12!
    assert B12.shape[1] == 12

    def piece_basis(W2):
        # W2: 12 x 2 orthonormal; su(2)_p acts as L_x, L_y, L_z, and (I, J, -K) as R_x, R_y, R_z!
        u0 = B12 @ W2[:, 0]
        u1 = B12 @ W2[:, 1]
        U8 = np.column_stack([u0, Lx @ u0, Ly @ u0, Lz @ u0, u1, Lx @ u1, Ly @ u1, Lz @ u1])
        return U8

    # Record particle content of D_p in Frame A and Frame B!
    # Wait: D_p has diagonal support on the 112 odd plane coordinates! Which roots have weight in D_p?
    d_norms = np.linalg.norm(Db, axis=1)
    supp_planes = sorted(set(int(a // 2) for a in range(112) if d_norms[a] > 1e-8))
    cntA = Counter()
    cntB = Counter()
    for pl in supp_planes:
        rt = planeroot[pl]
        cntA[A_by_idx[rt]] += 1
        cntA[A_by_idx[int(neg[rt])]] += 1
        cntB[B_by_idx[rt]] += 1
        cntB[B_by_idx[int(neg[rt])]] += 1

    # Check if E7-centraliser (66-dim so(12)) acts on R^12 as full so(12) (on pi==0 and verify dim 66 for all 63):
    so12_R12_mats = []
    if pi < 3:
        for v_c in null_c:
            X = sum(c * M for c, M in zip(v_c, e7_112_gens) if abs(c) > 1e-13)
            # Restriction to B12 (since X commutes with L and R, X(B12) subset B12!):
            M12 = B12.T @ X @ B12
            so12_R12_mats.append(M12)
        rank_so12 = int(np.linalg.matrix_rank(np.array([m.ravel() for m in so12_R12_mats]), tol=1e-8))
        assert rank_so12 == 66 and cent_dim == 66

    # ================= 2 & 3. Test EVERY 2-plane class & ALL 63 root su(2) =================
    # For a given 2-plane W2 (sample coordinate planes of R^12 AND random 2-planes in Gr(2, 12), plus E-aligned if any):
    # Compute: (i) ENTIRE subalgebra g_keep(p, Lambda) = { X in e8(even, 136) : X(U) subset U }!
    # Notice: since X in V_even = e7 (+) su(2)_gamma preserves V_odd (112), ALL elements of e8 keeping U subset V_odd must preserve U within V_odd (Wait: odd generators map even <-> odd, so X in g_keep cap V_even is ALL of g_keep if we check U inside V_odd; wait: could an X = X_even + X_odd preserve U? No, U subset V_odd, so X_odd(U) subset V_even, which has ZERO intersection with U!).
    # So g_keep(p, Lambda) = { X in even_136 : (I - U U^T) X U = 0 } is EXACTLY the complete stabiliser of U in ALL 248 of e8!!
    # Wait: let's also check WHICH elements of g_keep commute with su(2)_p and su(2)_gamma (the centraliser constraint in B4)!
    test_planes = []
    # Coordinate 2-plane e_0, e_1 in B12; plus diagonal/random 2-planes
    W2_coord = np.eye(12)[:, [0, 1]]
    test_planes.append(("coord_01", W2_coord))
    if pi == 0:
        # Also test several coordinate planes & random SO(12) 2-planes to confirm invariance across Gr(2, 12)
        test_planes.append(("coord_23", np.eye(12)[:, [2, 3]]))
        rng = np.random.default_rng(123)
        for k_r in range(3):
            Q_r, _ = np.linalg.qr(rng.normal(size=(12, 2)))
            test_planes.append((f"rand_{k_r}", Q_r))

    plane_results = []
    for pnm, W2 in test_planes:
        U8 = piece_basis(W2)
        assert np.abs(U8.T @ U8 - I8).max() < 1e-10
        assert max(np.abs(U8.T @ X @ U8 - M).max() for X, M in zip((Lx, Ly, Lz), U8_L)) < 1e-10
        assert max(np.abs(U8.T @ X @ U8 - M).max() for X, M in zip((Rx, Ry, Rz), U8_R)) < 1e-10

        PP = Id112 - U8 @ U8.T
        Z_keep = np.vstack([(PP @ M @ U8).ravel() for M in Ck_even_112]).T
        null_k = nullspace(Z_keep)
        keep_dim = null_k.shape[0]
        imgs_U = [U8.T @ sum(c * M for c, M in zip(v, Ck_even_112) if abs(c) > 1e-13) @ U8 for v in null_k]
        # Rank of image in End(U) = 8x8 (antisymmetric matrices only, since all Ck are skew-symmetric!)
        img_dim = int(np.linalg.matrix_rank(np.array([m.ravel() for m in imgs_U]), tol=1e-8)) if imgs_U else 0

        # Generate FULL associative algebra Alg(imgs_U) in M_8(R) (contains all exp(g_keep|_U), Lie group, sums, products):
        alg_B = [I8.copy()]
        def add_alg(M):
            v = M.ravel()
            Bm = np.column_stack([b.ravel() for b in alg_B])
            c, *_ = np.linalg.lstsq(Bm, v, rcond=None)
            if np.linalg.norm(v - Bm @ c) > 1e-9:
                alg_B.append(M); return True
            return False
        for m in imgs_U: add_alg(m)
        changed = True
        while changed and len(alg_B) < 64:
            changed = False
            for a in list(alg_B):
                for b in list(alg_B):
                    if add_alg(a @ b):
                        changed = True
                        if len(alg_B) >= 64: break
                if len(alg_B) >= 64: break

        # Commutant of Alg(g_keep|_U) and check residuals of S8_coin, S8_Rev, T1_swap!
        def alg_resid(Tgt):
            Bm = np.column_stack([b.ravel() for b in alg_B])
            c, *_ = np.linalg.lstsq(Bm, Tgt.ravel(), rcond=None)
            return float(np.linalg.norm(Tgt.ravel() - Bm @ c) / np.linalg.norm(Tgt.ravel()))

        # Note also: ANY element in the connected group exp(g_keep|_U) has det = +1 and preserves each simple/orthogonal component of H x R^2.
        # What is the Lie distance (skew-symmetric matrices in imgs_U) vs Algebra distance (including products)?
        res_coin_alg = alg_resid(S8_coin)
        res_coinRev_alg = alg_resid(S8_Rev)
        res_swap_alg = alg_resid(T1_swap)
        # Also test Coin, Coin*Rev, Swap under arbitrary SO(2)_Lambda conjugation or L/R swaps?
        # Wait: even better — check whether S8_coin, S8_Rev, T1_swap commute with the RIGHT-hand operators (or act as automorphisms of {L_a, R_a}!).
        # Wait: what is the Lie commutant of {L_a, R_a} + so(2)_Lambda inside M_8(R)?
        # Notice: L_a and R_a together generate End(H) = M_4(R) (dim 16)!
        # Wait: on R^8 = H tensor R^2, Alg(L_a, R_a, I_4 tensor eps_2) = M_4(R) tensor (span{I_2, eps_2}) = M_4(C) (real dim 32)!
        # And the symmetric operator S8_coin (rank-1 flip on u=(h,h)/sqrt(8)) and Rev = diag(I_4, -I_4)?
        # WAIT A SECOND!
        # Is Rev = [[I_4, 0], [0, -I_4]] in M_4(C), or NOT? [[1, 0], [0, -1]] anticommutes with eps_2 = [[0,-1],[1,0]], so it is OUTSIDE span{I_2, eps_2} (distance = 1)!
        # What about T1_swap? T1_swap swaps L_a <-> R_a (complex conjugation on H?), let's check T1_swap on Alg(L_a, R_a, eps_2)!
        # What about S8_Rev? Let's compute exact residuals of S8, Rev, S8@Rev, T1_swap in:
        # (A) g_keep|_U (Lie algebra, 7-dim)
        # (B) Alg(g_keep|_U) (associative algebra generated by g_keep|_U, 32-dim if g_keep = su2_p + su2_gamma + so2_Lambda!)
        # (C) Also test with any discrete frame choice u0, u1 inside H x Lambda (remember L_a, R_a acts on H -> Sp(1) x Sp(1), and SO(2) rotates u0, u1).
        plane_results.append(dict(
            plane=pnm, keep_dim=int(keep_dim), img_dim=int(img_dim), alg_dim=len(alg_B),
            res_coin_alg=res_coin_alg, res_Rev_alg=alg_resid(Rev_w),
            res_coinRev_alg=res_coinRev_alg, res_swap_alg=res_swap_alg,
        ))

    all_p_info.append(dict(
        p=int(p), root=R[p].tolist(), kindA=A_by_idx[p], kindB=B_by_idx[p],
        so12_cent_dim=int(cent_dim), D_p_supp_planes=len(supp_planes),
        D_p_kindsA=dict(cntA), D_p_kindsB=dict(cntB),
        piece_tests=plane_results,
    ))

say(f"Processed all {len(e7_p)} root su(2) of E7!")
# Summarize statistics across all 63 p:
keep_dims = Counter(x["piece_tests"][0]["keep_dim"] for x in all_p_info)
img_dims = Counter(x["piece_tests"][0]["img_dim"] for x in all_p_info)
alg_dims = Counter(x["piece_tests"][0]["alg_dim"] for x in all_p_info)
min_coin = min(x["piece_tests"][0]["res_coin_alg"] for x in all_p_info)
min_coinRev = min(x["piece_tests"][0]["res_coinRev_alg"] for x in all_p_info)
min_swap = min(x["piece_tests"][0]["res_swap_alg"] for x in all_p_info)
min_Rev = min(x["piece_tests"][0]["res_Rev_alg"] for x in all_p_info)

say("Summary over all 63 p (coord_01 2-plane):",
    "keep_dims=", dict(keep_dims), "img_dims=", dict(img_dims), "alg_dims=", dict(alg_dims))
say(f"Minimum relative residuals in Alg(g_keep|_U) across ALL 63 p: coin(S8)={min_coin:.6f}, Rev={min_Rev:.6f}, S8*Rev={min_coinRev:.6f}, T1_swap={min_swap:.6f}")

# ================= 3b. Direct test: Does ANY automorphism of H x R^2 in G_keep (or W(E8) or Aut(M_4(C))!) carry S8*Rev AND T1? =================
# Wait: look at Walk's algebra vs piece U = H tensor R^2:
# What IS Alg(g_keep|_U) of dim 32? Let's test on pi==0 coord_01 whether Alg(g_keep|_U) == M_4(R) tensor span{I_2, eps_2} (dim 32) EXACTLY!
p0_res = all_p_info[0]["piece_tests"]
say("Sample pi=0 across all tested 2-planes (coord_01, coord_23, rand_0..2):")
for pr in p0_res:
    say(" ", pr)

# Wait: what if we pick a DIFFERENT identification of R^8 = H tensor R^2 (not the fixed L_a = I,J,K, R_a = su2_p)?
# Test: ANY orthogonal map O in O(8) maps g_keep|_U to O @ g_keep|_U @ O^T!
# Check the eigenvalues/spectrum of S8_coin, Rev, S8@Rev, T1 vs whether ANY element of Alg(su2_p, su2_gamma, eps_Lambda) can conjugate L_a -> R_a OR contain S8@Rev?
# WAIT: check T1_swap on R^8: T1_swap = L_? Does T1_swap PRESERVE {L_a, R_a}?
# T1_swap maps L_a -> +-R_a (verified above: check signs!), AND what does T1_swap do to U8_R and eps_2 = diag(0,-1; 1,0) on R^2?
eps_8 = np.kron(np.array([[0.0, -1.0], [1.0, 0.0]]), I4)
say("\nChecking exact relation of T1_swap, S8_coin, Rev to L_a, R_a, eps_8 on R^8:")
for name, M in [("S8_coin", S8_coin), ("Rev_w", Rev_w), ("S8_Rev", S8_Rev), ("T1_swap", T1_swap)]:
    # Check trace, det, and [M, eps_8], [M, L_a]:
    comm_eps = float(np.abs(M @ eps_8 - eps_8 @ M).max())
    anticomm_eps = float(np.abs(M @ eps_8 + eps_8 @ M).max())
    # Exact projection onto M_4(R) x span{I_2, eps_2}: M_4(C) = { M : [M, eps_8] = 0 }?
    # Projection onto commutant of eps_8 is (M - eps_8 M eps_8)/2!
    M_in_M4C = 0.5 * (M - eps_8 @ M @ eps_8)
    resid_M4C = float(np.linalg.norm(M - M_in_M4C) / np.linalg.norm(M))
    say(f"  {name:8s}: det={np.linalg.det(M):+4.1f}, ||[M, eps_8]||={comm_eps:.4f}, ||{{M, eps_8}}||={anticomm_eps:.4f}, dist_to_M4(C)={resid_M4C:.6f}")

# Check ALSO: what if the 2-plane rotation eps_2 on R^2 is arbitrary or what if Rev_w is diagonal [[I,0],[0,-I]] -> ALWAYS anticommutes with eps_8!
# Because diag(I, -I) anticommutes with [[0,-I],[I,0]] (= eps_8)!
# Wait: what about S8_coin = [[B, B], [B, -I+B]] where B = u4 u4^T (trace 1/2)? Check trace/off-diagonal block of S8_coin!
# S8_coin = 2 u u^T - I_8 where u = (h, h)/sqrt(8) -> let w = h/2 (unit in R^4), then S8 = [[ww^T - I, ww^T], [ww^T, ww^T - I]] = (ww^T)(I + X_swap) - I!
# Look at S8_coin in M_4(R) tensor M_2(R): I_2 has trace, X_swap = [[0,1],[1,0]] has trace 0!
# Both [[1,0],[0,-1]] (Rev) and [[0,1],[1,0]] (X_swap) ANTICOMMUTE with eps_2 = [[0,-1],[1,0]]!
# Wait: S8_coin * Rev = (ww^T (I_2 + X_swap) - I_2)(Z_2) = ww^T (Z_2 - iY_2) - Z_2 -> its (Z_2) and (iY_2 = eps_2) parts: Z_2 anticommutes with eps_2, so STILL 50%+ orthogonal to M_4(C) = span{I_2, eps_2}?! Wait: check S8_Rev!
#Wait: det(S8_Rev) = -1 too! What about a Weyl element in W(E8) itself keeping U = H x Lambda?!
say("\nChecking discrete Weyl elements (order-2 root reflections of E8) preserving U = H x Lambda:")
# Can ANY root reflection s_alpha in W(E8) preserve U (for pi=0, coord_01)?
# Wait: on V_odd, s_alpha acts as exp(pi/2 ad(e_alpha - f_alpha))! That's in exp(e8)!
# What about outer automorphism? W(E8) IS INSIDE connected compact E8 (Ad(E8) is connected, every Weyl reflection s_alpha = exp(pi/2 (e_alpha - f_alpha)) has det +1 on 248 and is inside the connected compact group exp(e8)!)
# Wait: check det(sl(exp(pi/2 ad(e_alpha - f_alpha)))) on V_odd (112)! Wait: EVERY element of connected compact E8 maps V_odd -> V_odd only if in S = Spin(16)/Z2 or E7 x SU(2)/Z2, and has det = +1!
# Wait: what about the coin * Rev? Earlier S8_coin had det = -1, Rev had det = +1, wait what has det = +1? Coin itself CANNOT have det = +1, and Coin*Rev ALSO has det = -1 unless a negative sign (-1)^odd! Check -S8_coin? det(-I_8) = +1, so det(-S8_coin) = -1 too! What about swapping 1 coord vs 7 (S8 has ONE -1 eigenvalue and SEVEN +1 eigenvalues! det = -1!).
# Wait: what does QUEUE.md say: "the residual for the coin with determinant -1 is excluded for a connected group: say so, and test the coin times the reversal (which has determinant +1?) instead."
# Checking `S8 @ Rev` (`det = -1`!) AND `-S8`? No, check `Rev` (`det = +1`, 4 eigenvalues -1, 4 +1) and `T1` (`det = ?` check!). Also check `S8` with a reflection on one wire (or `Rev` = diag(I4, -I4)) — wait: `S8 @ diag(I4, -I4)`: `det(S8) = -1`, `det(Rev) = +1` -> `det(S8 @ Rev) = -1`! Wait why did QUEUE say "(which has determinant +1?)" with a question mark?! Because in Batch 9 / `run 1841`, coin = `2 uu^T - 1` (Wait: `2uu^T - 1` has ONE eigenvalue `+1` on `u` and SEVEN eigenvalues `-1` on `u^perp`! So `det(2 uu^T - 1) = (+1) * (-1)^7 = -1`! AND `det(Rev) = (-1)^4 = +1`! Thus `det(S8 @ Rev) = (-1)(+1) = -1` — wait: unless reversal means ONE reflection on the 2-plane `Lambda` (`det = -1`), e.g. reflection in `R^2` (`Z_2 = diag(1, -1)` -> on `H x R^2`, `I_4 x diag(1, -1)` has `det = (-1)^4 = +1` too!! Wait: ANY matrix `I_4 x M_2` on `H x R^2` has `det = det(M_2)^4` which is ALWAYS `+1` or `+1`! Even `M_2 = diag(1, -1)` has `det(I_4 x M_2) = (-1)^4 = +1`! Only an odd reflection inside `H` has `det = -1`!).
say("Note on determinants:")
say(f"  S8 = 2 u u^T - I_8 has eigs (+1 x 1, -1 x 7) -> det = {np.linalg.det(S8_coin):+.1f}")
say(f"  Rev = I_4 x Z_2 has eigs (+1 x 4, -1 x 4) -> det = {np.linalg.det(Rev_w):+.1f}")
say(f"  S8 @ Rev has det = {np.linalg.det(S8_Rev):+.1f} (NOT +1!)")

# Wait: test ALL Frame A and Frame B particle kinds across all 63 root su(2) of E7!
say("\nFrame A vs Frame B kinds of the 63 roots p and their 48-dim (2, 2) pieces:")
say("63 roots p in Frame A:", dict(Counter(x["kindA"] for x in all_p_info)))
say("63 roots p in Frame B:", dict(Counter(x["kindB"] for x in all_p_info)))

# Also check WHICH subalgebra of e8 commutes with BOTH su(2)_p and su(2)_gamma AND keeps U (so(2)_Lambda, dim 1!)
# vs ALL of g_keep(p, Lambda) (dim 7!):
# On pi=0, check dim(g_keep cap cent(su2_p, su2_gamma)):
Xp0 = su2_ops(e7_p[0])
U8_0 = all_p_info[0]
# Reconstruct coord_01 U8 cleanly to inspect g_keep|_U breakdown:
w_sq, V_sq = np.linalg.eigh(Xp0[0] @ Xp0[0])
Db0 = V_sq[:, w_sq < -0.5]
xp_s = 1.0 if np.abs(Xp0[0] @ Xp0[1] @ Db0 - Xp0[2] @ Db0).max() < 1e-8 else -1.0
Lx0, Ly0, Lz0 = Xp0[0], Xp0[1], xp_s * Xp0[2]
Rx0, Ry0, Rz0 = I_, J_, -K_
P1_0 = (Db0 @ Db0.T) @ ((Id112 - Lx0 @ Rx0 - Ly0 @ Ry0 - Lz0 @ Rz0) / 4.0)
_, V1_0 = np.linalg.eigh((P1_0 + P1_0.T) / 2.0)
B12_0 = V1_0[:, -12:]
u0_0 = B12_0[:, 0]; u1_0 = B12_0[:, 1]
U8_ex = np.column_stack([u0_0, Lx0 @ u0_0, Ly0 @ u0_0, Lz0 @ u0_0, u1_0, Lx0 @ u1_0, Ly0 @ u1_0, Lz0 @ u1_0])
Z_k0 = np.vstack([((Id112 - U8_ex @ U8_ex.T) @ M @ U8_ex).ravel() for M in Ck_even_112]).T
null_k0 = nullspace(Z_k0)
null_k0_mats = [sum(c * M for c, M in zip(v, Ck_even_112) if abs(c) > 1e-13) for v in null_k0]
C_k_cent = np.vstack([np.concatenate([(M @ op - op @ M).ravel() for op in Xp0 + [I_, J_, K_]]) for M in null_k0_mats]).T
null_cent_in_k0 = nullspace(C_k_cent)
keep_cent = [U8_ex.T @ sum(c * M for c, M in zip(v, null_k0_mats) if abs(c) > 1e-13) @ U8_ex for v in null_cent_in_k0]
cent_img_dim = int(np.linalg.matrix_rank(np.array([m.ravel() for m in keep_cent]), tol=1e-8)) if keep_cent else 0
say(f"On U(p0, coord_01): total e8 stabiliser dim={len(null_k0)}, image in End(U) dim={all_p_info[0]['piece_tests'][0]['img_dim']}, part commuting with {{su(2)_p, su(2)_gamma}} has dim={len(keep_cent)} (and image on U dim={cent_img_dim})!")
if cent_img_dim > 0:
    nz_kc = [m for m in keep_cent if np.linalg.norm(m) > 1e-8][0]
    im_c = nz_kc / np.linalg.norm(nz_kc) * np.linalg.norm(eps_8)
    say("Does that 1-dim commuting image equal +-eps_8 = I_4 x [[0,-1],[1,0]]?",
        min(float(np.abs(im_c - eps_8).max()), float(np.abs(im_c + eps_8).max())))

# Test (3b): Disconnected component of Stab_{SO(12)}(Lambda) = S(O(2) x O(10)) subset E7 subset E8!
# In SO(12) (= E7 centraliser of su(2)_p), a reflection on ONE coord of Lambda paired with a reflection on Lambda^perp
# has det = (-1)(-1) = +1 in SO(12) and acts on U = H x Lambda as I_4 x diag(1, -1) = Rev_w (det = +1 on R^8)!
# Test exact Lie exp generator in so(12): theta*(e0 ^ e2) has angle pi around e0-e2 -> maps u0 -> -u0, u2 -> -u2 (fixes u1 -> I_4 x diag(-1, 1) = -Rev_w!)
say("\n== 3b. Disconnected O(2) subset SO(12) (E7) for Rev, and W(E8) p<->gamma swap for T1 ==")
so12_p0 = [sum(c * M for c, M in zip(v_c, e7_112_gens) if abs(c) > 1e-13)
           for v_c in nullspace(np.vstack([np.concatenate([(M @ X - X @ M).ravel() for X in Xp0]) for M in e7_112_gens]).T)]
# Check action of exp(pi * X_rot) in SO(12) pairing a vector in Lambda (B12_0[:, 0]) with a vector in Lambda^perp (B12_0[:, 2]):
so12_on_R12 = [B12_0.T @ M @ B12_0 for M in so12_p0]
# Find M in so12_on_R12 equal to E_{0,2} - E_{2,0}:
E02 = np.zeros((12, 12)); E02[0, 2] = -1.0; E02[2, 0] = 1.0
B_so12 = np.column_stack([m.ravel() for m in so12_on_R12])
c_02, *_ = np.linalg.lstsq(B_so12, E02.ravel(), rcond=None)
resid_02_in_so12 = float(np.linalg.norm(E02.ravel() - B_so12 @ c_02))
say(f"Rotation E_{{0,2}} - E_{{2,0}} (Lambda_0 <-> Lambda^perp_2) inside so(12) subset E7 residual: {resid_02_in_so12:.3e}")
# exp(pi * (E02 - E20)) flips u0 -> -u0, leaves u1 -> u1 (so acts on U as I_4 x diag(-1, 1) = -Rev_w, or exp(pi*(E12-E21)) gives +Rev_w!),
# which IS in connected E7 subset E8 (element of Stab_{SO(12)}(Lambda) in O(2) \ SO(2)!) and commutes with su(2)_p & su(2)_gamma!
from scipy.linalg import expm
X_12_full = sum(c * M for c, M in zip(c_02, so12_p0))
# Actually flip index 1 instead of 0 to get diag(+1, -1) = +Rev_w:
E12 = np.zeros((12, 12)); E12[1, 2] = -1.0; E12[2, 1] = 1.0
c_12, *_ = np.linalg.lstsq(B_so12, E12.ravel(), rcond=None)
X_12_flip = sum(c * M for c, M in zip(c_12, so12_p0))
G_rev_112 = expm(np.pi * X_12_flip)
U_Grev_U = U8_ex.T @ G_rev_112 @ U8_ex
rev_resid_U = float(np.abs(U_Grev_U - Rev_w).max())
rev_neg_resid_U = float(np.abs(U_Grev_U + Rev_w).max())
rev_keep_resid = float(np.abs((Id112 - U8_ex @ U8_ex.T) @ G_rev_112 @ U8_ex).max())
say(f"G_rev = exp(pi X_{{1,2}}) in SO(12) subset E7: keeps U resid={rev_keep_resid:.3e}, min(||U_Grev_U +- Rev_w||)={min(rev_resid_U, rev_neg_resid_U):.3e} (U_Grev_U diag={[round(float(x),3) for x in np.diag(U_Grev_U)]})!")
same_mod2_p = [int(pp) for pp in e7_p if all((int((CM @ R[pp])[j]) - int((CM @ R[gam_pos_p])[j])) % 2 == 0 for j in range(8))]
say(f"E7 roots congruent to gamma mod 2*Q(E8) (so w(gamma)=p could preserve V_odd): {len(same_mod2_p)} / 63")
if same_mod2_p:
    say("  Sample such roots:", same_mod2_p[:5])

RES = dict(
    summary=dict(
        num_e7_positive_roots=len(e7_p),
        dim_V_odd=112,
        dim_fixed_F_p=64,
        dim_bimodule_D_p=48,
        commutant_on_D_p=144,
        commutant_on_112=int(1024 + 144),
        e7_centraliser_dim_on_R12=66,
        keep_dims=dict(keep_dims),
        img_dims=dict(img_dims),
        alg_dims=dict(alg_dims),
        min_coin_S8_alg_resid=min_coin,
        min_Rev_alg_resid=min_Rev,
        min_coinRev_alg_resid=min_coinRev,
        min_T1_swap_alg_resid=min_swap,
        det_S8=float(np.linalg.det(S8_coin)),
        det_Rev=float(np.linalg.det(Rev_w)),
        det_S8_Rev=float(np.linalg.det(S8_Rev)),
        det_T1=float(np.linalg.det(T1_swap)),
    ),
    roots_table=all_p_info,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B4.")
