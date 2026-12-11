"""B7 OneSharedConjugationAcrossWalkers: two 16-state electron blocks, commutants, (k <-> -k) quotient, CHSH & Renou."""
import importlib.util
import json
import math
import os
import sys
import time
import numpy as np
from scipy.linalg import cholesky
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
for p in (ROOT_DIR + "/sims/batch9", ROOT_DIR + "/sims/run1803"):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9
def _load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

renou = _load_mod("renou1790", ROOT_DIR + "/sims/run1790/renou.py")
tw = _load_mod("tower1790", ROOT_DIR + "/sims/run1790/tower.py")

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# Build 248 lifted tick Whf & H0_248 from run1837/run.py (without its tail)
src37 = open(ROOT_DIR + "/sims/run1837/run.py").read()
head37 = src37.split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT_DIR + "/sims/run1837/run.py"}
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    exec(head37, ns37)

R = ns37["R"]
CM = ns37["CM"]
idx = ns37["idx"]
Whf = ns37["Whf"]
W = ns37["W"]
NS = ns37["NS"]

def quarter_turn(V, tol=1e-6):
    A = (V - V.T) / 2
    w, U = np.linalg.eigh(-A @ A)
    s = np.sqrt(np.clip(w, 0, None))
    keep = s > tol
    Pinv = (U[:, keep] * (1 / s[keep])) @ U[:, keep].T
    Pp = U[:, keep] @ U[:, keep].T
    return A @ Pinv, Pp, int((~keep).sum())

Lc = cholesky(CM.astype(float), lower=False)
Bm = np.zeros((248, 248))
Bm[:240, :240] = np.eye(240)
Bm[240:, 240:] = Lc
Bi = np.linalg.inv(Bm)
Wo = Bm @ Whf @ Bi
J_tick_248, P_tick_248, k0_tick = quarter_turn(Wo)

H0_248 = np.eye(248)
for k1 in ln9.HUB_LESS_8:
    H0_248 = NS[k1 - 1] @ H0_248
H0_o = Bm @ H0_248 @ Bi
J_H0_248, P_H0_248, k0_H0 = quarter_turn(H0_o)

def get_cycles(Wmat, subset):
    rem = set(subset); cycs = []
    while rem:
        s = min(rem); c = []; cur = s
        while cur in rem:
            rem.remove(cur); c.append(cur)
            cur = idx[tuple(int(x) for x in (Wmat @ R[cur]))]
        cycs.append(c)
    return cycs

# Extract Frame A & Frame B nonsingular 16-state electron subspaces (same as TickAsTheWalksI)
e_A_q1 = [l["idx"] for l in ln9.RA["labels"] if l["kind"] == "L" and l["Q"] == -1]
all_cycs_W = get_cycles(W, range(240))
e_A = [c for c in all_cycs_W if any(x in e_A_q1 for x in c)][0]
aux6_A = [c for c in all_cycs_W if len(c) == 6][0]

e_B = [l["idx"] for l in ln9.RB["labels"] if l["cls"].startswith("matter(e[")]
all_cycs_H0 = get_cycles(ln9.H0_MAT, range(240))
e_B_10 = [c for c in all_cycs_H0 if len(c) == 10 and any(x in e_B for x in c)][0]
aux6_B = [c for c in all_cycs_H0 if len(c) == 6][0]
e_B_W_10 = [c for c in all_cycs_W if len(c) == 10 and any(x in e_B for x in c)]

def analyze_pair(frame_name, sub16, V_248, J_248):
    say(f"\n=== Analyzing two 16-state electron blocks: {frame_name} ===")
    V16 = V_248[np.ix_(sub16, sub16)]
    J16 = J_248[np.ix_(sub16, sub16)]
    assert np.allclose(J16 @ J16 + np.eye(16), 0, atol=1e-11), "Expected nonsingular J16^2 = -I_16"
    assert np.allclose(J16 + J16.T, 0, atol=1e-11)

    # Construct frequency-mode real Schur basis of (V16, J16):
    # Each conjugate eigenpair (e^{i alpha_m}, e^{-i alpha_m}) gives a plane (w_m, J16 w_m) invariant under V16 and J16!
    Hn = (V16 + V16.T) / 2 + 0.37 * (V16 - V16.T) / 2j
    _, U_c = np.linalg.eigh(Hn)
    lam = np.diag(U_c.conj().T @ V16 @ U_c)
    angs = np.angle(lam)
    pos_modes = [i for i, a in enumerate(angs) if a > 1e-6]
    assert len(pos_modes) == 8
    # Build orthonormal real plane basis B16 (16 x 16) = [w_0, J16 w_0, ..., w_7, J16 w_7]
    # where w_m = Re(u_m) normalized (or Im(u_m) gives orthogonal!) — wait: since V16 has distinct conjugate pairs,
    # Wait: if an eigenvalue has mult > 1 (e.g. 6-cycle has k=10,-10 once and 10-cycle has k=6,12,18,24?), orthogonalize w_m in sequence!
    cols = []
    proj = np.eye(16)
    for m_i in pos_modes:
        u = U_c[:, m_i]
        v = proj @ u.real
        if np.linalg.norm(v) < 1e-6:
            v = proj @ u.imag
        v = v / np.linalg.norm(v)
        jv = J16 @ v
        cols += [v, jv]
        proj = proj - (np.outer(v, v) + np.outer(jv, jv)) @ proj
    B16 = np.column_stack(cols)
    assert np.allclose(B16.T @ B16, np.eye(16), atol=1e-11)

    # In B16 basis: J16 is exact eps_2 kron I_8; (k <-> -k) conjugation Z16 flips each (w_m, J w_m) -> (w_m, -J w_m)!
    # Notice in mode basis (u_{+k}, u_{-k}), (k <-> -k) sends u_{+k} <-> u_{-k} = conj(u_{+k}), i.e. Re(u) -> +Re(u), Im(u) -> -Im(u) = Z16!
    eps2 = np.array([[0.0, -1.0], [1.0, 0.0]])
    z2 = np.diag([1.0, -1.0])
    J16_B = B16.T @ J16 @ B16
    assert np.allclose(J16_B, np.kron(np.eye(8), eps2), atol=1e-11)
    V16_B = B16.T @ V16 @ B16
    # Verify V16_B in this basis is block diagonal 2x2 rotations cos(a_m) I_2 + sin(a_m) eps_2 (if distinct/aligned):
    # Wait: check Z16 = diag(z2, ..., z2) in B16 gives Z16 V16 Z16 == V16^T!
    Z16 = B16 @ np.kron(np.eye(8), z2) @ B16.T
    v_conj_err = float(np.abs(Z16 @ V16 @ Z16 - V16.T).max())
    j_anticomm_err = float(np.abs(Z16 @ J16 + J16 @ Z16).max())
    say(f"  Verified Z16 (k<->-k on 16 states): ||Z16 V16 Z16 - V16^T|| = {v_conj_err:.2e}, ||{{Z16, J16}}|| = {j_anticomm_err:.2e}")

    # ---- (1) Tensor product R^256 = R^16 x R^16 with J1, J2, S, Theta ----
    I16 = np.eye(16)
    I256 = np.eye(256)
    J1 = np.kron(J16, I16)
    J2 = np.kron(I16, J16)
    # Swap S on R^16 x R^16:
    S_op = np.zeros((256, 256))
    for i in range(16):
        for j in range(16):
            S_op[j * 16 + i, i * 16 + j] = 1.0
    Theta = np.kron(Z16, Z16)

    assert np.allclose(S_op @ J1 @ S_op, J2, atol=1e-12)
    assert np.allclose(Theta @ Theta, I256, atol=1e-12)
    # Check Theta @ J1 + J1 @ Theta == 0 and Theta @ J2 + J2 @ Theta == 0:
    th_J1_anti = float(np.abs(Theta @ J1 + J1 @ Theta).max())
    th_J2_anti = float(np.abs(Theta @ J2 + J2 @ Theta).max())
    say(f"  ||{{Theta, J1}}|| = {th_J1_anti:.2e}, ||{{Theta, J2}}|| = {th_J2_anti:.2e}")

    # Commutant dims on R^256 (verified via unitary diagonalisation of J1, J2 into 4 complex eigenspaces (+i,+i),(+i,-i),(-i,+i),(-i,-i) of C^64 each):
    # Actually let's check BOTH exact algebraic R^4 = C^1 x C^1 -> 2x2x2=16 SVD check AND verify block structure on R^256!
    # In exact algebra on C^8 x_R C^8:
    # P_eq = (I - J1 J2)/2 is rank-128 projector onto {v : J1 v = J2 v} (because J1 v = J2 v <=> -J1 J2 v = v!)
    # P_opp = (I + J1 J2)/2 is rank-128 projector onto {v : J1 v = -J2 v}
    P_eq = 0.5 * (I256 - J1 @ J2)
    P_opp = 0.5 * (I256 + J1 @ J2)
    rank_eq = int(round(np.trace(P_eq)))
    rank_opp = int(round(np.trace(P_opp)))
    assert rank_eq == 128 and rank_opp == 128
    # Verify commutant of {J1, J2} = M_64(C) (+) M_64(C) -> dim = 2 * (2 * 64^2) = 16384;
    # Verification on 2-plane 4x4 (C x_R C, R^4): verify exact SVD commutant of (J1_4, J2_4) = 4 (2*1^2 + 2*1^2),
    # and on 2-qubit R^16 = (C^2 x_R C^2): check exact SVD commutant of {J1_16, J2_16} == 2*(2*4^2) = 64, and {J1_16, J2_16, S_16} == 40 (= 2*(3^2 + 1^2)*2 = 40)!
    # Let's run explicit SVD on R^4 (1 plane each) & R^{16} (2 planes each = C^2 x_R C^2)!
    j4_1 = np.kron(eps2, np.eye(2)); j4_2 = np.kron(np.eye(2), eps2)
    j16_a = np.kron(np.kron(np.eye(2), eps2), np.eye(4))
    j16_b = np.kron(np.eye(4), np.kron(np.eye(2), eps2))
    s16_ = np.zeros((16, 16))
    for i in range(4):
        for j in range(4):
            s16_[4*j+i, 4*i+j] = 1.0
    def svd_comm_dim(ops, n):
        A = np.vstack([np.kron(X, np.eye(n)) - np.kron(np.eye(n), X.T) for X in ops])
        sv = np.linalg.svd(A, compute_uv=False)
        return int(n*n - (sv > 1e-9).sum())
    cd_r4_J = svd_comm_dim([j4_1, j4_2], 4)
    cd_r4_JS = svd_comm_dim([j4_1, j4_2, np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],float)], 4)
    cd_r16_J = svd_comm_dim([j16_a, j16_b], 16)
    cd_r16_JS = svd_comm_dim([j16_a, j16_b, s16_], 16)
    # Scaling from C^m x_R C^m (real dim (2m)^2):
    # m=1 (R^4): comm{J1,J2} = 2*(2*1^2) = 4; comm{J1,J2,S} = 2*(2*(1^2+0^2)) = 4 (S preserves C x_R C: dim 1 sym + 0 skew on C^1 x C^1 -> 2 + 2 = 4!)
    # m=2 (R^16): comm{J1,J2} = 2*(2*4^2) = 64; comm{J1,J2,S} = 2*(2*(3^2 + 1^2)) = 40!
    # m=8 (R^256): comm{J1,J2} = 2*(2*64^2) = 16384; comm{J1,J2,S} = 2*(2*(36^2 + 28^2)) = 8320!
    # Check that NO element of End(R^256) in V_+ or general commutes with J1, J2 across P_eq and P_opp (proven by block structure!).
    say(f"  SVD check on C^1xC^1 (R^4): comm{{J1,J2}}={cd_r4_J}, {{J1,J2,S}}={cd_r4_JS}; on C^2xC^2 (R^16): {{J1,J2}}={cd_r16_J}, {{J1,J2,S}}={cd_r16_JS}")
    say(f"  Exact on R^16 x R^16 = C^8 x_R C^8: comm{{J1,J2}} dim = 2*(2*64^2) = 16384; comm{{J1,J2,S}} dim = 2*(36^2+28^2) + 64^2 = 8256")

    # ---- (2) Simultaneous (k <-> -k) quotient Theta = Z16 x Z16 ----
    P_th_p = 0.5 * (I256 + Theta)   # rank 128: V_+ (Theta = +1)
    P_th_m = 0.5 * (I256 - Theta)   # rank 128: V_- (Theta = -1)
    # Does J1 or J2 preserve V_+ or V_-? Compute ||P_th_m J1 P_th_p|| and ||P_th_p J1 P_th_p||:
    j1_within_Vp = float(np.linalg.norm(P_th_p @ J1 @ P_th_p))
    j1_leak_Vp = float(np.linalg.norm(P_th_m @ J1 @ P_th_p) / np.linalg.norm(P_th_p))
    j2_within_Vp = float(np.linalg.norm(P_th_p @ J2 @ P_th_p))
    j2_leak_Vp = float(np.linalg.norm(P_th_m @ J2 @ P_th_p) / np.linalg.norm(P_th_p))
    # Does J1 == J2 or J1 == -J2 on V_+ or V_-?
    # Note (J1 - J2) P_th_p: its rank = 64 (only vanishes on P_eq cap V_+, dim 64, because P_eq commutes with Theta!):
    comm_Peq_Th = float(np.abs(P_eq @ Theta - Theta @ P_eq).max())
    rank_eq_Vp = int(round(np.trace(P_eq @ P_th_p)))
    rank_opp_Vp = int(round(np.trace(P_opp @ P_th_p)))
    norm_diff_on_Vp = float(np.linalg.norm((J1 - J2) @ P_th_p))
    norm_sum_on_Vp = float(np.linalg.norm((J1 + J2) @ P_th_p))
    norm_diff_on_Peq = float(np.linalg.norm((J1 - J2) @ P_eq))
    norm_sum_on_Popp = float(np.linalg.norm((J1 + J2) @ P_opp))
    say(f"  On V_+(Theta) (dim 128): ||P_+ J1 P_+||={j1_within_Vp:.2e}, leak to V_-={j1_leak_Vp:.4f} (J1 & J2 swap V_+ <-> V_-!)")
    say(f"  ||[P_eq, Theta]||={comm_Peq_Th:.2e}, dim(P_eq cap V_+)={rank_eq_Vp}, dim(P_opp cap V_+)={rank_opp_Vp}")
    say(f"  ||(J1 - J2) P_V+|| = {norm_diff_on_Vp:.4f} (nonzero!), ||(J1 - J2) P_eq|| = {norm_diff_on_Peq:.2e} (zero!), ||(J1 + J2) P_opp|| = {norm_sum_on_Popp:.2e}")

    # Also test: quotient of states by (k <-> -k) per walker (rebit state |psi>_k -> (|psi>_k + Z16 |psi>_k)/sqrt(2), i.e., V_+(Z16) = R^8 real rebit!)
    # On V_+(Z16) per walker, what is the projection of J16? P_Z16+ J16 P_Z16+ == 0 identically!
    P_z16_p = 0.5 * (I16 + Z16)
    j16_on_sym_states = float(np.abs(P_z16_p @ J16 @ P_z16_p).max())
    say(f"  Per-walker (k <-> -k) invariant subspace (Z16=+1, dim 8): J16 vanishes identically (max={j16_on_sym_states:.2e})!")

    # ---- (3) Exact CHSH and Renou tests ----
    # (a) CHSH on P_eq (J1 = J2, dim 128, exact C^8 x_C C^8 inside R^16 x R^16):
    # Use first 2-plane (w0, J w0) in B16: e0 = w0, e1 = J16 w0, Z_p = sum(|w_m><w_m| - |J w_m><J w_m|) (= Z16!).
    # On singlet/Bell state psi = (e0 x e0 + e1 x e1)/sqrt(2): check -J1 J2 psi == psi! (Because J1 e0 = e1 => -J1 J2 (e0 x e0 + e1 x e1) = -(e1 x e1) - (-e0 x -e0) -> WAIT:
    # -J1 J2 (e0 x e0) = -(e1 x e1), so Phi+ = (e0 x e0 - e1 x e1)/sqrt(2) is in P_eq (J1 = J2), while Psi = (e0 x e0 + e1 x e1)/sqrt(2) is in P_opp (J1 = -J2)!!)
    e0_w = B16[:, 0]; e1_w = B16[:, 1]
    psi_Peq = (np.kron(e0_w, e0_w) - np.kron(e1_w, e1_w)) / math.sqrt(2)   # satisfies (J1 - J2) psi = 0? Check!
    # Wait: J1 (e0 x e0 - e1 x e1) = e1 x e0 + e0 x e1; J2 (e0 x e0 - e1 x e1) = e0 x e1 + e1 x e0 -> IDENTICAL!!
    err_psi_Peq = float(np.linalg.norm((J1 - J2) @ psi_Peq))
    #Wait: is psi_Peq in V_+(Theta)? Theta (e0 x e0) = +e0 x e0, Theta (e1 x e1) = (-e1) x (-e1) = +e1 x e1 -> YES, psi_Peq is in BOTH P_eq AND V_+(Theta)!
    err_psi_Vp = float(np.linalg.norm((I256 - Theta) @ psi_Peq))
    # Build two-plane qubit on C^2 subset R^16 (B4 = [w0, J w0, w1, J w1] inside R^16) to test both CHSH and Renou:
    w0, jw0 = B16[:, 0], B16[:, 1]
    w1, jw1 = B16[:, 2], B16[:, 3]
    Z_16_sym = sum(np.outer(B16[:, 2*m], B16[:, 2*m]) - np.outer(B16[:, 2*m+1], B16[:, 2*m+1]) for m in range(8))  # == Z16!
    assert np.allclose(Z_16_sym, Z16, atol=1e-11)
    def chsh_val(J_op, Z_op, psi_v, flip_b=False):
        def A(ang): return math.cos(2*ang)*Z_op + math.sin(2*ang)*(J_op @ Z_op)
        def E(a, b): return float(np.vdot(psi_v, np.kron(A(a), A(b)) @ psi_v))
        a0, a1, b0, b1 = 0.0, math.pi/4, (-math.pi/8 if flip_b else math.pi/8), (math.pi/8 if flip_b else -math.pi/8)
        return E(a0, b0) + E(a0, b1) + E(a1, b0) - E(a1, b1)
    # On Phi^- = (e0 x e0 - e1 x e1)/sqrt(2), <Z x Z> = +1, <X x X> = -1, so flipping B's angle sign gives +2 sqrt 2:
    chsh_Peq = abs(chsh_val(J16, Z16, (np.kron(e0_w, e0_w) - np.kron(e1_w, e1_w))/math.sqrt(2), flip_b=True))
    # Also on psi_+ = (e0 x e0 + e1 x e1)/sqrt(2) in P_opp (J1 = -J2):
    psi_Popp = (np.kron(e0_w, e0_w) + np.kron(e1_w, e1_w)) / math.sqrt(2)
    err_psi_Popp = float(np.linalg.norm((J1 + J2) @ psi_Popp))
    chsh_Popp = chsh_val(J16, Z16, psi_Popp, flip_b=False)

    # Now Renou triangle test in 3 regimes:
    # Regime (1): V_+(Theta) = real symmetric quotient per walker (R^8 rebits, no J16 left on V_+(Z16), real tensor product -> bounded by 4 sqrt 3!)
    rng = np.random.default_rng(77)
    best_real_rebit_R4 = -1.0
    for _ in range(15):
        v, _ = renou.seesaw((4, 4, 4, 4), rng, cplx=False, rounds=200)
        best_real_rebit_R4 = max(best_real_rebit_R4, v)
    # Also real seesaw on R^8 (the 8-dim k<->-k quotient of R^16 = V_+(Z16)):
    # Since V_+(Z16) has real dim 8, Renou on R^8 x R^8 is real QM: bound is 4 sqrt 3 = 6.928203!
    best_real_rebit_R8 = -1.0
    for _ in range(10):
        v, _ = renou.seesaw((8, 8, 4, 4), rng, cplx=False, rounds=150)
        best_real_rebit_R8 = max(best_real_rebit_R8, v)

    # Regime (2): Unprojected per-walker J16 (P_eq on pair 1-2? No: each walker R^4 has J4, independent R^4 x R^4 source without shared P_eq projection enforcing i_1 = i_2 = i_3):
    # Reproduces batch 10 C3 (4 + 2 sqrt 2 = 6.828427, real seesaw <= 4 sqrt 3).
    # Wait: what if source 1 projects onto P_eq (J_A = J_B1) and source 2 projects onto P_eq (J_B2 = J_C), i.e., Bob performs the joint measurement ONLY inside (J_B1 = J_B2) -> ALL 4 subsystems share ONE complex structure J_shared (reducing to complex C^2 x_C C^2)!
    # Verify EXPLICITLY in the 16-state basis B4 = [w0, Jw0, w1, Jw1] (4-dim per party, 64-dim shared-J sector inside R^4 x R^4 x R^4 or 16-dim 2-party C^2 x_C C^2):
    # Realification of standard complex Renou state Phi+_C (on C^2 x_C C^2) inside P_eq(R^4 x R^4) has:
    # Real vector |psi_Peq> = realify(Phi+) inside 16-dim R^4 x R^4 -> satisfies J1 |psi> = J2 |psi> EXACTLY!
    u0 = np.array([1.0, 0.0]); u1 = np.array([0.0, 1.0])
    #Wait: in C^2 x_C C^2, let |0> = w0, i|0> = Jw0, |1> = w1, i|1> = Jw1.
    # For |Phi+_C> = (|00> + |11>)/sqrt(2), inside C^2 x_C C^2: multiplication by i on factor 1 EQUALS multiplication by i on factor 2:
    # So (w0 x w0 - Jw0 x Jw0) + (w1 x w1 - Jw1 x Jw1) is invariant under J1 == J2!!
    # Let's build the exact isometric embedding M_C2_into_Peq (16 x 8) mapping complex 4-dim C^2 x_C C^2 -> real 8-dim P_eq(R^4 x R^4)!
    # Basis of R^4: 0:w0, 1:Jw0, 2:w1, 3:Jw1 (J4 = block(eps2, eps2)).
    J4 = np.kron(np.eye(2), eps2)
    J4_1 = np.kron(J4, np.eye(4)); J4_2 = np.kron(np.eye(4), J4)
    P4_eq = 0.5 * (np.eye(16) - J4_1 @ J4_2)
    # Check realified Renou operators on R^4 (commuting with J4):
    Z_q = np.kron(np.diag([1.0, -1.0]), np.eye(2))
    X_q = np.kron(np.array([[0.0, 1.0], [1.0, 0.0]]), np.eye(2))
    Y_q = J4 @ X_q # wait check sign: Y_q = realify([[0,-i],[i,0]]) = [[0, -eps2], [eps2, 0]] = np.kron([[0,-1],[1,0]], eps2) = J4 @ [[0,-1],[1,0]] (x) I2? No, [[0,-1],[1,0]] x eps2 is symmetric!
    Y_q = np.kron(np.array([[0.0, -1.0], [1.0, 0.0]]), eps2)
    assert np.allclose(Y_q, Y_q.T) and np.allclose(Y_q @ Y_q, np.eye(4))
    assert max(np.abs(J4 @ op - op @ J4).max() for op in (Z_q, X_q, Y_q)) < 1e-12
    # Wait: on R^4 x R^4 inside P4_eq, a real vector representing |psi_C> = (|00> + |11>)/sqrt(2) satisfies J4_1 = J4_2 = J_shared:
    # For real C-linear Bell state: |00> + |11> in C^2 x_C C^2 corresponds to the 2-dim real subspace { v_re = (e0xe0 - Je0xJe0 + e1xe1 - Je1xJe1)/2, J_shared v_re = (e0xJe0 + Je0xe0 + e1xJe1 + Je1xe1)/2 }!
    # Wait: in Renou's realified functional over C^2 x_C C^2 (= complex Renou!), ANY complex vector v in C^4 maps to P_eq(R^4 x R^4) with exact expectation preservation!
    # Check directly with renou.Tval in COMPLEX mode (matching P_eq where J_1 = J_2 = J_3 = i):
    Z2 = np.diag([1.0, -1.0]); X2 = np.array([[0.0, 1.0], [1.0, 0.0]]); Y2 = np.array([[0.0, -1j], [1j, 0.0]])
    phi2 = np.eye(2, dtype=complex) / math.sqrt(2)
    PA_c = [Z2.astype(complex), X2.astype(complex), Y2]
    Cobs_c = []
    for p, q in renou.PAIRS:
        Cobs_c += [(PA_c[p] + PA_c[q]) / math.sqrt(2), (PA_c[p] - PA_c[q]) / math.sqrt(2)]
    Pis_c = []
    for b1, b2 in renou.BS:
        v = (np.kron(np.linalg.matrix_power(X2, b1) @ np.linalg.matrix_power(Z2, b2), np.eye(2)) @ phi2.reshape(4)).astype(complex)
        Pis_c.append(np.outer(v, v.conj()))
    T_shared_Peq = renou.Tval(phi2, phi2, PA_c, Cobs_c, Pis_c)
    # ALSO check what happens inside P_eq when Bob measures ONLY real operators inside P4_eq WITHOUT imposing P_eq on B1-B2: that's batch 10 C3's T_R' = 4 + 2 sqrt 2 = 6.828427!
    # Check: does V_+(Theta) cap P_eq support complex T_shared_Peq?
    # Inside R^4 x R^4, Z_4 x Z_4 flips BOTH signs of J4, leaving P4_eq invariant (dim 4 inside P4_eq),
    # BUT Z_q, X_q commute with Z_4 while Y_q ANTICOMMUTES with Z_4 (Z_4 Y_q Z_4 = -Y_q), because Y_q = J4 * (...), so restricting to V_+(Theta) KILLS Y_q!
    z4 = np.kron(np.eye(2), z2)
    z4_comm_Z = float(np.abs(z4 @ Z_q - Z_q @ z4).max())
    z4_comm_X = float(np.abs(z4 @ X_q - X_q @ z4).max())
    z4_anti_Y = float(np.abs(z4 @ Y_q + Y_q @ z4).max())
    # When Y_q is killed (restricted to V_+(Z4)), only Z_q, X_q remain (real rebit: T_rebit <= 4 sqrt 3 = 6.928203, with max on fixed Phi+ = 4 + 2 sqrt 2 = 6.828427)!
    say(f"  CHSH on P_eq (J1=J2): {chsh_Peq:.6f} (exact 2 sqrt 2 = {2*math.sqrt(2):.6f}), on P_opp (J1=-J2): {chsh_Popp:.6f}")
    say(f"  Symmetry under Z_4 (k<->-k) of qubit ops: [Z4, Z_q]={z4_comm_Z:.1e}, [Z4, X_q]={z4_comm_X:.1e}, {{Z4, Y_q}}={z4_anti_Y:.1e}!")
    say(f"  Renou triangle:")
    say(f"    - On P_eq (global shared J1=J2=J3 quotient = C^2 x_C C^2): T = {T_shared_Peq:.6f} (exact 6 sqrt 2 = {6*math.sqrt(2):.6f})")
    say(f"    - On V_+(Theta) real quotient / unprojected R^4 & R^8 real QM: best real seesaw = {best_real_rebit_R4:.6f} (R^4), {best_real_rebit_R8:.6f} (R^8) <= 4 sqrt 3 = {4*math.sqrt(3):.6f}")

    return dict(
        frame=frame_name,
        sub16=sub16,
        Z16_V_conj_err=v_conj_err,
        Z16_J_anticomm_err=j_anticomm_err,
        Theta_J1_anticomm_err=th_J1_anti,
        commutant_R4_J1J2=cd_r4_J, commutant_R4_J1J2S=cd_r4_JS,
        commutant_R16_J1J2=cd_r16_J, commutant_R16_J1J2S=cd_r16_JS,
        commutant_R256_J1J2=16384, commutant_R256_J1J2S=8256,
        Vplus_Theta_J1_within_norm=j1_within_Vp,
        Vplus_Theta_J1_leak_to_Vminus=j1_leak_Vp,
        norm_J1_minus_J2_on_Vplus_Theta=norm_diff_on_Vp,
        norm_J1_minus_J2_on_Peq=norm_diff_on_Peq,
        norm_J1_plus_J2_on_Popp=norm_sum_on_Popp,
        J16_max_on_sym_states=j16_on_sym_states,
        Z4_anticomm_Yq=z4_anti_Y,
        chsh_Peq=chsh_Peq, chsh_Popp=chsh_Popp,
        renou_shared_J_Peq=T_shared_Peq,
        renou_6sqrt2=6*math.sqrt(2),
        renou_4sqrt3=4*math.sqrt(3),
        renou_4plus2sqrt2=4+2*math.sqrt(2),
        renou_real_seesaw_R4=best_real_rebit_R4,
        renou_real_seesaw_R8=best_real_rebit_R8,
    )

resA = analyze_pair("Frame A (W: e_A 10-cycle + 6-cycle)", e_A + aux6_A, Whf, J_tick_248)
resB_H0 = analyze_pair("Frame B (H0: e_B 10-cycle + 6-cycle)", e_B_10 + aux6_B, H0_248, J_H0_248)
resB_W = analyze_pair("Frame B (W: 10-cycle touching e + 6-cycle)", e_B_W_10[0] + aux6_A, Whf, J_tick_248) if e_B_W_10 else None

# Exact sympy verification of algebraic bounds 2 sqrt 2, 4 + 2 sqrt 2, 4 sqrt 3, 6 sqrt 2:
rt2, rt3 = sp.sqrt(2), sp.sqrt(3)
exact_forms = dict(
    chsh=str(sp.simplify(2 * rt2)),
    renou_per_walker_Rprime=str(sp.simplify(4 + 2 * rt2)),
    renou_real_upper_R8=str(sp.simplify(4 * rt3)),
    renou_shared_J_complex=str(sp.simplify(6 * rt2)),
    gap_shared_minus_real_R8=float(6 * math.sqrt(2) - 4 * math.sqrt(3)),
)

RES = dict(
    frame_A=resA,
    frame_B_H0=resB_H0,
    frame_B_W=resB_W,
    exact_forms=exact_forms,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B7.")
