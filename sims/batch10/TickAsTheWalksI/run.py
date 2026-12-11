"""C3 TickAsTheWalksI: J_tick = A(-A^2)^(-1/2) in the walk's CHSH and Renou tests (Readings A and B)."""
import json
import math
import os
import sys
import time
import numpy as np
from scipy.linalg import cholesky

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
import importlib.util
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
def log(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Build 248x248 lifted tick Wh and its orthonormal-frame J_can (from run1837/run1839)
src37 = open(ROOT_DIR + "/sims/run1837/run.py").read()
head37 = src37.split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT_DIR + "/sims/run1837/run.py"}
exec(head37, ns37)

CM = ns37["CM"]
R = ns37["R"]
roots = ns37["roots"]
idx = ns37["idx"]
Wh = ns37["Wh"]
Whf = ns37["Whf"]
W = ns37["W"]
Sm = ns37["Sm"]
NS = ns37["NS"]

def quarter_turn(V, tol=1e-6):
    """Exact CRY-860 / run1793 / run1839 recipe: J = A (-A^2)^(-1/2)."""
    A = (V - V.T) / 2
    w, U = np.linalg.eigh(-A @ A)
    s = np.sqrt(np.clip(w, 0, None))
    keep = s > tol
    Pinv = (U[:, keep] * (1 / s[keep])) @ U[:, keep].T
    Pp = U[:, keep] @ U[:, keep].T
    return A @ Pinv, Pp, int((~keep).sum())

# Orthonormal basis for E8 Cartan + roots (same as run1839)
Lc = cholesky(CM.astype(float), lower=False)
Bm = np.zeros((248, 248))
Bm[:240, :240] = np.eye(240)
Bm[240:, 240:] = Lc
Bi = np.linalg.inv(Bm)
Wo = Bm @ Whf @ Bi
assert np.allclose(Wo @ Wo.T, np.eye(248), atol=1e-12)

J_tick_248, P_tick_248, k0_tick = quarter_turn(Wo)
J_tick_std = Bi @ J_tick_248 @ Bm
log(f"Built J_tick on 248 states: singular dims (k=0,30) = {k0_tick}, |J^2+P| = {np.abs(J_tick_248 @ J_tick_248 + P_tick_248).max():.2e}")

# Also build H_0 lifted to 248 states for Reading B
H0_248 = np.eye(248)
for k1 in ln9.HUB_LESS_8:
    H0_248 = NS[k1 - 1] @ H0_248
H0_o = Bm @ H0_248 @ Bi
J_H0_248, P_H0_248, k0_H0 = quarter_turn(H0_o)
log(f"Built J_H0 on 248 states: singular dims = {k0_H0}")

def get_cycles(Wmat, subset):
    rem = set(subset)
    cycs = []
    while rem:
        s = min(rem)
        c = []
        cur = s
        while cur in rem:
            rem.remove(cur)
            c.append(cur)
            nxt_v = tuple(int(x) for x in (Wmat @ R[cur]))
            cur = idx[nxt_v]
        cycs.append(c)
    return cycs

def eig_k_spectrum(V_sub):
    evs = np.linalg.eigvals(V_sub)
    ks = sorted((int(round(math.atan2(z.imag, z.real) / (2 * math.pi) * 60)) % 60) for z in evs)
    return ks

def analyze_electron_subspace(frame_name, e_indices, aux6_indices, V_248, J_248, P_248):
    sub16 = list(e_indices) + list(aux6_indices)
    assert len(sub16) == 16 and len(set(sub16)) == 16
    V_16 = V_248[np.ix_(sub16, sub16)]
    J_16 = J_248[np.ix_(sub16, sub16)]
    P_16 = P_248[np.ix_(sub16, sub16)]
    # Check invariance
    off_V = float(np.abs(V_248[:, sub16] - np.eye(248)[:, sub16] @ V_16).max())
    ks_e = eig_k_spectrum(V_248[np.ix_(e_indices, e_indices)])
    ks_16 = eig_k_spectrum(V_16)
    n_sing_e = sum(1 for k in ks_e if k in (0, 30))
    n_sing_16 = sum(1 for k in ks_16 if k in (0, 30))

    # Diagonalise V_16 in complex unitary eigenbasis to verify J_16 = i sign(sin 2pi k/60)
    # Normal matrix V_16 -> eig via Hermitian combo
    H_norm = (V_16 - V_16.T) / 2j
    # Wait: use Schur or unitary eig of normal V_16: H = (V+V^T)/2 + 0.37*(V-V^T)/(2j)
    Hn = (V_16 + V_16.T) / 2 + 0.37 * (V_16 - V_16.T) / 2j
    _, U16 = np.linalg.eigh(Hn)
    lam16 = np.diag(U16.conj().T @ V_16 @ U16)
    j_eig = np.diag(U16.conj().T @ J_16 @ U16)
    expected_j = np.array([1j * np.sign(z.imag) if abs(z.imag) > 1e-6 else 0.0 for z in lam16])
    j_eig_resid = float(np.abs(U16.conj().T @ J_16 @ U16 - np.diag(expected_j)).max())

    # ---- CHSH test on a 2-state pair inside the 16-state subspace (and on the 8-dim link space)
    # Walk baseline: J_walk = tw.JL, Z = tw.Zfb, e0 = tw.e0 -> CHSH = 2 sqrt 2
    def chsh_with(J_op, Z_op, e0_vec):
        e1_vec = J_op @ e0_vec
        psi = (np.kron(e0_vec, e0_vec) + np.kron(e1_vec, e1_vec)) / np.sqrt(2)
        def A(a):
            return math.cos(2 * a) * Z_op + math.sin(2 * a) * (J_op @ Z_op)
        def E(a, b):
            return float(np.real(np.vdot(psi, np.kron(A(a), A(b)) @ psi)))
        a0, a1, b0, b1 = 0.0, math.pi / 4, math.pi / 8, -math.pi / 8
        return E(a0, b0) + E(a0, b1) + E(a1, b0) - E(a1, b1)

    chsh_walk = chsh_with(tw.JL, tw.Zfb, tw.e0)

    # Inside the 16-state subspace:
    # Check (A) if we pick Z_16 anticommuting with J_16 on a nonsingular 2-plane (k, 60-k) of the electron 10-cycle:
    # A real 2-plane spanned by real/imag parts of an eigenvector at k != 0, 30 has J_2 = [[0, -1], [1, 0]] (or -[[0,-1],[1,0]]).
    # Choose real vector e0_16 in the first frequency-3 plane of the electron cycle, normalized:
    k_vals = np.angle(lam16)
    pos_idx = [i for i, ang in enumerate(k_vals) if 1e-6 < ang < math.pi - 1e-6]
    # Construct real 2-plane basis for the first positive-frequency mode of the electron:
    u_c = U16[:, pos_idx[0]]
    # Ensure e0_16 is real unit vector in the 16-dim space:
    v_re = u_c.real
    v_re = v_re / np.linalg.norm(v_re)
    v_im = J_16 @ v_re
    # Note v_re and v_im span a J_16-invariant real 2-plane if n_sing_16 == 0 (or J_16^2 v_re = -v_re)
    plane_ok = float(np.linalg.norm(J_16 @ v_im + v_re))
    # Build Z_16 that flips J_16 on the 16-dim space (or on each (k,60-k) plane: Z(u_k) = u_{60-k}, i.e. complex conjugation in mode basis!)
    # Specifically, if J_16^2 = -I_16 (nonsingular), pick an orthonormal basis of 8 planes (e_m, J e_m) and define Z_16(e_m)=e_m, Z_16(J e_m)=-J e_m!
    if n_sing_16 == 0:
        # Build real symplectic basis of 8 planes from J_16:
        # Take eigenspaces of Hn paired by complex conjugation:
        # Actually, real orthogonal Schur / eig of (J_16): J_16 is skew-symmetric with J_16^2 = -I_16!
        # Any vector x -> plane (x, J_16 x); Gram-Schmidt 8 planes!
        basis_e = []
        proj = np.eye(16)
        for col in range(16):
            w = proj[:, col]
            nrm = np.linalg.norm(w)
            if nrm > 1e-6:
                w = w / nrm
                jw = J_16 @ w
                basis_e.append((w, jw))
                P_plane = np.outer(w, w) + np.outer(jw, jw)
                proj = proj - P_plane @ proj
        assert len(basis_e) == 8
        Z_16 = sum(np.outer(w, w) - np.outer(jw, jw) for w, jw in basis_e)
        e0_16 = basis_e[0][0]
        assert np.allclose(Z_16 @ J_16 + J_16 @ Z_16, 0, atol=1e-10)
        chsh_tick = chsh_with(J_16, Z_16, e0_16)
    else:
        Z_16 = None
        chsh_tick = None

    # ---- Renou et al. test (CRY-854, run1790/renou.py verbatim) ----
    # 1. Walk baseline with ONE shared scalar i (CRY-857, run1790 Option C)
    psi_w = (np.outer(tw.e0, tw.e0) + np.outer(tw.JL @ tw.e0, tw.JR @ tw.e0)) / np.sqrt(2)
    PA_w = [tw.Zfb.astype(complex), (tw.JL @ tw.Zfb).astype(complex), 1j * tw.JL]
    PC_w = [tw.Zfb.astype(complex), (tw.JR @ tw.Zfb).astype(complex), 1j * tw.JR]
    PB1_w = [tw.Zfb, tw.JR @ tw.Zfb, 1j * tw.JR]
    Cobs_w = []
    for (p, q) in renou.PAIRS:
        Cobs_w += [(PC_w[p] + PC_w[q]) / np.sqrt(2), (PC_w[p] - PC_w[q]) / np.sqrt(2)]
    psiB_w = (np.outer(tw.e0, tw.e0) + np.outer(tw.JR @ tw.e0, tw.JL @ tw.e0)) / np.sqrt(2)
    Pis_w = []
    for (b1, b2) in renou.BS:
        Op = np.linalg.matrix_power(PB1_w[1], b1) @ np.linalg.matrix_power(PB1_w[0], b2)
        v = (Op @ psiB_w).reshape(-1).astype(complex)
        Pis_w.append(np.outer(v, v.conj()))
    Pis_w[0] = Pis_w[0] + (np.eye(64) - sum(Pis_w))
    T_walk_shared_i = renou.Tval(psi_w.astype(complex), psi_w.astype(complex), PA_w, Cobs_w, Pis_w)

    # 2. Replacing the shared scalar i with J_tick:
    # Case 2a (direct substitution on a 16-state walker with a single plane pair, real tensor product, no central i):
    # Note: J_16 is a REAL operator on R^16 (J_16^T = -J_16). On the rebit plane span(e0, J_16 e0),
    # if Alice uses real observables Z_16, J_16 Z_16, and tries Y = J_16 (antisymmetric, NOT Hermitian! i*J_16 requires the external scalar i!),
    # Wait: in CRY-854, Y = i * J is HERMITIAN because of the scalar i, whereas J_tick itself is REAL ANTISYMMETRIC (J^T = -J, eigenvalues +-i)!
    # If instead J_tick plays the role of the complex structure K_w on each walker (like Option R' of run1790/partD.py,
    # where each walker has R^2 x R^2 or R^16 with real operator J_tick^2 = -1, and independent sources combine by the REAL tensor product):
    # Let's check BOTH:
    # (i) What happens if one plugs J_tick (antisymmetric, no scalar i) directly into Y_wrong = J_tick @ (or Y_walk) — J_tick is skew-symmetric so not a +-1 observable!
    # (ii) Using J_tick as per-walker complex structure (Option R' of run1790, CRY-854):
    #      Suppose walker 1 (A) and walker 2 (B1) share the 16-state space with K = J_16, and source 1 emits in the K_A = K_B1 sector
    #      (or K_A = -K_B1, singlet-like). Because J_16 is an operator on R^16 (real, NOT a central scalar i across independent sources),
    #      when A uses (Z_16, J_16 Z_16) and the real Bell measurement is used, OR over ALL real measurements on the 16-state space (compressed to the 4-dim R' subspace of one plane (w, Jw) x mode-pair, or 2-dim plane -> real rebits):
    #      Actually, inside ONE real 16-state space with J_16^2 = -1, a qubit state in C^1 (2 real dims) has only 1 complex dimension! Wait:
    #      To hold a qubit C^2 over R (4 real dims) with J_16^2 = -1, we take TWO planes of J_16 (say plane 0 at k0 and plane 1 at k1, 4 real dims out of the 16):
    #      Let Z_q = +1 on plane 0, -1 on plane 1 (commutes with J_16!), X_q swaps plane 0 <-> plane 1 (commutes with J_16!),
    #      and Y_q = J_16 * (swap with sign: [[0, -J_2], [J_2, 0]]) = J_16 X_q (commutes with J_16? Check: J_16 X_q vs X_q J_16!).
    #      CRITICAL CHECK: if plane 0 has frequency +k0 (so J_16 = +i on +k0) and plane 1 has frequency +k1 (both sin > 0), then J_16 commutes with X_q;
    #      if plane 1 has opposite sign of sin(2pi k/60), J_16 ANTICOMMUTES with X_q!
    #      Even when [J_16, Z_q] = [J_16, X_q] = 0 (realified complex qubit C^2 inside R^16!), if two independent sources combine over the REAL tensor product R^{16} x R^{16} (no shared scalar i), what does Renou's functional give?
    rng = np.random.default_rng(10)
    if n_sing_16 == 0:
        # Build 4-dim realified qubit inside the 16-state space using two positive-frequency planes (w0, Jw0) and (w1, Jw1)
        w0, jw0 = basis_e[0]
        w1, jw1 = basis_e[1]
        B4 = np.column_stack([w0, jw0, w1, jw1])  # 16 x 4 orthonormal
        J4 = B4.T @ J_16 @ B4                      # = block_diag(eps, eps), commutes with Z_q and X_q!
        eps2 = np.array([[0.0, -1.0], [1.0, 0.0]])
        Z_q = np.kron(np.diag([1.0, -1.0]), np.eye(2))
        X_q = np.kron(np.array([[0.0, 1.0], [1.0, 0.0]]), np.eye(2))
        Y_q = np.kron(np.array([[0.0, -1.0], [1.0, 0.0]]), eps2)  # = realify(Y2) = J4 @ ([[0,-1],[1,0]] (x) I2), symmetric! Y_q^2 = +1
        comm_resid = float(max(np.abs(J4 @ Z_q - Z_q @ J4).max(), np.abs(J4 @ X_q - X_q @ J4).max(), np.abs(J4 @ Y_q - Y_q @ J4).max()))
        y_sym_resid = float(np.abs(Y_q - Y_q.T).max())
        # Realified Phi+ state in R^4 x R^4 inside K_A = K_B1 sector (same as run1790/partD.py):
        u0, u1 = np.array([1.0, 0.0]), np.array([0.0, 1.0])
        ii2 = (np.outer(u0, u0) - np.outer(u1, u1)) / np.sqrt(2)
        psi4 = np.einsum('ab,cd->acbd', np.eye(2) / np.sqrt(2), ii2).reshape(4, 4)
        # With real observables Z_q, X_q, Y_q and real Bell measurement on K_B1 = K_B2 sector (Option R' of run1790/partD.py):
        A_r = [Z_q, X_q, Y_q]
        C_r = []
        for (p, q) in renou.PAIRS:
            C_r += [(A_r[p] + A_r[q]) / np.sqrt(2), (A_r[p] - A_r[q]) / np.sqrt(2)]
        Z2 = np.diag([1.0, -1.0])
        X2 = np.array([[0.0, 1.0], [1.0, 0.0]])
        phi2 = np.eye(2) / np.sqrt(2)
        def realvec4(v):
            return (np.einsum('ab,cd->acbd', v.real.reshape(2, 2), ii2) +
                    np.einsum('ab,cd->acbd', v.imag.reshape(2, 2), (np.outer(u0, u1) + np.outer(u1, u0)) / np.sqrt(2))).reshape(-1)
        Pis_r = []
        for (b1, b2) in renou.BS:
            v = (np.kron(np.linalg.matrix_power(X2, b1) @ np.linalg.matrix_power(Z2, b2), np.eye(2)) @ phi2.reshape(4)).astype(complex)
            vv1 = realvec4(v)
            vv2 = realvec4(1j * v)
            Pis_r.append(np.outer(vv1, vv1) + np.outer(vv2, vv2))
        rest_r = np.eye(16) - sum(Pis_r)
        T_tick_natural_Rprime = renou.Tval(psi4, psi4, A_r, C_r, [Pis_r[0] + rest_r] + Pis_r[1:])
        # Real see-saw with fixed states psi4 (per-walker real J_tick, real tensor product, no central i):
        best_real_seesaw = -1.0
        for ranks in [None, [2, 2, 6, 6]]:
            for _ in range(15):
                v_ss, _ = renou.seesaw((4, 4, 4, 4), rng, cplx=False, rounds=250, fix_states=(psi4, psi4), ranks=ranks)
                best_real_seesaw = max(best_real_seesaw, v_ss)
        # Also test: what if J_tick's eigenvalues on two planes have OPPOSITE signs of sin(2pi k/60)?
        # Then J_opp = block_diag(eps, -eps) anticommutes with X_q, so J_opp @ X_q is skew-symmetric and [J_opp, Y_q] != 0:
        J4_opp = np.kron(np.diag([1.0, -1.0]), eps2)
        y_opp_comm_norm = float(np.abs(J4_opp @ Y_q - Y_q @ J4_opp).max())
    else:
        comm_resid = None
        y_sym_resid = None
        T_tick_natural_Rprime = None
        best_real_seesaw = None
        y_opp_comm_norm = None

    return dict(
        frame=frame_name,
        n_electron_roots=len(e_indices),
        electron_ks=ks_e,
        subspace16_ks=ks_16,
        subspace16_invariance_resid=off_V,
        n_singular_dims_in_electron=n_sing_e,
        n_singular_dims_in_16=n_sing_16,
        j_tick_equals_i_sgn_sin_resid=j_eig_resid,
        chsh_walk_baseline=chsh_walk,
        chsh_2_sqrt_2=2 * math.sqrt(2),
        chsh_with_J_tick=chsh_tick,
        renou_walk_shared_i=T_walk_shared_i,
        renou_6_sqrt_2=6 * math.sqrt(2),
        renou_tick_per_walker_natural_Rprime=T_tick_natural_Rprime,
        renou_tick_per_walker_real_seesaw=best_real_seesaw,
        renou_4_plus_2sqrt2=4 + 2 * math.sqrt(2),
        renou_4_sqrt3=4 * math.sqrt(3),
        realified_qubit_comm_with_J4_resid=comm_resid,
        Y_q_sym_resid=y_sym_resid,
        opposite_freq_sign_Jopp_Y_comm_norm=y_opp_comm_norm,
    )

# Reading A: electron is kind == 'L', Q == -1 (10 roots), which sit inside L (20 roots, two 10-cycles under W)
RA = ln9.RA
e_A_q1 = [l["idx"] for l in RA["labels"] if l["kind"] == "L" and l["Q"] == -1]
all_cycs_W = get_cycles(W, range(240))
e_A_cycs_W = [c for c in all_cycs_W if any(x in e_A_q1 for x in c)]
e_A = e_A_cycs_W[0]   # one full 10-cycle of W containing half of L (Q=-1 and Q=0 alternated by W^15!)
six_cycs_W = [c for c in all_cycs_W if len(c) == 6]
# Also check a subspace WITH singular dims (e.g. two 3-cycles of f=0, which have k=0,20,40)
three_cycs_W = [c for c in all_cycs_W if len(c) == 3]
aux6_A_nonsing = six_cycs_W[0]
aux6_A_with_sing = three_cycs_W[0] + three_cycs_W[1]

log("Reading A electron 10-cycles under W:", [len(c) for c in e_A_cycs_W], "6-cycles:", len(six_cycs_W), "3-cycles:", len(three_cycs_W))
res_A_nonsing = analyze_electron_subspace("A (10-cycle + 6-cycle, nonsingular)", e_A, aux6_A_nonsing, Whf, J_tick_248, P_tick_248)
res_A_sing = analyze_electron_subspace("A (10-cycle + two 3-cycles, includes k=0)", e_A, aux6_A_with_sing, Whf, J_tick_248, P_tick_248)

# Reading B: old electron roots (cls starts with 'matter(e[')
RB = ln9.RB
e_B = [l["idx"] for l in RB["labels"] if l["cls"].startswith("matter(e[")]
# Note: in Reading B, there are 4 copies of e[1..4], plus -e[-4..-1] = 4. Let's check e_B under H0 AND under W!
cycs_e_B_H0 = get_cycles(ln9.H0_MAT, e_B)
cycs_e_B_W = get_cycles(W, e_B)
log("Reading B e[1..4] indices:", len(e_B), "cycles under H0:", [len(c) for c in cycs_e_B_H0], "cycles under W:", [len(c) for c in cycs_e_B_W])

# Under H0 (Reading B's conjugate tick): find all cycles of H0
all_cycs_H0 = get_cycles(ln9.H0_MAT, range(240))
# Check a 10-cycle in Reading B containing e[1..4] or conjugate to A's 10-cycle via g8^-1:
# Wait: g8 maps W to H0, so g8(e_A) is a 10-cycle of H0! And in RB, let's check what cycles e[1..4] belong to under H0:
e_B_H0_orbit = sorted({x for i in e_B for x in next(c for c in all_cycs_H0 if i in c)})
log("Reading B H0 orbit of e[1..4] len:", len(e_B_H0_orbit), "cycle lens:", [len(c) for c in all_cycs_H0 if any(x in e_B for x in c)])
# Pick a 10-cycle of H0 + a 6-cycle of H0 for Reading B (e.g. a 10-cycle touching e[1..4], or the 10-cycle of H0 containing e[2]/e[3])
ten_cycs_H0 = [c for c in all_cycs_H0 if len(c) == 10]
six_cycs_H0 = [c for c in all_cycs_H0 if len(c) == 6]
# Also check W on the 10-cycle containing an old electron root if any:
e_B_10_H0 = [c for c in ten_cycs_H0 if any(x in e_B for x in c)]
log("Reading B 10-cycles of H0 touching e[1..4]:", len(e_B_10_H0), "total 10-cycles of H0:", len(ten_cycs_H0))
e_B_10 = e_B_10_H0[0] if e_B_10_H0 else ten_cycs_H0[0]
res_B_H0 = analyze_electron_subspace("B (H0 10-cycle + 6-cycle)", e_B_10, six_cycs_H0[0], H0_248, J_H0_248, P_H0_248)

# Also in Reading B under W directly: check the W-cycle containing e[1] (length 5 in run1837!) and e[2]..e[4]
e_B_W_orbits = sorted({x for i in e_B for x in next(c for c in all_cycs_W if i in c)})
e_B_W_10 = [c for c in all_cycs_W if len(c) == 10 and any(x in e_B for x in c)]
log("Reading B W-cycles touching e[1..4]:", [len(next(c for c in all_cycs_W if i in c)) for i in e_B], "10-cycles:", len(e_B_W_10))
res_B_W = None
if e_B_W_10:
    res_B_W = analyze_electron_subspace("B (W 10-cycle touching e + 6-cycle)", e_B_W_10[0], aux6_A_nonsing, Whf, J_tick_248, P_tick_248)

# Check whether J_tick is a scalar across modes vs state-dependent:
# On 248 states, J_tick_std has 23 distinct non-zero eigenvalue pairs +-i (from k=1..29) + 18 zeros (k=0,30).
out = {
    "k0_singular_dims_Wh": k0_tick,
    "k0_singular_dims_H0": k0_H0,
    "is_J_tick_scalar_i": False,
    "J_tick_action_on_modes": "i * sign(sin(2 * pi * k / 60)) on frequency k/60 (0 on k=0, 30)",
    "reading_A_electron_roots_count": len(e_A_q1),
    "reading_A_electron_cycle_lengths_W": [len(c) for c in e_A_cycs_W],
    "reading_B_e_roots_count": len(e_B),
    "reading_B_e_cycle_lengths_H0": [len(next(c for c in all_cycs_H0 if i in c)) for i in e_B],
    "reading_B_e_cycle_lengths_W": [len(next(c for c in all_cycs_W if i in c)) for i in e_B],
    "reading_A_nonsingular_16": res_A_nonsing,
    "reading_A_with_singular_16": res_A_sing,
    "reading_B_H0_16": res_B_H0,
    "reading_B_W_16": res_B_W,
}

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out, f, indent=1)

log("=== SUMMARY ===")
for key in ("reading_A_nonsingular_16", "reading_A_with_singular_16", "reading_B_H0_16", "reading_B_W_16"):
    d = out[key]
    if d:
        log(f"{key}: sing_16={d['n_singular_dims_in_16']}, chsh_walk={d['chsh_walk_baseline']:.6f}, "
            f"chsh_tick={d['chsh_with_J_tick']}, renou_walk_shared_i={d['renou_walk_shared_i']:.6f}, "
            f"renou_Rprime={d['renou_tick_per_walker_natural_Rprime']}, renou_seesaw={d['renou_tick_per_walker_real_seesaw']}")

with open(os.path.join(HERE, "output.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
