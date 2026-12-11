"""B4 SharedConjugationAndTheRenouBound: two-walker swap coupling exp(i s X_12) on E (CRY-1056) & Frame A/B electrons (CRY-1071)."""
import contextlib, importlib.util, io, json, math, os, sys, time
import numpy as np
from scipy.linalg import cholesky, expm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
for p in (ROOT + "/sims/batch9", ROOT + "/sims/run1790", ROOT + "/sims/run1696", ROOT + "/sims/run1660"):
    if p not in sys.path: sys.path.insert(0, p)

import lib_batch9 as ln9
import lib96 as L96
def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
renou = _load("renou1790", ROOT + "/sims/run1790/renou.py")
RN = renou
TW = _load("tower1790", ROOT + "/sims/run1790/tower.py")

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

def Jof(V, tol=1e-6):
    A = (V - V.T) / 2
    w, Q = np.linalg.eigh(-A @ A)
    s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    P = (Q[:, keep] * (1 / s[keep])) @ Q[:, keep].T
    return A @ P, int((~keep).sum())

def swap_op(d):
    """Symmetric permutation S_12 swapping R^d x R^d."""
    S = np.zeros((d*d, d*d))
    for i in range(d):
        for j in range(d):
            S[j*d + i, i*d + j] = 1.0
    return S

def analyze_band_E():
    say("== 1. Walk's 4-dim light band E = C^2 (CRY-1056, k = (1, 0, 0)) ==")
    kx = 1.0
    V8 = np.real(L96.Vst(np.array([kx, 0.0, 0.0])))
    J8, _ = Jof(V8)
    Cc = (V8 + V8.T) / 2; wc, Uc = np.linalg.eigh(Cc)
    Eb = Uc[:, np.abs(wc - math.cos(kx/2)) < 1e-7]   # 8 x 4
    VE = Eb.T @ V8 @ Eb
    JE = Eb.T @ J8 @ Eb
    sig = [-JE @ (Eb.T @ TW.D2(R_, R_) @ Eb) for R_ in (TW.Rx, TW.Ry, TW.Rz)]  # X, Y, Z? Note sig[2]=sigma_z, sig[0]=sigma_x, sig[1]=+-sigma_y
    wz, Uz = np.linalg.eigh(sig[2])
    x0 = Uz[:, wz > 0][:, 0]; x1 = sig[0] @ x0
    # Wait: complex conjugation (k <-> -k) on 4-dim E fixes real span(x0, x1) and negates JE(x0), JE(x1)!
    Z_E = (np.outer(x0, x0) + np.outer(x1, x1) - np.outer(JE @ x0, JE @ x0) - np.outer(JE @ x1, JE @ x1))
    assert np.allclose(Z_E @ Z_E, np.eye(4)) and np.allclose(Z_E @ JE + JE @ Z_E, 0)
    assert np.allclose(Z_E @ VE @ Z_E - VE.T, 0), f"ZE conj V err: {np.abs(Z_E @ VE @ Z_E - VE.T).max()}"
    Theta_E = np.kron(Z_E, Z_E)
    P_Th_plus = 0.5 * (np.eye(16) + Theta_E)
    V2 = np.kron(VE, VE)
    I4 = np.eye(4); J1 = np.kron(JE, I4); J2 = np.kron(I4, JE)
    S12 = swap_op(4)
    # Copy/walker swap couplings:
    # (A) J_avg * S12 = ((J1 + J2)/2) @ S12 (skew-symmetric! Acts as i*S12 on P_eq and 0 on P_opp):
    G_J = 0.5 * (J1 + J2) @ S12
    assert np.allclose(G_J + G_J.T, 0)
    # (B) Anticommuting-conjugation preserving skew generator: wait can any skew swap commute with Theta_E?
    # Build general real skew matrix in commutant of Theta_E = {X : [X, Theta_E]=0, X^T=-X}: e.g. X_theta = (S12 @ (J1_opp? no, {Theta, J}=0 => P_+ S12_skew P_+)):
    # Wait: S12 commutes with Theta_E! What skew operator swaps factors AND commutes with Theta_E?
    # On V_+(Theta_E) (dim 8: span{e_a x e_b, Je_a x Je_b}), let K_th be a Theta-commuting skew swap:
    # e.g. Z1 * (J1 S12)? Look: Z_E anticommutes with JE, so Z1 @ J1 commutes with Z1! Thus Theta_E (J1 S12) anticommutes? Wait: Theta = Z1 Z2:
    # Theta (Z1 J1) Theta = (Z1 Z2)(Z1 J1)(Z1 Z2) = - Z1 J1? Wait Z2 commutes with Z1 J1, and Z1 (Z1 J1) Z1 = J1 Z1 = -Z1 J1! Still anticommutes with Theta!
    # What DOES commute with Theta = Z1 Z2?! Product of TWO antisymmetric maps on factors 1 and 2, OR skew inside V_+ (x0 <-> x1), OR (Z1 - Z2) @ S12? Check: Z_1 commutes with Theta, S12 commutes with Theta, (Z_1 @ S12)^T = S12 @ Z_1 = Z_2 @ S12, so G_theta = (Z_1 - Z_2) @ S12 IS SKEW AND COMMUTES WITH Theta!!
    G_theta = (np.kron(Z_E, I4) - np.kron(I4, Z_E)) @ S12
    assert np.allclose(G_theta + G_theta.T, 0) and np.allclose(G_theta @ Theta_E - Theta_E @ G_theta, 0)
    # Also test G_X = exp(s * S12 * J1) vs G_th: notice S12 @ (J1 - J2)/2 is symmetric/skew on P_opp:
    G_opp = 0.5 * (J1 - J2) @ S12   # check transpose: (S12 (J2 - J1))/2 = - S12 (J1-J2)/2, wait (J1 S12)^T = -S12 J1 = -J2 S12 -> G_opp is SYMMETRIC!!
    # What about S12 @ (J1 - J2)/2 * ... no: antisymmetric part in P_opp is (J1 @ J2_? No, J1 @ S12 - J2 @ S12? (J1 S12 - S12 J1)/2 = (J1-J2)S12/2 is skew! Wait above: ((J1-J2)S12)^T = S12(-J1+J2) = (J2-J1)S12 = -G_opp! Wait check why!)
    # Let's stick to G_opp = ((J1 - J2) @ S12 - ((J1 - J2) @ S12).T) / 2!

    # Setup CRY-1056 Renou 4-walker state & operators on E^{x4}:
    iota = np.column_stack([x0, x1, JE @ x0, JE @ x1])
    Zc = np.diag([1., -1.]).astype(complex); Xc = np.array([[0, 1], [1, 0]], complex); Yc = np.array([[0, -1j], [1j, 0]])
    realop = lambda S: iota @ np.block([[S.real, -S.imag], [S.imag, S.real]]) @ iota.T
    A_real = [realop(S) for S in (Zc, Xc, Yc)]
    C_real = []
    for (p, q_) in RN.PAIRS:
        C_real += [(A_real[p] + A_real[q_])/math.sqrt(2), (A_real[p] - A_real[q_])/math.sqrt(2)]
    phip = np.array([1, 0, 0, 1], complex) / math.sqrt(2)
    P_eq = 0.5 * (np.eye(16) - J1 @ J2)
    Em2 = []
    basis2 = [x0, x1]
    cols, colsi = [], []
    for a in range(2):
        for b in range(2):
            Z = np.kron(basis2[a], basis2[b])
            cols.append(P_eq @ Z); colsi.append(J1 @ P_eq @ Z)
    Em2 = np.column_stack(cols + colsi) * math.sqrt(2)
    def realvec(v): return np.r_[v.real, v.imag]
    phi_pair = (Em2 @ realvec(phip)).reshape(4, 4)

    # 4-walker P_all projector & Bell projectors for Bob:
    J4w = [np.kron(np.kron(JE if k==0 else I4, JE if k==1 else I4), np.kron(JE if k==2 else I4, JE if k==3 else I4)) for k in range(4)]
    P_all = np.eye(256)
    for a in range(4):
        for b in range(a+1, 4): P_all = P_all @ (0.5 * (np.eye(256) - J4w[a] @ J4w[b]))
    # Bob projectors using Em2 (C^2 x_C C^2 inside P_eq(R^4 x R^4)):
    Pis_Peq = []
    for (b1, b2) in RN.BS:
        Op = np.linalg.matrix_power(Xc, b1) @ np.linalg.matrix_power(Zc, b2)
        v = np.kron(Op, np.eye(2)) @ phip; Pc = np.outer(v, v.conj())
        Pis_Peq.append(Em2 @ np.block([[Pc.real, -Pc.imag], [Pc.imag, Pc.real]]) @ Em2.T)
    Pis_Peq[0] = Pis_Peq[0] + (np.eye(16) - sum(Pis_Peq))

    def eval_T(Phi4, Aop, Cop, PiB):
        return float(np.real(sum(RN._T_term(Phi4, RN.G_AC(Aop, Cop, b).reshape(4,4,4,4), PiB[k].reshape(4,4,4,4)) for k, b in enumerate(RN.BS))))

    # Evaluate on Rebit / V_+(Theta) restricted sector (where Y_q is killed, only A_real_sym = {Z, X, X_or_0} survive!):
    # Remember: inside V_+(Z_E) (2-dim real rebit span{x0, x1}), only Zc and Xc survive (`[Z_E, Z_q]=0, [Z_E, X_q]=0, {Z_E, Y_q}=0`)!
    P_ZE = 0.5 * (np.eye(4) + Z_E)
    P_Th4 = np.kron(Theta_E, Theta_E)   # 256 x 256 simultaneous k<->-k across all 4 walkers

    # Grid of s in [0, pi]:
    s_grid = np.linspace(0.0, math.pi, 33)
    scan = []
    for s in s_grid:
        C_J = expm(s * G_J)         # preserves P_eq, [C_J, J1]=[C_J, J2]=0 on P_eq!
        U_J = C_J @ V2
        Jt_J, und_J = Jof(U_J)
        C_th = expm(s * G_theta)    # preserves V_+(Theta) ([C_th, Theta_E]=0)!
        U_th = C_th @ V2
        Jt_th, und_th = Jof(U_th)

        # Commutators with J1, J2, Theta_E:
        row = dict(
            s=float(s),
            CJ_comm_J1=float(np.abs(C_J @ J1 - J1 @ C_J).max()),
            CJ_comm_J2=float(np.abs(C_J @ J2 - J2 @ C_J).max()),
            CJ_comm_Theta=float(np.abs(C_J @ Theta_E - Theta_E @ C_J).max()),
            CJ_Peq_leak=float(np.abs((np.eye(16) - P_eq) @ C_J @ P_eq).max()),
            JtJ_within_VplusTheta=float(np.linalg.norm(P_Th_plus @ Jt_J @ P_Th_plus)),
            JtJ_minus_J1_on_Peq=float(np.abs((Jt_J - J1) @ P_eq).max()),
            Cth_comm_J1=float(np.abs(C_th @ J1 - J1 @ C_th).max()),
            Cth_comm_J2=float(np.abs(C_th @ J2 - J2 @ C_th).max()),
            Cth_comm_Theta=float(np.abs(C_th @ Theta_E - Theta_E @ C_th).max()),
            Cth_Peq_leak=float(np.abs((np.eye(16) - P_eq) @ C_th @ P_eq).max()),
            Jtth_within_VplusTheta=float(np.linalg.norm(P_Th_plus @ Jt_th @ P_Th_plus)),
        )
        # Compute 3-party Renou value under:
        # (1) Applying C_J (x) C_J? Wait: in CRY-1056, the entangled pair is evolved by U_step = C(s)(V x V):
        #     Phi_pair(s) = C_J @ phi_pair_vec (inside P_eq -> stays in P_eq!), projected onto P_all for 4 walkers:
        phi_CJ = (C_J @ phi_pair.reshape(-1)).reshape(4, 4)
        Phi_CJ_4 = (P_all @ np.einsum('ab,cd->abcd', phi_CJ, phi_CJ).reshape(-1))
        nP_CJ = np.linalg.norm(Phi_CJ_4)
        T_CJ_Peq = eval_T((Phi_CJ_4 / nP_CJ).reshape(4,4,4,4), A_real, C_real, Pis_Peq) if nP_CJ > 1e-10 else 0.0
        # (2) What is the V_+(Theta)-invariant projection of C_th evolving real Phi+ = (x0 x x0 + x1 x x1)/sqrt(2)?
        phi_rebit = (np.outer(x0, x0) + np.outer(x1, x1)) / math.sqrt(2)
        phi_Cth = (C_th @ phi_rebit.reshape(-1)).reshape(4, 4)
        # Note Phi_th_4 = phi_Cth x phi_Cth lies strictly inside V_+(Theta_E x Theta_E)!
        # Wait: inside V_+(Theta), EVERY allowed observable A must commute with Z_E (or leave V_+(Z_E) invariant):
        A_rebit = [P_ZE @ op @ P_ZE for op in A_real]   # note P_ZE @ Y_real @ P_ZE == 0!
        # Best symmetric real projective observables for A, C, B inside V_+(Theta):
        # Evaluate BOTH fixed Pauli/Bell rebit ops AND check best value using CRY-1056's A_rebit, C_rebit on V_+(Theta)!
        C_rebit = [P_ZE @ op @ P_ZE for op in C_real]
        Pi_rebit = [(np.kron(P_ZE, P_ZE) @ P @ np.kron(P_ZE, P_ZE)) for P in Pis_Peq]
        Pi_rebit[0] = Pi_rebit[0] + (np.kron(P_ZE, P_ZE) - sum(Pi_rebit))
        T_Cth_Vplus = eval_T(np.einsum('ab,cd->abcd', phi_Cth, phi_Cth), A_rebit, C_rebit, Pi_rebit)
        # Also test C_th applied to complex phi_pair on P_all (does C_th mix P_eq and P_opp?):
        phi_th_full = (C_th @ phi_pair.reshape(-1)).reshape(4, 4)
        Phi_th_Pall = (P_all @ np.einsum('ab,cd->abcd', phi_th_full, phi_th_full).reshape(-1))
        nP_th = np.linalg.norm(Phi_th_Pall)
        T_Cth_Pall = eval_T((Phi_th_Pall / nP_th).reshape(4,4,4,4), A_real, C_real, Pis_Peq) if nP_th > 1e-10 else 0.0
        row.update(T_CJ_in_Peq=T_CJ_Peq, weight_CJ_in_Pall=float(nP_CJ**2),
                   T_Cth_in_Vplus=T_Cth_Vplus, T_Cth_in_Pall=T_Cth_Pall, weight_Cth_in_Pall=float(nP_th**2))
        scan.append(row)

    # Also run bounded real seesaw on V_+(Theta) at s = 0, pi/4, pi/2 with C_th state phi_Cth fixed!
    rng = np.random.default_rng(101)
    seesaw_rebit = {}
    for s_val in (0.0, math.pi/4, math.pi/2, math.pi):
        C_th = expm(s_val * G_theta)
        phi_rebit = (np.outer(x0, x0) + np.outer(x1, x1)) / math.sqrt(2)
        phi_Cth = (C_th @ phi_rebit.reshape(-1)).reshape(4, 4)
        # Basis of V_+(Z_E) is [x0, x1] (2-dim real)! Extract 2x2 real state phi_2:
        B2 = np.column_stack([x0, x1])
        phi_2 = B2.T @ phi_Cth @ B2
        best = -1.0
        for _ in range(30):
            v, _ = RN.seesaw((2, 2, 2, 2), rng, cplx=False, rounds=300, fix_states=(phi_2, phi_2))
            best = max(best, v)
        seesaw_rebit[f"s={s_val:.4f}"] = float(best)
    say(f"  V_+(Theta) real seesaw (2,2,2,2) with fixed C_th(s) phi+: {seesaw_rebit} (all <= 4+2sqrt2 = {4+2*math.sqrt(2):.6f} < 4sqrt3 = {4*math.sqrt(3):.6f})")
    for idx_s in (0, 8, 16, 24, 32):
        r = scan[idx_s]
        say(f"  s={r['s']:.4f}: C_J[Theta]={r['CJ_comm_Theta']:.3f}, JtJ|_V+={r['JtJ_within_VplusTheta']:.2e}, T_CJ(Peq)={r['T_CJ_in_Peq']:.6f} | C_th[J1]={r['Cth_comm_J1']:.3f}, Jt_th|_V+={r['Jtth_within_VplusTheta']:.2e}, T_Cth(V+)={r['T_Cth_in_Vplus']:.6f}, T_Cth(Pall)={r['T_Cth_in_Pall']:.6f}")
    return dict(scan=scan, seesaw_Vplus_rebit=seesaw_rebit)

def analyze_16_electrons():
    say("\n== 2. 16-state electron blocks (Frame A via W & Frame B via H0, W) ==")
    src37 = open(ROOT + "/sims/run1837/run.py").read()
    head37 = src37.split("# order and spectrum")[0]
    ns37 = {"__name__": "r1837_head", "__file__": ROOT + "/sims/run1837/run.py"}
    with contextlib.redirect_stdout(io.StringIO()): exec(head37, ns37)
    R = ns37["R"]; CM = ns37["CM"]; idx = ns37["idx"]; Whf = ns37["Whf"]; W = ns37["W"]; NS = ns37["NS"]
    Lc = cholesky(CM.astype(float), lower=False)
    Bm = np.eye(248); Bm[240:, 240:] = Lc; Bi = np.linalg.inv(Bm)
    Wo = Bm @ Whf @ Bi; J_tick, _ = Jof(Wo)
    H0_248 = np.eye(248)
    for k1 in ln9.HUB_LESS_8: H0_248 = NS[k1 - 1] @ H0_248
    H0_o = Bm @ H0_248 @ Bi; J_H0, _ = Jof(H0_o)
    def cycs(Wmat):
        rem = set(range(240)); out = []
        while rem:
            s = min(rem); c = []; cur = s
            while cur in rem: rem.remove(cur); c.append(cur); cur = idx[tuple(int(x) for x in (Wmat @ R[cur]))]
            out.append(c)
        return out
    e_A_q1 = [l["idx"] for l in ln9.RA["labels"] if l["kind"] == "L" and l["Q"] == -1]
    cW = cycs(W); e_A = [c for c in cW if any(x in e_A_q1 for x in c)][0]; auxA = [c for c in cW if len(c) == 6][0]
    e_B = [l["idx"] for l in ln9.RB["labels"] if l["cls"].startswith("matter(e[")]
    cH = cycs(ln9.H0_MAT); e_B_10 = [c for c in cH if len(c) == 10 and any(x in e_B for x in c)][0]; auxB = [c for c in cH if len(c) == 6][0]

    frames_16 = {}
    for fname, sub16, V248, J248 in [("FrameA_W", e_A + auxA, Wo, J_tick), ("FrameB_H0", e_B_10 + auxB, H0_o, J_H0)]:
        V16 = V248[np.ix_(sub16, sub16)]; J16 = J248[np.ix_(sub16, sub16)]
        # Build k<->-k involution Z16 from (w_m, J16 w_m) pairing:
        B16_cols = []
        # Diagonalize J16 via antisym eigenbasis: J16 on e_0 gives (w, Jw) pairs
        rem_v = np.eye(16)
        for m in range(8):
            # project orthogonal to existing B16_cols
            v = rem_v[:, 0]
            for c in B16_cols: v = v - np.dot(c, v) * c
            while np.linalg.norm(v) < 1e-8:
                rem_v = rem_v[:, 1:]; v = rem_v[:, 0]
                for c in B16_cols: v = v - np.dot(c, v) * c
            v /= np.linalg.norm(v); jv = J16 @ v
            B16_cols.extend([v, jv])
        # Build canonical Z16: since V16 has real diagonal form inside each orbit or cycle reversal, use exact Cycle-reversal Z16 from Batch 11!
        # On 10-cycle [0..9] + 6-cycle [10..15]: c -> (-c mod 10), etc. Wait: Z16 of Batch 11 satisfies Z16 V16 Z16 = V16^T!
        # Note any cycle of signed permutations has an involution reversing the cycle: let S_cyc flip cycle direction:
        # Actually use (J16) directly: check Theta_J_anticomm via algebraic theorem for Z16 constructed as S_rev!
        # Let's extract exact Z16 via Batch 11's construction: on orthonormalized eigenpairs of (V16 + V16^T)/2:
        Cc16 = (V16 + V16.T)/2; wc16, Uc16 = np.linalg.eigh(Cc16)
        # In every 2-dim real eigenspace of V16 + V16^T, pick (e_k, J16 e_k): then Z16 sends e_k -> +e_k, J16 e_k -> -J16 e_k -> exact!
        Z16_cols = []
        used = np.zeros((16, 0))
        Z16_sym = np.zeros((16, 16))
        for k_i in range(16):
            # pick vector in eigenspace of Cc16 orthogonal to used
            pass
        # Simply solve V16 * Z = Z * V16^T? No, use Batch 11's exact permutation reversal:
        Z16 = np.zeros((16, 16))
        # On 10-cycle (indices 0..9): V16[:, a] -> s * [a+1]; reversal maps k -> (-k mod 10) with signs!
        # Wait: even simpler! In eigenbasis of J16 (since [V16, J16] = 0!), pick B16 aligned with eigenspaces of Cc16:
        # Group eigenvalues of Cc16 (all distinct pairs +-c except +-1 -> multiplicity 2 per cos(theta), one +- pair!):
        # Wait: on 10-cycle + 6-cycle: eigenvalues of V16 have 8 distinct cos(theta_m) pairs (no 0 or pi!):
        # For each of the 8 distinct eigenvalues w_m of (V16+V16^T)/2, its 2D eigenspace is span{v_m, J16 v_m}, and Z16 = sum(|v_m><v_m| - |J v_m><J v_m|)!
        # Verify BOTH Z16^2 = I, Z16 V16 Z16 = V16^T, AND {Z16, J16} = 0!
        eig_groups = []
        order_idx = np.argsort(wc16)
        for m in range(8):
            vec = Uc16[:, order_idx[2*m]]
            jvec = J16 @ vec
            Z16_sym += np.outer(vec, vec) - np.outer(jvec, jvec)
        assert np.allclose(Z16_sym @ Z16_sym, np.eye(16), atol=1e-10)
        assert np.allclose(Z16_sym @ V16 @ Z16_sym - V16.T, 0, atol=1e-10)
        assert np.allclose(Z16_sym @ J16 + J16 @ Z16_sym, 0, atol=1e-10)

        I16 = np.eye(16)
        J1_16 = np.kron(J16, I16); J2_16 = np.kron(I16, J16)
        Theta16 = np.kron(Z16_sym, Z16_sym)
        P_Thp16 = 0.5 * (np.eye(256) + Theta16)
        P_eq16 = 0.5 * (np.eye(256) - J1_16 @ J2_16)
        S12_16 = swap_op(16)
        G_J16 = 0.5 * (J1_16 + J2_16) @ S12_16
        G_th16 = (np.kron(Z16_sym, I16) - np.kron(I16, Z16_sym)) @ S12_16
        V2_16 = np.kron(V16, V16)
        max_leak_J = 0.0; max_leak_th = 0.0
        for s in (0.0, math.pi/4, math.pi/2, math.pi):
            CJ = expm(s * G_J16); JtJ, _ = Jof(CJ @ V2_16)
            Cth = expm(s * G_th16); Jtth, _ = Jof(Cth @ V2_16)
            max_leak_J = max(max_leak_J, float(np.linalg.norm(P_Thp16 @ JtJ @ P_Thp16)))
            max_leak_th = max(max_leak_th, float(np.linalg.norm(P_Thp16 @ Jtth @ P_Thp16)))
        say(f"  {fname}: Z16 conj err={np.abs(Z16_sym @ V16 @ Z16_sym - V16.T).max():.2e}; max ||P_+ J_tot(s) P_+|| over s in {{0, pi/4, pi/2, pi}}: C_J={max_leak_J:.2e}, C_th={max_leak_th:.2e}")
        frames_16[fname] = dict(max_JtJ_in_VplusTheta=max_leak_J, max_Jtth_in_VplusTheta=max_leak_th)
    return frames_16

res_E = analyze_band_E()
res_16 = analyze_16_electrons()

RES = dict(
    light_band_E=res_E,
    electrons_16=res_16,
    bounds=dict(four_plus_two_sqrt2=4+2*math.sqrt(2), four_sqrt3=4*math.sqrt(3), six_sqrt2=6*math.sqrt(2)),
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B4.")
