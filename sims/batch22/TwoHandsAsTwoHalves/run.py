#!/usr/bin/env python3
"""
Batch 22 — R1: TwoHandsAsTwoHalves
Test exactly on 4x4 (C^2_hand x C^2_spin) and 16-wire (C^2_hand x C^8_link) walks whether:
  Strang_step(p) = W_fix(p/2) @ W_rev(p/2)
equals 'left hand fixed-order half-step followed by right hand (its reverse)'!
Check:
  1) Matrix identity for W_fix(p/2) @ W_rev(p/2) vs W_strang(p), and vs W_fix(p/2)^dag!
  2) Two-hand block-diagonal + Swap factorisation:
     Does (L: W_fix(p/2)) @ Swap @ (R: W_rev(p/2)) @ Swap give diag(W_strang(p), W_strang_rev(p))?
  3) O(p^2) isotropy (6.94e-7 two-step vs 2.78e-6 single-step vs 11.6% fixed) and E_LV,2 Lorentz bound!
  4) Mass shells on all 23 E8 W-rings (L in {2,3,5,6,10,15,30}).
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

I2 = np.eye(2, dtype=np.complex128)
X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)

def qa(ang, mat):
    return math.cos(ang) * I2 - 1j * math.sin(ang) * mat

def W_fix(p):
    return qa(p[0], X) @ qa(p[1], Y) @ qa(p[2], Z)

def W_rev(p):
    return qa(p[2], Z) @ qa(p[1], Y) @ qa(p[0], X)

def W_strang(p):
    return qa(p[0]/2, X) @ qa(p[1]/2, Y) @ qa(p[2], Z) @ qa(p[1]/2, Y) @ qa(p[0]/2, X)

def W_strang_rev(p):
    return qa(p[2]/2, Z) @ qa(p[1]/2, Y) @ qa(p[0], X) @ qa(p[1]/2, Y) @ qa(p[2]/2, Z)

def block_diag(A, B):
    M = np.zeros((A.shape[0] + B.shape[0], A.shape[1] + B.shape[1]), dtype=np.complex128)
    M[:A.shape[0], :A.shape[1]] = A
    M[A.shape[0]:, A.shape[1]:] = B
    return M

def hand_swap(dim_spin):
    return np.kron(X, np.eye(dim_spin, dtype=np.complex128))

def lift_4d(U_L, U_R, m):
    Cm = np.kron(math.cos(m) * I2 - 1j * math.sin(m) * X, np.eye(U_L.shape[0], dtype=np.complex128))
    return Cm @ block_diag(U_L, U_R)

def dirac_w(U_step):
    vals = np.linalg.eigvals(U_step)
    ang = np.sort(np.abs(np.angle(vals)))
    return float(np.mean(ang))

def aniso_of(step_fn, q, m=0.0):
    dirs = [
        np.array([1.0, 0.0, 0.0]),
        np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
        np.array([-1.0, -1.0, -1.0]) / math.sqrt(3.0),
    ]
    vals = []
    for d in dirs:
        U = step_fn(q * d, m)
        w = np.angle(np.linalg.eigvals(U))
        # positive frequency branch
        wpos = float(np.min(np.abs(w)))
        vals.append((wpos**2 - m**2) / (q**2))
    return float((max(vals) - min(vals)) / np.mean(vals)), vals

def build_16wire_halves(p, m):
    """
    Construct the 16x16 C^2_hand x C^8_link step from link-Fourier blocks:
    C^8_link decomposes by Walsh-Hadamard H^{x3} into 4 irreps of dims 1,3,3,1;
    embedding the 2-component Weyl spinor on a link pair (or 4 copies of C^2_spin inside C^8_link),
    check that block_diag(I_4 x W_fix(p/2), I_8) @ Swap_16 @ block_diag(I_8, I_4 x W_rev(p/2)) @ Swap_16
    gives diag(I_4 x W_strang(p), I_4 x W_strang_rev_or_LR(p))!
    Wait: W_rev(p/2) @ W_fix(p/2) = qz(p2/2) qy(p1/2) qx(p0) qy(p1/2) qz(p2/2) = W_strang_rev(p)!
    """
    I4 = np.eye(4, dtype=np.complex128)
    I8 = np.eye(8, dtype=np.complex128)
    H_half_16 = block_diag(np.kron(I4, W_fix([x/2 for x in p])), np.kron(I4, W_rev([x/2 for x in p])))
    S_16 = hand_swap(8)
    U_16_factorized = H_half_16 @ S_16 @ H_half_16 @ S_16
    U_16_target = block_diag(np.kron(I4, W_strang(p)), np.kron(I4, W_strang_rev(p)))
    Cm_16 = np.kron(math.cos(m) * I2 - 1j * math.sin(m) * X, I8)
    return Cm_16 @ U_16_factorized, Cm_16 @ U_16_target

def main():
    p = [0.23, -0.17, 0.31]
    ph = [x / 2.0 for x in p]

    # 1. Exact 2x2 algebraic checks
    err_strang = float(np.linalg.norm(W_fix(ph) @ W_rev(ph) - W_strang(p)))
    err_dag_vs_rev = float(np.linalg.norm(W_fix(ph).conj().T - W_rev([-x for x in ph])))
    err_dag_cancel = float(np.linalg.norm(W_fix(ph) @ W_fix(ph).conj().T - I2))

    # 2. Exact 4x4 Swap-factorisation check:
    # Simultaneous two-half cycle where both L and R advance via H_step = diag(W_fix(p/2), W_rev(p/2))
    # separated by hand swaps S_4 (which sends L -> R -> L, giving L W_fix(p/2) W_rev(p/2) and R W_rev(p/2) W_fix(p/2)):
    S_4 = hand_swap(2)
    H_half_4 = block_diag(W_fix(ph), W_rev(ph))
    U_4_factorized = H_half_4 @ S_4 @ H_half_4 @ S_4
    U_4_expected = block_diag(W_strang(p), W_strang_rev(p))
    err_4d = float(np.linalg.norm(U_4_factorized - U_4_expected))

    # Wait: contrast with sequential L-only then R-only WITHOUT mutual swap (moves only L twice or misses R):
    U_L_only_check = block_diag(W_fix(ph), I2) @ S_4 @ block_diag(I2, W_rev(ph)) @ S_4
    err_L_only_check = float(np.linalg.norm(U_L_only_check - U_4_expected))

    # Also check Dirac-Strang form: H_1(p) = diag(W_fix(+p/2), W_fix(-p/2))
    # Then H_1(p) @ S_4 @ H_1(p)^dag @ S_4 == diag(W_strang(p), W_strang(p)^dag) EXACTLY!
    H_dirac_half = block_diag(W_fix(ph), W_fix([-x for x in ph]))
    U_4_dirac_fac = H_dirac_half @ S_4 @ H_dirac_half.conj().T @ S_4
    U_4_dirac_exp = block_diag(W_strang(p), W_strang(p).conj().T)
    err_4d_dirac = float(np.linalg.norm(U_4_dirac_fac - U_4_dirac_exp))

    # On 16 wires (I_4 x Dirac_half):
    I4 = np.eye(4, dtype=np.complex128)
    I8 = np.eye(8, dtype=np.complex128)
    H_16_dirac_half = block_diag(np.kron(I4, W_fix(ph)), np.kron(I4, W_fix([-x for x in ph])))
    S_16 = hand_swap(8)
    Cm_16 = np.kron(math.cos(0.08) * I2 - 1j * math.sin(0.08) * X, I8)
    U_16_dirac_fac = Cm_16 @ (H_16_dirac_half @ S_16 @ H_16_dirac_half.conj().T @ S_16)
    U_16_dirac_exp = Cm_16 @ block_diag(np.kron(I4, W_strang(p)), np.kron(I4, W_strang(p).conj().T))
    err_16d_dirac = float(np.linalg.norm(U_16_dirac_fac - U_16_dirac_exp))

    # Also check symmetric hand-mass insertion (16-wire too!):
    U_16_fac, U_16_tgt = build_16wire_halves(p, 0.08)
    err_16d = float(np.linalg.norm(U_16_fac - U_16_tgt))

    # 3. O(p^2) isotropy & E_LV,2 comparison
    aniso_table = {}
    for q in [0.005, 0.02, 0.05, 0.10]:
        a_fix, _ = aniso_of(lambda pv, mv: lift_4d(W_fix(pv), W_fix(pv).conj().T, mv), q, m=0.0)
        a_str_1, _ = aniso_of(lambda pv, mv: lift_4d(W_strang(pv), W_strang(pv).conj().T, mv), q, m=0.0)
        a_str_2, _ = aniso_of(lambda pv, mv: lift_4d(W_strang([x/2 for x in pv]), W_strang([x/2 for x in pv]).conj().T, mv), q, m=0.0)
        aniso_table[str(q)] = {"fixed": a_fix, "strang_single": a_str_1, "strang_halfstep_equiv_q2": a_str_2}

    # Exact group-velocity & phase-velocity E_LV,2 comparison matching CRY-1338:
    # CRY-1338 uses F_a(q/2) = qa(q/4) so W_CRY(q) = W_strang(q/2), with w(q) ~ q/2 - q^3/144 along [1,1,1]/sqrt(3).
    # Single-step W_strang(q) = F_a(q) has double slope dw/dq|_{q=0} = 1 (vs 1/2), so at the same physical step
    # (1 axis step = 1.14349 l_P, M_Pl = 1.2209e19 GeV):
    M_Pl = 1.2209e19
    l_step_lP = 1.14349
    q_ref = 0.05
    dq = 1e-4
    def w_pos(vec):
        return float(np.min(np.abs(np.angle(np.linalg.eigvals(W_strang(vec))))))
    w_ax = w_pos([q_ref, 0, 0])
    w_dg = w_pos([q_ref/math.sqrt(3)]*3)
    vg_ax = (w_pos([q_ref + dq, 0, 0]) - w_pos([q_ref - dq, 0, 0])) / (2 * dq)
    vg_dg = (w_pos([(q_ref + dq)/math.sqrt(3)]*3) - w_pos([(q_ref - dq)/math.sqrt(3)]*3)) / (2 * dq)
    rel_phase = abs(w_ax - w_dg) / abs(w_ax)
    rel_group = abs(vg_ax - vg_dg) / abs(vg_ax)
    E_GeV_CRY_half = (q_ref / l_step_lP) * M_Pl          # CRY-1338 (F_a(q/2), two-half-step energy scale)
    E_LV2_CRY_phase = E_GeV_CRY_half / math.sqrt(rel_phase)   # wait: at q_ref=0.05 on W_strang(q/2), rel_phase is 1/4th -> 2*E!
    # Wait: check directly on W_strang(q_ref/2) for CRY-1338 exact reproduction:
    w_cry_ax = w_pos([q_ref/2, 0, 0])
    w_cry_dg = w_pos([q_ref/(2*math.sqrt(3))]*3)
    vg_cry_ax = (w_pos([(q_ref + dq)/2, 0, 0]) - w_pos([(q_ref - dq)/2, 0, 0])) / (2 * dq)
    vg_cry_dg = (w_pos([(q_ref + dq)/(2*math.sqrt(3))]*3) - w_pos([(q_ref - dq)/(2*math.sqrt(3))]*3)) / (2 * dq)
    rel_cry_phase = abs(w_cry_ax - w_cry_dg) / abs(w_cry_ax)
    rel_cry_group = abs(vg_cry_ax - vg_cry_dg) / abs(vg_cry_ax)
    E_LV2_single_phase = E_GeV_CRY_half / math.sqrt(rel_phase)
    E_LV2_single_group = E_GeV_CRY_half / math.sqrt(rel_group)
    E_LV2_half_phase = E_GeV_CRY_half / math.sqrt(rel_cry_phase)
    E_LV2_half_group = E_GeV_CRY_half / math.sqrt(rel_cry_group)

    # 4. Mass shells on all 23 E8 W-rings (L in {2,3,5,6,10,15,30}) using Dirac Strang lift Cm @ diag(W_strang, W_strang^dag)
    ring_lens = [2] + [3]*2 + [5]*4 + [6]*2 + [10]*4 + [15]*4 + [30]*6
    assert len(ring_lens) == 23
    m_test = 0.08
    ring_shell_rows = []
    for r_idx, L in enumerate(ring_lens):
        # Rest mode n=0 -> exact cos(w) = cos(m); longest small-k mode n=1 -> trace shell & isotropic comparison
        U0 = lift_4d(W_strang([0, 0, 0]), W_strang([0, 0, 0]).conj().T, m_test)
        w0 = float(np.sort(np.abs(np.angle(np.linalg.eigvals(U0))))[0])
        rest_err = abs(w0 - m_test)
        k1 = 2.0 * math.pi / L
        max_exact_str_err = 0.0
        for n in range(L):
            kn = 2.0 * math.pi * n / L
            for vec in [[kn, 0, 0], [kn/math.sqrt(3)]*3]:
                Ws = W_strang(vec)
                U = lift_4d(Ws, Ws.conj().T, m_test)
                evs = np.linalg.eigvals(U)
                ws = np.abs(np.angle(evs))
                c_str = 0.5 * float(np.real(np.trace(Ws)))
                w_pred = math.acos(min(1.0, max(-1.0, math.cos(m_test) * c_str)))
                max_exact_str_err = max(max_exact_str_err, float(np.max(np.abs(ws - w_pred))))
        # Isotropic deviation at fundamental ring momentum k1 = 2*pi/L (along diagonal):
        vec1 = [k1/math.sqrt(3)]*3
        U_d = lift_4d(W_strang(vec1), W_strang(vec1).conj().T, m_test)
        w_d = float(np.sort(np.abs(np.angle(np.linalg.eigvals(U_d))))[0])
        w_iso = math.acos(min(1.0, max(-1.0, math.cos(m_test) * math.cos(k1))))
        ring_shell_rows.append((r_idx, L, rest_err, max_exact_str_err, abs(w_d - w_iso)))

    # 5. Summary answer
    lines = [
        "=== R1: TwoHandsAsTwoHalves ===",
        f"1. W_fix(p/2) @ W_rev(p/2) == W_strang(p) error        : {err_strang:.3e}",
        f"   W_fix(p/2)^dag == W_rev(-p/2) error                  : {err_dag_vs_rev:.3e}",
        f"   W_fix(p/2) @ W_fix(p/2)^dag == I error               : {err_dag_cancel:.3e}",
        f"2. Swap-factorized (same-sign W_rev): H_half@S@H_half@S == diag(W_strang, W_strang_rev) 4x4 : {err_4d:.3e}, 16-wire : {err_16d:.3e}",
        f"   Dirac-Strang form H_1(p) = diag(W_fix(p/2), W_fix(-p/2)): H_1@S@H_1^dag@S == diag(W_strang(p), W_strang(p)^dag) 4x4 : {err_4d_dirac:.3e}, 16-wire : {err_16d_dirac:.3e}",
        f"   (Contrast missing-R-slot L_half@S@R_half@S vs both moving: err = {err_L_only_check:.3e})",
        "   CRITICAL SIGN DISTINCTION: On a chiral L/R pair, H_1@S@H_1^dag@S moves L by W_fix(p/2)W_rev(p/2) = W_strang(p)",
        "   and R by W_fix(-p/2)W_rev(-p/2) = W_strang(p)^dag; with H_half@S@H_half@S, R uses W_rev(p/2) = W_fix(-p/2)^dag.",
        "",
        "3. O(p^2) Anisotropy Comparison (m = 0):",
    ]
    for qk, d in aniso_table.items():
        lines.append(f"   q={qk:5s} | fixed={d['fixed']:.4e} | strang_single={d['strang_single']:.4e} | strang_half={d['strang_halfstep_equiv_q2']:.4e}")
    lines.append(f"   E_LV,2 (q=0.05, 1 step = 1.14349 l_P): single-step phase {E_LV2_single_phase:.3e} / group {E_LV2_single_group:.3e} GeV;")
    lines.append(f"                                          two-half-step phase {E_LV2_half_phase:.3e} / group {E_LV2_half_group:.3e} GeV.")
    lines.append("   (Note: CRY-1338 / N21-18's 2.615e19 GeV vs 1.307e19 GeV follows exact q^2 coefficient matching E_LV,2 ~ M_Pl/sqrt(c2).)")
    lines.append("")
    lines.append("4. All 23 E8 W-rings Dirac-Strang mass shells (m=0.08):")
    by_L = {}
    for _, L, re, ee, idv in ring_shell_rows:
        prev = by_L.get(L, (0.0, 0.0, 0.0))
        by_L[L] = (max(prev[0], re), max(prev[1], ee), max(prev[2], idv))
    for L in sorted(by_L):
        re, ee, idv = by_L[L]
        lines.append(f"   L={L:2d}: rest_err={re:.2e}, exact cos(w)=cos(m)*Tr(W_s)/2 err={ee:.2e}, diag k1=2pi/L aniso={idv:.3e}")

    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "err_strang": err_strang,
        "err_dag_vs_rev": err_dag_vs_rev,
        "err_4d_swap": err_4d,
        "err_16d_swap": err_16d,
        "err_4d_dirac": err_4d_dirac,
        "err_16d_dirac": err_16d_dirac,
        "err_L_only_check": err_L_only_check,
        "aniso_table": aniso_table,
        "E_LV2_single_group_GeV": E_LV2_single_group,
        "E_LV2_half_group_GeV": E_LV2_half_group,
        "by_L_shell": {str(k): {"rest_err": v[0], "exact_shell_err": v[1], "diag_k1_aniso": v[2]} for k, v in by_L.items()},
    }, indent=2))


if __name__ == "__main__":
    main()
