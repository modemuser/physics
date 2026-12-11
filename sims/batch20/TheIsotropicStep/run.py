import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def symbolic_strang_and_cry168():
    q0, q1, q2, m, eps = sp.symbols("q0 q1 q2 m eps", real=True)
    # 2x2 skew-adjoint Clifford generators G_a = -i * sigma_a (so G_a^2 = -I, G_a G_b = -eps_{abc} G_c)
    # Or use Pauli sigma matrices directly: F_a(x) = cos(x/2) I + i sin(x/2) sigma_a = exp(i (x/2) sigma_a)
    I2 = sp.eye(2)
    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    s3 = sp.Matrix([[1, 0], [0, -1]])

    def F(sig, ang):
        return sp.cos(ang / 2) * I2 + sp.I * sp.sin(ang / 2) * sig

    # 1) Fixed-order Weyl step A_L = F3(q2) F2(q1) F1(q0)
    U_fix_L = F(s3, eps * q2) * F(s2, eps * q1) * F(s1, eps * q0)
    tr_fix = sp.simplify(sp.trace(U_fix_L) / 2)
    # 1 - cos^2(w) = 1 - (tr/2)^2 for E^2 in QUA-127, or cos(w) = tr/2
    u_fix = sp.series(1 - tr_fix, eps, 0, 5).removeO()
    w2_fix = sp.expand(sp.series(2 * u_fix + (u_fix ** 2) / 3, eps, 0, 5).removeO().subs(eps, 1))

    # 2) Massive Dirac step coupling L and R hands with K = [[0, -I2], [I2, 0]]
    K = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])
    M_coup = sp.cos(m) * sp.eye(4) - sp.sin(m) * K

    U_fix_R = F(-s3, eps * q2) * F(-s2, eps * q1) * F(-s1, eps * q0)
    D_fix = M_coup * sp.diag(U_fix_L, U_fix_R)
    # Wait: symmetric Strang splitting on each hand:
    U_str_L = F(s1, eps * q0 / 2) * F(s2, eps * q1 / 2) * F(s3, eps * q2) * F(s2, eps * q1 / 2) * F(s1, eps * q0 / 2)
    U_str_R = F(-s1, eps * q0 / 2) * F(-s2, eps * q1 / 2) * F(-s3, eps * q2) * F(-s2, eps * q1 / 2) * F(-s1, eps * q0 / 2)
    tr_str = sp.simplify(sp.trace(U_str_L) / 2)
    u_str = sp.series(1 - tr_str, eps, 0, 5).removeO()
    w2_str = sp.expand(sp.series(2 * u_str + (u_str ** 2) / 3, eps, 0, 5).removeO().subs(eps, 1))

    # Massive Dirac trace / 4: cos(w) for D_str = M_coup * diag(U_str_L, U_str_R)
    D_str = M_coup * sp.diag(U_str_L, U_str_R)
    tr_D_fix = sp.simplify(sp.trace(D_fix) / 4)
    tr_D_str = sp.simplify(sp.trace(D_str) / 4)
    # Expand (tr(D)/4) up to O(eps^4): note at eps=0, tr/4 = cos(m)
    ser_D_fix = sp.expand(sp.series(tr_D_fix, eps, 0, 5).removeO().subs(eps, 1))
    ser_D_str = sp.expand(sp.series(tr_D_str, eps, 0, 5).removeO().subs(eps, 1))

    # Also evaluate exact CRY-168 rule-in-time F = cos(m) prod cos(q_a/2) - sin(m) prod sin(q_a/2)
    a, b, c = q0 / 2, q1 / 2, q2 / 2
    F_168 = (
        sp.cos(m) * sp.cos(eps * a) * sp.cos(eps * b) * sp.cos(eps * c)
        - sp.sin(m) * sp.sin(eps * a) * sp.sin(eps * b) * sp.sin(eps * c)
    )
    ser_168 = sp.expand(sp.series(F_168, eps, 0, 5).removeO().subs(eps, 1))

    return {
        "w2_massless_fixed": str(w2_fix),
        "w2_massless_strang": str(w2_str),
        "tr4_massive_fixed_O4": str(ser_D_fix),
        "tr4_massive_strang_O4": str(ser_D_str),
        "F_CRY168_O4": str(ser_168),
    }


def numeric_band_isotropy():
    """Evaluate exact 4x4 eigenfrequencies (and symmetric 8x8 parity-doubled CRY-168) across directions."""
    I2 = np.eye(2, dtype=complex)
    s1 = np.array([[0, 1], [1, 0]], dtype=complex)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    s3 = np.array([[1, 0], [0, -1]], dtype=complex)

    def F(sig, ang):
        return math.cos(0.5 * ang) * I2 + 1j * math.sin(0.5 * ang) * sig

    K = np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=complex)
    dirs = {
        "axis_[1,0,0]": np.array([1.0, 0.0, 0.0]),
        "fdiag_[1,1,0]": np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        "bdiag_[1,1,1]": np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
        "neg_bdiag_[-1,-1,-1]": np.array([-1.0, -1.0, -1.0]) / math.sqrt(3.0),
    }

    m = 0.05
    M_coup = math.cos(m) * np.eye(4, dtype=complex) - math.sin(m) * K

    def eval_eigs(mode: str, qvec: np.ndarray):
        q0, q1, q2 = float(qvec[0]), float(qvec[1]), float(qvec[2])
        if mode == "fixed":
            UL = F(s3, q2) @ F(s2, q1) @ F(s1, q0)
            UR = F(-s3, q2) @ F(-s2, q1) @ F(-s1, q0)
        elif mode == "strang":
            UL = F(s1, q0/2) @ F(s2, q1/2) @ F(s3, q2) @ F(s2, q1/2) @ F(s1, q0/2)
            UR = F(-s1, q0/2) @ F(-s2, q1/2) @ F(-s3, q2) @ F(-s2, q1/2) @ F(-s1, q0/2)
        elif mode == "exp_sym":
            # Exact U_0 = exp(i (q . sigma)/2)
            qn = math.sqrt(q0*q0 + q1*q1 + q2*q2)
            if qn < 1e-15:
                UL = I2.copy(); UR = I2.copy()
            else:
                q_sig = (q0 * s1 + q1 * s2 + q2 * s3) / qn
                UL = math.cos(0.5 * qn) * I2 + 1j * math.sin(0.5 * qn) * q_sig
                UR = math.cos(0.5 * qn) * I2 - 1j * math.sin(0.5 * qn) * q_sig
        else:
            raise ValueError(mode)
        D = M_coup @ np.block([[UL, np.zeros((2, 2), complex)], [np.zeros((2, 2), complex), UR]])
        ev = np.linalg.eigvals(D)
        angs = np.sort(np.abs(np.angle(ev)))  # positive frequency magnitudes (two degenerate pairs if isotropic)
        return angs

    rows = []
    q_mags = [0.005, 0.02, 0.05, 0.10]
    for mode in ("fixed", "strang", "exp_sym"):
        for qm in q_mags:
            w_by_dir = {dname: eval_eigs(mode, qm * dvec) for dname, dvec in dirs.items()}
            # Measure:
            # 1) single-direction band splitting |w_upper - w_lower| along [1,1,1]
            split_diag = float(np.max(w_by_dir["bdiag_[1,1,1]"]) - np.min(w_by_dir["bdiag_[1,1,1]"]))
            # 2) directional spread across all 4 directions in kinetic surplus (w^2 - m^2) / q^2
            k_effs = [(float(w[0]) ** 2 - m ** 2) / (qm ** 2) for w in w_by_dir.values()]
            k_eff_hi = [(float(w[-1]) ** 2 - m ** 2) / (qm ** 2) for w in w_by_dir.values()]
            all_k = k_effs + k_eff_hi
            aniso_Op2 = float(max(all_k) - min(all_k)) / 0.25  # fractional relative to isotropic c^2 = 1/4!
            # 3) rest-mass single-valuedness at q=0: check eigenvalues at q=0
            rows.append({
                "mode": mode,
                "m": m,
                "q_mag": qm,
                "split_diag": split_diag,
                "k_eff_min": float(min(all_k)),
                "k_eff_max": float(max(all_k)),
                "rel_Op2_anisotropy": aniso_Op2,
            })

    # Planck-scale E_LV,2 from CRY-582 (1 axis step = 1.14349 l_P, M_Pl = 1.22089e19 GeV)
    # For massless Strang (q0=q1=q2=q/sqrt(3)): w^2 = (q^2/4) * (1 - c4 q^2) -> measure exact w^2(axis) - w^2(diag) at q=0.05
    step_lP = 1.14349
    M_Pl_GeV = 1.22089e19
    qm0 = 0.05
    # Massless m=0 test for Strang vs fixed:
    M0 = np.eye(4, dtype=complex)
    def eval_m0(mode, qv):
        q0, q1, q2 = qv
        if mode == "strang":
            UL = F(s1, q0/2) @ F(s2, q1/2) @ F(s3, q2) @ F(s2, q1/2) @ F(s1, q0/2)
        elif mode == "fixed":
            UL = F(s3, q2) @ F(s2, q1) @ F(s1, q0)
        else:
            qn = math.sqrt(q0*q0 + q1*q1 + q2*q2)
            q_sig = (q0*s1 + q1*s2 + q2*s3) / qn
            UL = math.cos(0.5*qn)*I2 + 1j*math.sin(0.5*qn)*q_sig
        return float(np.max(np.abs(np.angle(np.linalg.eigvals(UL)))))

    w_ax_s = eval_m0("strang", qm0 * dirs["axis_[1,0,0]"])
    w_dg_s = eval_m0("strang", qm0 * dirs["bdiag_[1,1,1]"])
    w_fx_p = eval_m0("fixed", qm0 * dirs["bdiag_[1,1,1]"])
    w_fx_m = eval_m0("fixed", qm0 * dirs["neg_bdiag_[-1,-1,-1]"])
    # Check Strang O(q^4) coefficient: c_str = (w_dg_s^2 - w_ax_s^2) / ((qm0/2)^4)
    # Wait: speed along axis is 1/2 in lattice units (w = q/2), so s = q/2 = E * step_lP!
    s_lat = 0.5 * qm0
    c4_str = abs((w_dg_s ** 2 - w_ax_s ** 2) / (s_lat ** 4))
    # w^2 = s^2 (1 +- c4 s^2) => v_g = 1 +- (3/2) c4 s^2 => |dv/c| = (3/2) c4 step_lP^2 (E/M_Pl)^2
    coef_str_O2 = 1.5 * c4_str * (step_lP ** 2)
    E_LV2_str = M_Pl_GeV / math.sqrt(coef_str_O2)

    return rows, {
        "m0_q0.05_w_axis_strang": w_ax_s,
        "m0_q0.05_w_diag_strang": w_dg_s,
        "c4_strang": c4_str,
        "coef_dv_O2_strang": coef_str_O2,
        "E_LV2_strang_GeV": E_LV2_str,
        "m0_q0.05_fixed_pos_diag": w_fx_p,
        "m0_q0.05_fixed_neg_diag": w_fx_m,
    }


def main():
    sym = symbolic_strang_and_cry168()
    rows, lv = numeric_band_isotropy()

    lines = [
        "J5 TheIsotropicStep (Fixed-order F2 F1 F0 vs Symmetric Strang Splitting)",
        "=" * 82,
        "1) Exact SymPy expansions (half-angle s_a = q_a/2):",
        f"   Fixed massless w^2(F2 F1 F0)   = {sym['w2_massless_fixed']}",
        f"   Strang massless w^2(F0/2..F0/2) = {sym['w2_massless_strang']}",
        f"   Fixed massive tr(D)/4 O(q^4)    = {sym['tr4_massive_fixed_O4']}",
        f"   Strang massive tr(D)/4 O(q^4)   = {sym['tr4_massive_strang_O4']}",
        f"   CRY-168 F O(q^4)                = {sym['F_CRY168_O4']}",
        "",
        "2) Numeric Dirac dispersion isotropy across [1,0,0], [1,1,0], [1,1,1], [-1,-1,-1] (m=0.05):",
        "   mode      q_mag    diag_split     k_eff_min     k_eff_max     rel_O(p^2)_aniso",
    ]
    for r in rows:
        lines.append(
            f"   {r['mode']:8s}  {r['q_mag']:5.3f}   {r['split_diag']:11.3e}   {r['k_eff_min']:11.8f}   {r['k_eff_max']:11.8f}   {r['rel_Op2_anisotropy']:14.3e}"
        )

    lines.extend([
        "",
        "3) Planck-scale LIV check (m=0, q=0.05, CRY-582: 1 step = 1.14349 l_P, M_Pl = 1.22089e19 GeV):",
        f"   Fixed order [1,1,1] vs [-1,-1,-1] w: {lv['m0_q0.05_fixed_pos_diag']:.8f} vs {lv['m0_q0.05_fixed_neg_diag']:.8f} (O(E/M_Pl) linear asymmetry!)",
        f"   Strang axis vs [1,1,1] w:            {lv['m0_q0.05_w_axis_strang']:.10f} vs {lv['m0_q0.05_w_diag_strang']:.10f}",
        f"   Strang O(s^4) coeff c4 = {lv['c4_strang']:.6f} => |dv/c| = {lv['coef_dv_O2_strang']:.4f} (E/M_Pl)^2 => E_LV,2 = {lv['E_LV2_strang_GeV']:.3e} GeV",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"symbolic": sym, "rows": rows, "liv": lv}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
