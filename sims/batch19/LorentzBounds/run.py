import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def symbolic_expansions():
    a, b, c, nu, eps = sp.symbols("a b c nu eps", real=True)
    # CRY-168: F_exact = cos(nu)*cos(a)*cos(b)*cos(c) - sin(nu)*sin(a)*sin(b)*sin(c)
    # Use exact Taylor inversion of 1 - cos(w) = u => w^2 = 2*u + u^2/3 + O(u^3) (since w^2 = x^2 => 2*(x^2/2 - x^4/24) + (x^2/2)^2/3 = x^2)
    F_exact = (
        sp.cos(nu * eps) * sp.cos(a * eps) * sp.cos(b * eps) * sp.cos(c * eps)
        - sp.sin(nu * eps) * sp.sin(a * eps) * sp.sin(b * eps) * sp.sin(c * eps)
    )
    u_ser = sp.series(1 - F_exact, eps, 0, 5).removeO()
    w2_poly = sp.series(2 * u_ser + (u_ser ** 2) / 3, eps, 0, 5).removeO()
    w2_exact = sp.expand(w2_poly.subs(eps, 1))
    expected_w2 = nu ** 2 + a ** 2 + b ** 2 + c ** 2 + 2 * a * b * c * nu - sp.Rational(1, 3) * (
        a ** 2 * b ** 2 + b ** 2 * c ** 2 + c ** 2 * a ** 2 + nu ** 2 * (a ** 2 + b ** 2 + c ** 2)
    )
    res_exact = sp.simplify(w2_exact - expected_w2)

    # Massless diagonal check: a = b = c = s / sqrt(3), nu = 0
    s = sp.symbols("s", positive=True)
    w2_diag = w2_exact.subs({a: s / sp.sqrt(3), b: s / sp.sqrt(3), c: s / sp.sqrt(3), nu: 0})
    w2_axis = w2_exact.subs({a: s, b: 0, c: 0, nu: 0})

    # QUA-127: single-handed fixed-order Weyl: r = cos(kx)*cos(ky)*cos(kz) + sin(kx)*sin(ky)*sin(kz)
    kx, ky, kz = sp.symbols("kx ky kz", real=True)
    r_weyl = sp.cos(kx * eps) * sp.cos(ky * eps) * sp.cos(kz * eps) + sp.sin(kx * eps) * sp.sin(ky * eps) * sp.sin(kz * eps)
    E2_weyl = sp.series(1 - r_weyl ** 2, eps, 0, 5).removeO().subs(eps, 1).expand()

    return {
        "w2_exact_CRY168": str(w2_exact),
        "residual_CRY168": str(res_exact),
        "w2_axis_massless": str(sp.simplify(w2_axis)),
        "w2_diag_massless": str(sp.simplify(w2_diag)),
        "E2_single_handed_QUA127": str(E2_weyl),
    }


def main():
    sym = symbolic_expansions()
    # Physical scales:
    # From CRY-582: 1 axis-step = l_P / 0.87452 = 1.14349 l_P (cube side a_cube = 2 * 1.14349 = 2.2870 l_P)
    step_in_lP = 1.14349
    M_Pl_GeV = 1.22089e19  # from memory

    # 1) CRY-168 massless dispersion along diagonal vs axis:
    # w^2 = s^2 - s^4/9 => w = s * (1 - s^2/18 + ...) => group velocity v_g = dw/ds = 1 - s^2/6
    # Since s = |a| = (1/2)|k| = (1/2) * (E * a_cube) = E * step_in_lP = 1.14349 * (E / M_Pl):
    # |v_g - 1| = (1/6) * (1.14349)^2 * (E / M_Pl)^2 = 0.21793 * (E / M_Pl)^2
    # In standard quadratic LIV convention |v - c|/c = (E / E_LV,2)^2 (or 3/2 * (E / E_LV,2)^2):
    coef_sym_quad = (step_in_lP ** 2) / 6.0  # 0.21793
    E_LV2_GeV = M_Pl_GeV / math.sqrt(coef_sym_quad)

    # 2) CRY-168 massive handed term 2*a*b*c*nu at a=b=c=s/sqrt(3):
    # Delta_4_handed = 2 / (3 sqrt(3)) * s^3 * nu = 0.3849 * s^3 * nu
    # Relative shift in w^2: 0.3849 * s^3 * nu / (nu^2 + s^2)

    # 3) QUA-127 single-handed fixed-order massless: E^2 = k^2 - 2 kx ky kz + O(k^4)
    # Along diagonal kx=ky=kz = k/sqrt(3): E^2 = k^2 - (2/(3 sqrt(3))) k^3 => E = k * (1 - k/(3 sqrt(3))) => v_g = 1 - 2/(3 sqrt(3)) k = 1 - 0.3849 k
    # Here in P1 units k_P = a_cube * E (or step * E depending on convention; using step = 1.1435 l_P):
    coef_weyl_lin = (2.0 / (3.0 * math.sqrt(3.0))) * step_in_lP
    E_LV1_weyl_GeV = M_Pl_GeV / coef_weyl_lin

    # Evaluate fractional |delta v / c| at reference astrophysical energies (TeV, 100 TeV, 1e19 eV = 10^10 GeV)
    energies_GeV = [1.0e3, 1.0e5, 1.0e10]
    table_rows = []
    for E_val in energies_GeV:
        s_val = step_in_lP * (E_val / M_Pl_GeV)
        dv_cry168 = coef_sym_quad * ((E_val / M_Pl_GeV) ** 2)
        dv_qua127 = coef_weyl_lin * (E_val / M_Pl_GeV)
        table_rows.append({
            "E_GeV": E_val,
            "s_lat": s_val,
            "dv_CRY168_O2": dv_cry168,
            "dv_QUA127_O1": dv_qua127,
        })

    # Numeric spot-check of exact acos(F) at s = 0.05 along axis vs (+diagonal) vs (-diagonal) at nu=0.05
    s0, nu0 = 0.05, 0.05
    d_val = s0 / math.sqrt(3.0)
    def exact_w(ax, ay, az, n):
        F = math.cos(n)*math.cos(ax)*math.cos(ay)*math.cos(az) - math.sin(n)*math.sin(ax)*math.sin(ay)*math.sin(az)
        return math.acos(F)
    w_ax = exact_w(s0, 0.0, 0.0, 0.0)
    w_dg = exact_w(d_val, d_val, d_val, 0.0)
    w_m_p = exact_w(d_val, d_val, d_val, nu0)
    w_m_m = exact_w(-d_val, d_val, d_val, nu0)

    lines = []
    lines.append("B7 LorentzBounds (Symbolic expansions + Planck scale CRY-582 comparison)")
    lines.append("=" * 76)
    lines.append(f"SymPy residual CRY-168 w^2 - (nu^2+a^2+b^2+c^2+Delta_4) = {sym['residual_CRY168']}")
    lines.append(f"  Axis massless w^2     = {sym['w2_axis_massless']}")
    lines.append(f"  Diagonal massless w^2 = {sym['w2_diag_massless']}")
    lines.append(f"  Single-handed E^2     = {sym['E2_single_handed_QUA127']}")
    lines.append(f"\nNumeric exact cos(w)=F spot-check (s={s0}):")
    lines.append(f"  nu=0: w_axis={w_ax:.12f}, w_diag={w_dg:.12f}, (w_diag^2 - w_ax^2)/s^4 = {(w_dg**2 - w_ax**2)/(s0**4):.6f} (pred -1/9 = -0.111111)")
    lines.append(f"  nu={nu0}: w(+diag)={w_m_p:.10f}, w(-diag)={w_m_m:.10f}, split = {w_m_p - w_m_m:.3e}")
    lines.append(f"\nPhysical units using CRY-582 (1 axis-step = {step_in_lP} l_P, M_Pl = {M_Pl_GeV:.5e} GeV [from memory]):")
    lines.append(f"  1) Symmetric rule in time (CRY-168, nu=0): zero O(E/E_P); leading O(E^2/E_P^2) diagonal shift |dv/c| = {coef_sym_quad:.4f} (E/M_Pl)^2 => E_LV,2 = {E_LV2_GeV:.3e} GeV")
    lines.append(f"  2) Single-handed Weyl (QUA-127, nu=0): linear O(E/E_P) along diagonal |dv/c| = {coef_weyl_lin:.4f} (E/M_Pl) => E_LV,1 = {E_LV1_weyl_GeV:.3e} GeV")
    lines.append(f"  3) Massive combined fixed-order step (CRY-1159): band splitting 0.04..0.31 |q|^2 in kinetic term => O(0.1) fractional anisotropy ALREADY at O(p^2) (zeroth order in E/E_P)!")
    lines.append("\nFractional speed deviation |dv/c| at benchmark energies:")
    for row in table_rows:
        lines.append(f"  E = {row['E_GeV']:.1e} GeV (s={row['s_lat']:.3e}): CRY-168 O(E^2) = {row['dv_CRY168_O2']:.3e} | QUA-127 O(E) = {row['dv_QUA127_O1']:.3e}")

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "symbolic": sym,
                "E_LV2_CRY168_GeV": E_LV2_GeV,
                "E_LV1_QUA127_GeV": E_LV1_weyl_GeV,
                "benchmarks": table_rows,
                "numeric_spot": {
                    "w_axis": w_ax,
                    "w_diag": w_dg,
                    "norm_quartic_diff": (w_dg ** 2 - w_ax ** 2) / (s0 ** 4),
                    "massive_diag_split": w_m_p - w_m_m,
                },
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
