import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def t_light_over_M(phi: float) -> float:
    one_minus_e4 = -math.expm1(-4.0 * phi)
    return 8.0 * phi + 2.0 * math.log(one_minus_e4) - 2.0 / one_minus_e4


def tau_freefall_over_M(R_over_M: float) -> float:
    """Proper time elapsed from R_start/M down to R/M (v_inf = 0 radial plunge)."""
    return (4.0 / 3.0) * ((R_over_M / 2.0) ** 1.5 - 1.0)


def main():
    M = 1.0
    u0 = 0.2
    phi0 = math.atanh(u0)
    R0 = 2.0 / (-math.expm1(-4.0 * phi0))
    t0 = t_light_over_M(phi0)

    B_vals = [30, 100, 10**4, 10**10]
    E_vals = [0.01, 0.10, 1.00]

    lines = [
        "K2 ThePitchOfTheCoil (Coil pitch dphi/dbeta & total turns to pole: light ray vs free fall)",
        "=" * 92,
        f"Start: u_0 = {u0}, rho_0 = 2.50 M, R_0 = {R0:.4f} M, phi_0 = {phi0:.5f}",
        "",
        "1) Ingoing radial light ray (phase beta_t = E_inf * t): pitch dphi/dbeta_t = (1 - e^{-4phi})^2 / (8 M E_inf)",
        "   At phi -> +inf: dphi/dbeta_t -> 1 / (8 M E_inf) = const (logarithmic spiral in H5 z_lam = tan(lam) e^{i beta})",
    ]

    light_rows = []
    for B in B_vals:
        phi1 = 0.5 * math.log(B - 1)
        one_m_e4 = -math.expm1(-4.0 * phi1)
        dt_M = t_light_over_M(phi1) - t0
        R1 = 2.0 / one_m_e4
        R1_sub_2 = 2.0 * math.exp(-4.0 * phi1) / one_m_e4
        for Em in E_vals:
            turns = Em * dt_M / (2.0 * math.pi)
            pitch_asymp = 1.0 / (8.0 * Em)
            pitch_at_0 = ((-math.expm1(-4.0 * phi0)) ** 2) / (8.0 * Em)
            pitch_at_1 = (one_m_e4 ** 2) / (8.0 * Em)
            light_rows.append({
                "B": B, "phi1": phi1, "R1_sub_2M": R1_sub_2, "Em": Em,
                "dt_over_M": dt_M, "turns": turns,
                "pitch_0": pitch_at_0, "pitch_1": pitch_at_1, "pitch_asymp": pitch_asymp,
            })
            if Em == 0.10:
                lines.append(
                    f"   B={B:<10d} (phi1={phi1:6.3f}, R1-2M={R1_sub_2:.3e}M): dt={dt_M:6.2f}M | "
                    f"at Em=0.1: turns={turns:6.3f}, pitch(phi0->phi1)={pitch_at_0:.3f}->{pitch_at_1:.3f} (asymp {pitch_asymp:.3f})"
                )

    lines.extend([
        "",
        "2) Freely falling body from rest at infinity (E_inf = m_0, M*m_0 = 0.10): proper phase beta_tau = m_0 * tau vs far beta_t",
        "   Exact proper pitch: dphi / d(m_0 tau) = (1 / (8 M m_0)) (2M/R)^{5/2} / (1 - 2M/R) ~ (1 / (8 M m_0)) e^{+4 phi}",
        "   Exact far pitch:    dphi / d(m_0 t)   = (1 / (8 M m_0)) (2M/R)^{5/2}             -> 1 / (8 M m_0)",
    ])

    ff_rows = []
    tau_total_to_pole = (4.0 / 3.0) * (((R0 / 2.0) ** 1.5) - 1.0)
    m0 = 0.10
    turns_proper_pole = m0 * tau_total_to_pole / (2.0 * math.pi)
    for B in B_vals:
        phi1 = 0.5 * math.log(B - 1)
        one_m_e4 = -math.expm1(-4.0 * phi1)
        R1 = 2.0 / one_m_e4
        tau_B = (4.0 / 3.0) * (((R0 / 2.0) ** 1.5) - ((R1 / 2.0) ** 1.5))
        x_lo = math.log(2.0) - 4.0 * phi1 - math.log(one_m_e4)
        x_hi = math.log(R0 - 2.0)
        n_grid = 20000
        dx = (x_hi - x_lo) / n_grid
        t_ff = 0.0
        for i in range(n_grid + 1):
            w = 0.5 if (i == 0 or i == n_grid) else 1.0
            Rv = 2.0 + math.exp(x_lo + i * dx)
            t_ff += w * Rv * math.sqrt(Rv / 2.0) * dx
        pitch_prop_1 = (1.0 / (8.0 * m0)) * (one_m_e4 ** 2.5) * math.exp(4.0 * phi1)
        pitch_far_1 = (1.0 / (8.0 * m0)) * (one_m_e4 ** 2.5)
        ff_rows.append({
            "B": B, "phi1": phi1, "tau_to_B_over_M": tau_B, "turns_proper": m0 * tau_B / (2.0 * math.pi),
            "t_ff_over_M": t_ff, "turns_far": m0 * t_ff / (2.0 * math.pi),
            "pitch_proper_at_phi1": pitch_prop_1, "pitch_far_at_phi1": pitch_far_1,
        })
        lines.append(
            f"   B={B:<10d} (phi1={phi1:6.3f}): tau={tau_B:.4f}M (turns_prop={m0*tau_B/(2*math.pi):.4f}) | "
            f"t_ff={t_ff:6.2f}M (turns_far={m0*t_ff/(2*math.pi):.3f}) | "
            f"pitch_prop={pitch_prop_1:9.3e}, pitch_far={pitch_far_1:.3f}"
        )
    lines.append(f"   Free-fall proper limit at pole (B -> inf): tau_pole = {tau_total_to_pole:.4f} M, total proper coil turns = {turns_proper_pole:.4f} (FINITE!).")

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"light_rows": light_rows, "freefall_rows": ff_rows, "tau_pole": tau_total_to_pole, "turns_proper_pole": turns_proper_pole}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
