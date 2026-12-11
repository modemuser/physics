#!/usr/bin/env python3
"""
Batch 23 — H3: TheClockFromTheRuler
Exact symbolic (SymPy) and numerical orbit/ray verification of 'the clock is the ruler read by a pair'
against ALL FOUR classical tests at once (Newton fall, redshift, light bending, Shapiro delay, perihelion):
  Model 1 ('one rule: ruler psi^2 = (1+u)^2, 1 place/tick'):
    body clock N_eff = 1/psi^2, light coordinate speed c* = 1/psi^2
    => ds^2 = -(1+u)^{-4} dt^2 + dx^2 (a_space = 1, b_time = 1/psi^2).
  Model 2 (Variant A: light sees psi^4 places, body clock 1/psi^2):
    => ds^2 = -(1+u)^{-4} dt^2 + (1+u)^4 dx^2.
  Model 3 (Variant B: both light and body see psi^4 places):
    => N_eff = 1/psi^4, c* = 1/psi^4.
  Model 4 (Two-rule isotropic Schwarzschild: N = (1-u)/(1+u), psi^2 = (1+u)^2):
    => ds^2 = -N^2 dt^2 + psi^4 dx^2.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def symbolic_ppn_analysis():
    u = sp.Symbol("u", real=True, positive=True)
    # 1. Exact comparison of clocks
    N_two = (1 - u) / (1 + u)
    N_pair = 1 / (1 + u) ** 2
    N_psi4 = 1 / (1 + u) ** 4
    diff_N = sp.simplify(N_pair - N_two)
    series_two = sp.series(N_two, u, 0, 5)
    series_pair = sp.series(N_pair, u, 0, 5)
    series_diff = sp.series(diff_N, u, 0, 5)

    # PPN parameters in isotropic-like coordinates u = M / (2 rho):
    # Note standard PPN in isotropic radial rho (U = M/rho = 2u):
    # g_tt = -(1 - 2 U + 2 beta U^2 + ...) = -(1 - 4 u + 8 beta u^2 + ...)
    # g_ij = (1 + 2 gamma U + ...) delta_ij = (1 + 4 gamma u + ...) delta_ij
    # Wait: with our Newton scale U_N = 2 u = M / rho, N_eff = 1 - alpha_N U_N + ...
    # If N_eff^2 = 1 - 2 alpha_N U_N + 2 beta_eff U_N^2 + ...:
    # Let's define U = M/r = 2u => u = U/2!
    U = sp.Symbol("U", real=True, positive=True)
    models = {
        "1_ruler_psi2_only": (1 / (1 + U / 2) ** 2, sp.Integer(1)),
        "2_light_psi4_body_psi2": (1 / (1 + U / 2) ** 2, (1 + U / 2) ** 4),
        "3_both_psi4": (1 / (1 + U / 2) ** 4, (1 + U / 2) ** 4),
        "4_two_rule_schwarzschild": ((1 - U / 2) / (1 + U / 2), (1 + U / 2) ** 4),
    }

    table = {}
    for name, (N_expr, g_rr_expr) in models.items():
        g_tt_abs = sp.series(N_expr ** 2, U, 0, 4)
        g_rr_ser = sp.series(g_rr_expr, U, 0, 4)
        # g_tt_abs = 1 - 2 * alpha_fall * U + 2 * beta_tilde * U^2 + O(U^3)
        c1_t = sp.simplify(g_tt_abs.coeff(U, 1))
        c2_t = sp.simplify(g_tt_abs.coeff(U, 2))
        c1_r = sp.simplify(g_rr_ser.coeff(U, 1))
        alpha_fall = sp.simplify(-c1_t / 2)  # Newton fall / redshift factor relative to 1
        # Effective PPN gamma (relative to alpha_fall=1): g_rr = 1 + 2 gamma U + ...
        gamma = sp.simplify(c1_r / 2)
        # Effective PPN beta: c2_t = 2 beta
        beta = sp.simplify(c2_t / 2)
        # Bending factor relative to Einstein (4 M / b): (alpha_fall + gamma) / 2
        bending_factor = sp.simplify((alpha_fall + gamma) / 2)
        shapiro_factor = sp.simplify((alpha_fall + gamma) / 2)
        # Perihelion precession factor relative to Einstein (6 pi G M / p) for alpha_fall = 1:
        # From relativistic orbit: d^2 w / d phi^2 + w = (alpha_fall M / L^2) * ...
        # Let's compute exact orbit coefficient directly from effective potential!
        # For ds^2 = -A(r) dt^2 + B(r) (dr^2 + r^2 dphi^2):
        # Conserved E = A(r) dt/dtau, L = B(r) r^2 dphi/dtau =>
        # (dr/dphi)^2 * B(r) / (r^4 B(r)^2) + 1 / (B(r) r^2) = E^2 / (A(r) L^2) - 1/L^2 ... wait:
        # Exact identity: (dw/dphi)^2 + w^2 = (B(w) / L^2) * (E^2 / A(w) - 1) where w = 1/r, U = M w!
        Uw = sp.Symbol("Uw", real=True, positive=True)
        A_w = N_expr.subs(U, Uw) ** 2
        B_w = g_rr_expr.subs(U, Uw)
        c2_orbit = sp.simplify(sp.series(B_w * (1 / A_w - 1), Uw, 0, 3).coeff(Uw, 2))
        perihelion_factor = sp.simplify(c2_orbit / (6 * alpha_fall))
        table[name] = {
            "g_tt_series": str(g_tt_abs),
            "g_rr_series": str(g_rr_ser),
            "fall_factor": float(alpha_fall),
            "redshift_factor": float(alpha_fall),
            "gamma": float(gamma),
            "beta": float(beta),
            "light_bending_factor": float(bending_factor),
            "shapiro_delay_factor": float(shapiro_factor),
            "perihelion_factor": float(perihelion_factor),
            "perihelion_exact_str": str(perihelion_factor),
        }

    return {
        "N_pair_minus_N_two": str(diff_N),
        "N_pair_minus_N_two_series": str(series_diff),
        "N_two_series": str(series_two),
        "N_pair_series": str(series_pair),
        "models": table,
    }


def numerical_verification():
    """Verify light bending and perihelion advance by direct numerical ODE/integral integration."""
    M = 1.0
    b = 1000.0  # weak-field impact parameter
    # Ray bending integral: delta_phi = 2 * int_{r_min}^inf dr / (r^2 sqrt(n(r)^2 / (n_min r_min)^2 - 1/r^2)) - pi
    # With n(r) = sqrt(g_rr / (-g_tt)) = sqrt(B(r)) / N(r):
    from scipy import integrate
    def integrate_bending(n_func):
        r_min = b
        for _ in range(15):
            r_min = b / n_func(r_min)
        def ig(t):
            u_v = 1.0 - t * t
            r = r_min / u_v
            nr = n_func(r)
            den = math.sqrt(max(1e-30, (nr * r_min) ** 2 - (b * u_v) ** 2))
            return 2.0 * t * b / den
        val, _ = integrate.quad(ig, 0.0, 1.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        return (2.0 * val - math.pi) / (4.0 * M / b)

    def integrate_perihelion(A_func, B_func, p_orb=2000.0, ecc=0.2):
        w1 = (1.0 - ecc) / p_orb
        w2 = (1.0 + ecc) / p_orb
        A1, B1 = A_func(w1), B_func(w1)
        A2, B2 = A_func(w2), B_func(w2)
        E2 = (w2 ** 2 * B1 - w1 ** 2 * B2) / (w2 ** 2 * B1 / A1 - w1 ** 2 * B2 / A2)
        L2 = B1 * (E2 / A1 - 1.0) / (w1 ** 2)
        k_pts = np.arange(1, 2001)
        thetas = -0.5 * math.pi + math.pi * (k_pts - 0.5) / 2000.0
        dth = math.pi / 2000.0
        ws = 0.5 * (w1 + w2) + 0.5 * (w2 - w1) * np.sin(thetas)
        Fw = np.array([(B_func(w) / L2) * (E2 / A_func(w) - 1.0) - w ** 2 for w in ws])
        dws_dth = 0.5 * (w2 - w1) * np.cos(thetas)
        phi_tot = 2.0 * float(np.sum(dws_dth / np.sqrt(Fw)) * dth)
        dphi = phi_tot - 2.0 * math.pi
        einstein_dphi = 6.0 * math.pi * M / p_orb
        return dphi / einstein_dphi

    models_num = {
        "1_ruler_psi2_only": (lambda r: (1 + M / (2 * r)) ** 2, lambda w: (1 + M * w / 2) ** (-4), lambda w: 1.0),
        "2_light_psi4_body_psi2": (lambda r: (1 + M / (2 * r)) ** 4, lambda w: (1 + M * w / 2) ** (-4), lambda w: (1 + M * w / 2) ** 4),
        "3_both_psi4": (lambda r: (1 + M / (2 * r)) ** 6, lambda w: (1 + M * w / 2) ** (-8), lambda w: (1 + M * w / 2) ** 4),
        "4_two_rule_schwarzschild": (lambda r: ((1 + M / (2 * r)) ** 3) / (1 - M / (2 * r)),
                                     lambda w: ((1 - M * w / 2) / (1 + M * w / 2)) ** 2, lambda w: (1 + M * w / 2) ** 4),
    }
    num_out = {}
    for name, (nf, Af, Bf) in models_num.items():
        num_out[name] = {
            "bending_vs_Einstein_b1000": integrate_bending(nf),
            "perihelion_vs_Einstein_p2000": integrate_perihelion(Af, Bf, p_orb=2000.0, ecc=0.2),
        }
    return num_out


def main():
    t0 = time.time()
    lines = ["=== H3: TheClockFromTheRuler ==="]
    sym = symbolic_ppn_analysis()
    num = numerical_verification()

    lines.append(f"\nClock comparison: 1/psi^2 - N = {sym['N_pair_minus_N_two']} = {sym['N_pair_minus_N_two_series']}")
    lines.append(f"  1/psi^2 = {sym['N_pair_series']}")
    lines.append(f"  N_two   = {sym['N_two_series']}")
    lines.append("\n--- Classical Tests Scoreboard (SymPy Exact + Numerical Integrals) ---")
    print("\n".join(lines))

    for name, m in sym["models"].items():
        n = num[name]
        l = (f"  {name:26s} | Fall={m['fall_factor']:.3f}, Redshift={m['redshift_factor']:.3f}, "
             f"Bend={m['light_bending_factor']:.3f} (num {n['bending_vs_Einstein_b1000']:.5f}), "
             f"Shapiro={m['shapiro_delay_factor']:.3f}, "
             f"Peri={m['perihelion_exact_str']}={m['perihelion_factor']:.4f} (num {n['perihelion_vs_Einstein_p2000']:.5f}) "
             f"[gamma={m['gamma']:.2f}, beta={m['beta']:.2f}]")
        print(l); lines.append(l)

    out = {"symbolic": sym, "numerical": num, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
