#!/usr/bin/env python3
"""
W3 TheStepOnTheChart:
Symbolic (SymPy) + discrete numerical verification of the two-rules walk
on the tortoise/conformal chart (x_*, t) in 1+1D and the 3D curvature obstruction.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def sympy_chart_derivation():
    u, M, r = sp.symbols("u M r", positive=True)
    x, y, z = sp.symbols("x y z", real=True)

    N = (1 - u) / (1 + u)
    psi = 1 + u
    n_opt = sp.simplify(psi ** 2 / N)  # (1+u)^3 / (1-u)
    n_series = sp.series(n_opt, u, 0, 5)
    sigma = sp.log(n_opt)
    sigma_series = sp.series(sigma, u, 0, 5)

    # 3D Optical metric g_ij = n(r)^2 * delta_ij, u = M / (2*R), R = sqrt(x^2+y^2+z^2)
    R_sym = sp.sqrt(x ** 2 + y ** 2 + z ** 2)
    u_xyz = M / (2 * R_sym)
    sig_xyz = sp.log((1 + u_xyz) ** 3 / (1 - u_xyz))
    # Exact 3D Ricci tensor for g_ij = exp(2*sigma) * delta_ij (in d=3):
    # R_{ij} = - (d-2)*(sig_{;ij} - sig_i sig_j) - delta_{ij} * (lap(sig) + (d-2)|grad sig|^2)
    # Here d = 3 => d - 2 = 1:
    # R_{ij} = - (sig_{ij} - sig_i sig_j) - delta_{ij} * (lap(sig) + |grad sig|^2)
    coords = (x, y, z)
    gsig = [sp.diff(sig_xyz, c) for c in coords]
    grad_sq = sum(g ** 2 for g in gsig)
    hess = [[sp.diff(gsig[i], coords[j]) for j in range(3)] for i in range(3)]
    lap = sum(hess[i][i] for i in range(3))

    Ric = [[sp.simplify(-(hess[i][j] - gsig[i] * gsig[j]) - (1 if i == j else 0) * (lap + grad_sq))
            for j in range(3)] for i in range(3)]
    # Evaluate on axis (x=r, y=0, z=0) in series of M/r
    Ric_on_axis = [[sp.series(Ric[i][j].subs({x: r, y: 0, z: 0}), M, 0, 3) for j in range(3)] for i in range(3)]
    # Optical Ricci scalar g^{ij} R_{ij} = n^{-2} sum_i R_{ii}
    R_scalar_axis = sp.series((sum(Ric[i][i] for i in range(3)) / (n_opt.subs(u, M / (2 * r)) ** 2)).subs({x: r, y: 0, z: 0}), M, 0, 4)

    # 1+1D radial chart Jacobian dx_* / dx = psi^2 / N: conformal factor sqrt(N) -> 1+1D Dirac check
    # Under conformal metric g_{mu nu} = N(x)^2 eta_{mu nu}:
    # In 1+1D, sqrt(-g) = N^2, vierbein e_a^mu = N^{-1} delta_a^mu,
    # spin connection omega_mu^{01} contributes (1/2) N^{-1} gamma^a (d_a ln N) gamma_5? Let's verify exact cancellation:
    # (i gamma^a e_a^mu D_mu - m) psi = N^{-3/2} [ i gamma^a d_a - m N ] (N^{1/2} psi)
    fN = sp.Function("N")(sp.Symbol("t_or_x"))
    psi_t = sp.Function("psit")(sp.Symbol("xstar"))
    xstar = sp.Symbol("xstar")
    Nx = sp.Function("Nx")(xstar)
    # Check identity: (1/Nx) * (d/dxstar + 1/2 (Nx'/Nx)) (Nx^(-1/2) psi_t(xstar)) == Nx^(-3/2) d/dxstar psi_t(xstar)
    lhs = (1 / Nx) * (sp.diff(Nx ** (-sp.Rational(1, 2)) * psi_t, xstar) + sp.Rational(1, 2) * (sp.diff(Nx, xstar) / Nx) * Nx ** (-sp.Rational(1, 2)) * psi_t)
    rhs = Nx ** (-sp.Rational(3, 2)) * sp.diff(psi_t, xstar)
    dirac_1d_diff = sp.simplify(lhs - rhs)

    # Full 4D Schwarzschild Ricci / Kretschmann vs optical metric check:
    # In Schwarzschild, lapse N = (1-u)/(1+u), space psi^4 -> conformal factor of static space = psi^2/N.
    # For m > 0: E = N sqrt(m^2 + p^2 / psi^4) = sqrt( (m N)^2 + (N/psi^2)^2 p^2 )
    # In chart dx_* = (psi^2 / N) dx => p_* = (N / psi^2) p => E = sqrt( (m N(x_*))^2 + p_*^2 ) !
    return {
        "n_opt": str(n_opt),
        "n_opt_series": str(n_series),
        "sigma_series": str(sigma_series),
        "dirac_1d_conformal_residual": str(dirac_1d_diff),
        "Ric_opt_xx_axis": str(Ric_on_axis[0][0]),
        "Ric_opt_yy_axis": str(Ric_on_axis[1][1]),
        "Ric_opt_scalar_axis": str(R_scalar_axis),
    }


def step_uniform_dirac_1d(psi, m_arr):
    """1D Dirac walk with site-dependent or constant mass angle m_arr[j]."""
    N = psi.shape[0]
    cm = np.cos(m_arr)
    sm = 1j * np.sin(m_arr)
    p0 = cm * psi[:, 0] + sm * psi[:, 1]
    p1 = sm * psi[:, 0] + cm * psi[:, 1]
    out = np.empty_like(psi)
    out[:, 0] = np.roll(p0, +1)
    out[:, 1] = np.roll(p1, -1)
    return out


def numerical_chart_test_1d():
    """
    Test 1D walk in uniform chart coordinate x_*:
      1) m = 0 (light): strictly free walk c_* = 1.000000 in x_*.
      2) m = const uniform on chart x_* (NO N(x_*) in mass): NO gravitational fall!
      3) m(x_*) = m_0 * N(x_*) on chart x_* (conformal breaking ONLY by m N):
         reproduces gravitational fall law v^2 = 1 - sin^2(m_0 N) / sin^2(m_0 N_0) ~ 1 - (N/N_0)^2!
    """
    L = 2000
    M = 5.0
    dx_star = 0.25
    x_phys = np.zeros(L)
    x_phys[0] = 25.0
    for j in range(1, L):
        u_cur = min(M / (2.0 * x_phys[j - 1]), 0.45)
        N_c = (1.0 - u_cur) / (1.0 + u_cur)
        psi_c = 1.0 + u_cur
        x_phys[j] = x_phys[j - 1] + dx_star * (N_c / (psi_c ** 2))

    j0 = 600
    x0 = x_phys[j0]
    u0 = M / (2.0 * x0)
    N0 = (1.0 - u0) / (1.0 + u0)

    # 1) Massless packet on chart x_*
    j_idx = np.arange(L, dtype=float)
    psi_light = np.zeros((L, 2), dtype=np.complex128)
    amp_l = np.exp(-((j_idx - j0) ** 2) / (4.0 * 16.0 ** 2)) * np.exp(1j * 0.2 * (j_idx - j0))
    psi_light[:, 0] = amp_l
    psi_light /= np.sqrt(np.sum(np.abs(psi_light) ** 2))
    n_steps_l = 400
    m_zero = np.zeros(L)
    for _ in range(n_steps_l):
        psi_light = step_uniform_dirac_1d(psi_light, m_zero)
    prob_l = np.sum(np.abs(psi_light) ** 2, axis=1)
    dj_l = float(np.sum(prob_l * j_idx)) - j0
    c_star = dj_l / n_steps_l

    j_end_l = int(round(j0 + dj_l))
    x_end_l = x_phys[j_end_l]
    u_end_l = M / (2.0 * x_end_l)
    N_end_l = (1.0 - u_end_l) / (1.0 + u_end_l)
    dx_dt_phys = (x_phys[j_end_l + 1] - x_phys[j_end_l - 1]) / (2.0 * dx_star) * c_star
    ratio_N_psi2 = dx_dt_phys / (N_end_l / ((1.0 + u_end_l) ** 2))

    # 2) Massive uniform-mass (no N in m) vs conformal-breaking mass m * N(x_*)
    m0 = 0.25
    u_all = M / (2.0 * x_phys)
    N_all = (1.0 - u_all) / (1.0 + u_all)
    m_const = np.full(L, m0 * dx_star)
    m_conf = (m0 * dx_star) * N_all

    def run_massive(m_prof, is_conf, n_steps=500):
        psi = np.zeros((L, 2), dtype=np.complex128)
        env = np.exp(-((j_idx - j0) ** 2) / (4.0 * 24.0 ** 2))
        psi[:, 0] = env / math.sqrt(2.0)
        psi[:, 1] = env / math.sqrt(2.0)
        psi /= np.sqrt(np.sum(np.abs(psi) ** 2))
        for _ in range(n_steps):
            psi = step_uniform_dirac_1d(psi, m_prof)
        # Measure time-averaged velocity over 40 steps to eliminate single-step Zitterbewegung beat
        jm0 = float(np.sum(np.sum(np.abs(psi) ** 2, axis=1) * j_idx))
        for _ in range(40):
            psi = step_uniform_dirac_1d(psi, m_prof)
        prob = np.sum(np.abs(psi) ** 2, axis=1)
        jm = float(np.sum(prob * j_idx))
        xm = float(np.sum(prob * x_phys))
        v_star = (jm - jm0) / 40.0
        # Midpoint velocity over [jm0, jm] corresponds to midpoint N:
        um = M / (2.0 * xm)
        Nm = (1.0 - um) / (1.0 + um)
        v2_pred = 0.0
        if is_conf and Nm < N0:
            v2_pred = max(0.0, 1.0 - (math.sin(m0 * dx_star * Nm) / math.sin(m0 * dx_star * N0)) ** 2)
        return {
            "dj": jm - j0,
            "dx_phys": xm - x0,
            "x_end": xm,
            "N_end": Nm,
            "v_star": v_star,
            "v2_walk": v_star ** 2,
            "v2_pred_1_minus_N2_N02": v2_pred,
        }

    res_const = run_massive(m_const, is_conf=False)
    res_conf = run_massive(m_conf, is_conf=True)

    return {
        "light_chart_speed_c_star": c_star,
        "light_phys_ratio_to_N_div_psi2": ratio_N_psi2,
        "massive_uniform_on_chart": res_const,
        "massive_m_times_N_on_chart": res_conf,
    }


def main():
    t0 = time.time()
    sym = sympy_chart_derivation()
    num = numerical_chart_test_1d()
    out = {"sympy": sym, "numerical_1d": num, "elapsed_s": time.time() - t0}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    mc = num["massive_uniform_on_chart"]
    mn = num["massive_m_times_N_on_chart"]
    txt = "\n".join([
        "=== 1. SYMPY CONFORMAL CHART (x_*, t) ===",
        f"  Optical refractive index n(u) = psi^2/N = {sym['n_opt']}",
        f"  Series n(u)    = {sym['n_opt_series']}",
        f"  Series ln n(u) = {sym['sigma_series']}",
        f"  1+1D Dirac conformal rescaling (N^(1/2) psi) residual = {sym['dirac_1d_conformal_residual']}",
        f"  3D optical Ricci R_xx on axis (x=r, y=z=0) = {sym['Ric_opt_xx_axis']}",
        f"  3D optical Ricci R_yy on axis (x=r, y=z=0) = {sym['Ric_opt_yy_axis']}",
        f"  3D optical Ricci scalar R_opt              = {sym['Ric_opt_scalar_axis']}",
        "",
        "=== 2. 1D UNIFORM WALK ON CHART (x_*, t) ===",
        f"  Light (m=0)    : c_star = {num['light_chart_speed_c_star']:.8f}, (dx/dt)/(N/psi^2) = {num['light_phys_ratio_to_N_div_psi2']:.6f}",
        f"  Mass m const   : dj={mc['dj']:+.4e}, dx={mc['dx_phys']:+.4e}, v^2={mc['v2_walk']:.3e} (pred=0)",
        f"  Mass m * N(x_*): dj={mn['dj']:+.2f}, dx={mn['dx_phys']:+.2f}, x_end={mn['x_end']:.3f}, v^2={mn['v2_walk']:.6f} vs pred (1-(N/N0)^2)={mn['v2_pred_1_minus_N2_N02']:.6f}",
        f"\nElapsed: {out['elapsed_s']:.2f}s",
    ]) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
