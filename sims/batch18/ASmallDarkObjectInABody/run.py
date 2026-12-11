"""B10 ASmallDarkObjectInABody: smallest dark object, central PBH in uniform body/Earth, Lane-Emden n=1.5, 3."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt
import numpy as np

OUT = {}

# ---- (a) Smallest dark object in lattice units and Planck masses ----
# CRY-582 bound: axis step s >= 1.14349 l_P, cube side a = 2*s >= 2.28698 l_P
s_bound = 1.14349
a_bound = 2.0 * s_bound
ell_over_a = sqrt(3.0) / 2.0
place_over_a = ell_over_a / 4.0  # coordinate thickness of 1 proper place at psi = 2

print("=== (a) Smallest dark object (G = hbar = c = 1 -> M_Pl = l_P) ===")
smallest_cases = []
for name, M_over_a in [
    ("rho_lim = M/2 = 1 place at u->1 (ell/4)", 2.0 * place_over_a),
    ("rho_lim = M/2 = 1 axis step (s = a/2)", 1.0),
    ("rho_lim = M/2 = 1 BCC link (ell = sqrt3*a/2)", 2.0 * ell_over_a),
    ("rho_lim = M/2 = 1 cube side (a)", 2.0),
    ("Areal R_lim = 2M = 1 BCC link (ell)", 0.5 * ell_over_a),
    ("B5(c) E12 equality kappa = ln(lambda_12)", 1.077177),
]:
    M_min_Pl = M_over_a * a_bound
    smallest_cases.append({"criterion": name, "M_over_a": M_over_a, "M_min_MPl_bound": M_min_Pl})
    print(f"  {name:46s} | M/a = {M_over_a:.5f} | M_min >= {M_min_Pl:.5f} M_Pl")
OUT["part_a_smallest"] = smallest_cases

# ---- (b) Small dark object m_bh at centre of uniform body (M, R) ----
# Earth constants (known, from memory, SI)
G_SI = 6.67430e-11
c_SI = 2.99792458e8
hbar_SI = 1.054571817e-34
M_earth = 5.9722e24
R_earth = 6.371e6
rho_earth = M_earth / ((4.0 / 3.0) * pi * R_earth**3)  # 5513.5 kg/m^3
t_P = math.sqrt(hbar_SI * G_SI / c_SI**5)               # Planck time ~ 5.391e-44 s
l_P = c_SI * t_P                                        # Planck length ~ 1.616e-35 m
M_Pl_kg = math.sqrt(hbar_SI * c_SI / G_SI)              # Planck mass ~ 2.176e-8 kg

# Earth central excess u_earth(0) = 3 G M / (4 R c^2)
u_earth_0 = 3.0 * G_SI * M_earth / (4.0 * R_earth * c_SI**2)
# Check against (G M / R c^2)
compact_earth = G_SI * M_earth / (R_earth * c_SI**2)

print("\n=== (b) Small dark object of mass m_bh at centre of Earth (known, from memory constants) ===")
print(f"  Earth compactness GM/(R c^2) = {compact_earth:.4e}, central u_earth(0) = {u_earth_0:.4e}")
print("  1. Coherent massive matter (B6 reflection): turns back at u_turn = 1 - 2m/pi before reaching rho_1.")
print("     For m_e/M_Pl = 4.185e-23 and any m_bh >= 1e3 M_Pl (macroscopic PBH), s_turn >> 1 lattice place -> NO growth from coherent matter.")
print("  2. Hypothetical maximal geometric capture (A_cap = 16 pi r_g^2 at v=c, r_g = G m_bh/c^2):")
print("     dm_bh/dt = 16 pi G^2 rho_0 m_bh^2 / c^3  =>  tau_grow = c^3 / (16 pi G^2 rho_0 m_bh)")

earth_cases = []
for m_kg in (1.0, 1e6, 1e12, 1e15):
    r_lim_m = G_SI * m_kg / (2.0 * c_SI**2)  # isotropic M/2
    r_areal_m = 2.0 * G_SI * m_kg / c_SI**2
    # Shell radius with B=30 (guide) and B=beta*(m_bh/m_Pl)/a_bound:
    B_est = (8.0 / sqrt(3.0)) * (m_kg / M_Pl_kg) / a_bound
    r_shell_m = r_lim_m / (1.0 - 2.0 / max(4.0, B_est) - u_earth_0)
    tau_s = (c_SI**3) / (16.0 * pi * (G_SI**2) * rho_earth * m_kg)
    tau_ticks = tau_s / t_P
    tau_yr = tau_s / (365.25 * 86400.0)
    earth_cases.append({
        "m_bh_kg": m_kg, "rho_lim_m": r_lim_m, "R_areal_m": r_areal_m,
        "r_shell_m": r_shell_m, "tau_grow_s": tau_s, "tau_grow_yr": tau_yr, "tau_grow_ticks": tau_ticks
    })
    print(f"    m_bh={m_kg:7.1e} kg | R_areal={r_areal_m:9.3e} m | tau_grow = {tau_s:9.3e} s ({tau_yr:9.3e} yr, {tau_ticks:9.3e} ticks)")

OUT["part_b_earth"] = {
    "u_earth_0": u_earth_0,
    "compactness_GM_Rc2": compact_earth,
    "rho_earth_mean": rho_earth,
    "cases": earth_cases,
}

# ---- (c) Self-gravity criticality u(0) = (1/2) integral dm/r for uniform & Lane-Emden n=1.5, 3 ----
def solve_lane_emden(n, h=1e-4, xi_max=15.0):
    """Integrate theta'' + (2/xi) theta' + theta^n = 0 from xi=0 via RK4 until theta crosses 0."""
    # Near xi = 0: theta(h) = 1 - h^2/6 + n h^4/120, theta'(h) = -h/3 + n h^3/30
    xi = h
    th = 1.0 - h**2 / 6.0 + n * h**4 / 120.0
    dth = -h / 3.0 + n * h**3 / 30.0
    # Accumulate I_mass = int xi^2 theta^n dxi and I_pot = int xi theta^n dxi (since dm = 4 pi rho_c alpha^3 xi^2 th^n dxi, r = alpha xi)
    I_mass = (xi**3 / 3.0) * 1.0
    I_pot = (xi**2 / 2.0) * 1.0

    def f(x, t, dt):
        if t <= 0.0:
            return 0.0, 0.0
        return dt, -2.0 * dt / x - (t**n)

    while xi < xi_max:
        # RK4 step
        k1_t, k1_dt = f(xi, th, dth)
        k2_t, k2_dt = f(xi + 0.5*h, th + 0.5*h*k1_t, dth + 0.5*h*k1_dt)
        k3_t, k3_dt = f(xi + 0.5*h, th + 0.5*h*k2_t, dth + 0.5*h*k2_dt)
        k4_t, k4_dt = f(xi + h, th + h*k3_t, dth + h*k3_dt)
        th_n = th + (h / 6.0) * (k1_t + 2*k2_t + 2*k3_t + k4_t)
        dth_n = dth + (h / 6.0) * (k1_dt + 2*k2_dt + 2*k3_dt + k4_dt)
        if th_n <= 0.0:
            # Linear interpolation to exact root xi_1
            frac = th / (th - th_n)
            xi_1 = xi + frac * h
            dth_1 = dth + frac * (dth_n - dth)
            # Small remainder integral on [xi, xi_1] using midpoint
            h_rem = xi_1 - xi
            th_mid = 0.5 * th
            I_mass += h_rem * ((xi + 0.5*h_rem)**2) * (th_mid**n)
            I_pot += h_rem * (xi + 0.5*h_rem) * (th_mid**n)
            break
        # Trapezoid on [xi, xi + h]
        I_mass += 0.5 * h * (xi**2 * th**n + (xi + h)**2 * th_n**n)
        I_pot += 0.5 * h * (xi * th**n + (xi + h) * th_n**n)
        xi += h
        th, dth = th_n, dth_n
    # Analytical check: M_dimless = I_mass = -xi_1^2 * dth_1
    M_check = -(xi_1**2) * dth_1
    # u(0) = (1/2) * (M / I_mass) * (I_pot / alpha) = (1/2) * (M / R) * (xi_1 * I_pot / I_mass)
    ratio_u0_over_MR = 0.5 * (xi_1 * I_pot / I_mass)
    MR_crit = 1.0 / ratio_u0_over_MR
    rho_c_over_mean = (xi_1**3) / (3.0 * M_check)
    return {
        "n": n, "xi_1": xi_1, "neg_xi1_sq_dth1": M_check, "I_mass_err": abs(I_mass - M_check),
        "rho_c_over_rho_mean": rho_c_over_mean,
        "u0_over_M_over_R": ratio_u0_over_MR, "MR_crit": MR_crit,
    }

print("\n=== (c) Self-gravity criticality u(0) = (1/2) integral dm/r ===")
poly_rows = [
    {"n": 0.0, "xi_1": sqrt(6.0), "rho_c_over_rho_mean": 1.0, "u0_over_M_over_R": 0.75, "MR_crit": 4.0 / 3.0},
    solve_lane_emden(1.5),
    solve_lane_emden(3.0),
]
for p in poly_rows:
    print(f"  n={p['n']:3.1f} | xi_1={p['xi_1']:7.4f} | rho_c/rho_bar={p['rho_c_over_rho_mean']:7.3f} | "
          f"u(0)/(M/R) = {p['u0_over_M_over_R']:.6f} | critical (M/R)_crit = {p['MR_crit']:.6f}")
OUT["part_c_polytropes"] = poly_rows

with open("<local-path>", "w") as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
