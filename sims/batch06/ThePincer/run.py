"""A4 ThePincer: quantitative Bullet Cluster convolution and microlensing optical depth / finite-source test."""
import json
import math
import numpy as np

# All astrophysical numbers are FROM MEMORY (textbook cluster baryon budget & microlensing bounds).

# --- (a) Cluster collision (Bullet Cluster toy, 3D -> 2D projected surface density Sigma(x, 0)) ---
# Two subclusters collide along x-axis; shock-stopped gas sits at x = 0 (width sigma_gas = 150 kpc),
# collisionless galaxies pass through to x = +- 350 kpc (width sigma_gal = 120 kpc).
# Total baryonic fraction: f_gas = 0.85, f_gal = 0.15 (from memory: clusters are ~85% ICM gas, ~15% stars).
W = 5.4
f_gas = 0.85
f_gal = 0.15
x_gal = 350.0   # kpc (half of ~700 kpc separation, from memory)
sig_gas = 150.0 # kpc
sig_gal = 120.0 # kpc

# 3D grid for convolution with A2 kernel K(d) = A / d^2 on [d_min, R]
# Use 3D FFT on a 64^3 grid covering [-1500, 1500] kpc (box L = 3000 kpc)
Ngrid = 64
Lbox = 3000.0
dx = Lbox / Ngrid
coords = (np.arange(Ngrid) - Ngrid / 2) * dx
X, Y, Z = np.meshgrid(coords, coords, coords, indexing='ij')

def gauss3d(x0, sig):
    r2 = (X - x0)**2 + Y**2 + Z**2
    norm = (2 * math.pi * sig**2) ** (-1.5)
    return norm * np.exp(-0.5 * r2 / sig**2)

rho_gas = f_gas * gauss3d(0.0, sig_gas)
rho_gal = 0.5 * f_gal * (gauss3d(-x_gal, sig_gal) + gauss3d(x_gal, sig_gal))
rho_bar = rho_gas + rho_gal
# Normalize exactly on grid
rho_bar /= (np.sum(rho_bar) * dx**3)

# Grid coordinates centered at 0 for kernel (use fftshift)
kx_grid = np.fft.fftfreq(Ngrid, d=dx) * Lbox * dx  # actually distance from origin via roll:
D_coords = np.fft.ifftshift(coords)
DX, DY, DZ = np.meshgrid(D_coords, D_coords, D_coords, indexing='ij')
D_dist = np.sqrt(DX**2 + DY**2 + DZ**2)

def convolve_kernel(rho, d_min, R_max):
    K = np.zeros_like(D_dist)
    mask = (D_dist >= d_min) & (D_dist <= R_max)
    # Include d=0 core weight on [0, d_min) if d_min <= dx, else strictly [d_min, R_max]
    K[mask] = 1.0 / (D_dist[mask]**2)
    K_sum = np.sum(K) * dx**3
    if K_sum == 0:
        return np.zeros_like(rho)
    K *= (W / K_sum)
    conv = np.real(np.fft.ifftn(np.fft.fftn(rho) * np.fft.fftn(K))) * (dx**3)
    return conv

# Projected 2D surface density Sigma(x, y=0) = sum_z rho_tot(x, y=0, z) * dz
mid = Ngrid // 2
idx_x0 = mid  # x = 0
idx_xgal = int(round(x_gal / dx)) + mid  # x ~ +350 kpc

cluster_results = []
for R_max in [100.0, 300.0, 600.0, 1000.0]:
    rho_dark = convolve_kernel(rho_bar, max(dx, 50.0), R_max)
    rho_tot = rho_bar + rho_dark
    Sigma_dark_x = np.sum(rho_dark[:, mid, :], axis=1) * dx
    Sigma_tot_x = np.sum(rho_tot[:, mid, :], axis=1) * dx
    peak_idx = int(np.argmax(Sigma_tot_x))
    peak_x = float(coords[peak_idx])
    ratio_gal_to_center = float(Sigma_tot_x[idx_xgal] / Sigma_tot_x[idx_x0])
    dark_ratio_gal_to_center = float(Sigma_dark_x[idx_xgal] / Sigma_dark_x[idx_x0])
    cluster_results.append({
        "R_max_kpc": R_max,
        "peak_x_kpc": peak_x,
        "Sigma_tot_at_gal_over_center": ratio_gal_to_center,
        "Sigma_dark_at_gal_over_center": dark_ratio_gal_to_center,
    })

# Check critical f_gas threshold where bimodal galaxy peaks beat gas center for R_max = 300 kpc:
fgas_sweep = []
for fg in [0.85, 0.70, 0.50, 0.30, 0.15]:
    rb = fg * gauss3d(0.0, sig_gas) + 0.5 * (1.0 - fg) * (gauss3d(-x_gal, sig_gal) + gauss3d(x_gal, sig_gal))
    rb /= (np.sum(rb) * dx**3)
    rd = convolve_kernel(rb, max(dx, 50.0), 300.0)
    rt = rb + rd
    Sig = np.sum(rt[:, mid, :], axis=1) * dx
    fgas_sweep.append({
        "f_gas": fg,
        "peak_x_kpc": float(coords[int(np.argmax(Sig))]),
        "Sigma_tot_gal_over_center": float(Sig[idx_xgal] / Sig[idx_x0]),
    })

# --- (b) Microlensing (from memory: tau_LMC_MACHO ~ 5e-7 for f=1, EROS f_max ~ 0.08; Subaru HSC M31 R_src) ---
# Constants (from memory, SI / astronomical units):
G_SI = 6.674e-11
c_SI = 2.998e8
M_sun = 1.989e30
kpc_m = 3.086e19
R_sun = 6.96e8

# Standard LMC microlensing baseline (D_S = 50 kpc, D_L = 25 kpc, v_perp = 220 km/s, M_* = 0.5 M_sun,
# single-world halo MACHO optical depth tau_0 ~ 5e-7 at f_halo=1, EROS limit tau_limit ~ 4e-8 -> f_max ~ 0.08):
D_S_LMC = 50.0 * kpc_m
D_L_LMC = 25.0 * kpc_m
v_perp = 220e3
M_star = 0.5 * M_sun
tau_MACHO_f1 = 5e-7  # from memory: expected LMC optical depth if 100% of MW dark halo is compact bodies
f_EROS_limit = 0.08  # from memory: EROS-2 bound for 0.1-1 M_sun

# M31 Subaru HSC finite-source regime (D_S = 770 kpc, D_L = 400 kpc, source R_star ~ 1 R_sun -> projected R_E(M_eff)):
D_S_M31 = 770.0 * kpc_m
D_L_M31 = 400.0 * kpc_m

def einstein_radius(M_eff_kg, D_L, D_S):
    return math.sqrt(4.0 * G_SI * M_eff_kg / (c_SI**2) * D_L * (D_S - D_L) / D_S)

micro_rows = []
for N_eff in [7, 15, 100, 1000, 1e6, 1e10, 1e12, 1e14]:
    w_n = W / N_eff
    M_eff_Msun = (w_n * M_star) / M_sun
    R_E_LMC = einstein_radius(w_n * M_star, D_L_LMC, D_S_LMC)
    R_E_M31 = einstein_radius(w_n * M_star, D_L_M31, D_S_M31)
    # Finite-source parameter rho_src = R_src_proj / R_E = (R_star * D_L / D_S) / R_E
    R_src_proj_LMC = R_sun * (D_L_LMC / D_S_LMC)
    R_src_proj_M31 = R_sun * (D_L_M31 / D_S_M31)
    rho_LMC = R_src_proj_LMC / R_E_LMC
    rho_M31 = R_src_proj_M31 / R_E_M31
    t_E_days = (R_E_LMC / v_perp) / 86400.0
    # Point-source optical depth for stellar fraction f_* of shadow halo (f_* = 0.25 or 1.0):
    # Independent of N_eff because N_eff * w_n = W!
    # Wait: relative to our halo dark fraction, shadow stars carry f_* of dark mass (or 100% if no dark gas).
    # For N_eff = 15, if each world's halo is stellar (f_* = 1), point-source tau / tau_EROS_limit:
    micro_rows.append({
        "N_eff": N_eff,
        "w_n": w_n,
        "M_eff_Msun": M_eff_Msun,
        "R_E_LMC_m": R_E_LMC,
        "t_E_LMC_days": t_E_days,
        "rho_src_LMC": rho_LMC,
        "rho_src_M31": rho_M31,
        "finite_source_suppressed_M31": rho_M31 > 1.0,
        "finite_source_suppressed_LMC": rho_LMC > 1.0,
    })

out = {
    "cluster_collision_f_gas_0p85": cluster_results,
    "cluster_f_gas_sweep_R300": fgas_sweep,
    "microlensing_tau_note": {
        "tau_point_source_for_fstar1": tau_MACHO_f1,
        "eros_limit_f_max_mem": f_EROS_limit,
        "point_source_overshoot_if_stellar_halo": 1.0 / f_EROS_limit,
    },
    "microlensing_vs_N": micro_rows,
}

with open("sims/batch6/ThePincer/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("ThePincer OK")
for c in cluster_results:
    print(f"R={c['R_max_kpc']} kpc: peak_x={c['peak_x_kpc']:.1f} kpc, Sigma_tot(gal)/Sigma_tot(0)={c['Sigma_tot_at_gal_over_center']:.3f}")
for m in micro_rows:
    print(f"N={m['N_eff']:.0e}, w={m['w_n']:.2e}, M_eff={m['M_eff_Msun']:.2e} Msun, t_E={m['t_E_LMC_days']:.2e} d, rho_M31={m['rho_src_M31']:.2f}, suppressed_M31={m['finite_source_suppressed_M31']}")
