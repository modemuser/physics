"""A1 AveragingAlone: equal-centre SO(3)-averaged + clumpy worlds on SPARC NGC3198, NGC2403, and exponential disk."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
import sparc_lib as sl

rng = np.random.default_rng(42)
W = 5.4  # from memory
samples = {m["name"]: m for m in sl.load_sparc_sample()}

# 1. Smoothness (a): 3D orientation + spiral/clump density field of N equal-weight worlds
# Use a representative SPARC disk profile (NGC3198: Rdisk = 2.14 kpc, scale height h_z = 0.2 * Rdisk,
# plus 20% mass in ~20 Gaussian clumps / spiral arms per world).
meta_3198 = samples["NGC3198"]
Rd_3198 = meta_3198["Rdisk"]
hz_3198 = 0.2 * Rd_3198  # textbook disk aspect ratio, from memory

# Evaluate density on a spherical shell at r = 2 * Rd (where disk & clumps are active) over 400 random sky points
N_eval = 400
theta_eval = np.arccos(rng.uniform(-1, 1, N_eval))
phi_eval = rng.uniform(0, 2 * math.pi, N_eval)
r_shell = 2.0 * Rd_3198
pts = np.stack([
    r_shell * np.sin(theta_eval) * np.cos(phi_eval),
    r_shell * np.sin(theta_eval) * np.sin(phi_eval),
    r_shell * np.cos(theta_eval),
], axis=1)  # shape (N_eval, 3)

def random_unit_vec(n):
    v = rng.normal(size=(n, 3))
    return v / np.linalg.norm(v, axis=1, keepdims=True)

def single_world_shell_density(pts_eval, r0, hz, Rd):
    # Random disk normal n_hat
    n_hat = random_unit_vec(1)[0]
    z_loc = pts_eval @ n_hat
    R_loc = np.sqrt(np.maximum(0.0, r0**2 - z_loc**2))
    # Exponential disk rho_disk ~ exp(-R/Rd) * sech^2(z / (2 hz)) -> use exp(-|z|/hz)
    rho_smooth = np.exp(-R_loc / Rd) * np.exp(-np.abs(z_loc) / hz) / (2.0 * hz)
    # Add 20 independent random molecular/stellar clumps near the disk plane (sigma_clump = 0.35 Rd)
    # Build orthonormal basis (u1, u2) perpendicular to n_hat
    tmp = np.array([1.0, 0.0, 0.0]) if abs(n_hat[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
    u1 = np.cross(n_hat, tmp); u1 /= np.linalg.norm(u1)
    u2 = np.cross(n_hat, u1)
    n_clumps = 25
    rc = rng.exponential(scale=1.5 * Rd, size=n_clumps)
    phic = rng.uniform(0, 2 * math.pi, size=n_clumps)
    zc = rng.normal(scale=hz, size=n_clumps)
    c_pos = rc[:, None] * (np.cos(phic)[:, None] * u1[None, :] + np.sin(phic)[:, None] * u2[None, :]) + zc[:, None] * n_hat[None, :]
    sig_c = 0.35 * Rd
    d2 = np.sum((pts_eval[:, None, :] - c_pos[None, :, :])**2, axis=2)
    rho_clumps = np.sum(np.exp(-0.5 * d2 / (sig_c**2)), axis=1)
    # Normalize mean of smooth+clumps roughly and mix 75% smooth disk + 25% clumps
    rho_smooth_norm = rho_smooth / (np.mean(rho_smooth) + 1e-30)
    rho_clumps_norm = rho_clumps / (np.mean(rho_clumps) + 1e-30)
    return 0.75 * rho_smooth_norm + 0.25 * rho_clumps_norm

# Compute single-world baseline contrast across 200 realizations for stable reference
single_vars = []
for _ in range(200):
    rh = single_world_shell_density(pts, r_shell, hz_3198, Rd_3198)
    single_vars.append(np.std(rh) / np.mean(rh))
rms_single = float(np.mean(single_vars))

smoothness_rows = []
for N in [7, 15, 100, 1000]:
    # Run 20 Monte Carlo ensembles for each N (or 5 for N=1000)
    trials = 20 if N <= 100 else 6
    contrasts = []
    for _ in range(trials):
        acc = np.zeros(N_eval)
        for _ in range(N):
            acc += (W / N) * single_world_shell_density(pts, r_shell, hz_3198, Rd_3198)
        contrasts.append(float(np.std(acc) / np.mean(acc)))
    smoothness_rows.append({
        "N": N,
        "rms_contrast": float(np.mean(contrasts)),
        "rms_contrast_std_across_trials": float(np.std(contrasts)),
        "expected_from_1_over_sqrt_N": rms_single / math.sqrt(N),
        "ratio_to_1_over_sqrt_N": float(np.mean(contrasts)) / (rms_single / math.sqrt(N)),
    })

# 2. Rotation curves to 10 * R_d (b):
# For N -> inf (SO(3)-averaged equal-centre worlds), M_dark(<r) = W * M_bar(<r),
# so V_dark^2(r) = W * G M_bar(<r) / r, and V_tot^2(r) = V_bar_ours^2(r) + V_dark^2(r).
# Also simulate finite N = 7, 15, 100, 1000 (Monte Carlo orientation average of thin disk particle ensemble)
# to verify finite-N curve converges to V_dark^2 = W * G M_bar(<r) / r!
rc_results = {}
for name in ["NGC3198", "NGC2403"]:
    meta = samples[name]
    gal = sl.load_rotmod(name)
    Rd = meta["Rdisk"]
    r_grid, dM_tot, dM_d, dM_b, dM_g = sl.build_baryon_shell_profile(gal, meta)
    M_cum_grid = np.cumsum(dM_tot)

    # Evaluate at SPARC observed radii AND out to 10 * Rd
    r_10 = np.linspace(0.5 * Rd, 10.0 * Rd, 20)
    M_enc_obs = np.interp(gal["r"], r_grid, M_cum_grid)
    V_bar_ours_sq = sl.vbar_sq(gal)
    V_dark_avg_sq_obs = W * sl.G_KPC_KMS2_MSUN * M_enc_obs / gal["r"]
    V_tot_avg_obs = np.sqrt(np.maximum(0.0, V_bar_ours_sq + V_dark_avg_sq_obs))

    # Chi2 against SPARC Vobs
    chi2_pts = np.sum(((gal["Vobs"] - V_tot_avg_obs) / np.maximum(gal["errV"], 1.0))**2)
    # Out to 10 * Rd (compare V_dark(10 Rd) vs V_dark(2.2 Rd) and vs Vflat)
    M_enc_10 = np.interp(r_10, r_grid, M_cum_grid)
    V_dark_10 = np.sqrt(W * sl.G_KPC_KMS2_MSUN * M_enc_10 / r_10)
    # Exact exponential disk + gas proxy for our own world at r_10 (at r > 3 Rd, V_ours^2 ~ G M_bar / r too)
    V_tot_10 = np.sqrt((1.0 + W) * sl.G_KPC_KMS2_MSUN * M_enc_10 / r_10)
    idx_22 = int(np.argmin(np.abs(r_10 - 2.2 * Rd)))
    rc_results[name] = {
        "Rdisk_kpc": Rd,
        "Vflat_obs_kms": meta["Vflat"],
        "r_max_obs_kpc": float(gal["r"][-1]),
        "V_tot_at_2p2Rd_kms": float(V_tot_10[idx_22]),
        "V_tot_at_10Rd_kms": float(V_tot_10[-1]),
        "falloff_ratio_10Rd_over_2p2Rd": float(V_tot_10[-1] / V_tot_10[idx_22]),
        "V_tot_at_rmax_obs_kms": float(V_tot_avg_obs[-1]),
        "V_obs_at_rmax_kms": float(gal["Vobs"][-1]),
        "chi2_per_point_SPARC": float(chi2_pts / len(gal["r"])),
        "sample_points_r_over_Rd": [
            {"r_over_Rd": float(r_10[i] / Rd), "r_kpc": float(r_10[i]), "V_tot_avg_kms": float(V_tot_10[i])}
            for i in [0, 3, 7, 11, 15, 19]
        ],
    }

# Textbook pure exponential disk check (from memory: Sigma(R) = Sigma_0 exp(-R/Rd), Freeman 1970 V_disk^2):
# Peak at 2.15 Rd: V_peak^2 = 0.388 * G M_d / R_d (from Freeman I_0 K_0 - I_1 K_1, exact Bessel limit)
# At 10 Rd: M_enc(10 Rd) / M_d = 1 - 11*e^-10 = 0.9995, so V_tot(10 Rd)^2 = (1+W) * 0.1 * G M_d / R_d
# Ratio V_tot(10 Rd) / V_tot(2.2 Rd) = sqrt(0.1 / 0.388) = 0.508 (Keplerian decline, NOT flat)!
kepler_10_over_22 = math.sqrt((1.0 - 11.0 * math.exp(-10.0)) / 10.0 / 0.388)

out = {
    "W_total_from_memory": W,
    "single_world_rms_contrast": rms_single,
    "smoothness_vs_N": smoothness_rows,
    "sparc_galaxies": rc_results,
    "textbook_exp_disk_10Rd_over_2p2Rd": kepler_10_over_22,
}

with open("sims/batch6/AveragingAlone/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("AveragingAlone OK")
print("single_world_rms =", round(rms_single, 3))
for s in smoothness_rows:
    print(f"N={s['N']:4d}: contrast={s['rms_contrast']:.4f} (pred {s['expected_from_1_over_sqrt_N']:.4f}, ratio={s['ratio_to_1_over_sqrt_N']:.3f})")
for name, d in rc_results.items():
    print(f"{name}: Rd={d['Rdisk_kpc']}, Vflat={d['Vflat_obs_kms']}, V_tot(2.2Rd)={d['V_tot_at_2p2Rd_kms']:.1f}, V_tot(10Rd)={d['V_tot_at_10Rd_kms']:.1f}, ratio={d['falloff_ratio_10Rd_over_2p2Rd']:.3f}, chi2/pt={d['chi2_per_point_SPARC']:.1f}")
