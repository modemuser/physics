"""A9 GalaxiesWithoutShadows: occurrence rates, kernel dilution, and mass trend vs SPARC."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
from scipy.stats import norm, binom
import sparc_lib as sl

W = 5.4  # from memory

# 1. Bivariate Gaussian peak-threshold model across worlds:
# Each world has primordial+history density contrast z_n = sqrt(r_corr) * z_shared + sqrt(1 - r_corr) * eta_n,
# where r_corr in [0, 1] measures correlation between worlds (higher for early massive peaks, lower for late dwarfs).
# Galaxy forms if z_n > z_th. Given z_ours > z_th, what is conditional probability p_cond(z_th, r_corr)?
# Compute by numerical quadrature over z_shared > ... using Gaussian conditional density:
def cond_prob_and_empty(z_th, r_corr):
    # P(z_ours > z_th) = 1 - Phi(z_th)
    p_single = 1.0 - norm.cdf(z_th)
    if r_corr >= 0.9999:
        return 1.0, p_single
    if r_corr <= 1e-6:
        return p_single, p_single
    # Integrate over z_shared ~ N(0, 1):
    zs = np.linspace(-6.0, 6.0, 2000)
    dz = zs[1] - zs[0]
    p_zs = norm.pdf(zs)
    # Given z_shared = z: z_n ~ N(sqrt(r)*z, 1 - r)
    s_ind = math.sqrt(1.0 - r_corr)
    p_cond_z = 1.0 - norm.cdf((z_th - math.sqrt(r_corr) * zs) / s_ind)
    # Joint P(z_1 > z_th, z_2 > z_th) = int p_zs * p_cond_z^2 dz
    p_joint = float(np.sum(p_zs * (p_cond_z**2)) * dz)
    # Conditional P(z_2 > z_th | z_1 > z_th) = p_joint / p_single
    p_cond = p_joint / max(p_single, 1e-12)
    return float(p_cond), float(p_single)

# Evaluate across N_eff and correlation r_corr (early massive peak vs late small dwarf)
# Exact correlated calculation: integrate over z_shared given z_ours > z_th (for shadowless)
# or given z_ours <= z_th (for empty shadows)!
def correlated_rates(z_th, r_corr, N_eff):
    p_single = float(1.0 - norm.cdf(z_th))
    if r_corr <= 1e-6:
        p_cond = p_single
        k_low = int(math.floor(0.2 * N_eff))
        return p_cond, p_single, float(binom.cdf(k_low, N_eff, p_single)), float((1.0 - p_single)**N_eff), float(1.0 - binom.cdf(int(math.floor(0.3 * N_eff)), N_eff, p_single))
    zs = np.linspace(-6.0, 6.0, 2000)
    dz = zs[1] - zs[0]
    p_zs = norm.pdf(zs)
    s_ind = math.sqrt(1.0 - r_corr)
    p_z = 1.0 - norm.cdf((z_th - math.sqrt(r_corr) * zs) / s_ind)
    p_joint = float(np.sum(p_zs * (p_z**2)) * dz)
    p_cond = p_joint / max(p_single, 1e-12)
    # Posterior density of z_shared given z_ours > z_th: w_pos(z) = p_zs * p_z / p_single
    w_pos = (p_zs * p_z) / max(p_single, 1e-12)
    w_neg = (p_zs * (1.0 - p_z)) / max(1.0 - p_single, 1e-12)
    k_low = int(math.floor(0.2 * N_eff))
    k_empty = int(math.floor(0.3 * N_eff))
    prob_shadowless = float(np.sum(w_pos * binom.cdf(k_low, N_eff, p_z)) * dz)
    prob_strict_zero = float(np.sum(w_pos * ((1.0 - p_z) ** N_eff)) * dz)
    prob_empty_shadow = float(np.sum(w_neg * (1.0 - binom.cdf(k_empty, N_eff, p_z))) * dz)
    return p_cond, p_single, prob_shadowless, prob_strict_zero, prob_empty_shadow

regimes = [
    ("Massive early galaxy (high corr r=0.90, z_th=1.5)", 1.5, 0.90),
    ("Typical spiral (med corr r=0.60, z_th=1.0)", 1.0, 0.60),
    ("Small late dwarf (low corr r=0.25, z_th=0.5)", 0.5, 0.25),
    ("Ultra-faint/stochastic (r=0.10, z_th=0.5)", 0.5, 0.10),
]
model_rows = []
for label, z_th, r_c in regimes:
    for N_eff in [15, 100, 1000]:
        p_cond, p_single, prob_shadowless, prob_strict_zero, prob_empty_shadow_given_no_gal = correlated_rates(z_th, r_c, N_eff)
        model_rows.append({
            "regime": label,
            "N_eff": N_eff,
            "p_cond_twin": p_cond,
            "expected_Mdark_over_Mbar": W * p_cond,
            "prob_shadowless_lt_20pct": prob_shadowless,
            "prob_strict_zero_shadow": prob_strict_zero,
            "prob_empty_shadow_gt_30pct_given_dark_site": prob_empty_shadow_given_no_gal,
        })

# 2. Check actual mass trend in SPARC 175 galaxies:
# (a) M_dark/M_bar at optical radius ~ 2.2 R_disk (where spirals are baryon-dominated and dwarfs are DM-dominated)
# (b) M_dyn(r_max)/M_star (dynamical-to-stellar mass ratio) vs M_star
samples = sl.load_sparc_sample()
sparc_pts = []
for meta in samples:
    gal = sl.load_rotmod(meta["name"])
    r_max = gal["r"][-1]
    V_obs_end = gal["Vobs"][-1]
    M_b = (0.5 * meta["L36_1e9"] + 1.33 * meta["MHI_1e9"]) * 1e9
    M_star = 0.5 * meta["L36_1e9"] * 1e9
    M_dyn_end = r_max * (V_obs_end**2) / sl.G_KPC_KMS2_MSUN
    # Evaluate V_obs^2 / V_bar^2 - 1 at r nearest 2.2 * Rdisk (optical disk edge)
    vb2 = sl.vbar_sq(gal)
    idx_22 = int(np.argmin(np.abs(gal["r"] - 2.2 * max(meta["Rdisk"], 0.1))))
    dm_to_bar_22 = (gal["Vobs"][idx_22]**2 - vb2[idx_22]) / max(vb2[idx_22], 1.0)
    if M_b > 0 and M_dyn_end > 0 and M_star > 0:
        sparc_pts.append((math.log10(M_b), (M_dyn_end - M_b) / M_b, M_dyn_end / M_star, dm_to_bar_22))
sparc_arr = np.array(sparc_pts)
# Split into low-mass dwarfs (log10 M_b < 9.0) vs massive spirals (log10 M_b > 10.5)
dwarfs_mask = sparc_arr[:, 0] < 9.0
giants_mask = sparc_arr[:, 0] > 10.5
slope_sparc_22 = float(np.polyfit(sparc_arr[:, 0], np.log10(np.maximum(sparc_arr[:, 3], 0.05)), 1)[0])
slope_sparc_star = float(np.polyfit(sparc_arr[:, 0], np.log10(np.maximum(sparc_arr[:, 2], 0.1)), 1)[0])

out = {
    "W_mem": W,
    "stochastic_model_rows": model_rows,
    "sparc_empirical_mass_trend": {
        "n_dwarfs_logMb_lt_9": int(np.sum(dwarfs_mask)),
        "median_Mdark_over_Mb_rmax_dwarfs": float(np.median(sparc_arr[dwarfs_mask, 1])),
        "median_DM_over_bar_2p2Rd_dwarfs": float(np.median(sparc_arr[dwarfs_mask, 3])),
        "median_Mdyn_over_Mstar_dwarfs": float(np.median(sparc_arr[dwarfs_mask, 2])),
        "n_giants_logMb_gt_10p5": int(np.sum(giants_mask)),
        "median_Mdark_over_Mb_rmax_giants": float(np.median(sparc_arr[giants_mask, 1])),
        "median_DM_over_bar_2p2Rd_giants": float(np.median(sparc_arr[giants_mask, 3])),
        "median_Mdyn_over_Mstar_giants": float(np.median(sparc_arr[giants_mask, 2])),
        "log_DMbar2p2Rd_vs_log_Mb_slope": slope_sparc_22,
        "log_MdynMstar_vs_log_Mb_slope": slope_sparc_star,
    },
}

with open("sims/batch6/GalaxiesWithoutShadows/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("GalaxiesWithoutShadows OK")
for r in model_rows:
    if r["N_eff"] in (15, 1000):
        print(f"{r['regime'][:22]} N={r['N_eff']:4d}: E[Md/Mb]={r['expected_Mdark_over_Mbar']:.2f}, P(<0.2W)={r['prob_shadowless_lt_20pct']:.2e}")
print("SPARC empirical:", out["sparc_empirical_mass_trend"])
