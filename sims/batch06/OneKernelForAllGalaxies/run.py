"""A3 OneKernelForAllGalaxies: synthesis against BTFR_Lelli2019.mrt, RAR.mrt, SPARC dwarfs, and clusters."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
import sparc_lib as sl

# Load KernelFromSPARC results & SPARC tables directly
with open("sims/batch6/KernelFromSPARC/results.json") as f:
    a6 = json.load(f)

bt = [r for r in sl.load_btfr() if r["Vf"] > 0]
log_Vf = np.array([math.log10(r["Vf"]) for r in bt])
log_Mb = np.array([r["log_Mb"] for r in bt])
e_log_Vf = np.array([r["e_Vf"] / (r["Vf"] * math.log(10)) for r in bt])
e_log_Mb = np.array([r["e_log_Mb"] for r in bt])

slope_ols, int_ols = np.polyfit(log_Vf, log_Mb, 1)
slope_inv = 1.0 / np.polyfit(log_Mb, log_Vf, 1)[0]
w_bt = 1.0 / (e_log_Mb**2 + (3.8 * e_log_Vf)**2)
xm, ym = np.average(log_Vf, weights=w_bt), np.average(log_Mb, weights=w_bt)
slope_weighted = float(np.sum(w_bt * (log_Vf - xm) * (log_Mb - ym)) / np.sum(w_bt * (log_Vf - xm)**2))

# Check dwarfs vs giants in BTFR and SPARC
samples = sl.load_sparc_sample()
dwarf_violations = a6["galaxies_exceeding_W54_bound"]["count"]

# Galaxy cluster scaling check (from memory: M_b_cluster ~ 1e14 M_sun, r_core ~ 200-500 kpc, R_500 ~ 1 Mpc, M_dark/M_b ~ 5.4-6)
M_cl_Msun = 1e14
r_cl_obs_kpc = 500.0
# Using A6 S3a (W=5.4, a_* = 135.4 (km/s)^2/kpc) and S3b (W=19.49, a_* = 9.72 (km/s)^2/kpc):
a_star_S3a = a6["models"]["S3a_scale_accel_W54"]["best_x"][1]
a_star_S3b = a6["models"]["S3b_scale_accel_Wfree"]["best_x"][1]
R_cl_S3a_kpc = math.sqrt(sl.G_KPC_KMS2_MSUN * M_cl_Msun / a_star_S3a)
R_cl_S3b_kpc = math.sqrt(sl.G_KPC_KMS2_MSUN * M_cl_Msun / a_star_S3b)
# Fraction of dark mass enclosed inside r_cl_obs = 500 kpc for point-like 1/d^2 kernel on [0, R_cl]: ~ r_cl_obs / R_cl
frac_enclosed_S3a = min(1.0, r_cl_obs_kpc / R_cl_S3a_kpc)
frac_enclosed_S3b = min(1.0, r_cl_obs_kpc / R_cl_S3b_kpc)

out = {
    "btfr_Lelli2019_N": len(bt),
    "btfr_obs_slopes": {"OLS_y_on_x": float(slope_ols), "inverse_OLS": float(slope_inv), "error_weighted": slope_weighted},
    "a6_M1b_universal": {
        "btfr_slope": a6["rar_btfr"]["M1b_universal"]["btfr_mod_slope_Mb_vs_Vf"],
        "rar_rms_dex": a6["rar_btfr"]["M1b_universal"]["rar_rms_dex_vs_sparc_obs"],
        "rar_bias_at_minus11p75": a6["rar_btfr"]["M1b_universal"]["rar_binned_bias"][0]["bias_dex"],
    },
    "a6_S3b_accel_scaled": {
        "btfr_slope": a6["rar_btfr"]["S3b_accel_Wfree"]["btfr_mod_slope_Mb_vs_Vf"],
        "rar_rms_dex": a6["rar_btfr"]["S3b_accel_Wfree"]["rar_rms_dex_vs_sparc_obs"],
        "W": a6["models"]["S3b_scale_accel_Wfree"]["best_x"][2],
        "a_star_m_s2": a6["models"]["S3b_scale_accel_Wfree"]["a_star_m_s2"],
    },
    "dwarfs": {
        "sparc_galaxies_exceeding_W54_at_outer_edge": f"{dwarf_violations} / 175",
        "ultrafaint_Mdyn_over_Mstar_mem": "100 - 1000 (vs 6.4 max at W=5.4)",
    },
    "clusters_from_memory": {
        "M_b_cluster_Msun": M_cl_Msun,
        "R_cl_S3a_kpc": R_cl_S3a_kpc,
        "R_cl_S3b_kpc": R_cl_S3b_kpc,
        "enclosed_dark_frac_at_500kpc_S3a": frac_enclosed_S3a,
        "enclosed_dark_frac_at_500kpc_S3b": frac_enclosed_S3b,
        "effective_Mdark_over_Mb_500kpc_S3a": 5.4 * frac_enclosed_S3a,
        "effective_Mdark_over_Mb_500kpc_S3b": 19.49 * frac_enclosed_S3b,
    },
    "verdicts": {
        "a_BTFR": "DISAGREES (one linear kernel gives v^2 ~ M_b, slope ~2.4 vs 3.5-4.0)",
        "b_RAR": "DISAGREES (one linear kernel gives 0.365 dex scatter & -0.63 dex low-g bias)",
        "c_dwarfs": "DISAGREES (63/175 SPARC galaxies exceed W=5.4 bound; ultra-faints ~100-1000)",
        "c_clusters": "NEEDS DATA (global W~5.4 matches cosmic/cluster budget from memory, but radial lensing + X-ray gas profiles needed; galaxy-scaled S3 spreads to 1.8-6.7 Mpc)",
    },
}

with open("sims/batch6/OneKernelForAllGalaxies/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("OneKernelForAllGalaxies OK")
print("BTFR obs slopes:", out["btfr_obs_slopes"])
print("Clusters S3a R:", round(R_cl_S3a_kpc, 1), "kpc, M_d/M_b(500 kpc):", round(5.4 * frac_enclosed_S3a, 2))
print("Clusters S3b R:", round(R_cl_S3b_kpc, 1), "kpc, M_d/M_b(500 kpc):", round(19.49 * frac_enclosed_S3b, 2))
