"""A6 KernelFromSPARC: test universal and galaxy-scaled kernels across all 175 SPARC galaxies, RAR, and BTFR."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
from scipy.optimize import minimize
import sparc_lib as sl

samples = sl.load_sparc_sample()
rar_data = sl.load_rar()
btfr_data = {r["name"]: r for r in sl.load_btfr()}

# Precompute baryon profiles & observed quantities for all 175 galaxies
galaxies = []
for meta in samples:
    name = meta["name"]
    gal = sl.load_rotmod(name)
    r_obs = gal["r"]
    r_grid, dM_tot, _, _, _ = sl.build_baryon_shell_profile(gal, meta)
    M_b = float(np.sum(dM_tot))
    V_bar_sq = sl.vbar_sq(gal)
    errV = np.maximum(gal["errV"], 1.0)  # floor 1 km/s to avoid zero-error division
    # Precompute a = |s_mid - rp| and b = s_mid + rp on a 120-point radial grid up to r_obs[-1]
    Ns = 120
    r_max = float(r_obs[-1])
    s_edges = np.linspace(0.0, r_max, Ns + 1)
    s_mid = 0.5 * (s_edges[:-1] + s_edges[1:])
    ds = s_edges[1] - s_edges[0]
    a_mat = np.abs(s_mid[:, None] - r_grid[None, :])
    b_mat = s_mid[:, None] + r_grid[None, :]
    prefac = (2.0 * math.pi * s_mid[:, None] / r_grid[None, :]) * dM_tot[None, :]
    # Also compute exact baryonic Newtonian g_bar = max(0, V_bar^2) / r (in m/s^2 later)
    galaxies.append({
        "name": name,
        "meta": meta,
        "r": r_obs,
        "Vobs": gal["Vobs"],
        "errV": errV,
        "Vbar_sq": V_bar_sq,
        "M_b": M_b,
        "r_grid": r_grid,
        "dM_tot": dM_tot,
        "s_edges": s_edges,
        "ds": ds,
        "a_mat": a_mat,
        "b_mat": b_mat,
        "prefac": prefac,
    })

N_gal = len(galaxies)
N_pts_tot = sum(len(g["r"]) for g in galaxies)
print(f"Loaded {N_gal} galaxies, {N_pts_tot} total rotation curve points")

# Helper: fast enclosed M_dark(<r_obs) given a kernel primitive I(a, b) = int_a^b d * K(d) dd
def eval_gal_vtot(g, kernel_int_fn):
    I_ab = kernel_int_fn(g["a_mat"], g["b_mat"])
    dMdark_ds = np.sum(g["prefac"] * I_ab, axis=1)
    M_dark_s = np.concatenate([[0.0], np.cumsum(dMdark_ds * g["ds"])])
    M_dark_obs = np.interp(g["r"], g["s_edges"], M_dark_s)
    V_dark_sq = sl.G_KPC_KMS2_MSUN * M_dark_obs / g["r"]
    V_tot_sq = g["Vbar_sq"] + V_dark_sq
    return np.sqrt(np.maximum(0.0, V_tot_sq)), V_dark_sq

# Kernel primitives I(a, b) = int_a^b d * K(d) dd (with 4*pi * int_0^inf d^2 K(d) dd = W):
def prim_invd2(d_min, R_max, W):
    if R_max <= d_min * 1.001:
        R_max = d_min * 1.001
    A = W / (4.0 * math.pi * (R_max - d_min))
    def fn(a, b):
        lo = np.maximum(a, d_min)
        hi = np.minimum(b, R_max)
        valid = hi > lo
        out = np.zeros_like(a)
        out[valid] = A * np.log(hi[valid] / lo[valid])
        return out
    return fn

def prim_gauss(sigma, W):
    # K(d) = W / (2*pi*sigma^2)^(3/2) * exp(-d^2/(2 sigma^2))
    # int_a^b d * exp(-d^2/(2 sigma^2)) dd = sigma^2 * (exp(-a^2/(2 sigma^2)) - exp(-b^2/(2 sigma^2)))
    coef = W * (sigma**2) / ((2.0 * math.pi * sigma**2) ** 1.5)
    def fn(a, b):
        return coef * (np.exp(-0.5 * (a / sigma)**2) - np.exp(-0.5 * (b / sigma)**2))
    return fn

def prim_exp(r0, W):
    # 4*pi * int_0^inf d^2 exp(-d/r0) dd = 8*pi*r0^3 -> K(d) = W/(8*pi*r0^3) * exp(-d/r0)
    # int d * exp(-d/r0) dd = -r0 * (d + r0) * exp(-d/r0)
    coef = W / (8.0 * math.pi * r0**2)
    def fn(a, b):
        return coef * ((a + r0) * np.exp(-a / r0) - (b + r0) * np.exp(-b / r0))
    return fn

def prim_cored_invd2(d0, R_max, W):
    # K(d) = A / (d^2 + d0^2) on [0, R_max]
    # 4*pi*A * int_0^R d^2/(d^2 + d0^2) dd = 4*pi*A*(R - d0 * arctan(R/d0)) = W
    denom = R_max - d0 * math.atan(R_max / max(d0, 1e-6))
    A = W / (4.0 * math.pi * max(denom, 1e-6))
    def fn(a, b):
        hi = np.minimum(b, R_max)
        valid = hi > a
        out = np.zeros_like(a)
        out[valid] = 0.5 * A * np.log((hi[valid]**2 + d0**2) / (a[valid]**2 + d0**2))
        return out
    return fn

def prim_power(gamma, d_min, R_max, W):
    # K(d) = A * d^(-gamma) on [d_min, R_max]
    # Note: 4*pi*A * int d^(2-gamma) dd = W
    if abs(gamma - 3.0) < 1e-4:
        norm = math.log(R_max / d_min)
    else:
        p = 3.0 - gamma
        norm = (R_max**p - d_min**p) / p
    A = W / (4.0 * math.pi * max(norm, 1e-12))
    def fn(a, b):
        lo = np.maximum(a, d_min)
        hi = np.minimum(b, R_max)
        valid = hi > lo
        out = np.zeros_like(a)
        if abs(gamma - 2.0) < 1e-4:
            out[valid] = A * np.log(hi[valid] / lo[valid])
        else:
            q = 2.0 - gamma
            out[valid] = (A / q) * (hi[valid]**q - lo[valid]**q)
        return out
    return fn

def evaluate_dataset(gal_list, make_fn):
    tot_chi2 = 0.0
    tot_pts = 0
    per_gal = []
    tot_chi2_q12 = 0.0
    tot_pts_q12 = 0
    for g in gal_list:
        kfn = make_fn(g)
        Vtot, Vdark_sq = eval_gal_vtot(g, kfn)
        res = (g["Vobs"] - Vtot) / g["errV"]
        c2 = float(np.sum(res**2))
        n = len(g["r"])
        tot_chi2 += c2
        tot_pts += n
        if g["meta"]["Q"] <= 2:
            tot_chi2_q12 += c2
            tot_pts_q12 += n
        per_gal.append((c2 / n, c2, n, g["name"], g["meta"]["Vflat"], g["M_b"], g["meta"]["Q"]))
    per_gal.sort(reverse=True)
    med_chi2_nu = float(np.median([x[0] for x in per_gal]))
    return {
        "chi2_total": tot_chi2,
        "N_pts": tot_pts,
        "chi2_per_pt": tot_chi2 / tot_pts,
        "chi2_per_pt_Q12": tot_chi2_q12 / tot_pts_q12,
        "median_gal_chi2_per_pt": med_chi2_nu,
        "worst_5": [{"name": x[3], "chi2_pt": x[0], "Vflat": x[4], "M_b": x[5], "Q": x[6]} for x in per_gal[:5]],
        "best_5": [{"name": x[3], "chi2_pt": x[0], "Vflat": x[4], "M_b": x[5], "Q": x[6]} for x in per_gal[-5:]],
    }

def fit_model(gal_list, builder, x0, bounds):
    def obj(x):
        for i, (lo, hi) in enumerate(bounds):
            if x[i] < lo or x[i] > hi:
                return 1e18
        tot = 0.0
        for g in gal_list:
            kfn = builder(x, g)
            Vtot, _ = eval_gal_vtot(g, kfn)
            tot += float(np.sum(((g["Vobs"] - Vtot) / g["errV"])**2))
        return tot
    res1 = minimize(obj, x0, method="L-BFGS-B", bounds=bounds, options={"maxiter": 80, "ftol": 1e-7})
    res2 = minimize(obj, res1.x, method="Powell", bounds=bounds, options={"maxiter": 120, "ftol": 1e-6})
    return res2 if res2.fun <= res1.fun else res1

# --- Count galaxies exceeding W=5.4 bound: V_obs(r_max)^2 > 6.4 * G * M_b / r_max ---
exceed_W54 = []
for g in galaxies:
    V_max_allowed = math.sqrt(6.4 * sl.G_KPC_KMS2_MSUN * g["M_b"] / g["r"][-1])
    if g["Vobs"][-1] > V_max_allowed:
        exceed_W54.append({"name": g["name"], "Vobs_end": float(g["Vobs"][-1]), "V_max_W54": V_max_allowed, "ratio_sq": float((g["Vobs"][-1]/V_max_allowed)**2)})

print(f"Galaxies exceeding 6.4*GM_b/r_max at outer edge: {len(exceed_W54)} / {N_gal}")

models_summary = {}

# M0: Baryons only (W = 0)
res_M0 = evaluate_dataset(galaxies, lambda g: prim_invd2(1.0, 2.0, 0.0))
models_summary["M0_baryons_only"] = {"free_params": ["Ups_d=0.5", "Ups_b=0.7"], "n_free": 2, "n_kernel": 0, **res_M0}

# M1a: Universal 1/d^2, W=5.4 fixed (d_min, R)
fit_M1a = fit_model(galaxies, lambda x, g: prim_invd2(x[0], x[1], 5.4), [0.5, 25.0], [(0.05, 10.0), (10.5, 200.0)])
res_M1a = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_M1a.x[0], fit_M1a.x[1], 5.4))
models_summary["M1a_univ_invd2_W54"] = {"free_params": ["Ups_d", "Ups_b", "d_min", "R"], "n_free": 4, "n_kernel": 2, "best_x": [float(v) for v in fit_M1a.x], **res_M1a}

# M1b: Universal 1/d^2, W free (d_min, R, W) - seed from M1a to guarantee M1b <= M1a
fit_M1b = fit_model(galaxies, lambda x, g: prim_invd2(x[0], x[1], x[2]), [fit_M1a.x[0], fit_M1a.x[1], 5.4], [(0.05, 10.0), (10.5, 500.0), (0.5, 200.0)])
res_M1b = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_M1b.x[0], fit_M1b.x[1], fit_M1b.x[2]))
models_summary["M1b_univ_invd2_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "d_min", "R", "W"], "n_free": 5, "n_kernel": 3, "best_x": [float(v) for v in fit_M1b.x], **res_M1b}

# M2: Universal Gaussian (sigma, W)
fit_M2 = fit_model(galaxies, lambda x, g: prim_gauss(x[0], x[1]), [8.0, 10.0], [(0.2, 80.0), (1.0, 100.0)])
res_M2 = evaluate_dataset(galaxies, lambda g: prim_gauss(fit_M2.x[0], fit_M2.x[1]))
models_summary["M2_univ_gauss_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "sigma", "W"], "n_free": 4, "n_kernel": 2, "best_x": [float(v) for v in fit_M2.x], **res_M2}

# M3: Universal Exponential (r0, W)
fit_M3 = fit_model(galaxies, lambda x, g: prim_exp(x[0], x[1]), [5.0, 10.0], [(0.2, 50.0), (1.0, 100.0)])
res_M3 = evaluate_dataset(galaxies, lambda g: prim_exp(fit_M3.x[0], fit_M3.x[1]))
models_summary["M3_univ_exp_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "r0", "W"], "n_free": 4, "n_kernel": 2, "best_x": [float(v) for v in fit_M3.x], **res_M3}

# M4: Universal Cored 1/(d^2 + d0^2) on [0, R], W free (d0, R, W)
fit_M4 = fit_model(galaxies, lambda x, g: prim_cored_invd2(x[0], x[1], x[2]), [2.0, 30.0, 10.0], [(0.05, 20.0), (5.0, 200.0), (1.0, 100.0)])
res_M4 = evaluate_dataset(galaxies, lambda g: prim_cored_invd2(fit_M4.x[0], fit_M4.x[1], fit_M4.x[2]))
models_summary["M4_univ_cored_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "d0", "R", "W"], "n_free": 5, "n_kernel": 3, "best_x": [float(v) for v in fit_M4.x], **res_M4}

# M5: Universal Power law d^-gamma on [d_min, R], W free
fit_M5 = fit_model(galaxies, lambda x, g: prim_power(x[0], x[1], x[2], x[3]), [2.0, 0.5, 30.0, 10.0], [(0.5, 3.5), (0.05, 5.0), (8.0, 200.0), (1.0, 100.0)])
res_M5 = evaluate_dataset(galaxies, lambda g: prim_power(fit_M5.x[0], fit_M5.x[1], fit_M5.x[2], fit_M5.x[3]))
models_summary["M5_univ_power_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "gamma", "d_min", "R", "W"], "n_free": 6, "n_kernel": 4, "best_x": [float(v) for v in fit_M5.x], **res_M5}

# --- Part (b): Scaled kernels ---
# S1a: Scale with R_disk (W=5.4 fixed): d_min = c_min * Rd, R = c_R * Rd
fit_S1a = fit_model(galaxies, lambda x, g: prim_invd2(x[0] * max(g["meta"]["Rdisk"], 0.1), x[1] * max(g["meta"]["Rdisk"], 0.1), 5.4), [0.2, 8.0], [(0.01, 2.0), (2.5, 80.0)])
res_S1a = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_S1a.x[0] * max(g["meta"]["Rdisk"], 0.1), fit_S1a.x[1] * max(g["meta"]["Rdisk"], 0.1), 5.4))
models_summary["S1a_scale_Rdisk_W54"] = {"free_params": ["Ups_d", "Ups_b", "c_min", "c_R"], "n_free": 4, "n_scaling": 1, "best_x": [float(v) for v in fit_S1a.x], **res_S1a}

# S1b: Scale with R_disk, W free
fit_S1b = fit_model(galaxies, lambda x, g: prim_invd2(x[0] * max(g["meta"]["Rdisk"], 0.1), x[1] * max(g["meta"]["Rdisk"], 0.1), x[2]), [0.2, 10.0, 10.0], [(0.01, 2.0), (2.5, 80.0), (1.0, 100.0)])
res_S1b = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_S1b.x[0] * max(g["meta"]["Rdisk"], 0.1), fit_S1b.x[1] * max(g["meta"]["Rdisk"], 0.1), fit_S1b.x[2]))
models_summary["S1b_scale_Rdisk_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "c_min", "c_R", "W"], "n_free": 5, "n_scaling": 1, "best_x": [float(v) for v in fit_S1b.x], **res_S1b}

# S2: Scale R with M_b^alpha: R = R0 * (M_b / 1e10)^alpha, d_min = d0 (fixed small or scaled)
fit_S2 = fit_model(galaxies, lambda x, g: prim_invd2(x[0], max(x[0]*1.1, x[1] * (g["M_b"] / 1e10)**x[2]), x[3]), [0.2, 20.0, 0.5, 10.0], [(0.02, 5.0), (1.0, 100.0), (0.0, 1.5), (1.0, 100.0)])
res_S2 = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_S2.x[0], max(fit_S2.x[0]*1.1, fit_S2.x[1] * (g["M_b"] / 1e10)**fit_S2.x[2]), fit_S2.x[3]))
models_summary["S2_scale_Mb_power_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "d_min", "R0", "alpha", "W"], "n_free": 6, "n_scaling": 1, "best_x": [float(v) for v in fit_S2.x], **res_S2}

# S3a: Acceleration scale (alpha = 0.5 fixed, i.e. R = sqrt(G M_b / a_*)), W=5.4 fixed, d_min = c_min * R_0? Wait: keep d_min fixed universal!
# Note: in units where G=4.30091e-6, a_* in (km/s)^2 / kpc. Convert to m/s^2 via 1 (km/s)^2/kpc = 1e6 / 3.0857e19 = 3.2408e-14 m/s^2.
KMS2_KPC_TO_MS2 = 1e6 / 3.08567758e19
def build_S3(x, g, W_val):
    d_min = x[0]
    a_star_kms2_kpc = x[1]  # in (km/s)^2/kpc
    R_i = math.sqrt(sl.G_KPC_KMS2_MSUN * g["M_b"] / a_star_kms2_kpc)
    return prim_invd2(min(d_min, 0.5 * R_i), max(R_i, d_min * 1.1), W_val)

fit_S3a = fit_model(galaxies, lambda x, g: build_S3(x, g, 5.4), [0.5, 135.0], [(0.02, 5.0), (0.1, 50000.0)])
res_S3a = evaluate_dataset(galaxies, lambda g: build_S3(fit_S3a.x, g, 5.4))
models_summary["S3a_scale_accel_W54"] = {"free_params": ["Ups_d", "Ups_b", "d_min", "a_star"], "n_free": 4, "n_scaling": 1, "best_x": [float(v) for v in fit_S3a.x], "a_star_m_s2": float(fit_S3a.x[1] * KMS2_KPC_TO_MS2), **res_S3a}

# S3b: Acceleration scale R = sqrt(G M_b / a_*), W free (seed from S3a and a_star ~ 3700 / W^2)
fit_S3b = fit_model(galaxies, lambda x, g: build_S3(x[:2], g, x[2]), [0.5, 10.0, 20.0], [(0.02, 5.0), (0.01, 50000.0), (1.0, 500.0)])
res_S3b = evaluate_dataset(galaxies, lambda g: build_S3(fit_S3b.x[:2], g, fit_S3b.x[2]))
models_summary["S3b_scale_accel_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "d_min", "a_star", "W"], "n_free": 5, "n_scaling": 1, "best_x": [float(v) for v in fit_S3b.x], "a_star_m_s2": float(fit_S3b.x[1] * KMS2_KPC_TO_MS2), **res_S3b}

# S3c: Acceleration scale with core scaled by R_disk, W free
fit_S3c = fit_model(galaxies, lambda x, g: prim_invd2(x[0] * max(g["meta"]["Rdisk"], 0.1), max(math.sqrt(sl.G_KPC_KMS2_MSUN * g["M_b"] / x[1]), x[0]*max(g["meta"]["Rdisk"], 0.1)*1.1), x[2]), [0.3, 10.0, 20.0], [(0.01, 3.0), (0.01, 50000.0), (1.0, 500.0)])
res_S3c = evaluate_dataset(galaxies, lambda g: prim_invd2(fit_S3c.x[0] * max(g["meta"]["Rdisk"], 0.1), max(math.sqrt(sl.G_KPC_KMS2_MSUN * g["M_b"] / fit_S3c.x[1]), fit_S3c.x[0]*max(g["meta"]["Rdisk"], 0.1)*1.1), fit_S3c.x[2]))
models_summary["S3c_scale_accel_coreRd_Wfree"] = {"free_params": ["Ups_d", "Ups_b", "c_min_Rd", "a_star", "W"], "n_free": 5, "n_scaling": 2, "best_x": [float(v) for v in fit_S3c.x], "a_star_m_s2": float(fit_S3c.x[1] * KMS2_KPC_TO_MS2), **res_S3c}

# --- Part (c): RAR and BTFR comparison ---
def compute_rar_btfr(make_fn):
    log_gb_all, log_go_obs_all, log_go_mod_all = [], [], []
    btfr_mod = []
    for g in galaxies:
        Vtot, _ = eval_gal_vtot(g, make_fn(g))
        # RAR points: positive Vbar_sq
        mask = g["Vbar_sq"] > 0
        if np.any(mask):
            gb = (g["Vbar_sq"][mask] / g["r"][mask]) * KMS2_KPC_TO_MS2
            go_obs = ((g["Vobs"][mask]**2) / g["r"][mask]) * KMS2_KPC_TO_MS2
            go_mod = ((Vtot[mask]**2) / g["r"][mask]) * KMS2_KPC_TO_MS2
            log_gb_all.extend(np.log10(gb))
            log_go_obs_all.extend(np.log10(go_obs))
            log_go_mod_all.extend(np.log10(go_mod))
        if g["name"] in btfr_data and btfr_data[g["name"]]["Vf"] > 0:
            # Take model speed at outer radii (mean of last 3 points, matching SPARC Vf definition roughly)
            vf_mod = float(np.mean(Vtot[-min(3, len(Vtot)):]))
            btfr_mod.append((btfr_data[g["name"]]["log_Mb"], math.log10(btfr_data[g["name"]]["Vf"]), math.log10(max(vf_mod, 1.0))))
    log_gb_all = np.array(log_gb_all)
    log_go_obs_all = np.array(log_go_obs_all)
    log_go_mod_all = np.array(log_go_mod_all)
    rar_rms_vs_obs = float(np.sqrt(np.mean((log_go_mod_all - log_go_obs_all)**2)))
    # Compare against RAR.mrt bins / full RAR.mrt curve (McGaugh et al. 2016 RAR: g_obs = g_bar / (1 - exp(-sqrt(g_bar/g_dagger))))
    # Also interpolate RAR.mrt directly in log_gbar bins!
    bins = np.linspace(-12.5, -8.5, 9)
    rar_bins_cmp = []
    for i in range(len(bins) - 1):
        m_mrt = (rar_data["log_gbar"] >= bins[i]) & (rar_data["log_gbar"] < bins[i+1])
        m_mod = (log_gb_all >= bins[i]) & (log_gb_all < bins[i+1])
        if np.sum(m_mrt) >= 5 and np.sum(m_mod) >= 5:
            rar_bins_cmp.append({
                "log_gbar_mid": float(0.5*(bins[i]+bins[i+1])),
                "RAR_mrt_mean_log_gobs": float(np.mean(rar_data["log_gobs"][m_mrt])),
                "model_mean_log_gobs": float(np.mean(log_go_mod_all[m_mod])),
                "bias_dex": float(np.mean(log_go_mod_all[m_mod]) - np.mean(rar_data["log_gobs"][m_mrt])),
            })
    btfr_arr = np.array(btfr_mod)
    slope_obs, int_obs = np.polyfit(btfr_arr[:, 1], btfr_arr[:, 0], 1)
    slope_mod, int_mod = np.polyfit(btfr_arr[:, 2], btfr_arr[:, 0], 1)
    rms_btfr_obs = float(np.std(btfr_arr[:, 0] - (slope_obs * btfr_arr[:, 1] + int_obs)))
    rms_btfr_mod = float(np.std(btfr_arr[:, 0] - (slope_mod * btfr_arr[:, 2] + int_mod)))
    vf_rms_dex = float(np.sqrt(np.mean((btfr_arr[:, 2] - btfr_arr[:, 1])**2)))
    return {
        "rar_rms_dex_vs_sparc_obs": rar_rms_vs_obs,
        "rar_binned_bias": rar_bins_cmp,
        "btfr_n_gal": len(btfr_mod),
        "btfr_obs_slope_Mb_vs_Vf": float(slope_obs),
        "btfr_obs_scatter_dex": rms_btfr_obs,
        "btfr_mod_slope_Mb_vs_Vf": float(slope_mod),
        "btfr_mod_scatter_dex": rms_btfr_mod,
        "btfr_logVf_rms_error_dex": vf_rms_dex,
    }

rar_btfr = {
    "M1b_universal": compute_rar_btfr(lambda g: prim_invd2(fit_M1b.x[0], fit_M1b.x[1], fit_M1b.x[2])),
    "S3a_accel_W54": compute_rar_btfr(lambda g: build_S3(fit_S3a.x, g, 5.4)),
    "S3b_accel_Wfree": compute_rar_btfr(lambda g: build_S3(fit_S3b.x[:2], g, fit_S3b.x[2])),
}

# --- Part (d): Held-out alphabetical halves ---
gal_sorted = sorted(galaxies, key=lambda g: g["name"])
half1 = gal_sorted[:88]
half2 = gal_sorted[88:]

def run_holdout(name, builder, x0, bounds, is_S3=False):
    f1 = fit_model(half1, builder, x0, bounds)
    ev1_train = evaluate_dataset(half1, lambda g: builder(f1.x, g))
    ev1_test = evaluate_dataset(half2, lambda g: builder(f1.x, g))
    f2 = fit_model(half2, builder, x0, bounds)
    ev2_train = evaluate_dataset(half2, lambda g: builder(f2.x, g))
    ev2_test = evaluate_dataset(half1, lambda g: builder(f2.x, g))
    return {
        "fit_half1_x": [float(v) for v in f1.x],
        "half1_train_chi2_pt": ev1_train["chi2_per_pt"],
        "half2_test_chi2_pt": ev1_test["chi2_per_pt"],
        "fit_half2_x": [float(v) for v in f2.x],
        "half2_train_chi2_pt": ev2_train["chi2_per_pt"],
        "half1_test_chi2_pt": ev2_test["chi2_per_pt"],
    }

holdout = {
    "M1b_universal": run_holdout("M1b", lambda x, g: prim_invd2(x[0], x[1], x[2]), [0.05, 55.0, 5.4], [(0.05, 10.0), (10.5, 500.0), (0.5, 200.0)]),
    "S3b_accel_Wfree": run_holdout("S3b", lambda x, g: build_S3(x[:2], g, x[2]), [0.5, 10.0, 20.0], [(0.02, 5.0), (0.01, 50000.0), (1.0, 500.0)]),
}

out = {
    "N_gal": N_gal,
    "N_pts_tot": N_pts_tot,
    "galaxies_exceeding_W54_bound": {"count": len(exceed_W54), "examples": exceed_W54[:10]},
    "models": models_summary,
    "rar_btfr": rar_btfr,
    "holdout": holdout,
}

with open("sims/batch6/KernelFromSPARC/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("\n=== SPARC FIT SUMMARY ===")
for k, v in models_summary.items():
    print(f"{k:28s} | n_free={v['n_free']} | chi2/pt={v['chi2_per_pt']:7.2f} | Q12={v['chi2_per_pt_Q12']:7.2f} | med_gal={v['median_gal_chi2_per_pt']:6.2f} | x={v.get('best_x', [])}")
print("\n=== RAR & BTFR ===")
for k, v in rar_btfr.items():
    print(f"{k}: RAR_rms={v['rar_rms_dex_vs_sparc_obs']:.3f} dex, BTFR_slope={v['btfr_mod_slope_Mb_vs_Vf']:.2f} (obs {v['btfr_obs_slope_Mb_vs_Vf']:.2f}), Vf_err={v['btfr_logVf_rms_error_dex']:.3f} dex")
print("\n=== HOLDOUT ===")
for k, v in holdout.items():
    print(f"{k}: H1->H2 train={v['half1_train_chi2_pt']:.2f} test={v['half2_test_chi2_pt']:.2f} | H2->H1 train={v['half2_train_chi2_pt']:.2f} test={v['half1_test_chi2_pt']:.2f}")
