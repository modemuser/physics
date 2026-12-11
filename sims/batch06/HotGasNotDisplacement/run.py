"""A11 HotGasNotDisplacement: test hot diffuse gas halos against SPARC with ONLY W free."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
from scipy.optimize import minimize_scalar
import sparc_lib as sl

samples = sl.load_sparc_sample()
galaxies = []
for meta in samples:
    gal = sl.load_rotmod(meta["name"])
    r_grid, dM_tot, _, _, _ = sl.build_baryon_shell_profile(gal, meta)
    M_b = float(np.sum(dM_tot))
    galaxies.append({
        "name": meta["name"],
        "meta": meta,
        "r": gal["r"],
        "Vobs": gal["Vobs"],
        "errV": np.maximum(gal["errV"], 1.0),
        "Vbar_sq": sl.vbar_sq(gal),
        "M_b": M_b,
    })

N_pts = sum(len(g["r"]) for g in galaxies)

# Textbook hot CGM isothermal / pseudo-isothermal halo:
# rho_hot(r) = rho_0 / (1 + (r / r_c)^2)
# Exact enclosed mass: M_hot(<r) = 4 * pi * rho_0 * r_c^3 * (r/r_c - arctan(r/r_c))
# Asymptotic circular speed squared: V_inf^2 = 4 * pi * G * rho_0 * r_c^2
# So V_hot^2(r) = V_inf^2 * (1 - (r_c / r) * arctan(r / r_c))!
#
# To keep ONLY total weight W free (NO per-galaxy free parameters beyond global Ups_d=0.5, Ups_b=0.7):
# We must fix the hot gas profile from textbook / ordinary galaxy properties:
#
# Model H1 (Fixed MW-like isothermal hot halo, e.g. Foot 2014 T_halo ~ 200 eV -> V_inf_1 = 220 km/s, r_c = 5 kpc, scaled by W):
#   V_dark^2(r) = W * V_inf_1^2 * (1 - (r_c/r) * arctan(r/r_c)) / f_norm (where W is total dark/stellar-MW ratio, or simply prefactor A_W = W * V_inf_1^2)
#   Wait: strictly, if other worlds' CGM has M_hot(<R_vir) = f_cgm * M_b (constant cosmic hot-to-cold ratio)
#   in an isothermal halo out to R_vir:
#     M_hot(<R_vir) ~ 4*pi*rho_0*r_c^2 * R_vir = W_eff * M_b  =>  V_inf^2 = W_eff * G * M_b / R_vir.
#
# Model H2 (Self-similar baryon-scaled isothermal CGM: r_c = 2 * R_disk, R_vir = 10 * R_disk -> V_inf^2 = W_eff * G M_b / R_vir):
#   Only W_eff free!
#
# Model H3 (Cosmic virial-acceleration-scaled isothermal CGM: R_vir = sqrt(G M_b / a_vir), r_c = 2 * R_disk,
#   with a_vir fixed at textbook halo-virial scale ~ 1.2e-10 m/s^2? NO - choosing a_vir would add a parameter!
#   Use textbook virial scaling from memory: M_vir ~ (1 + f_cosmic) M_b with Delta_vir * rho_crit -> R_vir ~ (M_b)^{1/3}!
#   Specifically, at z=0, M_200 = 200 * rho_crit * (4/3)*pi*R_200^3 with rho_crit = 136 M_sun/kpc^3 (H0=70, from memory):
#   If M_200 = (Omega_m / Omega_b) * M_b ~ 6.4 * M_b (linear world-like scaling!), then R_200 = (3 * 6.4 M_b / (800 pi rho_crit))^(1/3)
#   = 53.5 kpc * (M_b / 1e10)^0.3333! That has ZERO extra free numbers beyond textbook rho_crit & W!
#   Let's also check H3b with stellar-to-halo mass relation? That has free scatter/parameters; stick to strict "only W free" + textbook!)

rho_crit_Msun_kpc3 = 136.0  # H0=70 km/s/Mpc -> 3 H0^2 / (8 pi G) = 136 M_sun / kpc^3 (from memory)
KMS2_KPC_TO_MS2 = 1e6 / 3.08567758e19

def eval_hot_model(vdark_fn):
    def obj(W_val):
        tot = 0.0
        for g in galaxies:
            vd2 = vdark_fn(g, W_val)
            vtot = np.sqrt(np.maximum(0.0, g["Vbar_sq"] + vd2))
            tot += float(np.sum(((g["Vobs"] - vtot) / g["errV"])**2))
        return tot
    res = minimize_scalar(obj, bounds=(0.01, 200.0), method="bounded")
    W_best = float(res.x)
    tot_chi2 = 0.0
    tot_chi2_q12 = 0.0
    tot_pts_q12 = 0
    per_gal = []
    for g in galaxies:
        vd2 = vdark_fn(g, W_best)
        vtot = np.sqrt(np.maximum(0.0, g["Vbar_sq"] + vd2))
        c2 = float(np.sum(((g["Vobs"] - vtot) / g["errV"])**2))
        n = len(g["r"])
        tot_chi2 += c2
        if g["meta"]["Q"] <= 2:
            tot_chi2_q12 += c2
            tot_pts_q12 += n
        per_gal.append((c2 / n, g["name"], g["meta"]["Vflat"], g["M_b"]))
    per_gal.sort(reverse=True)
    return {
        "W_best": W_best,
        "chi2_total": tot_chi2,
        "N_pts": N_pts,
        "chi2_per_pt": tot_chi2 / N_pts,
        "chi2_per_pt_Q12": tot_chi2_q12 / tot_pts_q12,
        "median_gal_chi2_per_pt": float(np.median([x[0] for x in per_gal])),
        "worst_5": [{"name": x[1], "chi2_pt": x[0], "Vflat": x[2], "M_b": x[3]} for x in per_gal[:5]],
    }

# H1: Fixed MW isothermal gas halo (V_inf_base = 220 km/s, r_c = 5 kpc, from memory) scaled by W/5.4
def vd2_H1(g, W):
    r = g["r"]
    rc = 5.0
    return (W / 5.4) * (220.0**2) * (1.0 - (rc / r) * np.arctan(r / rc))

# H2: Disk-scaled isothermal CGM (R_vir = 50 * R_disk, r_c = 2 * R_disk, M_hot(R_vir) = W * M_b)
def vd2_H2(g, W):
    r = g["r"]
    Rd = max(g["meta"]["Rdisk"], 0.1)
    rc = 2.0 * Rd
    Rvir = 50.0 * Rd
    # Exact M_hot(<r) / M_hot(<Rvir) = (r - rc*atan(r/rc)) / (Rvir - rc*atan(Rvir/rc))
    denom = Rvir - rc * math.atan(Rvir / rc)
    M_r = W * g["M_b"] * (r - rc * np.arctan(r / rc)) / denom
    return sl.G_KPC_KMS2_MSUN * M_r / r

# H3: Cosmic spherical-collapse virial scaling (R_200 from 200 * rho_crit and M_200 = 6.4 * M_b, r_c = 2 * R_disk, M_hot(R_200) = W * M_b)
def vd2_H3(g, W):
    r = g["r"]
    Rd = max(g["meta"]["Rdisk"], 0.1)
    rc = 2.0 * Rd
    M200 = 6.4 * g["M_b"]
    R200 = (3.0 * M200 / (4.0 * math.pi * 200.0 * rho_crit_Msun_kpc3)) ** (1.0 / 3.0)
    denom = max(R200 - rc * math.atan(R200 / rc), 1e-6)
    M_r = W * g["M_b"] * (r - rc * np.arctan(r / rc)) / denom
    return sl.G_KPC_KMS2_MSUN * M_r / r

# H4: Same H3 with W fixed = 5.4 * 0.85 (hot gas fraction ~85% of shadow halo baryons, 0 free halo params beyond Ups_d, Ups_b!)
res_H1 = eval_hot_model(vd2_H1)
res_H2 = eval_hot_model(vd2_H2)
res_H3 = eval_hot_model(vd2_H3)

# Also evaluate H3 at fixed W = 5.4 (and W = 4.6 = 5.4 * 0.85):
tot_H3_W54 = 0.0
for g in galaxies:
    vd2 = vd2_H3(g, 5.4)
    vtot = np.sqrt(np.maximum(0.0, g["Vbar_sq"] + vd2))
    tot_H3_W54 += float(np.sum(((g["Vobs"] - vtot) / g["errV"])**2))

out = {
    "H1_fixed_MW_isothermal_W_free": {"n_free": 3, "free_params": ["Ups_d=0.5", "Ups_b=0.7", "W"], **res_H1},
    "H2_Rdisk_isothermal_W_free": {"n_free": 3, "free_params": ["Ups_d=0.5", "Ups_b=0.7", "W"], **res_H2},
    "H3_cosmic_R200_isothermal_W_free": {"n_free": 3, "free_params": ["Ups_d=0.5", "Ups_b=0.7", "W"], **res_H3},
    "H3_at_W_5p4_fixed": {"n_free": 2, "chi2_per_pt": tot_H3_W54 / N_pts},
}

with open("sims/batch6/HotGasNotDisplacement/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("HotGasNotDisplacement OK")
for k, v in out.items():
    print(f"{k}: n_free={v.get('n_free')}, W_best={v.get('W_best', 5.4):.2f}, chi2/pt={v['chi2_per_pt']:.2f}, med={v.get('median_gal_chi2_per_pt', 'N/A')}")
