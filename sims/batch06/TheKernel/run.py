"""A2 TheKernel: exact 1/d^2 convolution on SPARC NGC3198 & DDO154, and (w_n, d_n) stack family."""
import sys
sys.path.insert(0, "sims/batch6")
import json
import math
import numpy as np
import sympy as sp
import sparc_lib as sl

W = 5.4  # from memory
samples = {m["name"]: m for m in sl.load_sparc_sample()}

# --- (a) Exact SymPy check of power-law inversion ---
r, alpha, M_b, G_s = sp.symbols('r alpha M_b G', positive=True)
V_sq = r**(2 * alpha)
M_enc = r * V_sq / G_s
rho_dark_sym = sp.simplify(sp.diff(M_enc, r) / (4 * sp.pi * r**2))
# Exponent of r in rho_dark: 2*alpha - 2; at alpha = 0 -> r^(-2)

# --- (b) Real SPARC galaxy convolutions for (d_min, R) grid ---
def make_invd2(d_min, R_max, W_tot=W):
    A = W_tot / (4.0 * math.pi * (R_max - d_min))
    def fn(a, b):
        lo = np.maximum(a, d_min)
        hi = np.minimum(b, R_max)
        valid = hi > lo
        out = np.zeros_like(a, dtype=float)
        out[valid] = A * np.log(hi[valid] / lo[valid])
        return out
    return fn

def halo_density_profile(s_eval, rp_grid, dM_grid, d_min, R_max):
    """Evaluate sphericalized dark density rho_dark(s) directly from shell integral."""
    A = W / (4.0 * math.pi * (R_max - d_min))
    a = np.abs(s_eval[:, None] - rp_grid[None, :])
    b = s_eval[:, None] + rp_grid[None, :]
    lo = np.maximum(a, d_min)
    hi = np.minimum(b, R_max)
    valid = hi > lo
    I_ab = np.zeros_like(a)
    I_ab[valid] = A * np.log(hi[valid] / lo[valid])
    # rho_dark(s) = (1 / (2 s)) sum_{rp} (I_ab / rp) dM_grid
    rho = np.sum(I_ab * (dM_grid[None, :] / rp_grid[None, :]), axis=1) / (2.0 * s_eval)
    return rho

pairs = [(0.2, 30.0), (1.0, 35.0), (2.0, 30.0), (5.0, 50.0), (10.0, 60.0), (0.2, 5.0)]
sparc_conv = {}
for name in ["NGC3198", "DDO154"]:
    meta = samples[name]
    gal = sl.load_rotmod(name)
    r_grid, dM_tot, _, _, _ = sl.build_baryon_shell_profile(gal, meta)
    M_b_tot = float(np.sum(dM_tot))
    # Baryon half-mass radius r50_b:
    M_cum = np.cumsum(dM_tot)
    r50_b = float(np.interp(0.5 * M_b_tot, M_cum, r_grid))

    V_bar_sq = sl.vbar_sq(gal)
    rows = []
    s_prof = np.linspace(0.15, max(float(gal["r"][-1]) * 1.2, 65.0), 120)
    for d_min, R_max in pairs:
        if d_min >= R_max:
            continue
        M_dark_obs = sl.convolve_shells_radial(gal["r"], r_grid, dM_tot, make_invd2(d_min, R_max), W)
        V_dark_sq = sl.G_KPC_KMS2_MSUN * M_dark_obs / gal["r"]
        V_tot = np.sqrt(np.maximum(0.0, V_bar_sq + V_dark_sq))
        chi2_pt = float(np.mean(((gal["Vobs"] - V_tot) / np.maximum(gal["errV"], 1.0))**2))
        rho_prof = halo_density_profile(s_prof, r_grid, dM_tot, d_min, R_max)
        # Core radius: radius where rho_dark drops to 1/2 of its maximum (or peak radius if shell-like)
        idx_peak = int(np.argmax(rho_prof))
        rho_max = float(rho_prof[idx_peak])
        # Find outer half-maximum radius past idx_peak
        post = rho_prof[idx_peak:]
        s_post = s_prof[idx_peak:]
        below = np.where(post <= 0.5 * rho_max)[0]
        r_half_max = float(s_post[below[0]]) if len(below) > 0 else float(s_post[-1])
        # Outer log-slope around R/2 (where d_min < r < R):
        mid_mask = (s_prof > max(2.0 * d_min, 1.5 * r50_b)) & (s_prof < 0.8 * R_max) & (rho_prof > 0)
        slope_mid = None
        if np.sum(mid_mask) >= 3:
            slope_mid = float(np.polyfit(np.log(s_prof[mid_mask]), np.log(rho_prof[mid_mask]), 1)[0])
        rows.append({
            "d_min_kpc": d_min,
            "R_max_kpc": R_max,
            "V_plateau_pred_kms": math.sqrt(W * sl.G_KPC_KMS2_MSUN * M_b_tot / (R_max - d_min)),
            "rho_peak_r_kpc": float(s_prof[idx_peak]),
            "r_core_halfmax_kpc": r_half_max,
            "rho_slope_mid": slope_mid,
            "V_tot_at_rmax_kms": float(V_tot[-1]),
            "V_obs_at_rmax_kms": float(gal["Vobs"][-1]),
            "chi2_per_pt": chi2_pt,
        })
    sparc_conv[name] = {
        "Rdisk_kpc": meta["Rdisk"],
        "r50_b_kpc": r50_b,
        "M_b_Msun": M_b_tot,
        "Vflat_obs_kms": meta["Vflat"],
        "R_ideal_from_plateau_kpc": W * sl.G_KPC_KMS2_MSUN * M_b_tot / (meta["Vflat"]**2),
        "models": rows,
    }

# --- (c) Exact SymPy integral for 3D random walk with w(n) = n^(-gamma) ---
n_s, d_s, sig_s, gam_s = sp.symbols('n d sigma gamma', positive=True)
integrand_rw = n_s**(-gam_s) * (2 * sp.pi * n_s * sig_s**2)**(-sp.Rational(3, 2)) * sp.exp(-d_s**2 / (2 * n_s * sig_s**2))
# Substitute u = d^2 / (2 * n * sig^2): integral becomes power of d times Gamma(gamma + 1/2)
K_rw_exact = sp.simplify(sp.integrate(integrand_rw, (n_s, 0, sp.oo)))
# Check exponent for gamma = 0 (const w_n -> 1/d) and gamma = 1/2 (w_n ~ n^-1/2 -> 1/d^2):
K_rw_gam0 = sp.simplify(K_rw_exact.subs(gam_s, 0))
K_rw_gam_half = sp.simplify(K_rw_exact.subs(gam_s, sp.Rational(1, 2)))

out = {
    "power_law_rho_dark": str(rho_dark_sym),
    "sparc_convolutions": sparc_conv,
    "random_walk_exact_integral": {
        "general_gamma": str(K_rw_exact),
        "gamma_0_const_weight": str(K_rw_gam0),
        "gamma_half_n_minus_half": str(K_rw_gam_half),
    },
    "stack_family_d_n_beta_w_n_minus_gamma": "gamma = 1 - beta for 0 < beta <= 1 (w_n proportional to dd_n/dn)",
}

with open("sims/batch6/TheKernel/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("TheKernel OK")
print("rho_dark(V~r^alpha) =", rho_dark_sym)
print("RW gamma=0:", K_rw_gam0, "| RW gamma=1/2:", K_rw_gam_half)
for name, d in sparc_conv.items():
    print(f"=== {name} (Rd={d['Rdisk_kpc']}, r50_b={d['r50_b_kpc']:.2f}, R_ideal={d['R_ideal_from_plateau_kpc']:.2f} kpc) ===")
    for m in d["models"]:
        print(f"  d_min={m['d_min_kpc']}, R={m['R_max_kpc']}: r_core={m['r_core_halfmax_kpc']:.2f}, peak_r={m['rho_peak_r_kpc']:.2f}, slope={m['rho_slope_mid']}, V_plat={m['V_plateau_pred_kms']:.1f}, chi2/pt={m['chi2_per_pt']:.2f}")
