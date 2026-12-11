"""A10 TheirLight: extra radiation Delta N_eff from other worlds' light/radiation."""
import json

W = 5.4  # from memory, starting assumption
g_gamma = 2.0
g_epm = 3.5          # (7/8) * 4
g_3nu = 5.25         # (7/8) * 6
g_1nu = 1.75         # (7/8) * 2
g_star_bbn_1MeV = g_gamma + g_epm + g_3nu  # 10.75

# Ciarcelluti (arXiv:astro-ph/0409633) 1-copy bound: x = T'/T < 0.64 (from partly read paper in shadow-worlds-2026-12-03.md)
x_ciarc = 0.64
dNeff_1copy_T1 = g_star_bbn_1MeV / g_1nu
dNeff_ciarc_bound = dNeff_1copy_T1 * (x_ciarc ** 4)

# Modern Planck/BBN bound (from memory): Delta N_eff < 0.30 (roughly 2-sigma)
dNeff_modern_mem = 0.30

# Weight W = 5.4 at T' = T before e+- annihilation (T ~ 1 MeV)
dNeff_W_full_1MeV = W * (g_star_bbn_1MeV / g_1nu)
dNeff_W_photons_1MeV = W * (g_gamma / g_1nu)

# After e+- annihilation (T < 0.1 MeV, e.g. at He4 freezeout/deuterium & CMB):
# T_nu = (4/11)^(1/3) T_gamma
r_nu_gamma = (4.0 / 11.0) ** (4.0 / 3.0)
g_1nu_after = g_1nu * r_nu_gamma
g_star_after = g_gamma + 3.0 * g_1nu_after  # ~ 3.3626
dNeff_W_full_after = W * (g_star_after / g_1nu_after)
dNeff_W_photons_after = W * (g_gamma / g_1nu_after)

# Required T'/T to satisfy bounds at fixed W = 5.4
x_max_ciarc_W = (dNeff_ciarc_bound / dNeff_W_full_1MeV) ** 0.25
x_max_modern_W = (dNeff_modern_mem / dNeff_W_full_1MeV) ** 0.25
x_max_modern_photons_after = (dNeff_modern_mem / dNeff_W_photons_after) ** 0.25

out = {
    "W": W,
    "ciarcelluti_1copy_x_bound": x_ciarc,
    "ciarcelluti_implied_dNeff_bound": dNeff_ciarc_bound,
    "modern_dNeff_bound_mem": dNeff_modern_mem,
    "before_epm_1MeV": {
        "dNeff_1copy_T1": dNeff_1copy_T1,
        "dNeff_W54_full_SM": dNeff_W_full_1MeV,
        "dNeff_W54_photons_only": dNeff_W_photons_1MeV,
        "excess_vs_ciarc_full": dNeff_W_full_1MeV / dNeff_ciarc_bound,
        "excess_vs_ciarc_photons": dNeff_W_photons_1MeV / dNeff_ciarc_bound,
        "excess_vs_modern_full": dNeff_W_full_1MeV / dNeff_modern_mem,
    },
    "after_epm_sub100keV_CMB": {
        "g_1nu_effective": g_1nu_after,
        "g_star_after": g_star_after,
        "dNeff_W54_full_rad": dNeff_W_full_after,
        "dNeff_W54_photons_only": dNeff_W_photons_after,
        "excess_vs_ciarc_photons": dNeff_W_photons_after / dNeff_ciarc_bound,
        "excess_vs_modern_photons": dNeff_W_photons_after / dNeff_modern_mem,
    },
    "required_T_prime_over_T_for_W54": {
        "vs_ciarc_full": x_max_ciarc_W,
        "vs_modern_full": x_max_modern_W,
        "vs_modern_photons_after": x_max_modern_photons_after,
    },
}

with open("sims/batch6/TheirLight/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("TheirLight OK")
print(f"1 MeV full SM: dNeff = {dNeff_W_full_1MeV:.2f} ({dNeff_W_full_1MeV/dNeff_ciarc_bound:.1f}x Ciarcelluti, {dNeff_W_full_1MeV/dNeff_modern_mem:.1f}x modern)")
print(f"1 MeV photons only: dNeff = {dNeff_W_photons_1MeV:.2f} ({dNeff_W_photons_1MeV/dNeff_ciarc_bound:.1f}x Ciarcelluti)")
print(f"After e+- photons only: dNeff = {dNeff_W_photons_after:.2f} (full rad {dNeff_W_full_after:.2f})")
print(f"Required T'/T: < {x_max_ciarc_W:.3f} (Ciarcelluti) / < {x_max_modern_W:.3f} (modern)")
