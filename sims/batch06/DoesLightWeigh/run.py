"""B8 DoesLightWeigh: quantitative tests of 'a mark needs a meeting' for light and neutrinos."""
import json
import math

# All cosmological & particle constants below are FROM MEMORY (textbook order-of-magnitude / standard cosmology),
# marked explicitly in output and lab notes.

# Physical constants (SI / natural units, from memory)
hbar_c_MeV_fm = 197.327  # MeV * fm
alpha_em = 1.0 / 137.036
m_e_MeV = 0.511
M_Pl_GeV = 1.2209e19     # Planck mass (non-reduced)
M_Pl_MeV = M_Pl_GeV * 1e3
sigma_T_natural = (8 * math.pi / 3) * (alpha_em / m_e_MeV)**2  # MeV^-2 (Thomson cross section)

# 1. BBN epoch: T in [0.05, 1.0] MeV (from memory)
# Radiation g_* = 10.75 (before e+- annihilation) to 3.36 (after)
# Hubble rate H = 1.66 * sqrt(g_*) * T^2 / M_Pl
# Equilibrium e+- density (T >= 0.5 MeV): n_e ~ (3/4) * (2*zeta(3)/pi^2) * 2 * T^3 ~ 0.18 * T^3 (exact Fermi-Dirac relativistic)
# Below T ~ 0.5 MeV: Boltzmann suppressed n_e ~ 2 * (m_e T / (2 pi))^(3/2) exp(-m_e / T) + residual eta_b * n_gamma
# Baryon-to-photon ratio eta_b ~ 6.1e-10 (from memory), n_gamma = (2*zeta(3)/pi^2) T^3 ~ 0.243 * T^3
zeta3 = 1.2020569
bbn_rows = []
for T in [1.0, 0.5, 0.2, 0.1, 0.07]:
    g_star = 10.75 if T >= 0.5 else 3.36
    H = 1.66 * math.sqrt(g_star) * (T**2) / M_Pl_MeV
    n_gamma = (2 * zeta3 / math.pi**2) * (T**3)
    # Electron number density (pair + ionization floor)
    if T >= m_e_MeV:
        n_e = 1.5 * (zeta3 / math.pi**2) * 2 * (T**3)  # relativistic e- + e+ (3/4 * 4 * zeta3/pi^2 * T^3)
    else:
        n_eq = 2 * ((m_e_MeV * T / (2 * math.pi))**1.5) * math.exp(-m_e_MeV / T)
        n_e = 2 * n_eq + 6.1e-10 * n_gamma
    # Klein-Nishina roughly O(sigma_T) at T ~ m_e (actually reduced by ~m_e/T above m_e, keep leading factor)
    sigma_eff = sigma_T_natural * (m_e_MeV / T if T > m_e_MeV else 1.0)
    Gamma_C = n_e * sigma_eff
    # Interaction time scale tau_int ~ 1 / sqrt(s) ~ 1 / (T + m_e) (perturbative QED Compton duration)
    tau_int = 1.0 / (T + m_e_MeV)
    duty_cycle = Gamma_C * tau_int / (1.0 + Gamma_C * tau_int)
    bbn_rows.append({
        "T_MeV": T,
        "Gamma_over_H": Gamma_C / H,
        "duty_cycle_Gamma_tau": duty_cycle,
        "R1_linear_Gamma_ratio_to_01MeV": None,  # filled below
    })
ref_G = bbn_rows[3]["Gamma_over_H"]  # T=0.1 MeV
for row in bbn_rows:
    row["R1_linear_Gamma_ratio_to_01MeV"] = row["Gamma_over_H"] / ref_G

# 2. Neutrinos at BBN and CMB (from memory: T_dec ~ 1.5 MeV, m_nu ~ 0.05 eV, N_eff = 3.04)
# T_nu = (4/11)^(1/3) T_gamma after e+- annihilation
m_nu_eV = 0.05
nu_rows = []
for epoch, T_nu_eV in [("BBN (1 MeV)", 1e6), ("BBN (0.1 MeV)", (4/11)**(1/3) * 1e5), ("CMB (z=1090)", (4/11)**(1/3) * 0.257)]:
    mean_E_eV = 3.151 * T_nu_eV
    gamma_nu = mean_E_eV / m_nu_eV
    nu_rows.append({
        "epoch": epoch,
        "T_nu_eV": T_nu_eV,
        "mean_E_over_m_nu_gamma": gamma_nu,
        "rest_meeting_rate_suppressed_by_1_over_gamma": 1.0 / gamma_nu,
        "mismatch_factor_gamma_sq": gamma_nu**2,
    })

# 3. CMB recombination (z_rec ~ 1090, z_eq ~ 3400, N_eff = 3.046; all from memory)
# Total radiation energy density rho_r = rho_gamma * (1 + 0.2271 * N_eff)
# Matter-radiation equality z_eq: rho_m(z_eq) = rho_r(z_eq)
# So at redshift z, rho_m(z) / rho_r(z) = (1 + z_eq) / (1 + z)
z_rec = 1090.0
z_eq = 3400.0
N_eff = 3.046
f_nu_in_r = (0.2271 * N_eff) / (1.0 + 0.2271 * N_eff)  # ~ 0.409
f_gamma_in_r = 1.0 - f_nu_in_r                         # ~ 0.591

matter_to_rad_rec = (1.0 + z_eq) / (1.0 + z_rec)
rho_r_frac_rec = 1.0 / (1.0 + matter_to_rad_rec)
rho_gamma_frac_rec = f_gamma_in_r * rho_r_frac_rec
rho_nu_frac_rec = f_nu_in_r * rho_r_frac_rec

# If free photons stop weighing at recombination (rho_grav,gamma -> 0):
H_ratio_after = math.sqrt(1.0 - rho_gamma_frac_rec)
delta_H_over_H = H_ratio_after - 1.0
# In linear perturbation theory, a sudden drop delta rho / rho_tot in the background/driving source
# induces an Early-ISW / potential decay delta Phi / Phi ~ O(rho_gamma_frac_rec) -> temperature boost delta T/T ~ 2 * delta Phi
# Standard Early ISW comes from residual radiation (~24% total, changing smoothly over z_eq -> z_rec).
# Turning off photons completely at z_rec removes 100% of photon gravity instantaneously (~14% of rho_tot),
# giving an abrupt ~7.3% drop in H(z_rec), ~14% drop in driving gravity Phi (Early ISW delta(C_l)/C_l ~ 2 * 0.14 ~ 30-50% on l~200),
# AND eliminating the post-recombination photon anisotropic stress / ISW trajectory.

# Also compute photon fraction at z = 3000, 1090, 500, 100
cmb_z_rows = []
for z in [3400, 1090, 500, 100, 0]:
    if z > 0:
        m_over_r = (1.0 + z_eq) / (1.0 + z)
        r_frac = 1.0 / (1.0 + m_over_r)
    else:
        # today: Omega_r ~ 9.2e-5, Omega_m+Lambda ~ 1.0 (from memory)
        r_frac = 9.2e-5
    g_frac = f_gamma_in_r * r_frac
    cmb_z_rows.append({
        "z": z,
        "rho_rad_frac": r_frac,
        "rho_gamma_frac": g_frac,
        "H_drop_if_photons_weightless": math.sqrt(1.0 - g_frac) - 1.0,
    })

out = {
    "bbn_scattering": bbn_rows,
    "neutrino_time_dilation": nu_rows,
    "cmb_recombination": {
        "z_rec_mem": z_rec,
        "z_eq_mem": z_eq,
        "N_eff_mem": N_eff,
        "f_gamma_in_radiation": f_gamma_in_r,
        "rho_rad_over_rho_tot_at_zrec": rho_r_frac_rec,
        "rho_gamma_over_rho_tot_at_zrec": rho_gamma_frac_rec,
        "H_drop_percent_at_zrec": 100.0 * delta_H_over_H,
        "z_profile": cmb_z_rows,
    },
    "mirror_box_Gamma_over_nu": {
        "example_L_1m_Gamma_Hz": 3e8,
        "note": "In a 1 m cavity, wall collision rate Gamma = c/L = 3e8 Hz > 0; R2 gives full E/c^2, R3 gives ~0 unless wall holds energy during bounce.",
    },
}

with open("sims/batch6/DoesLightWeigh/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("DoesLightWeigh OK")
for r in bbn_rows:
    print(f"T={r['T_MeV']} MeV: Gamma/H={r['Gamma_over_H']:.3e}, duty={r['duty_cycle_Gamma_tau']:.3e}")
print(f"At z_rec={z_rec}: rho_gamma/rho_tot={rho_gamma_frac_rec:.4f}, dH/H={delta_H_over_H:.4f}")
