"""A8 ThroughTheEons: linear CMB & structure-growth test of averaged same-T shadow worlds."""
import json
import math

# Cosmological quantities FROM MEMORY (textbook Planck/LCDM values, marked in lab notes & note):
r_s_Mpc = 147.0       # comoving sound horizon at recombination (Mpc)
k_D_Mpc_inv = 0.14    # Silk damping scale at recombination (Mpc^-1)
z_eq = 3400.0
z_rec = 1090.0
W = 5.4               # total dark/baryon ratio (from memory)
Omega_b_h2 = 0.0224
Omega_c_h2 = 0.120

# 1. Fourier kernel K_hat(k) for A2-type 1/d^2 kernel on [d_min, R_com] (and Gaussian of rms d_rms)
# Normalized so K_hat(0) = W = 5.4:
# For K(d) = A / d^2 on [0, R]: K_hat(k) = W * Si(k R) / (k R), where Si(x) = int_0^x (sin t / t) dt
def Si(x, nsteps=400):
    if x == 0:
        return 0.0
    dt = x / nsteps
    acc = 0.0
    for i in range(nsteps):
        t = (i + 0.5) * dt
        acc += math.sin(t) / t
    return acc * dt

def K_hat_invd2(k, R):
    if k * R < 1e-8:
        return W * (1.0 - (k * R)**2 / 18.0)
    return W * Si(k * R) / (k * R)

def K_hat_gauss(k, d_rms):
    return W * math.exp(-0.5 * (k * d_rms)**2 / 3.0)  # 3D rms: <d_x^2> = d_rms^2 / 3

# Acoustic peak wavenumbers k_m ~ m * pi / r_s (from memory: l_m ~ m * pi * D_A / r_s)
peaks = []
for m in [1, 2, 3]:
    k_m = m * math.pi / r_s_Mpc
    # Linear baryon transfer proxy at recombination: oscillatory cos(k r_s) * exp(-(k/k_D)^2)
    T_b_osc = abs(math.cos(k_m * r_s_Mpc)) * math.exp(-(k_m / k_D_Mpc_inv)**2)
    row = {
        "peak": m,
        "k_Mpc_inv": k_m,
        "silk_damping_exp": math.exp(-(k_m / k_D_Mpc_inv)**2),
        "K_hat_R_0p1Mpc": K_hat_invd2(k_m, 0.1),
        "K_hat_R_1Mpc": K_hat_invd2(k_m, 1.0),
        "K_hat_R_10Mpc": K_hat_invd2(k_m, 10.0),
        "K_hat_R_100Mpc": K_hat_invd2(k_m, 100.0),
    }
    peaks.append(row)

# Scale below which averaging suppresses K_hat(k) by 50%: Si(x)/x = 0.5 at x = 3.6350 -> k_avg ~ 3.635 / R
# Compare against sound horizon r_s = 147 Mpc (k_1 = pi / r_s = 0.0214 Mpc^-1)
# For averaging to even reach 50% at the 1st peak, R must be >= 3.635 / 0.0214 = 170.1 Mpc (comoving)!
x_half = 3.6350  # Si(3.6350)/3.6350 = 0.5000
k_1 = math.pi / r_s_Mpc
R_required_50pct_peak1 = x_half / k_1

# 2. Independent/uncorrelated worlds: variance of sum = sum w_n^2 * P_b(k) = (W^2 / N) * P_b(k)
uncorr = []
for N in [15, 100, 1000, 1e6, 1e43]:
    rms_ratio = W / math.sqrt(N)
    uncorr.append({"N_eff": N, "P_dark_over_P_b": (W**2)/N, "rms_delta_dark_over_delta_b": rms_ratio})

# 3. Structure growth suppression (b)(ii):
# CDM grows by factor ~(1 + 1.5 * a_rec / a_eq) from equality to recombination (Meszaros factor 1 + 3/2 * y)
# With z_eq = 3400, z_rec = 1090: y_rec = (1 + z_eq) / (1 + z_rec) = 3401 / 1091 = 3.117
# Linear CDM growth enhancement factor relative to uncoupled T'=T baryons (which oscillate instead of growing):
y_rec = (1.0 + z_eq) / (1.0 + z_rec)
cdm_growth_z_eq_to_rec = 1.0 + 1.5 * y_rec  # ~ 5.68
# Baryon-photon potential decays inside horizon; after z_rec baryons catch up to existing CDM wells,
# whereas with T'=T shadow baryons, no wells exist at k > k_1 until z < z_rec (delta_1090 smaller by >~5.7x,
# plus Silk damping exp(-(k/k_D)^2) at galaxy scales k ~ 1 Mpc^-1).

# 4. Ciarcelluti decoupling redshift: 1 + z'_dec ~ 1100 / x (from shadow-worlds-2026-12-03.md)
ciarc_table = []
for x in [1.0, 0.64, 0.34, 0.30, 0.20]:
    z_dec_prime = 1100.0 / x - 1.0
    ciarc_table.append({
        "x_Tprime_over_T": x,
        "z_dec_prime": z_dec_prime,
        "before_equality": z_dec_prime > z_eq,
    })

# 5. Cosmic time at z = 2 vs z = 0 (matter+Lambda approx, from memory: t_0 = 13.8 Gyr, t(z=2) = 3.3 Gyr)
t_ratio_z2 = 3.3 / 13.8

out = {
    "cosmology_from_memory": {
        "r_s_Mpc": r_s_Mpc,
        "k_D_Mpc_inv": k_D_Mpc_inv,
        "z_eq": z_eq,
        "z_rec": z_rec,
        "W": W,
    },
    "peaks_correlated_displaced": peaks,
    "R_comoving_Mpc_for_50pct_averaging_at_peak1": R_required_50pct_peak1,
    "uncorrelated_worlds": uncorr,
    "structure_growth_z_eq_to_rec": {
        "y_rec": y_rec,
        "cdm_meszaros_factor_at_zrec": cdm_growth_z_eq_to_rec,
    },
    "ciarcelluti_decoupling": ciarc_table,
    "high_z_spread_ratio_z2": {
        "t_z2_over_t0_mem": t_ratio_z2,
        "R_diffusive_sqrt_t": math.sqrt(t_ratio_z2),
        "R_ballistic_t": t_ratio_z2,
    },
}

with open("sims/batch6/ThroughTheEons/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("ThroughTheEons OK")
for p in peaks:
    print(f"Peak {p['peak']} (k={p['k_Mpc_inv']:.4f}): K_hat(R=0.1)={p['K_hat_R_0p1Mpc']:.4f}, K_hat(R=10)={p['K_hat_R_10Mpc']:.4f}, K_hat(R=100)={p['K_hat_R_100Mpc']:.4f}")
print(f"Comoving R needed for 50% averaging at peak 1: {R_required_50pct_peak1:.1f} Mpc (vs r_s={r_s_Mpc} Mpc)")
print(f"Meszaros CDM growth factor z_eq->z_rec: {cdm_growth_z_eq_to_rec:.2f}")
