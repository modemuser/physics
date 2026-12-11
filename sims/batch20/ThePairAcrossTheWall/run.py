import sys
sys.dont_write_bytecode = True
import math
import json
import numpy as np

M = 1.0
kappa = 1.0 / (4.0 * M)
T_H = kappa / (2.0 * math.pi)
E_inf = 0.05  # arbitrary fixed far frequency

lines = [
    "=== S1: ThePairAcrossTheWall — Spatial Shares vs Tolman Boltzmann Test ===",
    f"M = {M}, kappa = {kappa}, T_H = kappa/(2*pi) = {T_H:.8f}, fixed E_inf = {E_inf}",
    f"Tolman ratio E_loc/T_loc = E_inf/T_H = 8*pi*M*E_inf = {E_inf / T_H:.8f} (CONSTANT in rho!)",
    "",
    f"{'rho/M':>8} {'u=M/2r':>10} {'N=a/w':>10} {'phi':>10} {'2*phi':>10} {'E_eff(rho)':>12} {'alpha/omega':>12} {'exp(-E_inf/T_H)':>16}"
]

rows = []
for rho in [0.55, 0.7, 1.0, 1.5, 2.5, 5.0, 10.0, 50.0]:
    u = M / (2.0 * rho)
    alpha = 0.5 * (1.0 - u)
    omega = 0.5 * (1.0 + u)
    N = alpha / omega
    phi = 0.5 * math.log(omega / alpha)
    E_eff = 2.0 * phi * T_H
    tolman_const = math.exp(-E_inf / T_H)
    lines.append(f"{rho:8.3f} {u:10.6f} {N:10.6f} {phi:10.6f} {2*phi:10.6f} {E_eff:12.6f} {N:12.6f} {tolman_const:16.8f}")
    rows.append({
        "rho": rho, "u": u, "N": N, "phi": phi, "two_phi": 2 * phi,
        "E_eff": E_eff, "tolman_const": tolman_const
    })

# Also compare Unruh/Rindler mode hinge point: tan lambda_mode = exp(-pi E / kappa)
lines.append("")
lines.append("--- Unruh/Rindler mode hinge (tan lambda_mode = exp(-pi E / kappa), phi_mode = -pi E / kappa) ---")
mode_rows = []
for E in [0.01, 0.05, 0.1, 0.2, 0.5]:
    phi_m = -math.pi * E / kappa
    lam_m = math.atan(math.exp(phi_m))
    omega_m = math.sin(lam_m) ** 2
    alpha_m = math.cos(lam_m) ** 2
    fermi_fac = 1.0 / (math.exp(E / T_H) + 1.0)
    ent = -alpha_m * math.log(alpha_m) - omega_m * math.log(omega_m)
    lines.append(f"  E={E:.3f}: phi_m={phi_m:.6f}, omega_m={omega_m:.8f}, n_FD={fermi_fac:.8f}, diff={abs(omega_m-fermi_fac):.2e}, S_mode={ent:.6f}")
    mode_rows.append({"E": E, "phi_m": phi_m, "omega_m": omega_m, "n_FD": fermi_fac, "diff": abs(omega_m - fermi_fac), "S_mode": ent})

lines.append("")
lines.append("VERDICT: Spatial shares (alpha(rho), omega(rho)) have 2*phi(rho) varying from 0 to +inf,")
lines.append("so alpha/omega = exp(-2*phi(rho)) is NOT exp(-E_loc/T_loc) for any fixed far frequency E_inf.")
lines.append("Matching requires position-dependent E_eff(rho) = -ln(N(rho))/(8*pi*M) -> +inf at rho = M/2.")

out = "\n".join(lines) + "\n"
with open("sims/batch20/ThePairAcrossTheWall/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/ThePairAcrossTheWall/results.json", "w") as f:
    json.dump({"rows": rows, "mode_rows": mode_rows}, f, indent=2)
print(out)
