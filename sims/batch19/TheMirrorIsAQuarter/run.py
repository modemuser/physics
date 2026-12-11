import sys
sys.dont_write_bytecode = True
import json
import sympy as sp

phi, M, rho, B, k = sp.symbols('phi M rho B k', positive=True)

# 1. Complex quarter turn
res_tanh_q = sp.simplify(sp.tanh(phi + sp.I * sp.pi / 2) - 1 / sp.tanh(phi))
res_N_q = sp.simplify(sp.exp(-2 * (phi + sp.I * sp.pi / 2)) + sp.exp(-2 * phi))

u = M / (2 * rho)
rho_p = M**2 / (4 * rho)
u_p = sp.simplify(M / (2 * rho_p))
alpha = (1 - u) / 2
omega = (1 + u) / 2
alpha_p = sp.simplify((1 - u_p) / 2)
omega_p = sp.simplify((1 + u_p) / 2)
N = alpha / omega
N_p = sp.simplify(alpha_p / omega_p)
psi = 2 * omega
psi_p = sp.simplify(2 * omega_p)

drho_p = sp.diff(rho_p, rho)
res_u = sp.simplify(u_p - 1 / u)
res_N = sp.simplify(N_p + N)
res_alpha = sp.simplify(alpha_p + alpha / u)
res_omega = sp.simplify(omega_p - omega / u)
res_sum = sp.simplify(alpha_p + omega_p - 1)
res_psi = sp.simplify(psi_p - psi / u)
res_radial = sp.simplify(psi_p**4 * drho_p**2 - psi**4)
res_angular = sp.simplify(psi_p**4 * rho_p**2 - psi**4 * rho**2)

# 2. Whole counts mirror
rho_k = (M / 2) * B / (B - 2 * k)
rho_k_p = sp.simplify(M**2 / (4 * rho_k))
res_discrete = sp.simplify(rho_k_p - (M / 2 - k * M / B))

lines = [
    "=== T5: TheMirrorIsAQuarter ===",
    f"tanh(phi + i*pi/2) - 1/tanh(phi) = {res_tanh_q}",
    f"exp(-2(phi + i*pi/2)) + exp(-2*phi) = {res_N_q}",
    f"u' - 1/u = {res_u}",
    f"N' + N = {res_N}",
    f"alpha' + alpha/u = {res_alpha}",
    f"omega' - omega/u = {res_omega}",
    f"alpha' + omega' - 1 = {res_sum}",
    f"psi' - psi/u = {res_psi}",
    f"radial metric: psi'^4 (drho'/drho)^2 - psi^4 = {res_radial}",
    f"angular metric: psi'^4 rho'^2 - psi^4 rho^2 = {res_angular}",
    f"discrete shell mirror: rho_k' - (M/2 - k*M/B) = {res_discrete}",
]

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheMirrorIsAQuarter/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheMirrorIsAQuarter/results.json", "w") as f:
    json.dump({l.split(" = ")[0]: l.split(" = ")[1] for l in lines[1:]}, f, indent=2)
print(out)
