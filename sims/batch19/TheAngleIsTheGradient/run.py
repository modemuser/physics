import sys
sys.dont_write_bytecode = True
import json
import math
import sympy as sp

u = sp.Symbol('u', real=True, nonnegative=True)
phi = sp.Symbol('phi', real=True, nonnegative=True)
theta = sp.Symbol('theta', real=True)

alpha_u = (1 - u) / 2
omega_u = (1 + u) / 2
tau_u = 2 * sp.sqrt(alpha_u * omega_u)
N_u = alpha_u / omega_u
psi_u = 2 * omega_u

lines = []
lines.append("=== T1: TheAngleIsTheGradient (SymPy + mpmath/float checks) ===")

# 1. Identities in u -> theta = asin(u)
theta_expr = sp.asin(u)
res_tau = sp.simplify(tau_u - sp.cos(theta_expr))
res_sin = sp.simplify(u - sp.sin(theta_expr))
res_prod = sp.simplify(alpha_u * omega_u - sp.cos(theta_expr)**2 / 4)
res_psi = sp.simplify(psi_u - (1 + sp.sin(theta_expr)))
# tan^2(pi/4 - theta/2) check
N_theta = sp.tan(sp.pi/4 - theta/2)**2
res_N_trig = sp.simplify(sp.trigsimp((1 - sp.sin(theta))/(1 + sp.sin(theta)) - N_theta))

lines.append(f"tau - cos(asin(u)) = {res_tau}")
lines.append(f"alpha*omega - cos^2(asin(u))/4 = {res_prod}")
lines.append(f"psi - (1 + sin(asin(u))) = {res_psi}")
lines.append(f"(1 - sin(theta))/(1 + sin(theta)) - tan^2(pi/4 - theta/2) = {res_N_trig}")

# 2. Identities in phi with u = tanh(phi)
u_phi = sp.tanh(phi)
alpha_phi = (1 - u_phi) / 2
omega_phi = (1 + u_phi) / 2
N_phi = sp.simplify(alpha_phi / omega_phi)
res_N_phi = sp.simplify(N_phi.rewrite(sp.exp) - sp.exp(-2*phi))
theta_phi = sp.asin(sp.tanh(phi))
dtheta_dphi = sp.simplify(sp.diff(theta_phi, phi) - sp.sech(phi))
res_cos_sech = sp.simplify(sp.cos(theta_phi) - sp.sech(phi))
# For real phi >= 0, sech(phi) = sqrt(1 - tanh^2(phi))
max_err_N = 0.0
max_err_gd = 0.0
max_err_tan = 0.0
for val in [0.0, 0.01, 0.25, 0.5, 1.0, 2.5, 5.0]:
    u_v = math.tanh(val)
    th_v = math.asin(u_v)
    n_v = (1 - u_v) / (1 + u_v)
    max_err_N = max(max_err_N, abs(n_v - math.exp(-2*val)))
    max_err_tan = max(max_err_tan, abs(n_v - math.tan(math.pi/4 - th_v/2)**2))
    max_err_gd = max(max_err_gd, abs(math.cos(th_v) - 1.0/math.cosh(val)))

lines.append(f"N(tanh(phi)) - exp(-2*phi) symbolic = {res_N_phi}")
lines.append(f"d(asin(tanh(phi)))/dphi - sech(phi) symbolic = {dtheta_dphi}")
lines.append(f"cos(asin(tanh(phi))) - sech(phi) symbolic = {res_cos_sech}")
lines.append(f"numeric max_err N vs exp(-2phi): {max_err_N:.3e}")
lines.append(f"numeric max_err N vs tan^2(pi/4 - theta/2): {max_err_tan:.3e}")
lines.append(f"numeric max_err cos(theta) vs sech(phi): {max_err_gd:.3e}")

# 3. Whole counts spacing
lines.append("\n=== Whole counts theta_k = asin((B - 2k)/B) ===")
B = 1000
max_err_complement = 0.0
rows = []
for k in range(0, 11):
    th_k = math.asin((B - 2*k)/B)
    comp = math.pi/2 - th_k
    exact_comp = 2.0 * math.asin(math.sqrt(k/B))
    max_err_complement = max(max_err_complement, abs(comp - exact_comp))
    dth = (math.pi/2 - math.asin((B - 2*k)/B)) - (math.pi/2 - math.asin((B - 2*(k-1))/B)) if k > 0 else 0.0
    asym = (2.0 / math.sqrt(B)) * (math.sqrt(k) - math.sqrt(k-1)) if k > 0 else 0.0
    rows.append((k, th_k, comp, dth, asym))
    if k in (0, 1, 2, 3, 5, 10):
        lines.append(f"B={B}, k={k:2d}: pi/2-theta_k = {comp:.8f} (2*asin(sqrt(k/B)) diff={abs(comp-exact_comp):.2e}), step={dth:.8f}, asym={asym:.8f}")

lines.append(f"max_err complement formula (B={B}, k=0..10): {max_err_complement:.3e}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheAngleIsTheGradient/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheAngleIsTheGradient/results.json", "w") as f:
    json.dump({
        "res_tau": str(res_tau),
        "res_prod": str(res_prod),
        "res_psi": str(res_psi),
        "res_N_trig": str(res_N_trig),
        "res_N_phi": str(res_N_phi),
        "dtheta_dphi": str(dtheta_dphi),
        "max_err_N": max_err_N,
        "max_err_tan": max_err_tan,
        "max_err_gd": max_err_gd,
        "max_err_complement": max_err_complement,
    }, f, indent=2)
print(out)
