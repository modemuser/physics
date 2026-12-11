import sys
sys.dont_write_bytecode = True
import json
import math
import sympy as sp

m, phi_k, theta, phi = sp.symbols('m phi_k theta phi', real=True, positive=True)

# 1. Spherical Pythagoras & (t, T) slope
w = sp.acos(sp.cos(m) * sp.cos(phi_k))
dT_dt = sp.simplify(sp.diff(w, m))
dT_dt_rest = sp.simplify(dT_dt.subs(phi_k, 0))  # sin(m)/|sin(m)| -> 1 for 0 < m < pi
dT_dt_light = sp.simplify(dT_dt.subs(m, 0))     # 0

# 2. Rest frequency at latitude theta
N_theta = (1 - sp.sin(theta)) / (1 + sp.sin(theta))
E_rest = m * N_theta
E_rest_phi = m * sp.exp(-2 * phi)

# Numerical comparison table
rows = []
for th_v in [0.0, 0.3398369094541219, 0.8, 1.4]:  # 0, arcsin(1/3), 0.8, 1.4
    N_v = math.tan(math.pi/4 - th_v/2)**2
    phi_v = math.atanh(math.sin(th_v))
    ao_v = math.cos(th_v)**2 / 4.0
    for mv in [0.0, 0.1, 0.3]:
        slope_tT = 0.0 if mv == 0.0 else 1.0
        rows.append((th_v, math.sin(th_v), phi_v, N_v, ao_v, mv, slope_tT, mv * N_v))

lines = [
    "=== T7: TheAngleAndTheMass ===",
    f"dT/dt = dw/dm = {dT_dt}",
    f"dT/dt at rest (phi_k = 0, 0 < m < pi) = {dT_dt_rest}",
    f"dT/dt for light (m = 0, phi_k > 0) = {dT_dt_light}",
    "\nComparison table (theta, u=sin theta, phi, N, alpha*omega, m, dT/dt_rest, E_rest=m*N):",
]
for r in rows:
    lines.append(f"  theta={r[0]:.4f} (u={r[1]:.4f}, phi={r[2]:.4f}, N={r[3]:.4f}, ao={r[4]:.4f}) | m={r[5]:.1f} -> dT/dt={r[6]:.1f}, m*N={r[7]:.6f}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheAngleAndTheMass/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheAngleAndTheMass/results.json", "w") as f:
    json.dump({"dT_dt": str(dT_dt), "dT_dt_rest": str(dT_dt_rest), "dT_dt_light": str(dT_dt_light)}, f, indent=2)
print(out)
