import sys
sys.dont_write_bytecode = True
import json
import math
import sympy as sp

phi, M, c1, c2 = sp.symbols('phi M c1 c2', real=True, positive=True)

# 1. Check 3D radial Laplace equation in phi: d/dphi(cosh^2(phi) du/dphi) = 0 for u = tanh(phi)
u_sol = sp.tanh(phi)
lap_res = sp.simplify(sp.diff(sp.cosh(phi)**2 * sp.diff(u_sol, phi), phi))

# 2. Check dx*/dphi = 8M / (1 - e^{-4phi})^2 and compare with flat 8M near pole
lines = [
    "=== U11: TheStepInW ===",
    f"3D radial Laplace in phi: d/dphi(cosh^2(phi) d(tanh phi)/dphi) = {lap_res}",
    "\nCorrection factors in phi (dx*/dphi / (8M) = 1/(1 - e^-4phi)^2, mass N = e^-2phi, discrete step Delta x* = 1/N):",
]
rows = []
for pv in [0.1, 0.3, 0.7, 1.5, 3.0, 5.0]:
    e2 = math.exp(-2*pv)
    e4 = math.exp(-4*pv)
    fac = 1.0 / (1.0 - e4)**2
    dx_star = 1.0 / e2
    lines.append(f"  phi={pv:3.1f}: (dx*/dphi)/(8M)={fac:.6f}, mass N=e^-2phi={e2:.6f}, discrete step dx*={dx_star:.4f}")
    rows.append({"phi": pv, "metric_fac": fac, "N": e2, "dx_star": dx_star})

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheStepInW/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheStepInW/results.json", "w") as f:
    json.dump({"lap_res": str(lap_res), "rows": rows}, f, indent=2)
print(out)
