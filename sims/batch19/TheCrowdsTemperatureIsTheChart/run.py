import sys
sys.dont_write_bytecode = True
import json
import math
import sympy as sp

phi = sp.Symbol('phi', real=True, positive=True)
M = sp.Symbol('M', real=True, positive=True)
q, f = sp.symbols('q f', real=True, positive=True)

u = sp.tanh(phi)
alpha = (1 - u) / 2
omega = (1 + u) / 2
N = sp.exp(-2 * phi)
theta = sp.asin(u)

H_leg = omega * sp.log(N) - sp.log(alpha)
H_chart = -phi * sp.sin(theta) - sp.log(sp.cos(theta)) + sp.log(2)

# Numerical test
max_H_err = 0.0
rows = []
for pv in [0.1, 0.3, 0.7, 1.5, 3.0]:
    uv = math.tanh(pv)
    thv = math.asin(uv)
    av = (1 - uv)/2
    wv = (1 + uv)/2
    Nv = av / wv
    invTc = math.log(Nv)
    h1 = wv * math.log(Nv) - math.log(av)
    h2 = -pv * math.sin(thv) - math.log(math.cos(thv)) + math.log(2)
    max_H_err = max(max_H_err, abs(h1 - h2))
    # Compare weights at q=1, f=1
    w_crowd = Nv**1
    w_exp_theta = math.exp(-1.0 * thv)
    w_thermal_N = math.exp(-1.0 * Nv)
    rows.append((pv, thv, Nv, invTc, h1, w_crowd, w_thermal_N, w_exp_theta))

lines = [
    "=== U2: TheCrowdsTemperatureIsTheChart ===",
    f"max |H_legendre - (-phi sin theta - ln cos theta + ln 2)|: {max_H_err:.3e}",
    "\nphi, theta, N=e^-2phi, 1/T_c=-2phi, H(omega), N^1, exp(-N), exp(-theta):",
]
for r in rows:
    lines.append(f"  phi={r[0]:.2f}, th={r[1]:.4f}: N={r[2]:.5f}, 1/Tc={r[3]:.4f}, H={r[4]:.5f} | N^1={r[5]:.5f}, exp(-N)={r[6]:.5f}, exp(-th)={r[7]:.5f}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheCrowdsTemperatureIsTheChart/out.txt", "w") as f_out:
    f_out.write(out)
with open("sims/batch19/TheCrowdsTemperatureIsTheChart/results.json", "w") as f_out:
    json.dump({"max_H_err": max_H_err, "rows": rows}, f_out, indent=2)
print(out)
