import sys
sys.dont_write_bytecode = True
import json
import math
import numpy as np
import sympy as sp

# 1. SymPy: Mobius transformation of N under coordinate inversion in sphere R
M, rho, R = sp.symbols('M rho R', positive=True)
u = M / (2 * rho)
u_R = M / (2 * R)
u_inv = M / (2 * (R**2 / rho))
N = (1 - u) / (1 + u)
N_inv = sp.simplify((1 - u_inv) / (1 + u_inv))
N_mobius = sp.simplify(((1 - u_R**2) - (1 + u_R**2) * N) / ((1 + u_R**2) - (1 - u_R**2) * N))
res_mobius = sp.simplify(N_inv - N_mobius)

# Check ruler matching (R/rho)*(1 + u_inv) - (1 + u)
res_ruler = sp.simplify((R / rho) * (1 + u_inv) - (1 + u))

# 2. Numeric 3D multi-source Kelvin identity
rng = np.random.default_rng(19)
R_val = 2.7
sources = [(1.2, np.array([3.5, -1.1, 2.0])), (0.7, np.array([-4.0, 2.2, 1.5]))]
c_bg = 0.15
M0 = 0.9

def u_orig(x):
    val = c_bg + M0 / (2.0 * np.linalg.norm(x))
    for Mi, xi in sources:
        val += Mi / (2.0 * np.linalg.norm(x - xi))
    return val

def u_kelvin(x):
    r = np.linalg.norm(x)
    xp = (R_val**2 / r**2) * x
    return (R_val / r) * u_orig(xp)

def u_images(x):
    r = np.linalg.norm(x)
    val = M0 / (2.0 * R_val) + (2.0 * c_bg * R_val) / (2.0 * r)
    for Mi, xi in sources:
        ni = np.linalg.norm(xi)
        Mi_p = Mi * R_val / ni
        xi_p = (R_val**2 / ni**2) * xi
        val += Mi_p / (2.0 * np.linalg.norm(x - xi_p))
    return val

max_kelvin_err = 0.0
for _ in range(20):
    x = rng.normal(size=3) * 1.8
    if np.linalg.norm(x) < 0.2:
        x = np.array([1.1, 0.7, -0.5])
    err = abs(u_kelvin(x) - u_images(x))
    max_kelvin_err = max(max_kelvin_err, err)

# 3. BCC lattice check: does x -> R^2 x / |x|^2 preserve BCC sites or edges?
# BCC sites have coordinates all integers or all half-integers
def is_bcc(v, tol=1e-9):
    frac_int = np.max(np.abs(v - np.round(v)))
    frac_half = np.max(np.abs((v - 0.5) - np.round(v - 0.5)))
    return min(frac_int, frac_half) < tol

R_bcc = 3.0
bcc_pts = []
for ix in range(-4, 5):
    for iy in range(-4, 5):
        for iz in range(-4, 5):
            if ix == 0 and iy == 0 and iz == 0:
                continue
            bcc_pts.append(np.array([ix, iy, iz], dtype=float))
            bcc_pts.append(np.array([ix + 0.5, iy + 0.5, iz + 0.5], dtype=float))

on_bcc_count = 0
edge_preserved = 0
edge_total = 0
for p in bcc_pts:
    inv_p = (R_bcc**2 / np.dot(p, p)) * p
    if is_bcc(inv_p):
        on_bcc_count += 1
    # check one BCC link neighbor p + (0.5, 0.5, 0.5)
    q = p + np.array([0.5, 0.5, 0.5])
    if np.dot(q, q) > 0:
        inv_q = (R_bcc**2 / np.dot(q, q)) * q
        edge_total += 1
        if abs(np.linalg.norm(inv_p - inv_q) - math.sqrt(3)/2) < 1e-6:
            edge_preserved += 1

lines = [
    "=== T6: AnyBoxTurnedInsideOut ===",
    f"N_inv - Mobius(N) = {res_mobius}",
    f"(R/rho)*(1 + u_inv) - (1 + u) = {res_ruler}  (vanishes identically iff R = M/2)",
    f"3D multi-source Kelvin vs method of images max_err (20 random pts): {max_kelvin_err:.3e}",
    f"BCC lattice under inversion R={R_bcc}: {on_bcc_count}/{len(bcc_pts)} inverted points lie on BCC",
    f"BCC link lengths preserved under inversion: {edge_preserved}/{edge_total}",
]

out = "\n".join(lines) + "\n"
with open("sims/batch19/AnyBoxTurnedInsideOut/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/AnyBoxTurnedInsideOut/results.json", "w") as f:
    json.dump({
        "res_mobius": str(res_mobius),
        "res_ruler": str(res_ruler),
        "max_kelvin_err": max_kelvin_err,
        "on_bcc_count": on_bcc_count,
        "bcc_total": len(bcc_pts),
        "edge_preserved": edge_preserved,
        "edge_total": edge_total,
    }, f, indent=2)
print(out)
