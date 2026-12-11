import sys
sys.dont_write_bytecode = True
import json
import math
import numpy as np

def find_surface_kappa(M1, M2, d, n_ang=37):
    """Find u=1 surface around body 1 (z1=-d/2, body 2 z2=+d/2) and compute kappa = |grad u|/8."""
    z1, z2 = -0.5 * d, 0.5 * d
    # First check along the axis th=0 whether two disjoint u=1 surfaces exist
    # u_axis(r) = M1/(2r) + M2/(2(d-r)) has minimum at r_min = d * sqrt(M1)/(sqrt(M1)+sqrt(M2))
    r_axis_min = d * math.sqrt(M1) / (math.sqrt(M1) + math.sqrt(M2))
    u_min_axis = M1 / (2.0 * r_axis_min) + M2 / (2.0 * (d - r_axis_min))
    if u_min_axis >= 1.0:
        return None  # common merged peanut horizon!
    kappas = []
    rhos = []
    for th in np.linspace(0.0, math.pi, n_ang):
        def u_ray(r):
            r2 = math.sqrt((r * math.sin(th))**2 + (z1 + r * math.cos(th) - z2)**2)
            return M1 / (2.0 * r) + M2 / (2.0 * r2)
        lo = 0.05 * M1
        hi = r_axis_min if th == 0.0 else min(0.49 * d + M1, 5.0 * M1)
        # Ensure u_ray(hi) < 1 (for th > 0, u_ray decreases monotonically at large r)
        while u_ray(hi) >= 1.0 and th > 0.0:
            hi *= 1.5
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if u_ray(mid) > 1.0:
                lo = mid
            else:
                hi = mid
        r_surf = 0.5 * (lo + hi)
        x_s = r_surf * math.sin(th)
        z_s = z1 + r_surf * math.cos(th)
        r1 = math.sqrt(x_s**2 + (z_s - z1)**2)
        r2 = math.sqrt(x_s**2 + (z_s - z2)**2)
        gx = -(M1 / (2 * r1**3)) * x_s - (M2 / (2 * r2**3)) * x_s
        gz = -(M1 / (2 * r1**3)) * (z_s - z1) - (M2 / (2 * r2**3)) * (z_s - z2)
        grad_norm = math.sqrt(gx**2 + gz**2)
        kappas.append(grad_norm / 8.0)
        rhos.append(r_surf)
    return {
        "r_min": float(min(rhos)), "r_max": float(max(rhos)),
        "kappa_near": float(kappas[0]), "kappa_eq": float(kappas[len(kappas)//2]), "kappa_far": float(kappas[-1]),
        "kappa_spread_rel": float((max(kappas) - min(kappas)) / np.mean(kappas)),
        "kappa_isolated": 1.0 / (4.0 * M1),
        "u_min_axis": float(u_min_axis),
    }

lines = ["=== U6: TwoSpheresOnOneChart ==="]
cases = [
    (1.0, 1.0, 10.0),
    (1.0, 1.0, 4.0),
    (1.0, 1.0, 2.5),
    (1.0, 1.0, 1.8),
    (1.0, 2.0, 10.0),
    (1.0, 2.0, 4.0),
]

results = []
for M1, M2, d in cases:
    s1 = find_surface_kappa(M1, M2, d)
    s2 = find_surface_kappa(M2, M1, d)
    R1 = 0.5 * M1
    M2_img = M2 * R1 / d
    z2_img_offset = R1**2 / d
    lines.append(f"\nM1={M1}, M2={M2}, d={d} (1st Kelvin image of M2 in sphere 1: M2'={M2_img:.5f} at offset {z2_img_offset:.5f}):")
    if s1 is None:
        lines.append("  Merged common peanut horizon (u_min_axis >= 1.0).")
    else:
        lines.append(f"  Around M1 (1/(4M1)={s1['kappa_isolated']:.5f}, u_min_axis={s1['u_min_axis']:.4f}): kappa near={s1['kappa_near']:.5f}, eq={s1['kappa_eq']:.5f}, far={s1['kappa_far']:.5f} (spread {s1['kappa_spread_rel']:.2%})")
        lines.append(f"  Around M2 (1/(4M2)={s2['kappa_isolated']:.5f}): kappa near={s2['kappa_near']:.5f}, eq={s2['kappa_eq']:.5f}, far={s2['kappa_far']:.5f} (spread {s2['kappa_spread_rel']:.2%})")
    results.append({"M1": M1, "M2": M2, "d": d, "s1": s1, "s2": s2})

out = "\n".join(lines) + "\n"
with open("sims/batch19/TwoSpheresOnOneChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TwoSpheresOnOneChart/results.json", "w") as f:
    json.dump(results, f, indent=2)
print(out)
