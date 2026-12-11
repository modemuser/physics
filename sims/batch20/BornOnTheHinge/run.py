import sys
sys.dont_write_bytecode = True
import math
import json
from fractions import Fraction
import itertools

# Construct 240 E8 roots in standard R^8 coordinates:
# 112 integer roots: (+-1, +-1, 0, 0, 0, 0, 0, 0) permutations
# 128 half-integer roots: (+-1/2)^8 with even number of minus signs
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (-1, 1):
        for sj in (-1, 1):
            v = [0.0] * 8
            v[i] = float(si)
            v[j] = float(sj)
            roots.append(tuple(v))
for signs in itertools.product((-0.5, 0.5), repeat=8):
    if sum(1 for s in signs if s < 0) % 2 == 0:
        roots.append(signs)

assert len(roots) == 240, f"Expected 240 roots, got {len(roots)}"

# Pick any root as theta_root (since W(E8) acts transitively on roots, all give same g distribution)
theta_root = (1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
g_vals = [int(round(sum(a * b for a, b in zip(r, theta_root)))) for r in roots]

counts = {k: g_vals.count(k) for k in sorted(set(g_vals))}
sum_g2 = sum(g * g for g in g_vals)
mean_g2 = Fraction(sum_g2, 240)
nonzero_count = sum(1 for g in g_vals if g != 0)
zero_count = sum(1 for g in g_vals if g == 0)
omega_plain = Fraction(nonzero_count, 240)
alpha_plain = Fraction(zero_count, 240)

# Unit vector on R^240: v_g[r] = g(r) / sqrt(sum_g2)
norm_v_g = sum((g / math.sqrt(sum_g2)) ** 2 for g in g_vals)

# Hinge coordinates at (21/40, 19/40) vs (1/2, 1/2)
def hinge_coords(alpha, omega):
    u = omega - alpha
    lam = math.acos(math.sqrt(alpha))
    th = math.asin(u)
    phi = 0.5 * math.log(omega / alpha)
    N = alpha / omega
    return {"alpha": alpha, "omega": omega, "u": u, "lambda": lam, "theta": th, "phi": phi, "N": N,
            "4_alpha_omega": 4 * alpha * omega}

h_e8 = hinge_coords(float(alpha_plain), float(omega_plain))
h_vac = hinge_coords(0.5, 0.5)

res = {
    "n_roots": len(roots),
    "g_counts": counts,
    "sum_g2": sum_g2,
    "mean_g2": str(mean_g2),
    "alpha_plain": str(alpha_plain),
    "omega_plain": str(omega_plain),
    "norm_v_g": norm_v_g,
    "hinge_e8": h_e8,
    "hinge_vac": h_vac,
}

lines = [
    "=== S5: BornOnTheHinge & CRY-1208 (19/40 vs 1/2) ===",
    f"E8 roots count: {len(roots)}",
    f"g(a) = <a, theta_root> distribution: {counts}",
    f"sum(g^2) = {sum_g2}, mean(g^2) = {mean_g2} (= 4/rank at rank=8)",
    f"Plain counts: alpha_plain = {alpha_plain} ({float(alpha_plain):.6f}), omega_plain = {omega_plain} ({float(omega_plain):.6f})",
    f"Gap 1/2 - 19/40 = {Fraction(1,2) - omega_plain} = 6/240 (the two |g|=2 roots counted once instead of 4x)",
    f"Norm^2 of unit amplitude vector g/sqrt(120) on 240 roots = {norm_v_g:.15f}",
    "",
    "Hinge coordinates comparison (failed substitution test):",
    f"  E8 plain (21/40, 19/40): u={h_e8['u']:+.6f}, lam={h_e8['lambda']:.6f}, th={h_e8['theta']:+.6f}, phi={h_e8['phi']:+.6f}, N={h_e8['N']:.6f}, 4aw={h_e8['4_alpha_omega']:.6f}",
    f"  Empty    (1/2,   1/2  ): u={h_vac['u']:+.6f}, lam={h_vac['lambda']:.6f}, th={h_vac['theta']:+.6f}, phi={h_vac['phi']:+.6f}, N={h_vac['N']:.6f}, 4aw={h_vac['4_alpha_omega']:.6f}",
    "  -> 19/40 does NOT become 1/2 under any Hinge coordinate map.",
]

out = "\n".join(lines) + "\n"
with open("sims/batch20/BornOnTheHinge/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/BornOnTheHinge/results.json", "w") as f:
    json.dump(res, f, indent=2)
print(out)
