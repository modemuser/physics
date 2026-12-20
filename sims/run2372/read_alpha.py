"""run2372: alpha_em left free and read off the light nuclei; package functions only (a fit)."""
import numpy as np
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa, _ = F.walk_scale(MC2)
MEAS = np.array([2.2246, 8.482, 7.718, 28.296])
def parts(xd):
    """(strong bindings d, t, He-3, He-4) and their light per unit alpha_em, MeV"""
    x = {A: xd * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1), (4, 2))}
    bt = F.gain(3, x[3], 50) * kappa
    per = F.light_per_unit(1.0, MC2 / kappa) * kappa      # light per unit alpha_em per inverse raster unit: 4 kappa
    return np.array([F.gain(2, x[2], 400) * kappa, bt, bt, F.gain(4, x[4], 12) * kappa]), \
           np.array([0, 0, per * F.mean_inverse_distance(3, x[3], 50), per * F.mean_inverse_distance(4, x[4], 12)])
grid = np.linspace(0.866, 0.884, 7)
P = [parts(x) for x in grid]
S0 = np.array([p[0] for p in P]); C = np.array([p[1] for p in P])
fit = lambda M, x: np.array([np.polyval(np.polyfit(grid, M[:, k], 2), x) for k in range(4)])
print(f"light per unit alpha_em: He-3 {C[3,2]:.2f} MeV, He-4 {C[3,3]:.2f} MeV (so at 1/137: {C[3,2]/137.036:.3f}, {C[3,3]/137.036:.3f})")
best = None
for xd in np.linspace(0.866, 0.884, 361):
    s, c = fit(S0, xd), fit(C, xd)
    # alpha_em that minimises the relative misfit at this x_d (linear least squares)
    w = 1 / MEAS; a = float(((MEAS - s) * c * w * w).sum() / ((c * w) ** 2).sum())
    err = float((((s - a * c) - MEAS) * w) @ (((s - a * c) - MEAS) * w))
    if best is None or err < best[0]: best = (err, xd, a, s - a * c)
err, xd, a, B = best
print(f"fit of x_d and alpha_em to d, t, He-3, He-4: x_d = {xd:.4f}, 1/alpha_em = {1/a:.1f} (137.036); rms misfit {100*np.sqrt(err/4):.2f}%")
print("   " + "  ".join(f"{n} {b:.3f} ({m})" for n, b, m in zip(("d", "t", "He-3", "He-4"), B, MEAS)))
for xd in (0.875, 0.8776):
    s, c = fit(S0, xd), fit(C, xd)
    print(f"x_d {xd}: from He-3 - t: 1/alpha_em = {c[2]/(MEAS[1]-MEAS[2]):.1f};  from He-4 alone: 1/alpha_em = {c[3]/(s[3]-MEAS[3]):.1f}")
