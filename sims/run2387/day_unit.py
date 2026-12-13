"""run2387: kappa = m c^2/30 directly (light at that unit); x set by the triton (package functions only)."""
from scipy.optimize import brentq
from physics import config
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa = MC2 / 30
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
share = spin_isospin.pull_per_pair(4, 2) / spin_isospin.pull_per_pair(2, 1)
xd = brentq(lambda xd: F.gain(3, xd * share, 50) * kappa - 8.482, 0.88, 0.96, xtol=1e-5)
x = xd * share
d = F.gain(2, xd, 400) * kappa
he3 = F.gain(3, x, 50) * kappa - light * F.mean_inverse_distance(3, x, 50)
a = F.gain(4, x, 16) * kappa - light * F.mean_inverse_distance(4, x, 16)
print(f"kappa = m c^2/30 = {kappa:.3f} MeV, light unit {light:.4f} MeV; x_d = {xd:.5f}")
print(f"d {d:.3f} (2.225)  t 8.482 (set)  He-3 {he3:.3f} (7.718)  He-4 {a:.3f} (28.296)")
