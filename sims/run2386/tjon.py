"""run2386: the walk's Tjon line, the strength x_d varied alone (package functions only)."""
import time
from physics import config
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa, _ = F.walk_scale(MC2)
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
share = spin_isospin.pull_per_pair(4, 2) / spin_isospin.pull_per_pair(2, 1)
for xd in (0.80, 0.85, 7 / 8, 0.95, 1.0):
    t0 = time.time(); x = xd * share
    d = F.gain(2, xd, 400) * kappa; t = F.gain(3, x, 50) * kappa
    a = F.gain(4, x, 16) * kappa - light * F.mean_inverse_distance(4, x, 16)
    print(f"x_d = {xd:.4f}: d {d:7.3f}  t {t:7.3f}  He-4 {a:7.3f} MeV   He-4/t {a / t:.3f}   ({time.time() - t0:.0f} s)", flush=True)
print("measured: d 2.225  t 8.482  He-4 28.296   He-4/t 3.336")
