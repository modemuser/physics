"""run2371: kappa = m c^2/24 (u = 6 hbar/(m c)); a scan of x_d with package functions only."""
import numpy as np
from physics import config
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa = MC2 / 24; u = 6 * 197.327 / MC2
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa)
print(f"kappa = {kappa:.3f} MeV, u = {u:.4f} fm", flush=True)
for s in (0.25, 0.310):
    with config.override(nucleon_spin_split=s):
        for xd in (0.86, 0.87, 0.875, 0.88):
            x = {A: xd * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1), (4, 2))}
            bd = F.gain(2, x[2], 400) * kappa
            bt, _ = F.ground(3, x[3], 50); b4, _ = F.ground(4, x[4], 12)
            l3 = light * F.mean_inverse_distance(3, x[3], 50) * kappa; l4 = light * F.mean_inverse_distance(4, x[4], 12) * kappa
            print(f"s {s:.3f} x_d {xd:.3f}: d {bd:.3f} (2.225)  t {bt*kappa:.3f} (8.482)  He-3 {bt*kappa-l3:.3f} (7.718)  "
                  f"He-4 {b4*kappa-l4:.3f} (28.296)  a_t {F.scattering_length(x[2], 400)*u:.2f} fm (5.42)", flush=True)
