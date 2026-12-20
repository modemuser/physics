"""run2385: He-4 against the box (one-off scan of nuclei.few_body.gain)."""
import time
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
kappa, _ = F.walk_scale(938.92)
x4 = 7 / 8 * spin_isospin.pull_per_pair(4, 2) / spin_isospin.pull_per_pair(2, 1)
for R2 in (12, 14, 16):
    t = time.time()
    print(f"R2 = {R2}: He-4 (no light) = {F.gain(4, x4, R2) * kappa:.4f} MeV  ({time.time() - t:.0f} s)", flush=True)
