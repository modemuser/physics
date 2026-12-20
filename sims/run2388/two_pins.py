"""run2388: x_d by the deuteron, s by the triton, at kappa = m c^2/ℸ (package functions only)."""
from scipy.optimize import brentq
from physics import config
from physics.machine.tick import DAY
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa = MC2 / DAY
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
xd = brentq(lambda x: F.gain(2, x, 400) * kappa - 2.2246, 0.85, 0.95, xtol=1e-6)
def share(s):
    with config.override(nucleon_spin_split=s):
        return spin_isospin.pull_per_pair(4, 2) / spin_isospin.pull_per_pair(2, 1)
s = brentq(lambda s: F.gain(3, xd * share(s), 50) * kappa - 8.482, 0.0, 0.5, xtol=1e-6)
x = xd * share(s)
he3 = F.gain(3, x, 50) * kappa - light * F.mean_inverse_distance(3, x, 50)
he4 = F.gain(4, x, 16) * kappa - light * F.mean_inverse_distance(4, x, 16)
print(f"kappa = m c^2/{DAY} = {kappa:.3f} MeV; x_d = {xd:.6f} (deuteron 2.2246), s = {s:.6f} (triton 8.482), share {share(s):.6f}")
print(f"predicted: He-3 {he3:.3f} (7.718, {100*(he3/7.718-1):+.2f}%)  He-4 {he4:.3f} (28.296, {100*(he4/28.296-1):+.2f}%)")
