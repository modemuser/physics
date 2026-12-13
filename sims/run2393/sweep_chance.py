import json, math
import numpy as np
from physics import config
from physics.machine.tick import DAY
from physics.nuclei import few_body as F
from physics.nuclei import sweep as W
MC2 = 938.92; kappa = MC2 / DAY
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
c = W.Curves.from_rows(json.load(open("sims/run2393/curves.json"))["curves"])
obs = {"d": 2.2246, "t": 8.482, "He-3": 7.718, "He-4": 28.296}
sig = {"d": 0.01 * 2.2246, "t": 0.01 * 8.482, "He-3": 0.03 * 7.718, "He-4": 0.01 * 28.296}
chi = lambda s, inv: W.chi2(W.nuclei(c, 1 / inv, s, kappa, light), obs, sig)
I = np.linspace(38, 41, 30001); dI = I[1] - I[0]
dens = len(W.allowed(38, 41, 12)) / 3
chance = 0.0
for sn, sv in W.allowed(0.20, 0.30, 12):
    g = np.array([chi(sv, i) for i in I]); L = (g <= 9.49).sum() * dI
    chance += L * dens
    print(f"s = {sn:5s}: min chi2 {g.min():8.2f} at kappa/w {I[g.argmin()]:.4f}; window length {L:.4f}")
print(f"chance survivors (per allowed s): {chance:.3f}")
for name, v in (("79/2", 39.5), ("4π²", 4 * math.pi ** 2), ("118/3", 118 / 3), ("4ℷ = 40", 40.0)):
    print(f"s = 1/4, kappa/w = {name}: chi2 {chi(0.25, v):.2f}; nuclei", {k: round(x, 3) for k, x in W.nuclei(c, 1 / v, 0.25, kappa, light).items()})
