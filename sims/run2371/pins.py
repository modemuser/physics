"""run2371 round 2: pin the strength x_d on each measured number; package functions only (a scan)."""
import numpy as np
from physics import config
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
MC2 = 938.92; kappa, _ = F.walk_scale(MC2); u = 6 * 197.327 / MC2
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa)
MEAS = {"d": 2.2246, "t": 8.482, "He-3": 7.718, "He-4": 28.296, "a_t": 5.42}
def obs(xd):
    x = {A: xd * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1), (4, 2))}
    bt = F.gain(3, x[3], 50) * kappa; b4 = F.gain(4, x[4], 12) * kappa
    return {"d": F.gain(2, x[2], 400) * kappa, "t": bt, "He-3": bt - light * F.mean_inverse_distance(3, x[3], 50) * kappa,
            "He-4": b4 - light * F.mean_inverse_distance(4, x[4], 12) * kappa, "a_t": F.scattering_length(x[2], 400) * u}
grid = np.array([0.866, 0.870, 0.874, 0.878, 0.882])
table = [obs(x) for x in grid]
def at(xd): return {k: float(np.polyval(np.polyfit(grid, [r[k] for r in table], 2), xd)) for k in MEAS}
def fmt(o): return "  ".join(f"{k} {o[k]:7.3f} ({100*(o[k]/MEAS[k]-1):+5.1f}%)" for k in MEAS)
for pin in MEAS:
    xs = np.linspace(0.866, 0.882, 1601); vals = np.array([at(x)[pin] for x in xs])
    xd = float(xs[np.argmin(abs(vals - MEAS[pin]))])
    print(f"pin on {pin:5s}: x_d = {xd:.4f}   {fmt(at(xd))}", flush=True)
print(f"no pin, x_d = 7/8   : {fmt(obs(0.875))}", flush=True)
