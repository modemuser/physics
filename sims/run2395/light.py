import time
from physics import config
from physics.machine.tick import DAY
from physics.matter import few_body as F
MC2 = 938.92; kappa = MC2 / DAY; x3 = 0.7653
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
print(f"light unit e^2/u = {light:.4f} MeV (u = 3 sqrt5 hbar/(m c) = {3 * 5 ** .5 * 197.327 / MC2:.3f} fm)")
for R2 in (50, 80, 110):
    t0 = time.time(); g, m = F.gain(3, x3, R2), F.mean_inverse_distance(3, x3, R2)
    print(f"B R2 = {R2}: gain {g:.6f} kappa = {g * kappa:.4f} MeV, <1/r> {m:.5f}, light {light * m:.4f} MeV ({time.time() - t0:.0f} s)", flush=True)
d = (939.56542 - 938.27209) / (3 * MC2)
gp, gm = F.gain(3, x3 * (1 + d / 2), 50), F.gain(3, x3 * (1 - d / 2), 50)
dt = (gp * kappa / (1 + d / 2) - gm * kappa / (1 - d / 2))
print(f"M mass step d = {d:.3e}: t - He-3 gains {dt:.4f} MeV from the masses")
