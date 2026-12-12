"""Run 2323: the swap sign from the sixteen's fermion modes and each place's parity."""
import numpy as np
from physics.quantum import fermions as F

rng = np.random.default_rng(1)
orb = rng.normal(size=(3, 3))
spins = (F.UP, F.UP, F.DOWN)
for pos, es in [((0, 2, 1), (0, 0, 1)), ((2, 0, 1), (0, 0, 1)), ((1, 1, 0), (0, 1, 0)), ((1, 1, 2), (0, 0, 1))]:
    vals = np.array([[orb[k][x] for k in range(3)] for x in pos])
    print(pos, es, "modes", round(F.mode_amplitude(orb, spins, pos, es).real, 10),
          "det", round(float(F.amplitude(vals, spins, es)), 10))
