"""run2384 (one-off scan): the day's split of one pair (A = 2, Z = 1) with its slots in relation b = 0 or 1; the formula
of seesaws.ground_pull with b fixed, and whether three slots can be mutually disjoint."""
import itertools
import numpy as np
from physics.nuclei import seesaws as S
from physics.nuclei.force import day_product as force
from physics.nuclei import spin_isospin
slots = S.all_slots()
print("slots:", len(slots), "sizes", sorted({len(s) for s in slots}),
      "; mutually disjoint triples:", sum(1 for a, b, c in itertools.combinations(slots, 3) if not (a & b or a & c or b & c)))
I2 = np.eye(2)
sigma = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([0.5, -0.5])]
iso = [(np.kron(force._T3, I2), np.kron(force._T3, I2), 1.0), (np.kron(force._UP, I2), np.kron(force._UP.T, I2), 0.5),
       (np.kron(force._UP.T, I2), np.kron(force._UP, I2), 0.5)]
t3 = sum(spin_isospin.on(2, {i: np.kron(force._T3, I2)}).toarray() for i in range(2)).real.diagonal(); sector = np.flatnonzero(np.isclose(t3, 0))
for b in (0, 1, 2):
    day = (6 * b - 4.5) * np.eye(16) + 30 * sum(c * spin_isospin.on(2, {0: a, 1: bb}).toarray() for a, bb, c in iso)
    ex = 0.5 * np.eye(16) + 2 * sum(spin_isospin.on(2, {0: np.kron(I2, s), 1: np.kron(I2, s)}).toarray() for s in sigma)
    ev = np.linalg.eigvalsh((2 * day @ ex)[np.ix_(sector, sector)]).real
    print(f"b = {b}: pair's split {-ev[0]:.4f} w (levels {np.round(-ev[:4], 4)})")
