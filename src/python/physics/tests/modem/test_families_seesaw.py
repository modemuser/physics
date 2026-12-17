"""The break, first step (run 2451): the seesaw of the ring modes. A single chronon's seesaw is family-blind (it is its
quantum numbers, test_seesaw); a family is a mode psi_k = sum_j z^(jk) a_j / sqrt 5 over the five ring places of a name
(a_j = w^(6j) a_0, z = exp(2 pi i / 5)). Experiments."""
from __future__ import annotations

import cmath
import math
import sys

import numpy as np

from physics.math import alphabet, e8, kind as P
from physics.math.e8 import Root
from physics.machine import tick
from physics.observer import dictionary

_W = np.array(tick.tick_matrix(), dtype=float)
_ROW = np.array(e8.THETA, dtype=float) @ np.array(e8.CARTAN, dtype=float)
PHI = (1 + math.sqrt(5)) / 2


def _sides_forms():
    Qe, Qo = np.zeros((8, 8)), np.zeros((8, 8))
    for t in range(1, 31):
        r = _ROW @ np.linalg.matrix_power(_W, t)
        (Qe if t % 2 == 0 else Qo)[:] += np.outer(r, r)
    return Qe, Qo


def modes(name: str) -> list[tuple[float, float]]:
    """(E, p) of the ring modes k = 0..4 of a name with five ring places, from its first root."""
    Qe, Qo = _sides_forms()
    W6 = np.linalg.matrix_power(_W, 6)
    a0 = np.array(next(p.root for p in P.all_particles() if dictionary.name(p) == name), dtype=float)
    orb = [a0]
    for _ in range(4):
        orb.append(W6 @ orb[-1])
    assert len({tuple(np.round(v).astype(int)) for v in orb}) == 5
    w = cmath.exp(1j * alphabet.turn() / 5)
    out = []
    for k in range(5):
        psi = sum(w ** (j * k) * orb[j] for j in range(5)) / math.sqrt(5)
        ev, od = float(np.real(np.conj(psi) @ Qe @ psi)), float(np.real(np.conj(psi) @ Qo @ psi))
        out.append((ev + od, ev - od))
    return out


def test_the_families_split_by_the_golden_ratio() -> None:
    """Holds. The seesaw forms are kept by w^6, so a name's ring modes are its families' seesaws. They split: d, d^c,
    L, Lbar have E = 34, 34, 39, 39 at k = 0, 6 phi^2 = 9 + 3 sqrt 5 at |k| = 1 and 6 / phi^2 = 9 - 3 sqrt 5 at |k| = 2;
    u, u^c: 36, 6, 6; Q, Qbar: 71, 6, 6; e, e^c: 6, 6, 6 (family-blind); the ring: 0, 15 - 3 sqrt 5, 15 + 3 sqrt 5.
    Momentum sits in k = 0 only (L: -15 = 5 x -3; Q: +5); the families k != 0 are at rest. Every name's modes add to
    5 x its single chronon's energy: shared, not lost. Gluon, W and X have no five ring places (no family modes)."""
    expect = {"d": (34, 6 * PHI ** 2, 6 / PHI ** 2), "d^c": (34, 6 * PHI ** 2, 6 / PHI ** 2),
              "L": (39, 6 * PHI ** 2, 6 / PHI ** 2), "Lbar": (39, 6 * PHI ** 2, 6 / PHI ** 2),
              "u": (36, 6, 6), "u^c": (36, 6, 6), "Q": (71, 6, 6), "Qbar": (71, 6, 6),
              "e": (6, 6, 6), "e^c": (6, 6, 6), "ring": (0, 15 - 3 * math.sqrt(5), 15 + 3 * math.sqrt(5))}
    single = {"d": 14, "d^c": 14, "L": 15, "Lbar": 15, "u": 12, "u^c": 12, "Q": 19, "Qbar": 19, "e": 6, "e^c": 6,
              "ring": 12}
    for name, (e0, e1, e2) in expect.items():
        m = modes(name)
        E = [x[0] for x in m]
        assert math.isclose(E[0], e0, abs_tol=1e-9)
        assert all(math.isclose(E[k], e1, abs_tol=1e-9) for k in (1, 4))
        assert all(math.isclose(E[k], e2, abs_tol=1e-9) for k in (2, 3))
        assert math.isclose(sum(E), 5 * single[name], abs_tol=1e-9)
        assert all(abs(m[k][1]) < 1e-9 for k in (1, 2, 3, 4))
    assert math.isclose(modes("L")[0][1], -15, abs_tol=1e-9) and math.isclose(modes("Q")[0][1], 5, abs_tol=1e-9)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
