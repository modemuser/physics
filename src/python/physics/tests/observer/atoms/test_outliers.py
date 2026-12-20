"""Run 2339: the engine ranks the 3d row's atoms by their s-to-d move as the measured ground states do."""
from __future__ import annotations

import sys

from physics.observer.atoms.field import self_consistent as F
from physics.observer.atoms import valence as V


def _delta(z: int) -> float:
    built = {o: v for o, v in V.built_configuration(z).items() if v}
    moved = dict(built)
    moved["4s"] -= 1
    moved["3d"] = moved.get("3d", 0) + 1
    moved = {o: v for o, v in moved.items() if v}
    return (F.solve(z, F.hund(moved))["E"] - F.solve(z, F.hund(built))["E"]) * F.HARTREE_EV


def test_the_3d_movers_lie_below_the_3d_stayers() -> None:
    """Cr and Cu (measured movers) have lower Delta = E(3d^(n+1) 4s) - E(3d^n 4s^2) than V, Mn, Ni (stayers):
    Cr -2.60, Cu -2.18 against V -1.70, Ni -1.30, Mn +1.38 eV. The zero itself is off (local exchange).
    Pure numerics (24.2 s cold): iterative local-exchange SCF convergence across 3d transition-metal pairs (dominated by Mn, 171 iterations)."""
    d = {z: _delta(z) for z in (23, 24, 25, 28, 29)}
    assert max(d[24], d[29]) < min(d[23], d[25], d[28])
    assert abs(d[24] + 2.596) < 0.02 and abs(d[25] - 1.384) < 0.02


def main() -> int:
    test_the_3d_movers_lie_below_the_3d_stayers()
    print("ok test_the_3d_movers_lie_below_the_3d_stayers")
    return 0


if __name__ == "__main__":
    sys.exit(main())
