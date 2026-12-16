"""Run 2400 & 2401: the water molecule and the water dimer on the net (physics.observer.molecules.water)."""
from __future__ import annotations

import sys

from physics.observer.molecules import hydrogen as molecule
from physics.observer.molecules import water as W

SLOW: list[str] = []


def test_water_is_bent_at_bond_length() -> None:
    """Run 2400: at |b|^2 = 19 (1.81 a in the L = 64 box, a = 2.405), water is bent: 93.0 deg lies below 99.1 deg
    and both lie ~0.20 Hartree below the linear 180.0 deg arrangement."""
    ref = molecule.atom_reference(64)
    ha = 2.0 * abs(ref["e_1s"])
    r93 = W.water((3, 3, 1), (-3, 3, -1), L=64)
    r99 = W.water((3, 3, 1), (-3, 1, 3), L=64)
    r180 = W.water((3, 3, 1), (-3, -3, -1), L=64)
    assert r93["energy"] < r99["energy"] < r180["energy"]
    barrier_ha = (r180["energy"] - r93["energy"]) / ha
    assert 0.18 < barrier_ha < 0.22, f"unexpected barrier {barrier_ha:.4f} Ha"


def test_water_dimer_repels_on_coarse_net() -> None:
    """Run 2401: on the bare-nucleus a_B = 4 net, oxygen 1s collapses onto one site (rho(0) = 1.989), 2s loses its
    radial node and over-screens 2p (HOMO -0.291 Ha), collapsing the monomer dipole to 0.067 e*a (0.171 D).
    At collinear R_OO = 5.44 a (shift (9,9,3)), the dimer therefore repels (+0.0437 Ha = +1.19 eV) instead of
    forming a hydrogen bond; H1-H4 fail. Pins monomer symmetry, collinear angle, and computed repulsion."""
    ref = molecule.atom_reference(64)
    ha = 2.0 * abs(ref["e_1s"])
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=64)
    assert abs(r["energy_a"] - r["energy_b"]) < 1e-10
    assert abs(r["oh_o_angle"] - 180.0) < 1e-4
    bind_ha = r["binding"] / ha
    assert 0.040 < bind_ha < 0.048, f"unexpected dimer binding {bind_ha:.5f} Ha"


def main() -> int:
    test_water_is_bent_at_bond_length()
    print("ok test_water_is_bent_at_bond_length")
    test_water_dimer_repels_on_coarse_net()
    print("ok test_water_dimer_repels_on_coarse_net")
    return 0


if __name__ == "__main__":
    sys.exit(main())
