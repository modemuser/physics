"""Run 2400 & 2401: the water molecule and the water dimer on the net (physics.observer.molecules.water)."""
from __future__ import annotations

import sys

from physics.observer import si
from physics.observer.molecules import hydrogen as molecule
from physics.observer.molecules import water as W
from physics.tests.targets import expected_failure, run_module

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


def test_water_dimer_monomer_symmetry_and_collinear_angle() -> None:
    """Run 2401: at shift (9, 9, 3) in the L = 64 box, the two rotated monomers have equal energy and the
    donor-acceptor O-H...O angle is 180.0 deg."""
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=64)
    assert abs(r["energy_a"] - r["energy_b"]) < 1e-10
    assert abs(r["oh_o_angle"] - 180.0) < 1e-4


def _dimer_today() -> str:
    ref = molecule.atom_reference(64)
    ha = 2.0 * abs(ref["e_1s"])
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=64)
    bind_ha = r["binding"] / ha
    bind_ev = bind_ha * si.convert(1, "E_h", "eV")
    return (
        f"run 2401 (CRY-NEW-319): on the bare-nucleus a_B = 4, L = 64 BCC net at collinear R_OO = 5.44 a "
        f"(shift (9, 9, 3)), the water dimer repels with binding {bind_ha:+.4f} Ha ({bind_ev:+.3f} eV) instead of "
        f"forming a bound hydrogen bond (-0.25 to -0.10 eV), because oxygen 1s collapses onto the origin and "
        f"collapses the monomer dipole"
    )


@expected_failure(_dimer_today)
def test_water_dimer_forms_a_bound_hydrogen_bond() -> None:
    """Target (Curtiss, Frurip & Blander 1979; Rocher-Casterline et al. 2011): two water molecules form a bound
    hydrogen-bonded dimer at collinear R_OO ~ 5.6 a_0 (measured binding ~0.21 eV; Hartree-Fock range -0.25 to
    -0.10 eV)."""
    ref = molecule.atom_reference(64)
    ha = 2.0 * abs(ref["e_1s"])
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=64)
    bind_ev = (r["binding"] / ha) * si.convert(1, "E_h", "eV")
    assert -0.25 < bind_ev < -0.10, f"dimer binding {bind_ev:+.4f} eV"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
