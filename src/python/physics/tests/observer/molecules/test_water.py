"""Run 2400 & 2401: the water molecule and the water dimer on the net (physics.observer.molecules.water)."""
from __future__ import annotations

import sys

from physics import config
from physics.observer import si
from physics.observer.molecules import hydrogen as molecule
from physics.observer.molecules import water as W
from physics.tests.targets import expected_failure, run_module

SLOW: list[str] = []


def test_water_is_bent_at_bond_length() -> None:
    """Run 2400: at |b|^2 = 19 (1.81 a in the L = 64 box, a = 2.405), water is bent: 93.0 deg lies below 99.1 deg
    and both lie ~0.20 Hartree below the linear 180.0 deg arrangement."""
    ref = molecule.atom_reference()
    ha = 2.0 * abs(ref["e_1s"])
    r93 = W.water((3, 3, 1), (-3, 3, -1))
    r99 = W.water((3, 3, 1), (-3, 1, 3))
    r180 = W.water((3, 3, 1), (-3, -3, -1))
    assert r93["energy"] < r99["energy"] < r180["energy"]
    barrier_ha = (r180["energy"] - r93["energy"]) / ha
    assert 0.18 < barrier_ha < 0.22, f"unexpected barrier {barrier_ha:.4f} Ha"


# Run 2401: net_box_L=64 agrees with dimer default L=80 to 4e-4 eV (+1.1904 vs +1.1900 eV) in half the time.
_DIMER_L = int(config.get("net_box_L"))


def test_water_dimer_monomer_symmetry_and_collinear_angle() -> None:
    """Run 2401: at shift (9, 9, 3) in the net_box_L box, the two rotated monomers have equal energy and the
    donor-acceptor O-H...O angle is 180.0 deg.
    Pure numerics (13.7 s cold): 3D L=64 folded Grassmann PCG Hartree-Fock solves for water monomer and dimer (down from 17.1 s)."""
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=_DIMER_L)
    assert abs(r["energy_a"] - r["energy_b"]) < 1e-10
    assert abs(r["oh_o_angle"] - 180.0) < 1e-4


def _dimer_today() -> str:
    ref = molecule.atom_reference(_DIMER_L)
    ha = 2.0 * abs(ref["e_1s"])
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=_DIMER_L)
    bind_ha = r["binding"] / ha
    bind_ev = bind_ha * si.convert(1, "E_h", "eV")
    return (
        f"run 2401 (ONE-315): on the bare-nucleus a_B = 4, L = {_DIMER_L} BCC net at collinear R_OO = 5.44 a "
        f"(shift (9, 9, 3)), the water dimer repels with binding {bind_ha:+.4f} Ha ({bind_ev:+.3f} eV) instead of "
        f"forming a bound hydrogen bond (-0.25 to -0.10 eV), because oxygen 1s collapses onto the origin and "
        f"collapses the monomer dipole"
    )


@expected_failure(_dimer_today)
def test_water_dimer_forms_a_bound_hydrogen_bond() -> None:
    """Target (Curtiss, Frurip & Blander 1979; Rocher-Casterline et al. 2011): two water molecules form a bound
    hydrogen-bonded dimer at collinear R_OO ~ 5.6 a_0 (measured binding ~0.21 eV; Hartree-Fock range -0.25 to
    -0.10 eV)."""
    ref = molecule.atom_reference(_DIMER_L)
    ha = 2.0 * abs(ref["e_1s"])
    r = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=_DIMER_L)
    bind_ev = (r["binding"] / ha) * si.convert(1, "E_h", "eV")
    assert -0.25 < bind_ev < -0.10, f"dimer binding {bind_ev:+.4f} eV"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
