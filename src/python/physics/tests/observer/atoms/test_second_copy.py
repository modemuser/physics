"""The walk's second copy read every second tick (run 2859): the chapter, written first.

The lead (ONE-592): the theta branch is the omega branch's law at twice the momentum and half the phase,
2 theta(k) = omega(2 k), so the second copy may be the first walker read once per two ticks on the net of twice the
spacing, not a second particle. Target for the atom: one copy, so level n holds 2 n^2 (Pauli 1925).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.atoms.second_copy")


def test_without_mass_two_ticks_of_the_second_copy_are_one_tick_of_the_first_at_twice_the_momentum() -> None:
    """On one hand's tick (no mass) the theta branch's phase over two ticks equals the omega branch's phase over one
    tick at momentum 2 k, at every sampled momentum, read off the tick's own eigenvalues."""
    m = _module()
    assert m.massless_residual() < 1e-12


def test_with_mass_the_two_differ_by_minus_two_sin_squared_m_sin_squared_theta() -> None:
    """With the mass, two ticks of the theta copy (mass m) against one tick of the omega copy at 2 k with mass 2 m
    (the same mass per two ticks): cos 2 Theta(k) - cos Omega_2m(2 k) = -2 sin^2 m sin^2 theta(k), exactly, read off the
    massive ticks' eigenvalues."""
    m = _module()
    assert m.massive_identity_residual() < 1e-12


def test_in_the_far_view_the_second_copy_is_the_first_read_every_second_tick() -> None:
    """The gap is of fourth order: at rest it is zero, and halving both the mass and the momentum cuts it sixteenfold
    (within 5 per cent), so in the far view, where the atom's levels sit, two ticks of the theta copy are one tick of
    the omega copy on the net of twice the spacing."""
    m = _module()
    assert m.massive_gap(size=0.0) < 1e-12
    ratio = m.massive_gap(m=0.2, size=0.1) / m.massive_gap(m=0.1, size=0.05)
    assert abs(ratio / 16 - 1) < 0.05


def _off() -> str:
    m = _module()
    return (f"with the mass the second copy is not the first read every second tick: two ticks of it differ from one "
            f"tick of the first at twice the momentum and twice the mass by cos 2 Theta - cos Omega' = -2 sin^2 m "
            f"sin^2 theta, at m = 0.7 and |k| = 0.3 as large as {m.massive_gap():.2e}, of order m^2 k^2; and a walker at "
            "2 k is still a state of its own at k, so the copy would not halve the count")


@expected_failure(_off)
def test_target_the_second_copy_is_the_first_read_every_second_tick() -> None:
    """With the mass, two ticks of the theta copy are exactly one tick of the omega copy on the net of twice the
    spacing (momentum 2 k, mass 2 m per two ticks), so the theta copy is the same walker read every second tick."""
    m = _module()
    assert m.massive_gap() < 1e-12, _off()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
