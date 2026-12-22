"""The electron as the machine's modes times the walk's spin (run 2876): the chapter, written first.

The machine's electron (the day's table, ONE-042) has five massive ring modes and a time reversal with T^2 = +1
(ONE-609); spin one half is the walk's (observer.quantum.spin, ONE-591). On the product, e modes x one walk doublet,
the mass is the day's m^2 (B B^dagger on e) times one, and time reversal is a keeping mirror lift times the walk's
antiunitary reversing its spin, T = (sigma x V) K. Targets: Kramers (1930) with Wigner's T^2 = -1 for half-integer
spin (1932); three charged leptons (PDG), so three spin-one-half particles, each mass one Kramers pair.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.particles.spin_modes")


def test_the_walks_antiunitary_reversing_its_spin_is_one_and_squares_to_minus_one() -> None:
    m = _module()
    assert m.walk_reversal_solutions() == 1 and m.walk_reversal_square() == -1


def test_the_machines_time_reversal_keeps_each_ring_mode() -> None:
    """sigma K reverses the tick (T W T^-1 = w^-1), so it keeps w^6's eigenvalue: k -> k, for every keeping lift."""
    m = _module()
    assert m.machine_reversal_keeps_the_mode()


def test_target_kramers_on_the_electron() -> None:
    """A time reversal of the product keeping the masses with T^2 = -1."""
    m = _module()
    assert m.product_reversal_keeps_the_masses() and m.product_reversal_square() == -1


def _why() -> str:
    return _module().why_not()


@expected_failure(_why)
def test_target_three_spin_one_half_particles() -> None:
    """Each massive level is exactly one Kramers pair, and there are three levels."""
    m = _module()
    assert m.level_multiplicities() == (2, 2, 2), _why()


@expected_failure(_why)
def test_target_the_kramers_partner_of_k_is_minus_k() -> None:
    m = _module()
    assert m.partner_modes() == {k: -k for k in (-2, -1, 0, 1, 2)}, _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
