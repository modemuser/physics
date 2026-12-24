"""Mass, energy and charge of a root in one formula (run 2900): the chapter, written first.

ONE-252: a root's energy is its charges, E = 12 - 6 Y^2 + 18 T3^2 + 4 b_3 (b_3 the brightness on the clock of three,
colour). ONE-281: over the matter roots m^2 = E^2 - p^2 = 4 E_e E_o, the day's even and odd halves. The owner: mass,
energy and charge must be one equivalence. Predicted: the momentum is charge too, p = 12 Y T3, so
    m^2 = (12 - 6 Y^2 + 18 T3^2 + 4 b_3)^2 - (12 Y T3)^2
for all 240 roots, exactly.
Target: the measured order and ratios of the first generation's d, u, e from it (PDG).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.mass_from_charges")


def test_the_energy_and_the_momentum_are_charges() -> None:
    m = _m()
    assert all(m.energy(r) == m.energy_from_charges(r) for r in m.roots())
    assert all(abs(m.momentum(r)) == abs(m.momentum_from_charges(r)) for r in m.roots())


def test_mass_energy_and_charge_in_one_formula() -> None:
    m = _m()
    assert len(m.roots()) == 240
    assert all(m.mass_squared(r) == m.mass_squared_from_charges(r) for r in m.roots())


def test_less_hypercharge_is_heavier_for_the_right_handed() -> None:
    """T3 = 0: m = 12 - 6 Y^2 + 4 b_3; e, u, d"""
    assert _m().right_handed_masses() == {"e": 6, "u": 12, "d": 14}


@expected_failure(lambda: _m().report_order())
def test_target_the_order_in_every_generation() -> None:
    """the formula has no generation in it (ONE-637), so e < u < d must hold in all three"""
    m = _m()
    assert all(m.order_holds()), m.report_order()


@expected_failure(lambda: _m().report())
def test_target_the_first_generations_ratios() -> None:
    m = _m()
    assert m.ratios_hit(), m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
