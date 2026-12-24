"""The dictionary between ticks and charges (run 2956). An EQUATION chapter, written first.

Targets: hypercharge, weak and electric charge (Glashow 1961, Q = T3 + Y; PDG), E^2 - p^2 = m^2 (Einstein 1905), each read off the
ticks' values g(t) and nothing else, on every root and every body.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.ticks_and_charges")


def test_target_the_charges_are_sums_of_ticks() -> None:
    """Y = - sum/6 over the day's thirty, T3 = +-(even - odd)/30, Q = - sum/12 over the second loop's twenty-four"""
    m = _m()
    assert m.off("Y") == m.off("T3") == m.off("Q") == 0


def test_target_electric_charge_is_weak_and_hypercharge() -> None:
    """two loops of different length, one sum rule: Gell-Mann, Nishijima, Glashow"""
    assert _m().q_is_t3_and_y()


def test_target_one_energy_said_six_ways() -> None:
    """ticks squared, charges, clocks, frames of E9, the trace of the body's matrix; since run 2960 the four polygons"""
    m = _m()
    assert set(m.energies()) == {"ticks", "charges", "clocks", "frames", "matrix", "polygons"}
    assert m.spread(m.energies()) < 1e-9


def test_target_one_mass_said_five_ways() -> None:
    """E^2 - p^2, pairs of ticks at right angles, the charges, the determinant"""
    m = _m()
    assert set(m.masses_squared()) == {"energy and momentum", "pairs of ticks", "charges", "matrix", "polygons"}
    assert m.spread(m.masses_squared()) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
