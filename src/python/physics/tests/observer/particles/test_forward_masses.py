"""The mass matrix read forward (run 2874): the chapter, written first.

An electron's switches are the corners of a standing neutral L (ONE-607: a + nu = b, nu in the (10, 6); run 2315: a
neutral L orbit standing gives the electron its masses). The package's day under the lifted tick,
D = sum_t S^t M S^-t (observer.particles.masses), gives the electron by ring mode 15 sqrt10 (k = 0), 15 tan(pi/5)
(|k| = 1), 15 tan(2 pi/5) (|k| = 2) (ONE-042): k and -k paired, because S is real. Read forward with the one i
(CRY-857), the day is D_j = sum_t exp(2 pi i j t / 30) S^t M S^-t. Targets: three charged leptons (PDG: e S003,
mu S004, tau S035), so three distinct nonzero masses, in the measured ratios.
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.math import alphabet
from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.particles.forward_masses")


def test_every_switch_neutrino_is_a_neutral_l() -> None:
    m = _module()
    assert m.switch_neutrinos_are_neutral_l()


def test_the_forward_day_lives_on_the_clock_of_two() -> None:
    """On the electron's block S^t M S^-t repeats every two ticks, so D_j = 0 unless j = 0 or 15, and j = 15 (the sign
    (-1)^t) gives j = 0's masses mode by mode."""
    m = _module()
    assert m.living_frequencies() == (0, 15)
    assert m.mass_of_mode(15) == m.mass_of_mode(0)


def test_the_unphased_day_is_the_packages() -> None:
    m = _module()
    want = sorted([15 * math.sqrt(10)] + [15 * math.tan(alphabet.half_turn() / 5)] * 2 + [15 * math.tan(alphabet.turn() / 5)] * 2)
    assert all(abs(x - y) < 1e-9 for x, y in zip(m.masses(0), want)) and len(m.masses(0)) == 5


def _why() -> str:
    return _module().why_paired()


@expected_failure(_why)
def test_target_read_forward_some_clock_separates_k_from_minus_k() -> None:
    m = _module()
    assert any(m.pairs_split(j) for j in m.living_frequencies()), _why()


@expected_failure(_why)
def test_target_three_distinct_masses() -> None:
    """Three charged leptons: some forward reading gives exactly three distinct nonzero masses."""
    m = _module()
    assert any(len(m.distinct(m.masses(j))) == 3 and len(m.masses(j)) == 3 for j in m.living_frequencies()), _why()


@expected_failure(_why)
def test_target_the_measured_ratios() -> None:
    """m_mu/m_e and m_tau/m_mu (PDG) to one part in a hundred, from some forward reading."""
    m = _module()
    assert m.best_ratio_miss() < 0.01, _why()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
