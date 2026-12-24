"""The jumping electron (run 2858): the chapter, written first.

The two-halves picture: the electron is never in one place; it jumps back and forth between itself and the neutrino.
Targets: the trembling of a massive electron between its two hands at the rate of its mass (Dirac 1928; Schroedinger
1930: the right-hand weight of an electron begun in the left hand at rest is sin^2(m t)); each jump taking in or
giving off a neutral partner (the Higgs-type relation, Weinberg 1967) with the charge -1 on both hands; and, for the
atom, one electron filling both branches of the walk (ONE-589), so that level n holds 2 n^2 (Pauli 1925).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.atoms.jumping_electron")


def test_target_at_rest_the_electron_jumps_between_its_hands_as_sin_squared_m_t() -> None:
    """Begun in the left hand at rest, the walk's massive electron has right-hand weight sin^2(m t) after t ticks,
    exactly, for every tick of a day and several masses."""
    m = _module()
    assert m.hand_jumping_residual() < 1e-12


def test_target_each_jump_takes_in_or_gives_off_a_neutrino_and_keeps_the_charge() -> None:
    """On the machine every left electron and each of its right partners differ by a neutrino frame (charge 0), and
    both hands carry charge -1: the electron jumps through the neutrino without its charge ever changing."""
    m = _module()
    assert m.jumps_through_neutrinos() == (30, True, True)


def test_each_tick_swaps_the_electrons_landing_with_the_neutrinos() -> None:
    """On the links the tick carries the electron's landing (0, 0, 0, 1) to the neutrino's (1, 1, 1, -1) and back: read
    against a fixed charge ray the landing alternates -1, 0, -1, 0 (mean -1/2, the doublet's hypercharge); read against
    the ray turned with it, the charge never changes (the tick keeps the links' form)."""
    m = _module()
    fixed, turned = m.landing_over_ticks(6)
    assert fixed == [-1, 0, -1, 0, -1, 0]
    assert turned == [-1] * 6


def _stays() -> str:
    m = _module()
    return (f"a state begun on the omega branch keeps all but {m.weight_moved_between_branches():.1e} of its weight "
            "there over a thousand ticks: the branches are eigenspaces of the tick, and the jumping between hands "
            "(rate m) happens inside each branch, which holds both hands one to one; the two halves are within one "
            "branch, and the two branches stay two copies: 4 n^2")


@expected_failure(_stays)
def test_target_one_electron_fills_both_branches_of_the_walk() -> None:
    """The two halves as the walk's two branches: a state begun on one branch puts at least a quarter of its weight
    on the other as it jumps."""
    m = _module()
    assert m.weight_moved_between_branches() > 0.25, _stays()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
