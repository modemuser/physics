"""The W's seesaw laid on the walk (run 2857): the chapter, written first.

Targets: the left lepton doublet's weak isospin, T_3 = +1/2 for the neutrino and -1/2 for the electron, with
Q = T_3 + Y and Y = -1/2 (Glashow 1961; Gell-Mann 1956, Nishijima 1955); and, for the atom, the walk's two
spin-one-half doublets (ONE-589) as that doublet: a fixed T_3 on the walk, commuting with spin, that puts them at
+1/2 and -1/2, so that only one binds and level n holds 2 n^2 (Pauli 1925).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.atoms.seesaw_on_walk")


def test_target_the_seesaw_gives_the_lepton_doublets_isospin_and_hypercharge() -> None:
    """On every slot T_3 = -<r, w>/2 gives the neutrino +1/2 and the electron -1/2, and Q - T_3 = -1/2 for both: the
    hypercharge the links read on a walker at rest (ONE-590)."""
    m = _module()
    table = m.seesaw_isospin()
    assert len(table) == 10
    assert set(table.values()) == {((Fraction(1, 2), Fraction(-1, 2)), (Fraction(-1, 2), Fraction(-1, 2)))}


def test_the_walks_spin_half_states_are_spin_times_four() -> None:
    """The walk's eight states with J^2 = 3/4 (two hands, two doublets each) are spin one half times a four-state
    index: the operators commuting with the walk's spin there are all sixteen of gl(4)."""
    m = _module()
    assert m.commutant_dimension() == 16


def test_each_massive_branch_is_a_helicity_pair() -> None:
    """Each massive positive branch (ONE-589) at small momentum is kept by the spin along the motion and holds
    helicities -1/2 and +1/2: a massive spin-one-half particle in motion."""
    m = _module()
    for branch in ("omega", "theta"):
        for direction in m.DIRECTIONS[:3]:
            commutator, helicities = m.helicity_pair(branch, direction)
            assert commutator < 1e-3 and helicities == [-0.5, 0.5]


def test_in_the_far_view_five_fixed_index_operators_keep_both_branches() -> None:
    """Of the sixteen operators 1 x t on the index, five keep both branches in every sampled direction as k -> 0 (their
    residual falls as k: a ratio of 3 between k = 0.03 and 0.01), and the other eleven are held off by a gap."""
    m = _module()
    count, ratio, gap = m.far_view_index_operators()
    assert count == 5 and abs(ratio - 3) < 0.05 and gap > 1


def _not_split() -> str:
    m = _module()
    return (f"none of the five fixed index operators that keep both branches tells them apart: the largest difference "
            f"between their values on the omega and the theta branch, over seven directions, is {m.branch_split():.1e}; "
            "each branch's two helicities sit in different states of the index (its commutator with the spin at rest "
            f"stays {m.rest_spin_commutator('omega', (1, 1, -1)):.3f} as k -> 0), and the split is a k^4 term that "
            "turns with the direction of motion: a seesaw, one fixed axis, cannot follow it")


@expected_failure(_not_split)
def test_target_a_fixed_isospin_splits_the_walks_two_doublets() -> None:
    """A fixed T_3 on the index, commuting with spin, gives the omega branch one value and the theta branch another in
    every direction of motion (then Q = T_3 - 1/2 makes one the electron and the other the neutrino)."""
    m = _module()
    assert m.branch_split() > 0.4, _not_split()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
