"""The colour cube, built from E8's coloured joins (run 2890): the chapter.

ONE-625: colour reaches the down quarks' mass only as a product of coloured joins closing as a colour singlet. Built
here from E8's brackets, three ways: (a) each coloured root a boson of its own, emitted and reabsorbed on the left
quark; (b) three coloured joins of three colours (epsilon_abc); (c) the coloured field the lifted cycle keeps (one
vector per colour, as the up quarks' Higgs was the cycle-kept vector of its roots, ONE-623), emitted and reabsorbed.
The cube is the Higgs join times the loop on the incoming left quark, M G; the loop's scale cancels in the ratios.

Facts: (a) is flavour-blind, 12 for the down quarks and 6 for the up quarks; (b) does not exist in E8 (no two
coloured joins of the down sector sum to a root, no three of three colours sum to a root or to zero); (c) for the
down quarks G = 4 + (2/3) signed, eigenvalues 10/3, 10/3, 16/3, for the up quarks 6 (one coloured root per colour).
Guard: the leptons have no coloured joins, the cube leaves Koide as it was.
Targets (PDG via quark_angle, windows of phase_power): the down quarks with the cube at the electrons' phase 2/9;
the down quarks with the cube's flavour part flipped or the cube dividing (the owner's proposal) at any phase;
the up quarks' m_t/m_c through the same piece.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.colour_cube")


def test_each_coloured_boson_alone_is_flavour_blind() -> None:
    m = _m()
    assert m.independent_loop("down") == Fraction(12) and m.independent_loop("up") == Fraction(6)


def test_three_coloured_joins_of_three_colours_do_not_bracket() -> None:
    m = _m()
    assert m.pairs_that_bracket("down") == 0 and m.triples_that_close("down") == 0


def test_the_cycle_kept_loop() -> None:
    """corrected 22 Dec (run 2896): read on left quarks of one colour; the first version added the three colours up in
    bare basis signs that differ from colour to colour and gave 10/3, 10/3, 16/3"""
    m = _m()
    assert m.kept_loop_eigenvalues("down") == (Fraction(0), Fraction(2), Fraction(2))
    assert m.kept_loop_eigenvalues("up") == (Fraction(2), Fraction(2), Fraction(2))
    assert m.kept_loop_commutes_with_the_cycle("down") and m.kept_loop_commutes_with_the_cycle("up")


def test_guard_the_cube_leaves_the_leptons() -> None:
    assert _m().lepton_ratio_miss() < 1e-4


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks_with_the_cube_at_the_electrons_phase() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks_with_the_cube_flipped_at_some_phase() -> None:
    """the owner's proposal: the flavour part's sign flipped, or the cube dividing; at any phase"""
    m = _m()
    assert m.hits_flipped(), m.report("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_top_over_the_charm_with_the_cube() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
