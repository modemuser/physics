"""The down quark's joins (run 2889): the chapter, written first.

On the lifted wheel (ONE-623, ONE-624) the down quark is the electrons' wheel at its own phase: the same Higgs root,
an orthogonal Yukawa, the same sign of the lifted cycle. Colour has no way in there. Read here: every join E8 makes
between a sector's left and right roots (all generations, all colours), by difference or by sum.

Facts: the joins of the three sectors (leptons: within a generation by the difference only; down: within by the
difference through the neutral L, across generations by the sum through coloured roots of charge -2/3; up: within
by the sum through coloured roots of charge 4/3, across by the difference through the neutral L-bar: up and down are
mirror images); the down's coloured roots are closed under the generation cycle and no vector in their span is
colour-blind (each cycle-kept vector carries one colour); a sum join carries Q to the conjugate of d, so its ad
vanishes from Q to d.

Target (the owner's expectation, 22 Dec): the down quarks at the electrons' phase 2/9 on the lifted wheel against
PDG's ratios (quark_angle, windows of phase_power).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.down_joins")


def test_up_and_down_join_as_mirror_images() -> None:
    m = _m()
    assert m.join_table() == {
        "leptons": {("difference", "within"): ("L", "0", Fraction(2, 9))},
        "down": {("difference", "within"): ("L", "0", Fraction(650, 2601)),
                 ("sum", "across"): ("Qbar", "-2/3", Fraction(90, 361))},
        "up": {("sum", "within"): ("X", "4/3", Fraction(2, 9)),
               ("difference", "across"): ("Lbar", "0", Fraction(546, 2209))},
    }


def test_no_colour_blind_vector_among_the_downs_coloured_roots() -> None:
    m = _m()
    assert m.coloured_roots_closed_under_the_cycle()
    assert m.cycle_kept_vectors_are_single_coloured()


def test_a_sum_join_carries_q_to_the_conjugate_of_d() -> None:
    m = _m()
    to_d, to_dbar = m.sum_join_reach()
    assert to_d == 0 and to_dbar > 0


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks_at_the_electrons_phase() -> None:
    m = _m()
    assert m.down_at_two_ninths_hits(), m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
