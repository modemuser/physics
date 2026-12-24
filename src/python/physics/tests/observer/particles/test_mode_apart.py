"""The mode apart and the eighth turn (run 2896): the chapter, written first.

ONE-629's formula has one generation mode apart (the cycle-fixed one, factor f) and two alike; the down quarks' fit
asks f = sqrt2 = 1/cos(1/8 turn). The owner: stay in the machinery, put both mechanisms into tests, see whether the
algebra delivers them. Their place: the coloured field the lifted cycle keeps (run 2890), one colour at a time, as a
turn K. Every state is read in the cycle's own modes (1, omega, conj omega), on roots of one colour, so no bare
basis sign enters.

Facts: K turns the 248 at the rates 0, 1, 2 with 134, 112 and 2 states: E8 over E7 x SU(2), (133,1) + (1,3) + (56,2).
The down quarks of the two other colours: the mode apart still, the two alike at rate 1 (an eighth turn leaves them
cos = 1/sqrt2). The leptons L and e: the mode apart at rate 1, the two alike still.
Targets: one turn of this field gives the down quarks' f^2 (window of ONE-627) and leaves the charged leptons'
measured ratios; the same Phi as ONE-627's leaves the leptons' ratios.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.math import alphabet
from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.mode_apart")


def test_the_field_splits_e8_over_e7() -> None:
    assert _m().rate_counts() == {0: 134, 1: 112, 2: 2}


def test_the_field_is_kept_by_the_cycle() -> None:
    assert _m().kept_by_the_cycle()


def test_the_down_quarks_one_mode_still_two_turned() -> None:
    m = _m()
    for name in ("Q_down", "d"):
        assert m.rates(name, "other") == (0, 1, 1), name
        assert m.rates(name, "own") == (1, 0, 0), name


def test_the_leptons_the_other_way_round() -> None:
    m = _m()
    for name in ("L", "e"):
        assert m.rates(name, "none") == (1, 0, 0), name


def test_an_eighth_turn_gives_sqrt_two() -> None:
    m = _m()
    assert abs(m.factor("Q_down", "other", alphabet.turn() / 8) ** 2 - 2) < 1e-12
    assert abs(m.factor("L", "none", alphabet.turn() / 8) ** 2 - 1 / 2) < 1e-12


def test_the_cycle_fixes_e7_and_a_circle() -> None:
    """248 = 134 + 57 + 57 under the lifted cycle; the 134 has a centre of dimension 1, and the other 133 are one
    simply laced algebra of Coxeter number 18 (its Killing form 18/30 of E8's): dimension 19 x rank, so rank 7: E7"""
    m = _m()
    assert m.cycle_eigenspaces() == (134, 57, 57)
    assert m.fixed_algebra() == {"centre": 1, "rest": 133, "killing_ratio": Fraction(18, 30)}


def test_the_mode_apart_is_e7s_the_two_alike_are_e8s() -> None:
    """E6 < E7 < E8: every generation's cycle-kept mode lies in E7's 133, its two others in the two 56s"""
    m = _m()
    for name in ("L", "e", "Q_down", "d", "Q_up", "u"):
        assert m.layers(name) == ("E7", "56", "56"), name


def test_every_kept_turn_that_splits_the_modes_splits_the_leptons() -> None:
    """64 turns on root orbits: 36 (E6's) treat the three modes alike, 28 set the cycle-kept mode apart, in every family"""
    m = _m()
    assert m.kept_turns() == {"alike": 36, "apart": 28, "apart and leaving L and e alone": 0}


def test_every_turn_that_leaves_the_leptons_alone_is_blind_to_generations() -> None:
    """every turn of the 134 (sums too) that leaves L alone lies in E6 (45 dimensions, SO(10)'s), and E6 treats the
    three modes alike. A turn moves a state and its conjugate, so both must stay"""
    m = _m()
    assert m.lepton_stabiliser(("L",), turns=True) == {"dimension": 45, "outside E6": 0}
    assert m.lepton_stabiliser(("L", "e"), turns=True) == {"dimension": 24, "outside E6": 0}


def test_one_way_joins_outside_e6_leave_the_leptons_alone() -> None:
    """first written as 0 and wrong: without the conjugates 17 elements outside E6 annihilate L and e (joins E_k with no
    E_-k beside them, as a Higgs is)"""
    assert _m().lepton_stabiliser(("L", "e"), turns=False)["outside E6"] == 17


@expected_failure(lambda: _m().report())
def test_target_one_turn_serves_the_down_quarks_and_the_leptons() -> None:
    m = _m()
    assert m.turns_that_serve_both(), m.report()


@expected_failure(lambda: _m().report_same_field())
def test_target_the_leptons_ratios_under_the_down_quarks_own_field() -> None:
    m = _m()
    assert m.lepton_miss_under_the_same_field() < 1e-4, m.report_same_field()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
