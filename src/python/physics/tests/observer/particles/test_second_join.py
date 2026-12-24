"""The down quarks' second Higgs join (run 2897): the chapter, written before the landing and f^2 were read.

ONE-632: 17 one-way joins outside E6, kept by the generation cycle, give zero on the charged leptons L and e. A mass
join must be colourless and electrically neutral.

Facts (the sort was read before this chapter; the rest not): one of the 17 is neutral and colourless. Of unit length
it is conjugate to a root vector, as the Higgs E_h is, so the two come with one natural strength each.
Targets: the Higgs and the second join together, one strength each, raise the down quarks' mode apart by f^2 inside
the measured window (ONE-627), leave the charged leptons at 1, and leave the down quarks no more massless right-handed
partners than the Higgs alone does.
Sharpened after the first reading: E8 holds more left and right states of each kind than the three generations, so the
targets are read in the full tables. The leptons' target, first read on the three left L alone, was too weak: it held
there (now a fact) and fails in the full table.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.second_join")


def test_one_of_the_seventeen_is_neutral_and_colourless() -> None:
    assert _m().sorted_joins() == {"neutral and colourless": 1, "coloured or charged": 16}


def test_it_is_the_up_quarks_higgs_reversed() -> None:
    assert _m().is_the_up_higgs_reversed()


def test_it_is_a_root_vector_turned() -> None:
    """the turn E + E^* of the unit join has the Higgs's own spectrum: rates 0, 1, 2 on 134, 112, 2 states"""
    m = _m()
    assert m.turn_spectrum("second") == m.turn_spectrum("higgs") == {0: 134, 1: 112, 2: 2}


def test_it_reaches_the_down_quarks_mode_apart_alone() -> None:
    m = _m()
    assert m.strengths("second", "Q_down") == (1, 0, 0)
    assert m.strengths("second", "L") == (0, 0, 0)
    assert m.strengths("higgs", "Q_down") == m.strengths("higgs", "L") == (1, 1, 1)


def test_the_two_joins_squares_add() -> None:
    m = _m()
    full = m.full_table("Q_down")
    assert abs(m.f_squared("Q_down") - 2) < 1e-9 and abs(full[0] / full[1] - 2) < 1e-9


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks_mode_apart() -> None:
    """reached until run 2935 compared the quarks' masses at one scale (window until then 1.858-2.110)"""
    m = _m()
    lo, hi = m.window()
    assert lo <= m.f_squared("Q_down") <= hi, m.report()
    full = m.full_table("Q_down")
    assert lo <= full[0] / full[1] <= hi, m.report()


def test_the_full_tables() -> None:
    """every left state of the kind E8 holds against every right one, squared strengths: the down quarks' and the
    leptons' tables are the same; of the five up quarks one is left without a mass, the three generations' mode apart"""
    m = _m()
    assert m.full_table("Q_down") == m.full_table("L") == (2, 1, 1, 1, 1)
    assert m.full_table("Q_up") == (1, 1, 1, 1, 0)
    assert m.strengths_reversed("Q_up") == (0, 1, 1)


def test_the_three_left_leptons_feel_the_higgs_alone() -> None:
    assert abs(_m().f_squared("L") - 1) < 1e-12


@expected_failure(lambda: _m().report())
def test_target_the_leptons_stay_at_one() -> None:
    m = _m()
    assert abs(m.f_squared_right("e") - 1) < 1e-12, m.report()


@expected_failure(lambda: _m().report())
def test_target_no_right_handed_partner_left_over() -> None:
    m = _m()
    assert m.right_states_reached("Q_down") == 3, m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
