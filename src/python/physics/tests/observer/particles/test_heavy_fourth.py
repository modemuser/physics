"""What a heavy fourth state does to the central equation (run 2908)? The chapter, written first.

ONE-643 left a fourth right-handed d and a fourth L, each joined by the other Higgs from one half. Made heavy by a
neutral direction of E8, such a state can change one term: H on the kept mode, H^2 = (cos t + sin t)^2 for a light
state at angle t between the generations' own and the fourth. Facts: which directions can do it, and what they do to
the right-handed d and to L. Targets: the down quarks' two ratios, with the leptons' kept.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.heavy_fourth")


def test_what_can_make_a_state_heavy() -> None:
    """what commutes with colour, the weak force and charge: 24 directions and hypercharge"""
    assert _m().neutral_directions() == (24, 1)


def test_the_24_act_alike_on_the_right_handed_d_and_on_l() -> None:
    """one root X, which leaves both Higgses alone, takes the ten d of one colour to the ten L of one weak side; the 24
    commute with it, and hypercharge tells the two sides apart by one number"""
    m = _m()
    assert m.states() == (10, 10)
    assert m.crossing_error() < 1e-9 and m.hypercharge_gap() != 0


def test_both_higgses_join_the_two_tens_alike() -> None:
    """X carries what the two Higgses join to the left down quarks into what they join to the right-handed e"""
    assert _m().join_error() < 1e-9


def test_the_fourth_states_body_has_the_same_phase() -> None:
    """charge and colour fix delta: 650/2601 on the fourth d too"""
    m = _m()
    assert m.fourth_phases() == {m.down_phase()}


def test_leptons_kept_and_hypercharge_used_make_the_three_down_quarks_heavy() -> None:
    """a direction with an amount of hypercharge that is nought on the leptons' three L is not nought on any of the
    three right-handed d"""
    assert min(_m().heavy_generations()) > 1e-3


def test_target_the_leptons_keep_their_ratios() -> None:
    m = _m()
    assert m.lepton_miss(m.lepton_angles()[0]) < 1e-4


@expected_failure(lambda: _m().report())
def test_target_the_bottom_over_the_strange_with_the_leptons_kept() -> None:
    m = _m()
    assert any(m.in_window(1, m.down_ratios(t)[1]) for t in m.lepton_angles()), m.report()


@expected_failure(lambda: _m().report_any())
def test_target_both_down_ratios_at_any_angle() -> None:
    """the leptons left aside: H on the kept mode from 0 to sqrt2"""
    m = _m()
    assert m.angles_that_serve() > 0, m.report_any()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
