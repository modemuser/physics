"""The day of sixty ticks and E9's own shift in the central equation (run 2930). An EQUATION chapter, written first.

Thirty ticks write a frame on the stack; a day is two frames, there and back, sixty ticks, after which every state is
itself again. E9's bracket shifts the still directions of a state by its own root, wherever on the coil the state stands.
Over a day the shifts close, and their turn is delta.

Targets, established physics: the vertex operator of a root shifts E9's oscillators by that root (Frenkel and Kac 1980,
Segal 1981); Weyl's relation (Weyl 1927); spin one half comes back after two turns, light after one; an electron left
alone stays an electron.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.day_of_sixty")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_thirty_a_frame_two_frames_a_day_two_days_a_year() -> None:
    """counted from the lifted loops: the ticks after which every root is back, every state is back, and the second loop
    is back with them"""
    assert _m().names() == {"frame": 30, "day": 60, "year": 120}


def test_target_light_is_one_frame_the_electron_two() -> None:
    """photon and gluons are back after one frame, as is all that has no weak charge, and the W; the left halves of matter
    are minus themselves after one and back after two"""
    m = _m()
    assert {n: m.frames_to_return(n) for n in ("photon", "gluon", "W", "e", "u", "d")} == dict.fromkeys(
        ("photon", "gluon", "W", "e", "u", "d"), {1})
    assert {n: m.frames_to_return(n) for n in ("L", "Q_up", "Q_down")} == dict.fromkeys(("L", "Q_up", "Q_down"), {2})


def test_target_e9_shifts_a_state_by_its_own_root() -> None:
    """[h t^n, E_a t^m] = <h, a> E_a t^(m+n), nothing in the centre, for all 240 roots and all still directions"""
    assert _m().bracket_shifts_by_the_own_root()


def test_the_shares_of_a_days_places() -> None:
    """every tick of the day at the place the quarter turns have reached: four places, half of alpha and half of omega
    there, the same back"""
    assert _m().places("leptons") == (Fraction(1, 3), Fraction(1, 6), Fraction(1, 3), Fraction(1, 6))


def test_a_day_closes_and_turns_by_delta() -> None:
    """each quarter's ticks gathered first; with E9's own size of the shift, no factor free; also as matrices"""
    m, f = _m(), _f()
    for s in SECTORS:
        assert m.day(s) == ((0, 0), f.phase(s)) and m.as_matrices_error(s) < 1e-9


def test_in_the_ticks_own_order_the_day_closes_too() -> None:
    """sixty shifts, one a tick, none gathered (23 Dec)"""
    for s in SECTORS:
        assert all(closes for closes, _ in _m().in_the_ticks_order(s)), s


@expected_failure(lambda: _m().report_order())
def test_target_the_ticks_own_order_turns_by_delta() -> None:
    """Weyl's turn is an area; the central equation has the areas of all pairs, squared (test_pairs_of_ticks)"""
    for s in SECTORS:
        assert {turn for _, turn in _m().in_the_ticks_order(s)} == {_f().phase(s)}, _m().report_order()


def test_a_frame_alone_does_not() -> None:
    """one frame with its own shares leaves the state shifted, and turns by twice delta"""
    m, f = _m(), _f()
    for s in SECTORS:
        left, turn = m.frame_alone(s)
        assert left != (0, 0) and turn == 2 * f.phase(s)


def test_the_two_frames_are_there_and_back() -> None:
    m, f = _m(), _f()
    for s in SECTORS:
        (there, one), (back, other) = m.two_frames(s)
        assert back == tuple(-x for x in there) and one == other == f.phase(s) / 2


def test_which_steps_along_the_stack_come_back() -> None:
    """n frames at a time: an even number leaves the state shifted; of the odd ones only one frame at a time gives delta"""
    m, f = _m(), _f()
    for s in SECTORS:
        back = {n: turn for n in range(1, 7) for left, turn in [m.day(s, frames=n)] if left == (0, 0)}
        assert set(back) == {1, 3, 5} and [n for n, turn in back.items() if turn == f.phase(s)] == [1]


def test_the_sign_is_a_place_on_the_coil_the_shift_is_not() -> None:
    """with all nine mirrors the states are back after thirty when the closing mirror stands at the coil's start, after
    sixty half a round on: the sign can be moved. The shift of a body with unequal ends is never back after thirty"""
    m = _m()
    bm = importlib.import_module("physics.observer.particles.body_matrix")
    assert m.nine_mirrors(half_a_round_on=False) == 30 and m.nine_mirrors(half_a_round_on=True) == 60
    assert all(bm.quarters_that_close(bm.matrix_of(s), days=1) == set() for s in SECTORS)


def test_the_storeys_days() -> None:
    """ticks until a storey's own loop, all its nodes but the hub, has its roots back, and its states"""
    assert _m().storeys() == {4: (6, 12), 5: (6, 12), 6: (6, 12), 7: (12, 24), 8: (30, 60)}


def test_three_loops_along_the_long_arm_meet_in_a_year() -> None:
    """leave out the hub, the next node, the one after: 30, 20, 24 ticks on the roots, 60, 40, 24 on the states. All
    three are first back together after a year, four, six and five rounds, or two, three and five"""
    m = _m()
    assert m.along_the_arm() == ((30, 60), (20, 40), (24, 24))
    assert m.rounds_a_year() == ((4, 6, 5), (2, 3, 5)) and m.all_three_are_back() == (120, 120)


def test_the_equation_uses_it() -> None:
    """the generations' step in the central equation is one day's shift, for matter and for the neutrinos' partners"""
    m, f = _m(), _f()
    so = importlib.import_module("physics.observer.particles.shift_order")
    assert all(so.step_angle(s) == m.day(s)[1] == f.phase(s) for s in SECTORS)
    assert m.day("leptons", length=6)[1] == 3 * f.phase("leptons")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
