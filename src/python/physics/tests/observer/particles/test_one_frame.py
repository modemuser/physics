"""One frame at a time (run 2931). An EQUATION chapter, written first.

The shift is made tick by tick, so its step along the stack is no longer than a tick can reach. A tick reaches two frames
at most. Two do not bring the shift back, one does.

Targets, established physics: E9's roots are E8's a frame up or down, and its ninth simple root is one frame up less the
highest root (Kac 1990); a charged fermion left alone stays what it is; the equation's delta.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.one_frame")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_one_mirror_touches_the_stack() -> None:
    """of the nine mirrors one alone changes the frame of a state, and its root is one frame long"""
    assert _m().frames_of_the_nine_roots() == {0: 8, 1: 1}


def test_how_far_a_tick_moves() -> None:
    """126 roots stay in their frame, 112 move by one, two by two: the one that meets its own mirror, and its opposite.
    The same in every order of the nine that was tried"""
    m = _m()
    assert m.frames_moved_in_a_tick() == {0: 126, 1: 112, 2: 2} and m.the_same_in_other_orders()


def test_the_reach_is_two_in_any_order() -> None:
    """a mirror in a root moves by the product with it, and no two of E8's roots have more than two"""
    assert _m().reach() == 2


def test_the_frames_moved_are_the_ticks_value() -> None:
    """tick by tick through a frame's thirty, for all 240 roots: the package's own bit is the way along the stack"""
    assert _m().frames_moved_are_the_bits()


def test_target_of_the_steps_in_reach_one_comes_back() -> None:
    m, f = _m(), _f()
    for s in SECTORS:
        assert m.steps_in_reach_that_come_back(s) == {1: f.phase(s)}


def test_steps_beyond_reach_would_come_back_too() -> None:
    """the return alone does not do it: three and five frames at a time close as well; a tick does not reach them"""
    m = _m()
    assert all(m.steps_that_come_back(s, up_to=6) == {1, 3, 5} for s in SECTORS)


def test_it_is_no_longer_put_in() -> None:
    put_in = _f().PUT_IN
    # a fourth since run 2938, which counts what stood uncounted in the text: that the generations are three
    # (test_three_places);
    # a fifth in run 2939: two turns that commute act as one (test_two_in_one_go); four again since run 2954
    # (test_fewest_turns),
    # three since run 2956 (test_shared_turns), two and two conditions since run 2958
    # (test_nearest_point, which counts them)
    assert len(put_in) == 2 and not any("one frame" in p for p in put_in)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
