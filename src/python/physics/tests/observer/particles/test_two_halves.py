"""Everything has two halves, and light's stand at distance nought however many frames apart (run 2959). An EQUATION
chapter, written first; the owner's.

Targets: photon and gluons are massless, the W, the Z and all matter are not (PDG); E9's bracket at level one (Kac 1968,
Moody 1968).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

FRAMES = (0, 1, 2, 30, 10 ** 6)


def _m():
    return importlib.import_module("physics.observer.particles.two_halves")


def test_target_frames_count_nothing_in_the_distance() -> None:
    """a state and itself m frames on: nought for every m; an electron's halves: two for every m"""
    m = _m()
    assert {m.light_apart(k) for k in FRAMES} == {0}
    assert {m.electron_apart(k) for k in FRAMES} == {2}


def test_target_no_mirror_moves_photon_and_gluons() -> None:
    m = _m()
    assert m.moved_by("gluon") == {0} and m.photon_and_gluons_still() == 9


def test_target_every_matter_state_and_the_w_and_z_are_moved() -> None:
    m = _m()
    assert m.matter_moved() == m.matter() == 200
    assert 2 in m.moved_by("W") and m.z_is_moved()


def test_what_stands_out() -> None:
    """neutrinos, the lightest matter, are taken farthest; the six carriers of charge 4/3 not at all (their targets are in
    test_one_formula_ratios)"""
    assert _m().farthest_moved() == {"neutrinos": 8, "other matter": 2, "6 carriers": 0}


def test_to_move_nothing_would_tell_the_halves_apart() -> None:
    """a body's halves differ in the hypercharge, which the day leaves still; light's do not differ"""
    m = _m()
    assert all(m.halves_differ_by_day(s) for s in ("leptons", "down", "up"))


def test_target_lights_halves_are_sent_out_and_taken_in() -> None:
    """[q on frame m, q on frame n] is nought but for n = -m, and there m times q's size; so a charge at rest, m = 0, is
    the one thing without another half"""
    m = _m()
    assert m.pairing() == {(a, b): (a * 2 if a + b == 0 else 0) for a in range(-3, 4) for b in range(-3, 4)}


def test_two_put_in_and_nothing_asked_beside() -> None:
    f = importlib.import_module("physics.observer.particles.one_formula")
    assert len(f.PUT_IN) == 2 and not hasattr(f, "ASKED")
    assert len(f.LOOSE) == 3


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
