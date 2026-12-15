"""A wave sent at the clock's stop, stepped tick by tick on the package's clock (run 2706: at the stop there
are no ticks left, so nothing moves there; a wave can neither pass through nor bounce back).

Targets:
    the wave slows as N -> 0 and freezes: it never crosses the stop        test_wave_never_crosses_the_stop
    it never returns: no share of its flow comes back out                  test_wave_never_returns
    its front's arrival time grows without bound as it nears the stop      test_front_freezes
    no echoes, then (Westerweck et al. 2018; LVK 2021)                     test_no_echoes_from_a_frozen_wave
Question: an infaller's own ticks to the stop                              test_own_ticks_converge
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.spacetime import freeze
from physics.tests.targets import run_module


def test_wave_never_crosses_the_stop() -> None:
    """After many ticks no share of the wave stands at or beyond the stop."""
    r = freeze.send(ticks=4000)
    assert r["crossed"] == 0 and r["held"] > 1 - 1e-12


def test_wave_never_returns() -> None:
    """No share of the flow comes back past the place it was sent from."""
    r = freeze.send(ticks=4000)
    assert r["returned"] == 0


def test_front_freezes() -> None:
    """The ticks for the front to reach the k-th last place grow without bound (each tenfold nearer takes about the
    same added time, ln: the peel rate kappa), so it never arrives."""
    t = [freeze.ticks_to_reach(Fraction(1, 10 ** k)) for k in (2, 3, 4)]
    assert t[0] < t[1] < t[2] and abs((t[2] - t[1]) / (t[1] - t[0]) - 1) < 0.1


def test_no_echoes_from_a_frozen_wave() -> None:
    """A wave that freezes sends nothing back: the share returned from the stop is zero."""
    assert freeze.send(ticks=4000)["returned"] == 0


def test_own_ticks_converge() -> None:
    """The question: a share's own ticks (sum of N over the outside's ticks while it waits) to come within eps of the
    stop converge as eps -> 0 (to the proper distance, finite), while the outside's ticks diverge."""
    own = [freeze.own_ticks_to_reach(Fraction(1, 10 ** k)) for k in (3, 5, 8)]
    assert abs(own[2] - own[1]) < abs(own[1] - own[0]) and abs(own[2] - own[1]) < 1e-2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
