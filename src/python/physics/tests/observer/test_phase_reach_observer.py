"""How closely the icosian counts reach a phase (run 2714): the published theorems on integer points of quaternion
orders in SU(2), and the best single-ion clock, as targets for the package's own ring (physics.math.e8.icosian).

The observer's part of tests/math/e8/test_phase_reach.py (18 Dec: math reads nothing of physics, and a test that reads
the observer stands under tests/observer); the math stays in tests/math/e8/test_phase_reach.py."""
from __future__ import annotations

import math
import sys

from physics.modem import reach
from physics.tests.targets import run_module


def test_target_brewer_2019_one_ion_in_one_second_reaches_the_aluminium_clock() -> None:
    """Brewer et al. 2019: the 27Al+ clock's fractional systematic uncertainty 9.4e-19. Target: the phase the package's
    counts reach for one ion in one second (as many letters as ticks in a second, the median target) divided by the
    turns of the clock line in that second (nu = c/lambda, lambda ~ 267 nm) is at most the clock's 9.4e-19."""
    from physics.observer import si
    from physics.data import clocks
    frac, lam = clocks.value("al27_systematic"), clocks.value("al27_wavelength")
    nu = si.value("c") / lam
    ticks = int(1.0 / si.tick_seconds())        # the tick is our Planck time: no Setting
    eps_turns = reach.reached(ticks, reach.median_constant()) / reach.turn()
    assert eps_turns / nu <= frac


def test_target_brewer_2019_one_tick_is_a_smaller_part_of_the_period_than_the_clocks_uncertainty() -> None:
    """Brewer et al. 2019: fractional systematic uncertainty 9.4e-19 of the 27Al+ line (lambda ~ 267 nm). Target: one
    tick (the Planck time, no Setting) is a smaller part of one period of the clock than that: t_P nu < 9.4e-19, so the
    counts' steps in time are finer than the best clock's reading of its own period (run 2798)."""
    from physics.observer.atoms import ion_clock
    from physics.data import clocks
    part = ion_clock.tick_in_periods()
    assert 0 < part < clocks.value("al27_systematic"), part
    assert math.isclose(part * ion_clock.ticks_in_a_period(), 1.0)


def test_target_brewer_2019_the_events_of_two_for_the_clocks_precision_fit_in_one_period() -> None:
    """Target: a phase to the clock's 9.4e-19 of a turn costs l = 3 log_4(1/eps) events of two (CRY-NEW-508; the
    median target, modem.reach.letters_needed), and they fit in one period of the clock, l k t_P <= 1/nu, as long as an
    event of two takes k <= N ticks, N = 1/(nu t_P l). How many ticks an event of two takes is NOT fixed by the
    package (no function, no Setting): the result is the bound N, and it holds for both candidates the package's
    own statements offer (ion_clock.candidates: the year, what a body lives; one, a halving a tick)."""
    from physics import config
    from physics.observer.atoms import ion_clock
    from physics.modem.modulation import tick_laws
    assert not [n for n in config.SETTINGS if "event" in n and "tick" in n], "ticks per event of two would be a put-in"
    l, N = ion_clock.events_needed(), ion_clock.ticks_per_event_bound()
    assert 80 <= l <= 90, l                                       # 83 at 1e-18 of a turn (CRY-NEW-508)
    assert math.isclose(N * l, ion_clock.ticks_in_a_period())
    assert N > 1e26, N
    cands = ion_clock.candidates()
    assert cands == {"year": tick_laws.year(), "tick": 1}
    for name, k in cands.items():
        assert k <= N, (name, k, N)
        assert math.isclose(ion_clock.margin(k), N / k) and ion_clock.margin(k) > 1e24
        assert ion_clock.seconds_for_the_precision(k) * ion_clock.frequency() <= 1.0
    assert ion_clock.seconds_for_the_precision(N) * ion_clock.frequency() <= 1.0 + 1e-12
    assert ion_clock.seconds_for_the_precision(2 * N) * ion_clock.frequency() > 1.0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
