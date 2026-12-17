"""How closely the icosian counts reach a phase (run 2714): the published theorems on integer points of quaternion
orders in SU(2), and the best single-ion clock, as targets for the package's own ring (physics.math.e8.icosian).

The observer's part of tests/math/e8/test_phase_reach.py (18 Dec: math reads nothing of physics, and a test that reads
the observer stands under tests/observer); the math stays in tests/math/e8/test_phase_reach.py."""
from __future__ import annotations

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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
