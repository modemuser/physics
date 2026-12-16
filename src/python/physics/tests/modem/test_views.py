"""The views from the projection (run 2452): what the modem's projection makes of a chronon's two sides, and how
Einstein's and Newton's forms are reached from it. Laws are tests."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.math.e8 import ROOTS, Root
from physics.modem.screen import reflect as F

ROOTS = [Root(r) for r in ROOTS]


def test_the_projection_reads_the_sides_as_clock_ruler_and_depth() -> None:
    """Holds for every root with two nonempty sides: through projection.from_counts(E_odd, E_even) the clock is
    N = sigma_o/sigma_e = E_odd/E_even = e^(-2 phi), the ruler psi^2 = (2 sigma_e)^2, u_s = tanh phi = sin theta, and
    the observer at those counts stands at depth y = phi (u_s = tanh y, N = e^(-2y)); its stream temperature is
    1/T = ln(sigma_o/sigma_e) = -2 phi. The side shares sigma_e = E_e/B, sigma_o = E_o/B fill the projection's alpha,
    omega slots here; alpha, omega proper are the tick shares (tests/modem/demodulation/test_two_pairs.py)."""
    from physics import observer
    from physics.modem import translation as D, projection as J
    n = 0
    for a in ROOTS:
        ev, od = F.sides(a)
        if ev == 0 or od == 0:
            continue
        h = J.from_counts(od, ev)
        assert h.N == Fraction(od, ev) == h.alpha / h.omega and h.psi2 == (2 * h.omega) ** 2
        assert abs(h.N - math.exp(-2 * h.phi)) < 1e-12
        assert abs(math.tanh(h.phi) - h.u) < 1e-12 and abs(math.sin(h.theta) - h.u) < 1e-12
        assert abs(observer.from_counts(od, ev).y - h.phi) < 1e-12
        assert abs(D.inverse_temperature(h.alpha, h.omega) + 2 * h.phi) < 1e-12
        n += 1
    assert n == 240


def test_owed_the_interval_of_a_light_running_back() -> None:
    """Owed. A light has one side empty: u = +1 or -1, and its interval 1 - u^2 is 0 at both. projection.interval
    computes N psi^2 and gives 0 at u = +1, but at u = -1 the clock N = (1 - u)/(1 + u) divides by zero."""
    from physics.modem import projection as J
    assert J.interval(Fraction(1)) == 0
    h = J.from_counts(9, 0)
    assert h.u == -1 and 1 - h.u ** 2 == 0
    try:
        J.interval(Fraction(-1))
    except ZeroDivisionError:
        return
    raise AssertionError("the interval at u = -1 is now defined: this test is no longer owed")


def test_einstein_from_the_two_sides() -> None:
    """Holds, symbolically. With m = 2 sqrt(E_e E_o) and phi = (1/2) ln(E_e/E_o): m cosh phi = E_e + E_o,
    m sinh phi = E_e - E_o, E^2 - p^2 = m^2; and velocities add as rapidities, the clocks multiply."""
    import sympy as sp
    from physics.modem import translation as D, projection as J
    e, o = sp.symbols("E_e E_o", positive=True)
    m, ph = 2 * sp.sqrt(e * o), sp.log(e / o) / 2
    assert sp.simplify((m * sp.cosh(ph)).rewrite(sp.exp) - (e + o)) == 0
    assert sp.simplify((m * sp.sinh(ph)).rewrite(sp.exp) - (e - o)) == 0
    assert sp.simplify((e + o) ** 2 - (e - o) ** 2 - m ** 2) == 0
    v1, v2 = Fraction(1, 2), Fraction(2, 5)
    assert J.clock(D.add_velocities(v1, v2)) == J.clock(v1) * J.clock(v2)


def test_newton_is_the_slow_limit() -> None:
    """Holds, symbolically: E = m + m v^2/2 + O(v^4), p = m v + O(v^3), velocities add to first order, and the clock of
    the field, N = (2 rho - M)/(2 rho + M), is 1 - M/rho + O(M^2): Newton's potential."""
    import sympy as sp
    from physics.observer.spacetime import gravity
    m, v, M, r, eps = sp.symbols("m v M rho eps", positive=True)
    v1, v2 = sp.symbols("v1 v2")
    g = 1 / sp.sqrt(1 - v ** 2)
    assert sp.simplify(sp.series(m * g, v, 0, 4).removeO() - (m + m * v ** 2 / 2)) == 0
    assert sp.simplify(sp.series(m * g * v, v, 0, 3).removeO() - m * v) == 0
    add = (eps * v1 + eps * v2) / (1 + eps ** 2 * v1 * v2)
    assert sp.simplify(sp.series(add, eps, 0, 2).removeO() - eps * (v1 + v2)) == 0
    assert gravity.clock(Fraction(1), Fraction(10 ** 6)) == Fraction(2 * 10 ** 6 - 1, 2 * 10 ** 6 + 1)
    assert sp.simplify(sp.series((2 * r - M) / (2 * r + M), M, 0, 2).removeO() - (1 - M / r)) == 0


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
