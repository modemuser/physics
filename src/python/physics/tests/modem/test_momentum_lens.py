"""Momentum at the lens: seesaw boost and screen boost on the (1,1) plane (run 2463)."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import e8
from physics import observer
from physics.modem.screen import reflect as F
from physics.modem.translation import momentum as Mm

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_CRY_NEW_266_momentum_at_the_lens() -> None:
    """Holds. At a chronon's own depth y = (1/2) ln(E_e/E_o), p = E tanh y = m sinh y; boosting the seesaw by
    rapidity dy gives p' = p cosh dy + E sinh dy = m sinh(y + dy) and keeps E'^2 - p'^2 = m^2. On E12's screen,
    observer.boost_four_momentum(p4, y) boosts (E_pl, p_par) in the (1,1) boost plane by (cosh y, sinh y), fixes
    the perpendicular space, preserves eta = diag(-1, 1, 1, 1), and composes additively."""
    import sympy as sp

    e, o, dy = sp.symbols("E_e E_o dy", positive=True)
    y0 = sp.log(e / o) / 2
    E_sym, p_sym, m_sym = e + o, e - o, 2 * sp.sqrt(e * o)
    assert sp.simplify((E_sym * sp.tanh(y0)).rewrite(sp.exp) - p_sym) == 0
    assert sp.simplify((m_sym * sp.sinh(y0)).rewrite(sp.exp) - p_sym) == 0
    ep = e * sp.exp(dy) + o * sp.exp(-dy)
    pp = e * sp.exp(dy) - o * sp.exp(-dy)
    assert sp.simplify((pp - (p_sym * sp.cosh(dy) + E_sym * sp.sinh(dy))).rewrite(sp.exp)) == 0
    assert sp.simplify((pp - m_sym * sp.sinh(y0 + dy)).rewrite(sp.exp)) == 0
    assert sp.simplify(ep ** 2 - pp ** 2 - m_sym ** 2) == 0

    for a in ROOTS:
        ev, od = F.sides(a)
        E, p, m = ev + od, ev - od, 2.0 * math.sqrt(ev * od)
        y_root = 0.5 * math.log(ev / od)
        assert abs(p - E * math.tanh(y_root)) < 1e-12
        assert abs(p - m * math.sinh(y_root)) < 1e-12
        for delta_y in (0.0, 0.3, math.log(2.0) / 2.0, -0.7):
            eb, pb, m2b = Mm.seesaw_boost(a, delta_y)
            assert abs(m2b - 4 * ev * od) < 1e-11
            assert abs(eb - (E * math.cosh(delta_y) + p * math.sinh(delta_y))) < 1e-11
            assert abs(pb - (p * math.cosh(delta_y) + E * math.sinh(delta_y))) < 1e-11
            assert abs(pb - m * math.sinh(y_root + delta_y)) < 1e-11

    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    t_hat, x_hat = observer.boost_frame()
    assert abs(float(t_hat @ eta @ t_hat) + 1.0) < 1e-12
    assert abs(float(x_hat @ eta @ x_hat) - 1.0) < 1e-12
    assert abs(float(t_hat @ eta @ x_hat)) < 1e-12

    for p4 in (np.array([5.0, 1.0, -2.0, 1.5]), np.array([1.0, 1.0, 0.0, 0.0]), np.array([3.0, 0.0, 0.0, 2.0])):
        e_pl = -float(p4 @ eta @ t_hat)
        p_par = float(p4 @ eta @ x_hat)
        p_perp = p4 - e_pl * t_hat - p_par * x_hat
        for yv in (0.0, 0.5, -0.8):
            pb4 = np.array(observer.boost_four_momentum(p4, yv), dtype=float)
            assert abs(float(pb4 @ eta @ pb4) - float(p4 @ eta @ p4)) < 1e-12
            e_pl_b = -float(pb4 @ eta @ t_hat)
            p_par_b = float(pb4 @ eta @ x_hat)
            p_perp_b = pb4 - e_pl_b * t_hat - p_par_b * x_hat
            assert abs(e_pl_b - (e_pl * math.cosh(yv) + p_par * math.sinh(yv))) < 1e-12
            assert abs(p_par_b - (p_par * math.cosh(yv) + e_pl * math.sinh(yv))) < 1e-12
            assert np.max(np.abs(p_perp_b - p_perp)) < 1e-12
        comp = np.array(observer.boost_four_momentum(observer.boost_four_momentum(p4, 0.4), -0.7), dtype=float)
        direct = np.array(observer.boost_four_momentum(p4, -0.3), dtype=float)
        assert np.max(np.abs(comp - direct)) < 1e-12


def test_CRY_NEW_330_energy_at_the_lens() -> None:
    """Holds (run 2510). A chronon at its own depth phi = (1/2) ln(E_e/E_o) has E = m cosh phi (m = 2 sqrt(E_e E_o)); an
    observer at depth y reads it through the screen boost (observer.screen_boost, on E12's (1,1) boost plane) as
    E' = E cosh y + p sinh y = m cosh(phi + y), the mass kept, and E' - E = (m cosh phi)(cosh y - 1) + p sinh y. All 240
    roots; at y = 0 the lens is the identity; the lens energy never falls below the mass."""
    import sympy as sp
    from physics.modem.projection import lens

    ph, yy, m = sp.symbols("phi y m", real=True)
    assert sp.simplify((m * sp.cosh(ph) * sp.cosh(yy) + m * sp.sinh(ph) * sp.sinh(yy) - m * sp.cosh(ph + yy)).rewrite(sp.exp)) == 0

    for a in ROOTS:
        ev, od = F.sides(a)
        E, p, mass = ev + od, ev - od, 2.0 * math.sqrt(ev * od)
        phi = 0.5 * math.log(ev / od)
        assert abs(E - mass * math.cosh(phi)) < 1e-11
        assert abs(observer.energy_seen(F.sides(a), 0.0) - E) < 1e-11
        for y in (0.3, -0.7, 1.1):
            E_seen, m_seen = observer.energy_seen(F.sides(a), y), observer.mass_seen(F.sides(a), y)
            assert abs(E_seen - mass * math.cosh(phi + y)) < 1e-10
            assert abs(E_seen - (E * math.cosh(y) + p * math.sinh(y))) < 1e-10
            assert abs(m_seen - mass) < 1e-10
            assert E_seen >= mass - 1e-10


def test_CRY_NEW_331_distance_at_the_lens() -> None:
    """Holds (run 2510). The ruler at the observer's depth y: psi = e^y sech y = 1 + tanh y, so psi^2 = (2 omega)^2 of
    the projection's counts, for all 240 roots at their own depth. A displacement on the screen (a root's move over a
    window, modem.point of its link move) boosts by the lens as dx' = dx cosh y + dt sinh y, dt' = dt cosh y + dx sinh y
    in the boost plane, the perpendicular parts kept and the interval dt^2 - |dx|^2 kept: a step on one link (a null
    one) stays null."""
    import numpy as np
    from physics import observer
    from physics.modem.projection import lens
    from physics.modem import modem as Mod, projection as J
    from physics.modem.translation import momentum as Mm

    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    for a in ROOTS:
        ev, od = F.sides(a)
        y = observer.from_counts(od, ev).y
        assert abs(float(J.from_counts(od, ev).psi2) - lens.ruler_at_depth(y)) < 1e-12
        assert abs(lens.ruler_at_depth(y) ** 0.5 - (1.0 + math.tanh(y))) < 1e-12

    t_hat, x_hat = observer.boost_frame()
    for a in ROOTS:
        for w in (1, 2, 3, 5, 8, 30):
            c = Mm.move([a], w)
            d = Mod.point(tuple(int(x) for x in c))
            dt, dx = -float(d @ eta @ t_hat), float(d @ eta @ x_hat)
            perp = d - dt * t_hat - dx * x_hat
            for y in (0.4, -0.9):
                d2 = observer.seen_displacement(c, y)
                dt2, dx2 = -float(d2 @ eta @ t_hat), float(d2 @ eta @ x_hat)
                assert abs(dx2 - (dx * math.cosh(y) + dt * math.sinh(y))) < 1e-9
                assert abs(dt2 - (dt * math.cosh(y) + dx * math.sinh(y))) < 1e-9
                assert np.max(np.abs(d2 - dt2 * t_hat - dx2 * x_hat - perp)) < 1e-9
                assert abs(float(d2 @ eta @ d2) - float(d @ eta @ d)) < 1e-8
            if w == 1:
                assert abs(float(d @ eta @ d)) < 1e-12 and abs(float(observer.seen_displacement(c, 0.4) @ eta @ observer.seen_displacement(c, 0.4))) < 1e-9


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
