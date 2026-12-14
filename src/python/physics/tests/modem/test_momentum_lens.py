"""Momentum at the lens: seesaw boost and screen boost on the (1,1) plane (run 2463)."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics import e8, observer
from physics.machine import reflect as F
from physics.modem import momentum as Mm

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


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
