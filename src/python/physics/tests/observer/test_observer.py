"""Tests for physics.observer: the observer's depth, shares, counts and the light mass agree with hinge and membrane."""
from __future__ import annotations

import math
from fractions import Fraction

from physics.modem import projection
from physics.modem.projection import lens
from physics import observer as OB
from physics.modem.demodulation import root_reading as RR
from physics.math import kind as particles
from physics.modem import day_sums
from physics.observer import dictionary


def test_depth_shares_counts_agree() -> None:
    for E, Q in ((1, 2), (3, 5), (1, 99), (7, 7)):
        o, h = OB.from_counts(E, Q), projection.from_counts(E, Q)
        assert abs(o.u - float(h.u)) < 1e-12 and abs(o.alpha - float(h.alpha)) < 1e-12
        assert abs(o.interval - float(h.interval)) < 1e-12 and abs(o.count_ratio - Q / E) < 1e-9
        assert abs(o.angle_per_tick - float(h.alpha * h.omega)) < 1e-12
        assert abs(o.light_mass(Fraction(2)) - lens.light_mass_from_counts(E, Q, Fraction(2))) < 1e-12


def test_thirds_and_turns() -> None:
    from physics.math.e8 import series
    t = OB.from_u(OB.THIRDS_U)
    assert abs(t.angle_per_tick - 2 / 9) < 1e-12 and abs(t.light_mass(Fraction(2)) - 8 / 9 * math.sqrt(2)) < 1e-12
    lam = OB.stretch(12)
    assert lam > 1 and abs(lam - series.stretch_exact(12)) < 1e-12
    assert abs(float(series.salem_factor(12).eval(lam))) < 1e-12
    o = OB.after_turns(30, 12)
    assert abs(o.count_ratio - lam ** 60) / lam ** 60 < 1e-9 and abs(o.y - 30 * math.log(lam)) < 1e-12



def test_counts_from_the_structure() -> None:
    import numpy as np
    from physics.observer.spacetime import observer_time
    for n in (10, 12, 13):
        lam, vp, vm, G = OB.boost_plane(n)
        assert abs(vp @ G @ vp) < 1e-12 and abs(vm @ G @ vm) < 1e-12 and abs(vp @ G @ vm + 1) < 1e-12
        _, T = OB._coxeter(n)
        w = np.array(observer_time(n)[0], float)
        Q, E = OB.counts_of(w, n); Q1, E1 = OB.counts_of(T @ w, n)
        assert Q > 0 and E > 0 and abs(Q1 / Q - lam) < 1e-10 and abs(E1 / E - 1 / lam) < 1e-10
        assert float(w @ G @ w) + 2 * Q * E > 0                    # the rest of w is space-like
    o, r = OB.structural_observer(12), OB.structural_observer(12, 0, tuple(reversed(range(12))))
    assert abs(o.y + r.y) < 1e-10                                   # the reversed turn swaps the two counts
    assert abs(OB.structural_observer(12, 30).y - o.y - 30 * math.log(OB.stretch(12))) < 1e-10



def test_frames_and_the_now() -> None:
    import numpy as np
    from physics.observer.spacetime import observer_time
    for n in (10, 12, 13):
        lam, vp, vm, G = OB.boost_plane(n)
        w = np.array(observer_time(n)[0], float); y0 = OB.depth_of(w, n); fr = OB.frames(n)
        assert all(abs(f @ G @ f) < 1e-12 for f in fr) and float(w @ G @ w) < 0      # a frame light-like, the sum a body
        ys = [OB.depth_of(f, n) for f in fr]
        assert all(abs((ys[i] + ys[-1 - i]) / 2 - y0) < 1e-10 for i in range(len(ys)))  # frames mirror about the body
        assert abs(ys[0] - y0 - math.log(lam) / 2) < 1e-10 and abs(y0 - ys[-1] - math.log(lam) / 2) < 1e-10
        assert abs(OB.depth_of(OB.now(w, n), n) - y0) < 1e-10                         # the now keeps the depth
        for win in ({0: 1, 1: 1, 2: 1}, {k: 1 for k in range(30)}):
            assert abs(OB.depth_of(OB.now(w, n, win), n) - y0 - OB.window_shift(win, n)) < 1e-9



def test_the_arrow() -> None:
    from physics.math.e8 import ROOTS
    from physics.machine import tick as TK
    from physics.modem import day_sums
    from physics.modem.stack import levels
    o = tuple(TK.order_in_use()); ro = tuple(reversed(o))
    R = {r: RR.read_root(r) for r in ROOTS}
    now = [r for r in ROOTS if R[r].in_the_now]
    assert len(now) == 28 and all(abs(levels.level_after(r, t)) <= 1 for r in now for t in range(90))   # CRY-1653
    assert all(R[r].drift_per_day == -R[r].f and RR.read_root(r, ro).drift_per_day == R[r].f for r in ROOTS)
    for n in (10, 12, 13):                                   # the same order leans the observer to the growing side
        fwd = OB.structural_observer(n, 0, RR.tick_order_in_En(n))
        back = OB.structural_observer(n, 0, tuple(reversed(RR.tick_order_in_En(n))))
        assert fwd.y > 0 and abs(fwd.y + back.y) < 1e-10



def test_bodies_add_their_counts() -> None:
    from fractions import Fraction as Fr
    from physics.math.e8 import ROOTS
    from physics.math import kind as P
    B = RR.body_of(ROOTS)
    assert (B.E, B.Q, B.F, B.alpha, B.u) == (3780, 3420, 0, Fr(21, 40), Fr(-1, 20))
    h = projection.from_counts(B.E, B.Q)
    assert h.u == B.u and abs(OB.from_counts(B.E, B.Q).u - float(B.u)) < 1e-12
    now = RR.body_of([r for r in ROOTS if RR.read_root(r).in_the_now])
    assert now.alpha == now.omega == Fr(1, 2) and now.F == 0           # the now, added up, is balanced
    for r in ROOTS[:40]:                                                # r and -r: same counts, opposite drift
        a, b = RR.read_root(r), RR.read_root(tuple(-x for x in r))
        assert (a.E, a.Q) == (b.E, b.Q) and a.f == -b.f
    for a in range(5):                                                  # u u d (left-handed, three colours) at a place
        Q = dictionary.of("Q", (a,))
        up = [p for p in Q if p.T3 > 0]; dn = [p for p in Q if p.T3 < 0]
        for x in up:
            for y in up:
                for z in dn:
                    if len({x.colour, y.colour, z.colour}) == 3:
                        assert RR.body_of([x.root, y.root, z.root]).F == -3 == -6 * (x.Y + y.Y + z.Y)


def test_brownian_from_a_daily_draw() -> None:
    m, v = RR.copy_walk_variance([6, 5, 4, 3], days=100, walkers=1000)
    assert abs(m + 4.5) < 0.1 and abs(v - 1.25) < 0.2


def test_drift_is_a_conserved_charge_hypercharge_in_the_ticks_frame() -> None:
    from physics.math.e8 import ROOTS
    from physics.observer.particles import vertices
    from physics.machine import tick as TK
    f = {r: day_sums.day_sum(r) for r in ROOTS}
    assert all(f[a] + f[b] + f[c] == 0 for a, b, c in vertices.triples())
    assert all(RR.drift_as_hypercharge(r) == particles.particle(r).Y for r in ROOTS)
    assert {r for r in ROOTS if f[r] == 0} == {r for r in ROOTS if particles.particle(r).Y == 0}


def test_the_observer_takes_nothing_from_the_machine() -> None:
    """observer.py imports nothing of the machine: it sees the modem's screen and counts as numbers (run 2426)."""
    import os
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "observer/__init__.py")).read()
    assert "physics.machine" not in src and "from physics import machine" not in src


if __name__ == "__main__":
    for name in ("test_depth_shares_counts_agree", "test_thirds_and_turns", "test_counts_from_the_structure", "test_frames_and_the_now", "test_the_arrow", "test_bodies_add_their_counts", "test_brownian_from_a_daily_draw", "test_drift_is_a_conserved_charge_hypercharge_in_the_ticks_frame", "test_the_observer_takes_nothing_from_the_machine"):
        globals()[name](); print("ok", name)
