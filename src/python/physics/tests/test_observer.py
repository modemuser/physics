"""Tests for physics.observer: the observer's depth, shares, counts and the light mass agree with hinge and membrane."""
from __future__ import annotations

import math
from fractions import Fraction

from .. import hinge, membrane, observer as OB


def test_depth_shares_counts_agree() -> None:
    for E, Q in ((1, 2), (3, 5), (1, 99), (7, 7)):
        o, h = OB.from_counts(E, Q), hinge.from_counts(E, Q)
        assert abs(o.u - float(h.u)) < 1e-12 and abs(o.alpha - float(h.alpha)) < 1e-12
        assert abs(o.interval - float(h.interval)) < 1e-12 and abs(o.count_ratio - Q / E) < 1e-9
        assert abs(o.angle_per_tick - float(h.alpha * h.omega)) < 1e-12
        assert abs(o.light_mass() - membrane.light_mass_from_counts(E, Q)) < 1e-12


def test_thirds_and_turns() -> None:
    t = OB.from_u(OB.THIRDS_U)
    assert abs(t.angle_per_tick - 2 / 9) < 1e-12 and abs(t.light_mass() - 8 / 9 * math.sqrt(242 / 5)) < 1e-12
    lam = OB.stretch(12)
    assert abs(lam - 1.2612309611) < 1e-9
    o = OB.after_turns(30, 12)
    assert abs(o.count_ratio - lam ** 60) / lam ** 60 < 1e-9 and abs(o.y - 30 * math.log(lam)) < 1e-12



def test_counts_from_the_structure() -> None:
    import numpy as np
    from ..spacetime import observer_time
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
    from ..spacetime import observer_time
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
    from ..e8 import ROOTS
    from .. import tick as TK
    o = tuple(TK.STANDARD_ORDER); ro = tuple(reversed(o))
    R = {r: OB.read_root(r) for r in ROOTS}
    now = [r for r in ROOTS if R[r].in_the_now]
    assert len(now) == 28 and all(abs(TK.level_after(r, t)) <= 1 for r in now for t in range(90))   # CRY-1653
    assert all(R[r].drift_per_day == -R[r].f and OB.read_root(r, ro).drift_per_day == R[r].f for r in ROOTS)
    for n in (10, 12, 13):                                   # the same order leans the observer to the growing side
        fwd = OB.structural_observer(n, 0, OB.tick_order_in_En(n))
        back = OB.structural_observer(n, 0, tuple(reversed(OB.tick_order_in_En(n))))
        assert fwd.y > 0 and abs(fwd.y + back.y) < 1e-10



def test_bodies_add_their_counts() -> None:
    import itertools
    from fractions import Fraction as Fr
    from ..e8 import ROOTS
    from ..labels import old_label as O
    B = OB.body_of(ROOTS)
    assert (B.E, B.Q, B.F, B.alpha, B.u) == (3780, 3420, 0, Fr(21, 40), Fr(-1, 20))
    h = hinge.from_counts(B.E, B.Q)
    assert h.u == B.u and abs(B.observer().u - float(B.u)) < 1e-12
    now = OB.body_of([r for r in ROOTS if OB.read_root(r).in_the_now])
    assert now.alpha == now.omega == Fr(1, 2) and now.F == 0           # the now, added up, is balanced
    for r in ROOTS[:40]:                                                # r and -r: same counts, opposite drift
        a, b = OB.read_root(r), OB.read_root(tuple(-x for x in r))
        assert (a.E, a.Q) == (b.E, b.Q) and a.f == -b.f
    lab = {r: O(r) for r in ROOTS}
    for g, F in ((1, 0), (2, -3), (3, -6)):                             # u u d with three colours
        up = [r for r in ROOTS if lab[r].kind == "u" and lab[r].generation == g]
        dn = [r for r in ROOTS if lab[r].kind == "d" and lab[r].generation == g]
        Fs = {OB.body_of([a, b, c]).F for a, b in itertools.combinations(up, 2) for c in dn
              if len({lab[a].colour, lab[b].colour, lab[c].colour}) == 3}
        assert Fs == {F}



def test_one_frame_a_day_per_family() -> None:
    for kind in ("e", "nu", "e^c", "nu^c", "u", "d", "u^c", "d^c"):
        by = OB.drift_by_copy(kind)
        assert set(by) == {1, 2, 3, 4}
        assert all(by[g] == [x - (g - 1) for x in by[1]] for g in (2, 3, 4)), kind
    assert OB.drift_by_copy("e") == {1: [6], 2: [5], 3: [4], 4: [3]}
    m, v = OB.copy_walk_variance([6, 5, 4, 3], days=100, walkers=1000)
    assert abs(m + 4.5) < 0.1 and abs(v - 1.25) < 0.2                       # variance of the copies' drifts



def test_drift_is_a_conserved_charge_hypercharge_in_the_ticks_frame() -> None:
    from ..e8 import ROOTS
    from ..labels import tick_frame_label
    from .. import vertices, tick as TK
    f = {r: TK.day_sum(r) for r in ROOTS}
    assert all(f[a] + f[b] + f[c] == 0 for a, b, c in vertices.triples())
    assert all(OB.drift_as_hypercharge(r) == tick_frame_label(r).Y for r in ROOTS)
    assert {r for r in ROOTS if f[r] == 0} == {r for r in ROOTS if tick_frame_label(r).Y == 0}


if __name__ == "__main__":
    for name in ("test_depth_shares_counts_agree", "test_thirds_and_turns", "test_counts_from_the_structure", "test_frames_and_the_now", "test_the_arrow", "test_bodies_add_their_counts", "test_one_frame_a_day_per_family", "test_drift_is_a_conserved_charge_hypercharge_in_the_ticks_frame"):
        globals()[name](); print("ok", name)
