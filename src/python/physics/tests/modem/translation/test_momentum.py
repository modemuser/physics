"""The shape of energy, momentum and mass, read through the modem (modem.translation.momentum, run 2447). Each passing
test holds a computed fact of the link move; a published target not reached is an expected failure
(physics/tests/targets.py)."""
from __future__ import annotations

import numpy as np

from physics.math import e8
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.translation import momentum as Mm
from physics.modem import modulation as Mo
from physics.tests.targets import expected_failure, run_module

ROOTS = [Root(r) for r in e8.ROOTS]
WINDOWS = (1, 4, 8, 30, 120)


def test_the_move_is_additive_and_kept_in_every_meeting() -> None:
    """Holds. A body's move is the move of its summed root, and every meeting keeps the summed root: a fuse
    (a + b becomes one), a reflection (a - h, b + h) and an annihilation (a, -a: nothing) leave the summed root unchanged
    (checked on all 240 x 240 unordered pairs) and leave the move unchanged over every window and start (checked on
    all 120 annihilations and the sample ROOTS[::12] x ROOTS[::12] of fuses and reflections across all windows and
    starts s = 0..7; since move is linear in the summed root, checking root-sum conservation everywhere and linearity
    across all (w, s) suffices, while the full 240^2 x 5 x 8 loop takes over a minute)."""
    fuses, refls = [], []
    for i, a in enumerate(ROOTS):
        for b in ROOTS[i:]:
            if b != a and b != -a:
                for _, a2, b2 in F.elastic(a, b):
                    assert tuple(a2 + b2) == tuple(a + b)
    sample = ROOTS[::12]
    for i, a in enumerate(sample):
        for b in sample[i:]:
            if a @ b == -1:
                fuses.append((a, b))
            elif b not in (a, -a):
                for _, a2, b2 in F.elastic(a, b):
                    refls.append(((a, b), (a2, b2)))
    assert fuses and refls
    anns = [(a, -a) for i, a in enumerate(ROOTS) if tuple(-a) > tuple(a)]
    for w in WINDOWS:
        for s in range(8):
            for a, b in fuses:
                assert (Mm.move((a, b), w, s) == Mm.move([a + b], w, s)).all()
            for pair, after in refls:
                assert (Mm.move(pair, w, s) == Mm.move(after, w, s)).all()
            for a, b in anns:
                assert not Mm.move((a, b), w, s).any()


def test_light_speed_tick_by_tick_and_mass_in_the_year() -> None:
    """Holds: the checkerboard's shape. Over one tick every root moves on one link only: null, m2 = 0, at the speed of
    light. Over a year (default order) every root moves along the links' time: m2 = 12 f^2, E = f, p = 0."""
    for a in ROOTS:
        for s in range(8):
            assert Mm.m2(Mm.move([a], 1, s)) == 0
        c = Mm.move([a], 120)
        f = day_sums.day_sum(a)
        assert Mm.m2(c) == 12 * f * f and Mm.energy(c) == f and not Mm.momentum(c).any()


def test_in_the_year_mass_is_the_steady_clock_and_the_clocks_are_momentum() -> None:
    """Holds: how the parts reshuffle. m2 pulled back to E8 is a sum over the tick's clocks, m2 = sum_d k_d |P_d a|^2.
    Over the year (default order) it is the steady clock alone, k = (360, 0, 0, 0). Over four ticks in 't mod 4' it
    is exactly k = (2/5, -2, -1, -3/5): the clocks of two, three and five enter with a minus sign, as momentum."""
    k, res = Mm.clock_split(120)
    assert res < 1e-12 and np.allclose(k, [360, 0, 0, 0], atol=1e-9)
    k, res = Mm.clock_split(4, "t mod 4")
    assert res < 1e-12 and np.allclose(k, [2 / 5, -2, -1, -3 / 5], atol=1e-9)


@expected_failure("under period-8 parity-balanced link orders with shares N = (2,2,2,2), (4,2,2,0), (4,4,0,0), "
                  "(8,0,0,0), a root moves c = (f/2) N over a year so m2 = (f^2/4)(64 - sum N_j^2) = 108, 90, 72, 0 "
                  "at f = 3 instead of keeping 12 f^2 (CRY-NEW-244, run 2447)")
def test_a_change_of_link_order_keeps_the_rest_mass_squared() -> None:
    """Target (Einstein 1905; Lorentz invariance of rest mass): changing the period-8 parity-balanced link order is a
    boost and leaves m2 = -c^T eta c invariant at 12 f^2 for every root and order."""
    seqs = ((0, 1, 2, 3, 1, 0, 3, 2), (0, 0, 1, 2, 0, 0, 2, 1), (0, 0, 1, 1, 0, 0, 1, 1), (0,) * 8)
    assert all(Mm.m2(Mm.move_in(a, seq, 120)) == 12 * day_sums.day_sum(a) ** 2 for a in ROOTS for seq in seqs)


def test_the_charge_move_of_a_bouncing_pair_is_blind_to_the_bounces() -> None:
    """The charge move is not energy (Einstein's box: light bouncing inside adds E/c^2; the energy move, the squared
    bits, is in tests/modem/test_light.py, run 2448). A reflection keeps the summed root, so a
    bouncing pair moves, over any window, as the two would without bouncing: over the year its m2 is 12 (f_a + f_b)^2,
    and for two like chronons the pair's mass is exactly twice one's. The bounces add nothing."""
    for i, a in enumerate(ROOTS):
        fa = day_sums.day_sum(a)
        for b in ROOTS[i:]:
            if b in (a, -a):
                continue
            fb = day_sums.day_sum(b)
            for _, a2, b2 in F.elastic(a, b):
                assert Mm.m2(Mm.move([a2, b2], 120)) == Mm.m2(Mm.move([a, b], 120)) == 12 * (fa + fb) ** 2


def test_the_quadratic_candidate_is_kept_by_reflection_only() -> None:
    """The quadratic candidate for energy, the summed brightness sum |a_i|^2 (2 a chronon, positive, the same in every
    window, all clocks counted): a reflection keeps it (4 to 4); a fuse loses 2 (4 to 2); an annihilation loses 4 (to
    nothing), where light should carry it off. Run 2448: the energy is not |a|^2 but the squared bits (test_light);
    there an annihilation under 'reflect' is a radiation into two lights and keeps it."""
    for i, a in enumerate(ROOTS):
        for b in ROOTS[i:]:
            if a @ b == -1:
                assert Mm.brightness((a, b)) == 4 and Mm.brightness([a + b]) == 2
            elif b == -a:
                assert Mm.brightness((a, b)) == 4
            elif b != a:
                for _, a2, b2 in F.elastic(a, b):
                    assert Mm.brightness((a, b)) == Mm.brightness([a2, b2]) == 4
    assert all(sum(Mo.brightness_of(a, d) for d in Mo.CARRIERS) == 2 for a in ROOTS)


def test_CRY_NEW_332_distance_on_the_waves() -> None:
    """Holds (run 2510). A body's move over a window splits by the tick's clocks, c = sum over d in (1, 2, 3, 5) of the
    move of the clock's own piece, c_d = M_w P_d a (modem.demodulation.durations.clock_moves), exactly. The steady clock (d = 1)
    moves every link alike when the window is a whole number of link orders (8 ticks; windows 8, 16, 40, 120 here): all
    time, no space (at 30 it does leave space). So the
    distance (the space part c - (1/4) sum c) is made by the clocks of 2, 3 and 5 alone, space(c) = sum over d > 1 of
    space(c_d); over the year (120) those add to nothing on every link, and a window of 8 shows space on some roots."""
    from fractions import Fraction
    from physics.modem.demodulation import durations as D
    moved = {}
    for w in (8, 16, 40, 120):
        n_space = 0
        for a in ROOTS:
            cd = D.clock_moves(a, w)
            c = D.per_link(a, w)
            assert tuple(sum(cd[d][j] for d in Mo.CARRIERS) for j in range(4)) == c
            assert D.space_part(cd[1]) == (0, 0, 0, 0)
            assert D.space_part(c) == tuple(sum(D.space_part(cd[d])[j] for d in (2, 3, 5)) for j in range(4))
            if w == 120:
                assert all(x == 0 for d in (2, 3, 5) for x in cd[d])
            n_space += any(x != 0 for x in D.space_part(c))
        moved[w] = n_space
    assert moved[120] == 0 and moved[8] > 0
    # a window that is not a whole number of link orders (30) leaves space on the steady clock too
    assert any(any(x != 0 for x in D.space_part(D.clock_moves(a, 30)[1])) for a in ROOTS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
