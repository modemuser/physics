"""The shape of energy, momentum and mass, read through the modem (modem.translation.momentum, run 2447). Physics gives the shape;
each test asserts a part of it that holds or, named 'owed', exactly how it fails today. Experiments."""
from __future__ import annotations

import sys

import numpy as np

from physics.math import e8
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.translation import momentum as Mm
from physics.modem import modulation as Mo

ROOTS = [Root(r) for r in e8.ROOTS]
WINDOWS = (1, 4, 8, 30, 120)


def test_the_move_is_additive_and_kept_in_every_meeting() -> None:
    """Holds. A body's move is the move of its summed root, and every meeting keeps the summed root: a fuse
    (a + b becomes one), a reflection (a - h, b + h) and an annihilation (a, -a: nothing) leave the move of the pair
    unchanged over every window."""
    fuse = next((a, b) for a in ROOTS for b in ROOTS if a @ b == -1)
    refl = next((a, b) for a in ROOTS for b in ROOTS if b not in (a, -a) and len(F.elastic(a, b)) == 1)
    _, a2, b2 = F.elastic(*refl)[0]
    for w in WINDOWS:
        for s in (0, 3):
            assert (Mm.move(fuse, w, s) == Mm.move([fuse[0] + fuse[1]], w, s)).all()
            assert (Mm.move(refl, w, s) == Mm.move([a2, b2], w, s)).all()
            assert not Mm.move([ROOTS[5], -ROOTS[5]], w, s).any()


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


def test_owed_a_change_of_link_order_is_not_a_boost() -> None:
    """Owed (a boost keeps m2). Under a period-8 order with link shares N (as many even ticks as odd on each link) a root
    moves c = (f/2) N over a year, so m2 = (f^2/4)(64 - sum N_j^2): 108, 90, 72, 0 for N = (2,2,2,2), (4,2,2,0),
    (4,4,0,0), (8,0,0,0) at f = 3. The order changes the mass, down to light on one link: it is not a boost. Read the
    other way, an invariant m2 picks the equal shares (the default)."""
    seqs = {(2, 2, 2, 2): (0, 1, 2, 3, 1, 0, 3, 2), (4, 2, 2, 0): (0, 0, 1, 2, 0, 0, 2, 1),
            (4, 4, 0, 0): (0, 0, 1, 1, 0, 0, 1, 1), (8, 0, 0, 0): (0,) * 8}
    for a in ROOTS[::7]:
        f = day_sums.day_sum(a)
        for N, seq in seqs.items():
            c = Mm.move_in(a, seq, 120)
            assert (2 * c == f * np.array(N)).all()
            assert 4 * Mm.m2(c) == f * f * (64 - sum(n * n for n in N))


def test_the_charge_move_of_a_bouncing_pair_is_blind_to_the_bounces() -> None:
    """The charge move is not energy (Einstein's box: light bouncing inside adds E/c^2; the energy move, the squared
    bits, is in tests/modem/test_light.py, run 2448). A reflection keeps the summed root, so a
    bouncing pair moves, over any window, as the two would without bouncing: over the year its m2 is 12 (f_a + f_b)^2,
    and for two like chronons the pair's mass is exactly twice one's. The bounces add nothing."""
    for a in ROOTS[::5]:
        for b in ROOTS:
            if b in (a, -a):
                continue
            for _, a2, b2 in F.elastic(a, b):
                assert Mm.m2(Mm.move([a2, b2], 120)) == Mm.m2(Mm.move([a, b], 120)) == 12 * (day_sums.day_sum(a) + day_sums.day_sum(b)) ** 2


def test_the_quadratic_candidate_is_kept_by_reflection_only() -> None:
    """The quadratic candidate for energy, the summed brightness sum |a_i|^2 (2 a chronon, positive, the same in every
    window, all clocks counted): a reflection keeps it (4 to 4); a fuse loses 2 (4 to 2); an annihilation loses 4 (to
    nothing), where light should carry it off. Run 2448: the energy is not |a|^2 but the squared bits (test_light);
    there an annihilation under 'reflect' is a radiation into two lights and keeps it."""
    fuse = next((a, b) for a in ROOTS for b in ROOTS if a @ b == -1)
    refl = next((a, b) for a in ROOTS for b in ROOTS if b not in (a, -a) and len(F.elastic(a, b)) == 1)
    _, a2, b2 = F.elastic(*refl)[0]
    assert Mm.brightness(refl) == Mm.brightness([a2, b2]) == 4
    assert Mm.brightness(fuse) - Mm.brightness([fuse[0] + fuse[1]]) == 2
    assert Mm.brightness([ROOTS[5], -ROOTS[5]]) == 4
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
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
