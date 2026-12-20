"""The four-frame window: the reading of runs 2413 and 2414, kept by name (modem.screen.window).

Before run 2416 the screen read each chronon's four bits a tick, one from each turned frame C4^i (the four
generations), <w^s C4^i a, theta>, while the chronon walked inside E8 (the old chronons, retired on 14 Dec, run 2426:
the four bits are computed here from w, C4 and theta directly). Since run 2416 the chronons
ticks by E12's own tick, one bit a tick onto one link, and the screen shows that. These tests state what stays true of
the window as mathematics: the links' form, the screen's C4, E8 perpendicular to the links, the conjugate ticks, time
from the four the turn fixes, the day's beat. Whether the E12 tick shows the same is asked in tests/observer/test_universe.py.
"""
from __future__ import annotations

import sys

import numpy as np

from physics.math import e8
from physics.modem.modulation.loop import DAY
from physics.modem import modem as M
from physics.math.e8 import turns

ETA = np.diag([-1.0, 1, 1, 1])


def _four_bits(a, s: int) -> tuple[int, ...]:
    """The window's four bits of root a at tick s: <w^s C4^i a, theta>, i = 0..3."""
    from physics.machine import tick
    from physics.math.e8 import turns
    w, C = tick.tick_matrix(), turns.turn_of_four()
    th, G = np.array(e8.THETA, dtype=np.int64), np.array(e8.CARTAN, dtype=np.int64)
    ws = np.linalg.matrix_power(w, s)
    return tuple(int(th @ G @ ws @ np.linalg.matrix_power(C, i) @ np.array(a, dtype=np.int64)) for i in range(4))


def test_the_screens_links_carry_e12s_form() -> None:
    """The four links of the screen, n_i = (sqrt3/2; s_i/2) with s_i the tetrahedron's corners, have the Gram matrix
    of E12's four null links: 0 on the diagonal, -1 off it."""
    from physics.observer import spacetime
    gram = M.SCREEN_LINKS.T @ ETA @ M.SCREEN_LINKS
    assert np.allclose(gram, np.array(spacetime.link_gram(12), dtype=float))


def test_the_screens_c4_is_a_quarter_turn_with_a_hand() -> None:
    """The screen's C4 L (L n_j = n_(j-1)) keeps the form, L^4 = 1, it fixes time, its eigenvalues are 1 (time), -1
    (one axis of space) and +-i (the plane across it), and its determinant on space is -1. Turning any chronon by the
    machine's C4 turns its point on the screen by L, at every tick of a day, for all 240 roots."""
    from physics.machine import tick
    L = M.SCREEN_TURN
    assert np.allclose(L.T @ ETA @ L, ETA) and np.allclose(np.linalg.matrix_power(L, 4), np.eye(4))
    assert np.allclose(L[:, 0], [1, 0, 0, 0]) and np.allclose(L[0], [1, 0, 0, 0])
    ev = np.linalg.eigvals(L)
    assert sorted((round(z.real, 9), round(z.imag, 9)) for z in ev) == [(-1, 0), (0, -1), (0, 1), (1, 0)]
    assert round(float(np.linalg.det(L[1:, 1:])), 9) == -1
    C = turns.turn_of_four()
    for a in e8.ROOTS:
        for s in range(DAY):
            v, w = _four_bits(a, s), _four_bits(tuple(int(x) for x in C @ np.array(a)), s)
            assert np.allclose(M.point(w), L @ M.point(v))


def test_the_screen_shows_the_turned_four_of_the_octonion() -> None:
    """The machine's C4 on E8 (the 240 roots are the unit integral octonions) has eigenvalues 1 (five times), -1 and
    +-i: one four it turns as the four links (1, i, -1, -i), one four it fixes. theta is orthogonal to everything C4
    fixes, so the bits, hence the screen, never see the fixed four; at one tick the four bits obey g_0 + .. + g_3 = 0."""
    from physics.machine import tick
    C = turns.turn_of_four()
    ev = sorted((round(z.real, 9), round(z.imag, 9)) for z in np.linalg.eigvals(C))
    assert ev == [(-1, 0), (0, -1), (0, 1)] + [(1, 0)] * 5
    G, th = np.array(e8.CARTAN), np.array(e8.THETA)
    fixed = np.linalg.svd(C - np.eye(8))[2][-5:]
    assert np.allclose(fixed @ G @ th, 0)
    rows = np.array([th @ G @ np.linalg.matrix_power(C, i) for i in range(4)])
    assert np.array_equal(rows.sum(axis=0), np.zeros(8))


def test_e8_stands_perpendicular_to_the_screen_and_one_c4_turns_both() -> None:
    """At E12 the four links are perpendicular to every simple root of E8; E8 is unimodular (det 1), so E12 splits as
    E8 + its complement, of signature (3, 1); the links' Gram has det -3 = det E12, so the four links span the
    complement exactly. The screen is that complement. Hence the machine's C4 on E8 together with the cyclic shift of
    the links is one isometry of the whole E12 lattice: one C4 turns the machine and the screen."""
    from physics.observer import spacetime as ST
    C, L = np.array(ST.cartan(12)), np.array(ST.null_links(12))
    assert not (L @ C[:, :8]).any()
    assert round(np.linalg.det(np.array(ST.cartan(8)))) == 1
    assert round(np.linalg.det(L @ C @ L.T)) == ST.det_En(12) == -3
    assert ST.signature(12) == (3, 1)


def test_the_four_links_tick_by_four_conjugate_ticks() -> None:
    """The turn of four does not commute with the tick, and C w C^-1 is no power of w (another element of order 30):
    the bit on link i, <w^s C^i a, theta> = <C^i (C^-i w C^i)^s a, theta>, is the root ticked by the conjugate tick
    C^-i w C^i. One tick, seen from four turned frames; the C4's i is not an i that commutes with time."""
    from physics.machine import tick
    C, w = turns.turn_of_four(), tick.tick_matrix()
    D = C @ w @ np.linalg.inv(C)
    assert not np.array_equal(C @ w, w @ C)
    assert not any(np.allclose(D, np.linalg.matrix_power(w, k)) for k in range(30))
    assert np.allclose(np.linalg.matrix_power(D, 30), np.eye(8)) and not np.allclose(np.linalg.matrix_power(D, 15), np.eye(8))


def test_time_on_the_screen_is_the_four_the_turn_fixes_carried_into_view_by_the_tick() -> None:
    """The modem turns, then ticks, then reads: link i carries <w^s C^i a, theta>. With P the projector onto what C4
    fixes (P = (1 + C + C^2 + C^3)/4) and Q = 1 - P: a point's time comes from P a alone and its space from Q a alone, at
    every tick of a day, for all 240 roots. At tick 0 theta sees no P a, so the screen starts as pure space; the tick
    carries the fixed four into view as time. In the other order (tick, then turn: <C^i w^s a, theta>, one tick on
    all four links) the four bits always add to 0: a screen with no time at all."""
    from physics.machine import tick
    C, w = turns.turn_of_four().astype(float), tick.tick_matrix().astype(float)
    G, th = np.array(e8.CARTAN, dtype=float), np.array(e8.THETA, dtype=float)
    P = (np.eye(8) + C + C @ C + C @ C @ C) / 4
    Q = np.eye(8) - P
    Cs = [np.linalg.matrix_power(C, i) for i in range(4)]
    for s in range(DAY):
        ws = np.linalg.matrix_power(w, s)
        for r in e8.ROOTS:
            a = np.array(r, dtype=float)
            x = M.point([th @ G @ ws @ Ci @ a for Ci in Cs])
            xp = M.point([th @ G @ ws @ Ci @ P @ a for Ci in Cs])
            xq = M.point([th @ G @ ws @ Ci @ Q @ a for Ci in Cs])
            assert np.allclose(x[0], xp[0]) and np.allclose(xp[1:], 0)
            assert np.allclose(x[1:], xq[1:]) and np.allclose(xq[0], 0)
            assert abs(sum(th @ G @ Ci @ ws @ a for Ci in Cs)) < 1e-9


def test_the_day_has_a_beat_of_pure_space_that_tells_which_tick_runs() -> None:
    """Every chronon, whenever born, is pure space (t = 0) at ticks 28, 29 and 0 of every day, and at no other tick:
    a beat every chronon shares. A chronons run back (w^-1) beats at 0, 1, 2; the conjugate ticks C^-k w C^k at
    (0, 1, 29), (0, 1, 2), (0, 10, 20). The turn as the machine sees it, w^-s C w^s, comes back only after a full day."""
    from physics.machine import tick
    C, w = turns.turn_of_four().astype(float), tick.tick_matrix().astype(float)
    G, th = np.array(e8.CARTAN, dtype=float), np.array(e8.THETA, dtype=float)
    P = (np.eye(8) + C + C @ C + C @ C @ C) / 4
    inv = np.linalg.inv
    beat = lambda T: [s for s in range(DAY) if np.allclose(P @ np.linalg.matrix_power(inv(T), s) @ th, 0)]
    assert beat(w) == [0, 28, 29]
    assert beat(inv(w)) == [0, 1, 2]
    Ck = lambda k: np.linalg.matrix_power(C, k)
    assert [beat(inv(Ck(k)) @ w @ Ck(k)) for k in (1, 2, 3)] == [[0, 1, 29], [0, 1, 2], [0, 10, 20]]
    assert [s for s in range(1, DAY + 1) if np.allclose(np.linalg.matrix_power(w, DAY - s) @ C @ np.linalg.matrix_power(w, s), C)] == [DAY]


def test_the_form_on_the_screen_is_the_form_on_the_links() -> None:
    """A point's reading by -t^2 + x^2 + y^2 + z^2 is the four bits' reading by E12's form (spacetime.link_reading), for
    every root and every tick of a day; at tick 0 every chronon is a point of pure space (its four bits add to 0)."""
    from physics.observer import spacetime
    for a in e8.ROOTS:
        rows = [_four_bits(a, s) for s in range(DAY)]
        for s, g in enumerate(rows):
            if not any(g):
                continue
            name, q = spacetime.link_reading(g)
            name2, q2 = spacetime.point_reading(tuple(M.point(g)))
            assert name == name2 and abs(float(q) - q2) < 1e-9
        assert abs(M.point(rows[0])[0]) < 1e-12


def main() -> int:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
