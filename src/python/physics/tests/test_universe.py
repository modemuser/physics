"""The universe: a machine, one modem, observers; only data and labels reach an observer (physics.universe, run 2413)."""
from __future__ import annotations

import inspect
import sys
from fractions import Fraction

import numpy as np

from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world
from physics.machine.loop import DAY, YEAR
from physics.modem import modem as M
from physics.nuclei import seesaws as S
from physics.observer import Observer
from physics.universe import Universe

SLOTS = S.all_slots()
QQQ = next(i for i, t in enumerate(S.quark_triples(SLOTS[0], "p")) if all(P.particle(q).name == "Q" for q in t))
HYDROGEN_SLOT = next(i for i, k in enumerate(SLOTS) if len(k & SLOTS[0]) == 1)


def _screen(x) -> bool:
    """reals and labels only: floats, strings, and plain tuples and dicts of them; no whole number, no Root, no array,
    no engine"""
    if type(x) in (float, str):
        return True
    if type(x) is tuple:
        return all(_screen(v) for v in x)
    if type(x) is dict:
        return all(type(k) is str and _screen(v) for k, v in x.items())
    return False


ETA = np.diag([-1.0, 1, 1, 1])


def test_a_chronon_is_known_from_six_ticks_of_its_bits() -> None:
    """Demodulation: the rows theta^T G W^s C4^i have rank 3, 4, 5, 6, 7, 8 over the first 1..6 ticks, so six ticks
    of a chronon's bits fix its root; from a day of bits the modem recovers every one of the 240 roots exactly."""
    ranks = [int(np.linalg.matrix_rank(np.array([r for s in range(k) for r in M._rows(s)]))) for k in range(1, 7)]
    assert ranks == [3, 4, 5, 6, 7, 8]
    for r in e8.ROOTS:
        w = world.World()
        w.add([r])
        w.step(6)
        assert M.Modem(w).demodulate(0) == Root(r)


def test_only_reals_and_labels_reach_the_observer() -> None:
    """Everything an observer's glimpse holds is a real or a label (3 + 1 reals, the screen's turn, names), for a
    proton, an electron, a positron that annihilates with an electron, and a neutron, at depth 0 and at depth 0.7."""
    u = Universe.new(depths=(0.0, 0.7))
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.prepare("positron", "e+", apart=3)
    u.prepare("electron", "e-", apart=3)
    u.prepare("neutron", "n", apart=7)
    u.run(DAY)
    for lab in u.observers:
        g = lab.look(u.modem, 0, DAY)
        assert _screen(g)
        assert [set(a[:2]) for a in g["annihilations"]] == [{"e+", "e-"}]


def test_the_observer_only_looks_at_the_screen() -> None:
    """The observer has eyes and no hands: it prepares nothing, and its look calls the modem's read and nothing else of
    the modem, the machine or the universe."""
    assert not hasattr(Observer, "prepare")
    src = inspect.getsource(Observer.look)
    assert "modem.read(" in src
    for forbidden in ("modem.machine", "modem.inside", "modem.send", "modem.demodulate", "Universe", "world"):
        assert forbidden not in src, forbidden


def test_a_glimpse_does_not_depend_on_when_it_is_taken() -> None:
    """The machine never waits and never streams: a window looked at after one year or after four reads the same."""
    a, b = Universe.new(), Universe.new()
    for u in (a, b):
        u.prepare("proton", "p", choice=QQQ)
        u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    a.run(YEAR)
    b.run(4 * YEAR)
    ga, gb = a.observers[0].look(a.modem, 3 * DAY, DAY), b.observers[0].look(b.modem, 3 * DAY, DAY)
    assert ga == gb


def test_hydrogen_on_the_screen() -> None:
    """What the observer sees of hydrogen (a Q Q Q proton, its electron on a slot sharing one index): the labels Q Q Q
    and L; each body's place in R^(3,1) grows by the same four reals every day, the proton's and the electron's in
    different directions: on the screen too the electron leaves (run 2411)."""
    u = Universe.new()
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.run(3 * DAY)
    lab = u.observers[0]
    days = [lab.look(u.modem, d * DAY, DAY)["bodies"] for d in range(3)]
    assert days[0]["p"]["labels"] == ("Q", "Q", "Q") and days[0]["e"]["labels"] == ("L",)
    for tag in ("p", "e"):
        step = days[0][tag]["place"]
        assert all(np.allclose(days[d][tag]["place"], [(d + 1) * v for v in step]) for d in range(3))
    assert days[0]["p"]["place"] != days[0]["e"]["place"]


def test_the_universe_lists_its_put_ins() -> None:
    """A universe says what it was built with: the crossing rule, the one meeting and how the modem places a body. The
    machine's own numbers are shown, not set."""
    assert Universe.new().put_ins() == ("lens_plane", "modem_placement", "world_crossing", "world_meeting")
    assert Universe.numbers()["day"] == 30 and Universe.numbers()["roots"] == 240


def test_the_screens_links_carry_e12s_form() -> None:
    """The four links of the screen, n_i = (sqrt3/2; s_i/2) with s_i the tetrahedron's corners, have the Gram matrix
    of E12's four null links: 0 on the diagonal, -1 off it."""
    from physics import spacetime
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
    C = tick.turn_of_four()
    w = world.World()
    w.add(list(e8.ROOTS))
    w.add([tuple(int(x) for x in C @ np.array(r)) for r in e8.ROOTS])
    w.step(DAY)
    bits = w.bits(0, DAY)
    for k in range(240):
        for s in range(DAY):
            assert np.allclose(M.point(bits[240 + k]["bits"][s]), L @ M.point(bits[k]["bits"][s]))


def test_the_screen_shows_the_turned_four_of_the_octonion() -> None:
    """The machine's C4 on E8 (the 240 roots are the unit integral octonions) has eigenvalues 1 (five times), -1 and
    +-i: one four it turns as the four links (1, i, -1, -i), one four it fixes. theta is orthogonal to everything C4
    fixes, so the bits, hence the screen, never see the fixed four; at one tick the four bits obey g_0 + .. + g_3 = 0."""
    from physics.machine import tick
    C = tick.turn_of_four()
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
    from physics import spacetime as ST
    C, L = np.array(ST.cartan(12)), np.array(ST.null_links(12))
    assert not (L @ C[:, :8]).any()
    assert round(np.linalg.det(np.array(ST.cartan(8)))) == 1
    assert round(np.linalg.det(L @ C @ L.T)) == ST.det_En(12) == -3
    assert ST.signature(12) == (3, 1)


def test_the_four_links_tick_by_four_conjugate_ticks() -> None:
    """The turn of four does not commute with the tick, and C W C^-1 is no power of W (another element of order 30):
    the bit on link i, <W^s C^i a, theta> = <C^i (C^-i W C^i)^s a, theta>, is the root ticked by the conjugate tick
    C^-i W C^i. One tick, seen from four turned frames; the C4's i is not an i that commutes with time."""
    from physics.machine import tick
    C, W = tick.turn_of_four(), tick.tick_matrix()
    D = C @ W @ np.linalg.inv(C)
    assert not np.array_equal(C @ W, W @ C)
    assert not any(np.allclose(D, np.linalg.matrix_power(W, k)) for k in range(30))
    assert np.allclose(np.linalg.matrix_power(D, 30), np.eye(8)) and not np.allclose(np.linalg.matrix_power(D, 15), np.eye(8))


def test_time_on_the_screen_is_the_four_the_turn_fixes_carried_into_view_by_the_tick() -> None:
    """The modem turns, then ticks, then reads: link i carries <W^s C^i a, theta>. With P the projector onto what C4
    fixes (P = (1 + C + C^2 + C^3)/4) and Q = 1 - P: a point's time comes from P a alone and its space from Q a alone, at
    every tick of a day, for all 240 roots. At tick 0 theta sees no P a, so the screen starts as pure space; the tick
    carries the fixed four into view as time. In the other order (tick, then turn: <C^i W^s a, theta>, one tick on
    all four links) the four bits always add to 0: a screen with no time at all."""
    from physics.machine import tick
    C, W = tick.turn_of_four().astype(float), tick.tick_matrix().astype(float)
    G, th = np.array(e8.CARTAN, dtype=float), np.array(e8.THETA, dtype=float)
    P = (np.eye(8) + C + C @ C + C @ C @ C) / 4
    Q = np.eye(8) - P
    Cs = [np.linalg.matrix_power(C, i) for i in range(4)]
    for s in range(DAY):
        Ws = np.linalg.matrix_power(W, s)
        for r in e8.ROOTS:
            a = np.array(r, dtype=float)
            x = M.point([th @ G @ Ws @ Ci @ a for Ci in Cs])
            xp = M.point([th @ G @ Ws @ Ci @ P @ a for Ci in Cs])
            xq = M.point([th @ G @ Ws @ Ci @ Q @ a for Ci in Cs])
            assert np.allclose(x[0], xp[0]) and np.allclose(xp[1:], 0)
            assert np.allclose(x[1:], xq[1:]) and np.allclose(xq[0], 0)
            assert abs(sum(th @ G @ Ci @ Ws @ a for Ci in Cs)) < 1e-9


def test_the_day_has_a_beat_of_pure_space_that_tells_which_tick_runs() -> None:
    """Every chronon, whenever born, is pure space (t = 0) at ticks 28, 29 and 0 of every day, and at no other tick:
    a beat every chronon shares. A world run back (W^-1) beats at 0, 1, 2; the conjugate ticks C^-k W C^k at
    (0, 1, 29), (0, 1, 2), (0, 10, 20). The turn as the machine sees it, W^-s C W^s, comes back only after a full day."""
    from physics.machine import tick
    C, W = tick.turn_of_four().astype(float), tick.tick_matrix().astype(float)
    G, th = np.array(e8.CARTAN, dtype=float), np.array(e8.THETA, dtype=float)
    P = (np.eye(8) + C + C @ C + C @ C @ C) / 4
    inv = np.linalg.inv
    beat = lambda T: [s for s in range(DAY) if np.allclose(P @ np.linalg.matrix_power(inv(T), s) @ th, 0)]
    assert beat(W) == [0, 28, 29]
    assert beat(inv(W)) == [0, 1, 2]
    Ck = lambda k: np.linalg.matrix_power(C, k)
    assert [beat(inv(Ck(k)) @ W @ Ck(k)) for k in (1, 2, 3)] == [[0, 1, 29], [0, 1, 2], [0, 10, 20]]
    assert [s for s in range(1, DAY + 1) if np.allclose(np.linalg.matrix_power(W, DAY - s) @ C @ np.linalg.matrix_power(W, s), C)] == [DAY]


def test_the_form_on_the_screen_is_the_form_on_the_links() -> None:
    """A point's reading by -t^2 + x^2 + y^2 + z^2 is the four bits' reading by E12's form (spacetime.link_reading), for
    every root and every tick of a day; at tick 0 every chronon is a point of pure space (its four bits add to 0)."""
    from physics import spacetime
    w = world.World()
    w.add(list(e8.ROOTS))
    w.step(DAY)
    for c in w.bits(0, DAY).values():
        for s, g in enumerate(c["bits"]):
            if not any(g):
                continue
            name, q = spacetime.link_reading(g)
            name2, q2 = spacetime.point_reading(tuple(M.point(g)))
            assert name == name2 and abs(float(q) - q2) < 1e-9
        assert abs(M.point(c["bits"][0])[0]) < 1e-12


def test_two_observers_see_one_screen_through_two_lenses() -> None:
    """The depth y acts as a boost of the screen (observer.screen_boost): it keeps the form, boosts of y and y' make
    one of y + y'. An observer at depth 0.7 reads every point of hydrogen as body, light or space exactly as one at
    depth 0, with the same form, while its times differ; the screen's turn it sees is still of order four."""
    from physics.observer import screen_boost
    B = screen_boost(0.7)
    assert np.allclose(B.T @ ETA @ B, ETA) and np.allclose(screen_boost(0.0), np.eye(4))
    assert np.allclose(screen_boost(0.3) @ screen_boost(0.4), B)
    u = Universe.new(depths=(0.0, 0.7))
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.run(DAY)
    a, b = (lab.look(u.modem, 0, DAY) for lab in u.observers)
    for tag in ("p", "e"):
        assert a["bodies"][tag]["seen"] == b["bodies"][tag]["seen"]
        for x, y in zip(a["bodies"][tag]["points"], b["bodies"][tag]["points"]):
            assert abs(np.array(x) @ ETA @ np.array(x) - np.array(y) @ ETA @ np.array(y)) < 1e-9
    assert any(abs(x[0] - y[0]) > 1e-6 for x, y in zip(a["bodies"]["p"]["points"], b["bodies"]["p"]["points"]))
    assert np.allclose(np.linalg.matrix_power(np.array(b["turn"]), 4), np.eye(4))


def main() -> int:
    for t in (test_a_chronon_is_known_from_six_ticks_of_its_bits, test_only_reals_and_labels_reach_the_observer,
              test_the_screens_links_carry_e12s_form, test_the_screens_c4_is_a_quarter_turn_with_a_hand,
              test_the_screen_shows_the_turned_four_of_the_octonion,
              test_e8_stands_perpendicular_to_the_screen_and_one_c4_turns_both, test_the_four_links_tick_by_four_conjugate_ticks,
              test_time_on_the_screen_is_the_four_the_turn_fixes_carried_into_view_by_the_tick,
              test_the_day_has_a_beat_of_pure_space_that_tells_which_tick_runs, test_the_form_on_the_screen_is_the_form_on_the_links, test_two_observers_see_one_screen_through_two_lenses,
              test_the_observer_only_looks_at_the_screen, test_a_glimpse_does_not_depend_on_when_it_is_taken,
              test_hydrogen_on_the_screen, test_the_universe_lists_its_put_ins):
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
