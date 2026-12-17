"""The universe on E12's tick: a machine, one modem, observers; one bit a tick crosses, a meeting is the only way back
(physics.observer.universe, runs 2413, 2416). The four-frame window of runs 2413 and 2414 is kept in
tests/modem/test_four_frame_window.py."""
from __future__ import annotations

import inspect
import sys
from collections import Counter

import numpy as np

from physics.math import e8, kind as P
from physics.observer import spacetime
from physics.math.e8 import Root
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.math.e8 import turns
from physics.modem import day_sums
from physics.modem.screen import chronons as chronons
from physics.modem.modulation.loop import DAY, YEAR
from physics.modem.stack import links as L
from physics.modem import modem as M
from physics.modem.screen.places import Places
from physics.observer.nuclei import seesaws as S
from physics.observer import Observer, screen_boost
from physics.observer.universe import Universe
from physics.modem.screen import raster_meetings as MP
from physics.observer import dictionary

SLOTS = S.all_slots()
QQQ = next(i for i, t in enumerate(S.quark_triples(SLOTS[0], "p")) if all(dictionary.name(P.particle(q)) == "Q" for q in t))
HYDROGEN_SLOT = next(i for i, k in enumerate(SLOTS) if len(k & SLOTS[0]) == 1)
ETA = np.diag([-1.0, 1, 1, 1])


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


def _all_roots_apart(links: str = L.DEFAULT) -> Places:
    """The 240 roots, each sent a thousand steps along the first link from the last, so that none meets another."""
    w = Places(links=links)
    for i, r in enumerate(e8.ROOTS):
        w.add([r], at=(1000 * i, 0, 0, 0))
    return w


# ---------------------------------------------------------------------------------------------- the tick
def test_the_chronons_tick_is_e12s_tick_and_the_rasters_hop() -> None:
    """The chronons steps a chronon (alpha, c) to (w alpha, c + g n_j), g = <w alpha, theta>, j = t mod 4: E12's tick
    T_j on a root (CRY-1057, Lean) and the raster's hop (modem.screen.raster). The bit takes -2, -1, 0, 1, 2 on 1, 56, 126,
    56, 1 roots, and the chronons' places over a year are the raster's, chronon by chronon, for all 240 roots (sent a
    thousand steps apart, so that none meets), when the modem lays the bits in the raster's order, t mod 4."""
    w = _all_roots_apart("t mod 4")
    far = np.array([[1000 * i, 0, 0, 0] for i in range(240)])
    m = w.chronons
    assert sorted(Counter(m.bit(c.root) for c in m.chronons).items()) == [(-2, 1), (-1, 56), (0, 126), (1, 56), (2, 1)]
    assert all(m.bit(Root(r)) == int(E.HOP[i]) for i, r in enumerate(e8.ROOTS))
    p = MP.Raster(64, 'ii')
    p.add([(0, 0)] * 240, list(range(240)))
    for _ in range(YEAR):
        w.step()
        p.step()
        assert np.array_equal(np.array([q.c for q in w.places]) - far, p.c)


def test_a_chronon_is_known_from_eight_ticks_of_its_bits() -> None:
    """One bit a tick: the rows theta^T G w^(s+1) have rank s + 1 up to eight and stay at eight, and the bits of a day
    tell all 240 roots apart. So the modem knows a chronon after eight ticks: '?' before, its name after."""
    w = tick.tick_matrix()
    rows = [np.array(e8.THETA) @ np.array(e8.CARTAN) @ np.linalg.matrix_power(w, s + 1) for s in range(12)]
    assert [int(np.linalg.matrix_rank(np.array(rows[:k]))) for k in range(1, 13)] == [1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8]
    apart = _all_roots_apart()
    apart.step(DAY)
    assert len({tuple(c["bits"]) for c in apart.chronons.bits(0, DAY).values()}) == 240
    m = M.Modem(apart.chronons)
    assert all(m.demodulate(k) == Root(e8.ROOTS[k]) for k in range(240))
    u = Universe.new()
    u.prepare("electron", "e")
    u.run(7)
    assert u.modem.name(0) == "?"
    u.run(1)
    assert u.modem.name(0) == "L"


def test_the_machine_runs_both_ways_through_its_meetings() -> None:
    """A gas of 200 pairs aimed to meet (tests/machine/test_conservation._gas), with the meeting 'fuse', ticked a year
    forward and a year back: every place, every root and every meeting comes back exactly. Running back undoes annihilations and
    fusions alike; nothing in the machine is only added."""
    from physics.tests.machine.test_conservation import _gas
    w = _gas("fuse")
    start = [(c.root, c.died) for c in w.chronons.chronons], [(tuple(p.c), p.merged_into) for p in w.places]
    w.step(YEAR)
    kinds = Counter(e[1] for e in w.chronons.events)
    assert kinds["fuse"] > 0 and kinds["annihilate"] > 0
    w.unstep(YEAR)
    assert ([(c.root, c.died) for c in w.chronons.chronons], [(tuple(p.c), p.merged_into) for p in w.places]) == start
    assert not w.chronons.events


# ---------------------------------------------------------------------------------------------- the screen
def test_a_tick_shows_only_light_and_a_body_needs_four() -> None:
    """On one tick every step lies on one null link, g n_j: a body's step at a tick is light or nothing, never a body.
    Read over four ticks, one on each link, a step can be a body, light or space: over the fifteen fours of sixty
    ticks the 240 roots give body 30, light 900, space 2370, nothing 300."""
    w = _all_roots_apart()
    w.step(60)
    c = Counter()
    for chron in w.chronons.bits(0, 60).values():
        steps = [g * M.SCREEN_LINKS[:, L.link(s)] for s, g in enumerate(chron["bits"])]
        for x in steps:
            assert not np.any(x) or spacetime.point_reading(tuple(x))[0] == "light"
        for k in range(15):
            x = np.sum(steps[4 * k:4 * k + 4], axis=0)
            c["nothing" if not np.any(x) else spacetime.point_reading(tuple(x))[0]] += 1
    assert c == Counter(light=900, space=2370, nothing=300, body=30)


def test_over_a_year_every_root_rests_in_space_and_moves_along_time_by_its_day_sum() -> None:
    """Over a year (the tick and the balanced link order together, run 2436) a chronon's place moves c_j = f on every
    link, f its day sum: along time only, nothing in space (a body at rest; f = -6Y, a hypercharge reading, not a mass);
    the gluons, the ring and the W (f = 0) do not move. The bit of tick t is f/30 - (sigma/2)(-1)^t plus carriers of
    period 3 and 5 (CRY-1829); the balanced order gives every link as many even ticks as odd, so sigma's part cancels
    on each. Under 't mod 4' (the default until run 2436) over sixty ticks c_j = (f - 15 sigma (-1)^j)/2: every weak
    doublet (L, Q, W, X and opposites) drifted, space-like, faster than light (run 2435)."""
    old = _all_roots_apart("t mod 4")
    old.step(60)
    for i, (a, place) in enumerate(zip(e8.ROOTS, old.places)):
        f, sg = day_sums.day_sum(Root(a)), int(E.SIGMA[i])
        assert [2 * (v - a0) for v, a0 in zip(place.c, place.path[0])] == [f - 15 * sg * (-1) ** j for j in range(4)]
    w = _all_roots_apart()
    w.step(YEAR)
    out: dict[str, set] = {}
    for i, (a, place) in enumerate(zip(e8.ROOTS, w.places)):
        r = Root(a)
        f, sg = day_sums.day_sum(r), int(E.SIGMA[i])
        c = [v - a0 for v, a0 in zip(place.c, place.path[0])]
        assert c == [f] * 4
        x = M.point(c)
        reading = "nothing" if not any(c) else spacetime.point_reading(tuple(x))[0]
        assert np.allclose(x[1:], 0)
        out.setdefault(dictionary.name(P.particle(r)), set()).add(reading)
    assert {n for n, v in out.items() if v == {"nothing"}} == {"gluon", "ring", "W"}
    assert all(v == {"body"} for n, v in out.items() if n not in ("gluon", "ring", "W"))


# ---------------------------------------------------------------------------------------------- the observer
def test_only_reals_and_labels_reach_the_observer() -> None:
    """What an observer gets from a glimpse is reals and labels: the screen's turn, each body's labels, steps, place
    and readings, the meetings. No whole number, no root, no engine."""
    u = Universe.new()
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.prepare("positron", "e+", slot=HYDROGEN_SLOT, apart=3)
    u.run(DAY)
    for lab in (Observer(0.0), Observer(0.4)):
        g = lab.look(u.modem, 0, DAY)
        assert _screen(g) and set(g) == {"turn", "bodies", "meetings"}
        assert g["bodies"]["p"]["labels"] == ("Q", "Q", "Q")


def test_the_observer_only_looks_at_the_screen() -> None:
    """The observer's look calls the modem's read, and its mark for the meetings it read, and nothing else of the
    modem, the machine or the universe; an observer has no hand to prepare with."""
    src = inspect.getsource(Observer.look)
    assert "modem.read(" in src and "modem.mark(" in src
    for forbidden in ("modem.machine", "modem.inside", "modem.send", "modem.demodulate", "Universe", ".chronons"):
        assert forbidden not in src
    assert not hasattr(Observer, "prepare")


def test_a_glimpse_does_not_depend_on_when_it_is_taken() -> None:
    """The machine never waits and never streams: a window looked at after one year or after two reads the same."""
    a, b = Universe.new(), Universe.new()
    for u in (a, b):
        u.prepare("proton", "p", choice=QQQ)
        u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    a.run(YEAR)
    b.run(2 * YEAR)
    assert a.observers[0].look(a.modem, 3 * DAY, DAY) == b.observers[0].look(b.modem, 3 * DAY, DAY)


def test_two_observers_see_one_screen_through_two_lenses() -> None:
    """The depth y acts as a boost of the screen (observer.screen_boost): it keeps the form, boosts of y and y' make
    one of y + y'. Observers at depth 0 and 0.7 read every step and every four of hydrogen alike (the form is kept),
    while their times differ; the screen's turn each sees is of order four."""
    B = screen_boost(0.7)
    assert np.allclose(B.T @ ETA @ B, ETA) and np.allclose(screen_boost(0.0), np.eye(4))
    assert np.allclose(screen_boost(0.3) @ screen_boost(0.4), B)
    u = Universe.new(depths=(0.0, 0.7))
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.run(YEAR)
    a, b = (lab.look(u.modem, 0, YEAR) for lab in u.observers)
    for tag in ("p", "e"):
        assert a["bodies"][tag]["seen"] == b["bodies"][tag]["seen"]
        assert a["bodies"][tag]["seen_over_four"] == b["bodies"][tag]["seen_over_four"]
    assert any(abs(x[0] - y[0]) > 1e-6 for x, y in zip(a["bodies"]["p"]["points"], b["bodies"]["p"]["points"]))
    assert np.allclose(np.linalg.matrix_power(np.array(b["turn"]), 4), np.eye(4))


# ---------------------------------------------------------------------------------------------- meetings
def test_an_electron_and_a_positron_sent_to_one_place_annihilate_only_if_their_first_tick_is_empty() -> None:
    """A meeting is an event of the tick. An electron and a positron sent to one place are exact opposites; on each
    tick they step by opposite bits. In 4 of the 10 slots the first bit is 0: neither moves, they meet at tick 1 and
    annihilate, and the observer sees one meeting where they were sent, with no label left. In the other 6 they part
    at once and never meet again within a year."""
    out = Counter()
    for slot in range(10):
        u = Universe.new()
        u.prepare("electron", "e-", slot=slot)
        u.prepare("positron", "e+", slot=slot)
        u.run(YEAR)
        g = u.observers[0].look(u.modem, 0, YEAR)
        out[tuple(m[:3] for m in g["meetings"])] += 1
        if g["meetings"]:
            assert g["meetings"][0][3] == (0.0,) * 4
            assert g["bodies"]["e-"]["labels"] == () == g["bodies"]["e+"]["labels"]
    assert out == Counter({(): 6, (("annihilate", "e-", "e+"),): 4})


def test_hydrogen_in_the_chronons_meets_as_on_the_raster() -> None:
    """Run 2415 in the chronons: the proton root and the electron root of two slots sharing one index, sent to one place
    with the meeting 'fuse'. In 12 of the 60 placements they fuse at tick 1 into one ring root (both first bits are
    0) and stay one; the other 48 never meet within a year. As on the raster, without its wrap-around, when the modem
    lays the bits in the raster's order, t mod 4 (under the balanced order 2 more meet, at tick 8: test_places)."""
    out = Counter()
    for k in SLOTS:
        for l in SLOTS:
            if len(k & l) != 1:
                continue
            m = Places(chronons.Chronons(meeting="fuse"), links="t mod 4")
            m.add([S.proton(k)], tag="p")
            m.add([S.electron(l)], tag="e")
            m.step(YEAR)
            w = m.chronons
            out[tuple(e[0] for e in w.events)] += 1
            if w.events:
                r0 = Root(int(v) for v in np.linalg.matrix_power(w.w_inv, w.t) @ np.array(w.chronons[0].root))
                assert dictionary.name(P.particle(r0)) == "ring"
    assert out == Counter({(): 48, (1,): 12})


def test_sixty_ticks_give_each_link_one_half_of_the_day() -> None:
    """Under 't mod 4' the day (30 ticks) and the order share a factor 2, so tick and link realign after
    lcm(30, 4) = 60 ticks, two days. In those sixty ticks each link gets 15 ticks, one half of the day: links 0 and 2 the
    even ticks of the day, links 1 and 3 the odd ones, each once. A year gives each link the same half twice. Under the
    default order (length 8) the period is the year and each link gets the whole day once (modem.demodulation.durations)."""
    from physics.modem.demodulation import durations as D
    assert (D.PERIOD, D.LINK_SHARE, D.SHARED) == (YEAR, DAY, 2) == (120, 30, 2)
    for j in range(4):
        sixty = sorted(D.link_ticks(j, 60, order="t mod 4"))
        assert sixty == list(range(j % 2, DAY, 2))
        year = Counter(D.link_ticks(j, YEAR, order="t mod 4"))
        assert set(year) == set(sixty) and set(year.values()) == {2}
        assert sorted(D.link_ticks(j)) == list(range(DAY))


def test_the_four_frame_windows_results_do_not_carry_to_e12s_tick() -> None:
    """Run 2426. On E12's tick a four is four consecutive ticks, one bit on each link, (g_4m, .., g_4m+3); in the old
    window it was four turned frames at one tick. Over the fifteen fours of a period, for all 240 roots: the machine's
    C4 turns the four by the screen's L in only 294 of 3600 cases; time does not come from the four C4 fixes alone;
    there is no beat (no four where all are pure space). Instead every four shows exactly 126 roots at time 0."""
    from physics.machine import tick
    from physics.modem import modem as Mo
    w, C = tick.tick_matrix(), turns.turn_of_four()
    th, G = np.array(e8.THETA), np.array(e8.CARTAN)
    wp = [np.linalg.matrix_power(w, s + 1) for s in range(60)]
    four = lambda v, m: tuple(float(th @ G @ wp[4 * m + k] @ v) for k in range(4))
    R = [np.array(r, float) for r in e8.ROOTS]
    P4 = (np.eye(8) + C + C @ C + C @ C @ C) / 4
    turned = sum(np.allclose(Mo.point(four(C @ a, m)), Mo.SCREEN_TURN @ Mo.point(four(a, m))) for a in R for m in range(15))
    assert turned == 294
    assert not all(abs(Mo.point(four(a - P4 @ a, m))[0]) < 1e-9 for a in R for m in range(15))
    assert [sum(abs(Mo.point(four(a, m))[0]) < 1e-9 for a in R) for m in range(15)] == [126] * 15


# ---------------------------------------------------------------------------------------------- the mark
def _pair_that_meets() -> Universe:
    """An electron and a positron sent to one place in a slot whose first bit is 0: they annihilate at tick 1."""
    for slot in range(10):
        u = Universe.new(depths=(0.0, 0.5))
        u.prepare("electron", "e-", slot=slot)
        u.prepare("positron", "e+", slot=slot)
        u.run(DAY)
        if u.machine.events:
            return u
    raise AssertionError("no slot meets")


def test_a_look_that_reads_no_meeting_writes_nothing() -> None:
    """Choosing a depth and a window writes nothing: hydrogen looked at for a year by two observers has no meeting,
    the modem keeps no mark, and the universe runs back to its start."""
    u = Universe.new(depths=(0.0, 0.7))
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.run(YEAR)
    for lab in u.observers:
        lab.look(u.modem, 0, YEAR)
    assert u.modem.marks == [] and u.modem.last_mark() is None
    assert u.run(-YEAR) == 0


def test_a_mark_is_only_added_and_the_universe_will_not_run_back_past_it() -> None:
    """The arrow appears where something is read. An electron and a positron annihilate at tick 1. Unread, the
    universe runs back through the meeting to its start. Read, the look writes a mark (the meeting's tick and the
    observer's depth) through the modem; the universe runs back as far as the meeting and refuses to go past it,
    staying where it is. The machine alone still runs back: the arrow is not in the machine, it is the mark.
    The record only grows: a second look by the same observer adds nothing, a second observer adds its own mark."""
    free = _pair_that_meets()
    assert free.run(-DAY) == 0 and not free.machine.events
    u = _pair_that_meets()
    g = u.observers[0].look(u.modem, 0, DAY)
    assert [m[0] for m in g["meetings"]] == ["annihilate"]
    assert u.modem.marks == [(1, 0, 0.0)]
    assert u.run(-(DAY - 1)) == 1
    try:
        u.run(-1)
        raise AssertionError("ran back past a mark")
    except ValueError:
        pass
    assert u.now == 1 and len(u.machine.events) == 1
    u.observers[0].look(u.modem, 0, 1)
    assert len(u.modem.marks) == 1
    u.observers[1].look(u.modem, 0, 1)
    assert u.modem.marks == [(1, 0, 0.0), (1, 0, 0.5)]
    u.modem.places.unstep(1)
    assert u.machine.t == 0 and not u.machine.events and len(u.modem.marks) == 2


def test_the_universe_lists_its_put_ins() -> None:
    """A universe says what it was built with: the lens's plane, which link a tick takes, how the modem places a body,
    the meeting, and whether the meetings are the put-in ones or the found one (meeting_rules, run 2731). The numbers each side counts in are shown, not set: the machine's tick, hour, day and year, and
    space-time's four links with the observer's step, four, link share and period."""
    assert Universe.new().put_ins() == ("chronons_meeting", "lens_plane", "link_order", "meeting_rules", "modem_placement")
    n = Universe.numbers()
    assert n["machine"]["day"] == 30 and n["machine"]["roots"] == 240
    assert n["space-time"] == {"links": 4, "step": 1, "four": 4, "link share": 30, "period": 120}


def main() -> int:
    tests = [v for k, v in list(globals().items()) if k.startswith("test_") and callable(v)]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
