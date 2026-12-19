"""The dictionary between the modem's links and spacetime's links (run 1804, CRY-948; run 2405, CRY-NEW-193): the
twelve carriers between the copies of the sixteen are carried exactly onto the twelve steps of space by one element of
E12's Weyl group. Each test is an experiment that fails if the claim fails."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.math import e8
from physics.observer.spacetime import modem_links as D
from physics.observer import dictionary


def test_the_twelve_carriers_are_the_twelve_steps_of_space() -> None:
    """g(tau_j - tau_k) = n_(5-j) - n_(5-k) for all twelve ordered pairs: the link between neighbouring E8s in the
    modem, a carrier between copies, read by the observer is a step between spacetime's links."""
    assert len(D.carriers()) == len(D.steps()) == 12
    assert all(D.carriers_are_steps().values())


def test_carriers_are_roots_of_e8_and_steps_are_roots_of_e12() -> None:
    """Every carrier is a root of E8 (norm 2, in the 240), every link is null, every step has norm 2."""
    roots = {tuple(Fraction(x) for x in r) for r in e8.ROOTS}
    for c in D.carriers().values():
        assert D.ip(c, c) == 2 and c[8:] == (0,) * 4 and tuple(c[:8]) in roots
    assert all(D.ip(n, n) == 0 for n in D.links())
    assert all(D.ip(s, s) == 2 for s in D.steps().values())


def test_the_dictionary_is_an_isometry_of_e12() -> None:
    """g keeps E12's form on the simple roots (it is a Weyl element up to -1 on E8, an isometry)."""
    basis = [tuple(Fraction(1 if i == k else 0) for i in range(12)) for k in range(12)]
    images = [D.g(b) for b in basis]
    for i in range(12):
        for j in range(i, 12):
            assert D.ip(images[i], images[j]) == D.ip(basis[i], basis[j])


def test_two_frames_each_hold_one_motion_still() -> None:
    """Run 2405 (CRY-NEW-194). In the tick's own labels (physics.math.kind) the tick keeps a root's name over a whole
    day, and no carrier hop (a step of space) keeps one; the copies' frame is the mirror (CRY-961, CRY-254)."""
    from physics.math import kind as PA
    from physics.machine import tick
    w = tick.tick_matrix()
    for r in e8.ROOTS:
        x = tuple(int(v) for v in r)
        name = dictionary.name(PA.particle(x))
        for _ in range(30):
            x = tuple(int(v) for v in e8.act(w, x))
            assert dictionary.name(PA.particle(x)) == name
    car = [tuple(int(v) for v in c[:8]) for c in D.carriers().values()]
    for r in e8.ROOTS:
        a = tuple(int(v) for v in r)
        for c in car:
            if e8.inner(a, c) == -1:
                assert dictionary.name(PA.particle(tuple(x + y for x, y in zip(a, c)))) != dictionary.name(PA.particle(a))


def test_the_window_curve_in_the_copies_frame() -> None:
    """Run 2407 (CRY-NEW-195). In the copies' frame (physics.observer.particles.copies) no matter root keeps its kind over a
    day; the day means of the labels lie on one line, Q = (8/5) Y and T3 = (3/5) Y, for all 240 roots; the charge rides
    on the rings of 3 and 5 only, so a window of 15 ticks reads the day exactly and shorter windows do not."""
    from fractions import Fraction as F
    from physics.machine import tick
    from physics.observer.particles import copies as CP
    w = tick.tick_matrix()

    def day(r: tuple[int, ...]) -> list[tuple[int, ...]]:
        out = [r]
        for _ in range(29):
            out.append(tuple(int(x) for x in e8.act(w, out[-1])))
        return out

    kept = 0
    for r in e8.ROOTS:
        x = tuple(int(v) for v in r)
        labs = [CP.label(y) for y in day(x)]
        if CP.label(x).copy is not None and len({lab.kind for lab in labs}) == 1:
            kept += 1
        q = [lab.charge for lab in labs]
        qd = sum(q, F(0)) / 30
        yd = sum((lab.Y for lab in labs), F(0)) / 30
        assert qd == F(8, 5) * yd and sum((lab.T3 for lab in labs), F(0)) / 30 == F(3, 5) * yd
        for k in (15, 30):
            assert all(sum((q[(s + i) % 30] for i in range(k)), F(0)) / k == qd for s in range(30))
    assert kept == 0


def test_colour_shows_below_the_day_and_never_in_a_nucleon() -> None:
    """Run 2407 (CRY-NEW-196). Tick's frame: a single quark's colour averaged over a window of the ladder is nonzero
    at every start for a tick and for the hour (10 ticks) and exactly zero for a day (30) and a body (120); the 90
    quark triples (charges 2/3, 2/3, -1/3) that sum to the proton root are colourless at every tick."""
    from fractions import Fraction as F
    from physics.math import kind as P
    from physics.machine import tick
    from physics.observer.nuclei import seesaws as S
    w = tick.tick_matrix()

    def step(r: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(int(x) for x in e8.act(w, r))

    def colour(r: tuple[int, ...]) -> tuple[F, ...]:
        f = P.particle(r).force[:3]
        m = F(sum(f), 3)
        return tuple(F(x) - m for x in f)

    def orbit(r: tuple[int, ...], n: int) -> list[tuple[int, ...]]:
        out = [r]
        for _ in range(n - 1):
            out.append(step(out[-1]))
        return out

    quarks = [tuple(p.root) for p in P.all_particles() if dictionary.name(p) in ("Q", "u", "d", "u^c", "d^c", "Qbar")]
    for q in quarks:
        cols = [colour(x) for x in orbit(q, 150)]
        for k, shows in ((1, True), (10, True), (30, False), (120, False)):
            for s in range(30):
                win = tuple(sum((c[i] for c in cols[s:s + k]), F(0)) for i in range(3))
                assert (win != (0, 0, 0)) == shows
    proton = S.proton(S.all_slots()[0])
    byq: dict[F, list[tuple[int, ...]]] = {}
    for x in P.all_particles():
        if dictionary.name(x) != "gluon" and colour(tuple(x.root)) != (0, 0, 0):
            byq.setdefault(F(x.charge), []).append(tuple(x.root))
    trip = [(a, b, c) for a in byq[F(2, 3)] for b in byq[F(2, 3)] if b > a for c in byq[F(-1, 3)]
            if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton)]
    assert len(trip) == 90
    for t in trip:
        orbs = [orbit(q, 30) for q in t]
        for i in range(30):
            assert tuple(sum((colour(o[i])[c] for o in orbs), F(0)) for c in range(3)) == (0, 0, 0)


def test_the_windows_of_resolution() -> None:
    """Run 2407 (CRY-NEW-196): the four windows, body, frame, hour, tick, and the rings each leaves unaveraged."""
    from physics.data import codata
    from physics.modem.modulation import windows as Wn
    from physics.observer import si
    assert [r.ticks for r in Wn.RUNGS] == [120, 30, 10, 1]
    assert Wn.window_shows(30) == {"ring of three": False, "ring of five": False}
    assert Wn.window_shows(10) == {"ring of three": True, "ring of five": False}
    assert Wn.window_shows(1) == {"ring of three": True, "ring of five": True}
    m_p = si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV")
    assert Wn.energy_gev(1, m_p) == Wn.DAY * m_p
    assert Wn.energy_gev(Wn.DAY, m_p) == m_p
    from physics.math import kind as P
    u = next(tuple(p.root) for p in P.all_particles() if dictionary.name(p) == "u")
    assert Wn.colour_seen(u, 10) and not Wn.colour_seen(u, 30)
    try:
        Wn.window_shows(0)
    except ValueError:
        pass
    else:
        raise AssertionError("a window below one tick")


def test_the_three_hours_are_the_three_colours() -> None:
    """Run 2407: for every quark root the day's three hours show three different colours, one turned round into the
    next, adding to zero: a day is a red, a green and a blue hour."""
    from physics.math import kind as P
    from physics.modem.modulation import windows as Wn
    n = 0
    for p in P.all_particles():
        if dictionary.name(p) in ("Q", "u", "d", "u^c", "d^c", "Qbar"):
            h = Wn.hour_colours(tuple(p.root))
            turn = lambda c, s: tuple(c[(i - s) % 3] for i in range(3))
            assert len(set(h)) == 3 and any(h[1] == turn(h[0], s) and h[2] == turn(h[1], s) for s in (1, 2))
            assert all(sum(c[i] for c in h) == 0 for i in range(3))
            n += 1
    assert n == 150


def test_colour_is_the_carrier_of_three() -> None:
    """Run 2408 (CRY-NEW-197): the tick's carrier of three is a plane; a root's part on it has the squared length of
    its colour weight for all 240 roots, is zero exactly for the colourless, and one tick turns the colour by a third
    of a turn; the share of a root's length on it is 0, 1/3 (quarks, X) or 1 (gluons)."""
    from fractions import Fraction as F
    from physics.math import kind as P
    from physics.machine import tick
    from physics.modem import modulation as Mo
    from physics.modem.modulation import windows as Wn
    assert {d: Mo.rank(d) for d in (1, 2, 3, 5)} == {1: 1, 2: 1, 3: 2, 5: 4}
    w = tick.tick_matrix()

    def colour(r: tuple[int, ...]) -> tuple[F, ...]:
        f = P.particle(r).force[:3]
        m = F(sum(f), 3)
        return tuple(F(x) - m for x in f)

    shares = {}
    for p in P.all_particles():
        r = tuple(int(x) for x in p.root)
        c = colour(r)
        assert Mo.norm(Mo.piece(r, 3)) == sum(x * x for x in c)
        c1 = colour(tuple(int(x) for x in e8.act(w, r)))
        assert c == (0, 0, 0) or c1 in ((c[2], c[0], c[1]), (c[1], c[2], c[0]))
        shares.setdefault(dictionary.name(p), set()).add(Wn.colour_share(r))
    assert shares["gluon"] == {1} and shares["u"] == shares["d"] == {F(1, 3)} and shares["e"] == shares["W"] == {0}


def test_the_carriers_are_the_forces() -> None:
    """Run 2408 (CRY-NEW-197): the tick's carriers split E8's rank 8 as 1 + 1 + 2 + 4, and on all 240 roots
    |P_1 a|^2 = (6/5) Y^2 (the steady part, hypercharge), |P_2 a|^2 = 2 T3^2 (the carrier of two, weak isospin),
    |P_3 a|^2 = |colour|^2 (the carrier of three); the carrier of five, rank 4, holds the rest."""
    from fractions import Fraction as F
    from physics.math import kind as P
    from physics.modem import modulation as Mo
    for p in P.all_particles():
        r = tuple(int(x) for x in p.root)
        b = {d: Mo.norm(Mo.piece(r, d)) for d in (1, 2, 3, 5)}
        assert b[1] == F(6, 5) * F(p.Y) ** 2 and b[2] == 2 * F(p.T3) ** 2
        assert sum(b.values()) == 2


def main() -> int:
    for t in (test_the_twelve_carriers_are_the_twelve_steps_of_space,
              test_carriers_are_roots_of_e8_and_steps_are_roots_of_e12, test_the_dictionary_is_an_isometry_of_e12,
              test_two_frames_each_hold_one_motion_still, test_the_window_curve_in_the_copies_frame,
              test_colour_shows_below_the_day_and_never_in_a_nucleon,
              test_the_windows_of_resolution,
              test_the_three_hours_are_the_three_colours,
              test_colour_is_the_carrier_of_three,
              test_the_carriers_are_the_forces):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
