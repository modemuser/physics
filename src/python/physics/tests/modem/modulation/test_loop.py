"""The loop (physics.modem.modulation.loop): the engine steps tick by tick, readers close once a window."""
from __future__ import annotations

import sys
from fractions import Fraction as F

from physics.observer import dictionary as L
from physics.observer import properties
from physics.math import kind as P
from physics.modem.modulation import loop as Lp
from physics.machine import tick
from physics.modem.screen import raster_meetings as MP

SLOW: list[str] = []


def test_a_day_brings_every_root_back() -> None:
    """w^30 = 1: after a day of the loop every root is itself again."""
    roots = [tuple(int(x) for x in p.root) for p in P.all_particles()]
    e = Lp.Roots(roots)
    Lp.Loop(e).run(tick.DAY)
    assert e.roots == roots and e.t == tick.DAY


def test_the_readers_close_once_a_window() -> None:
    """Over a year: 120 tick readings, 12 hour readings, 4 day readings, 1 year reading, at the window's last tick."""
    g = next(tuple(int(x) for x in p.root) for p in P.all_particles() if L.name(p) == "gluon")
    out = properties.colour_by_window([g])
    assert [len(out[n]) for n in ("tick", "hour", "day", "year")] == [120, 12, 4, 1]
    assert [t for t, _ in out["hour"]][:3] == [10, 20, 30] and out["year"][0][0] == 120


def test_a_quark_shows_colour_by_the_hour_and_none_by_the_day() -> None:
    """Run 2407 through the loop: a quark's colour averaged over an hour is never nought, and the three hours of a
    day turn round by a third of a turn and add to nought; over a day and a year it is nought."""
    for name in ("u", "d", "u^c", "Q"):
        q = next(tuple(int(x) for x in p.root) for p in P.all_particles() if L.name(p) == name)
        out = properties.colour_by_window([q])
        hours = [v for _, v in out["hour"]]
        assert all(v != (0, 0) for v in hours)
        for k in range(0, 12, 3):
            h = hours[k:k + 3]
            assert tuple(sum(c[i] for c in h) for i in range(2)) == (0, 0)
        assert all(v == (0, 0) for _, v in out["day"]) and out["year"][0][1] == (0, 0)


def test_a_nucleon_is_colourless_at_every_tick() -> None:
    """Run 2407 through the loop: the proton root's quark triples are colourless at every tick."""
    from physics.observer.nuclei import seesaws as S
    proton = S.proton(S.all_slots()[0])
    coloured = [x for x in P.all_particles() if L.name(x) != "gluon" and properties.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(x.root) for x in coloured if x.charge == F(2, 3)]
    down = [tuple(x.root) for x in coloured if x.charge == F(-1, 3)]
    triple = next((a, b, c) for a in up for b in up if b > a for c in down
                  if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton))
    out = properties.colour_by_window(triple, ticks=tick.DAY)
    assert all(v == (0, 0) for _, v in out["tick"])


def test_windows_are_whole_ticks() -> None:
    """A window below one tick, or a fractional run, is refused."""
    for bad in (lambda: Lp.Loop(Lp.Roots([]), [Lp.Mean("x", 0)]), lambda: Lp.Loop(Lp.Roots([])).run(F(1, 2))):
        try:
            bad()
        except AssertionError:
            continue
        raise AssertionError("accepted a window or a run that is not whole ticks")


def test_the_raster_runs_in_the_loop() -> None:
    """The raster (modem.screen.raster, the hop along the four links) is an engine of the loop: three quark roots on one pixel
    read the same colour hour by hour as the same roots ticking at no place (the hop moves places, not roots)."""
    from physics.math import e8
    qs = [next(tuple(int(x) for x in p.root) for p in P.all_particles() if L.name(p) == n) for n in ("u", "u^c", "d")]
    pl = MP.Raster(L=32)
    pl.add([[16, 16]] * 3, [e8.INDEX[q] for q in qs])
    a = Lp.Loop(pl, [Lp.Mean("hour", Lp.HOUR, f=properties.raster_colour)]).run(tick.DAY)
    b = Lp.Loop(Lp.Roots(qs), [Lp.Mean("hour", Lp.HOUR, f=properties.colour)]).run(tick.DAY)
    assert a.reading("hour") == b.reading("hour") and pl.t == tick.DAY


def test_meetings_on_one_pixel_do_not_hold_a_nucleon() -> None:
    """Run 2409 (CRY-NEW-198), a failed prediction kept as a test: three quark roots summing to the proton root, on
    three neighbouring pixels of the raster, fly apart under every meeting rule (none, reflect, pass, fuse): the spread
    on the four links is 60 after a year and 240 after four, 15 link steps a day. Meetings act only on one pixel, and
    once apart the three never meet again."""
    import numpy as np
    from physics.math import e8
    from physics.observer.nuclei import seesaws as S
    proton = S.proton(S.all_slots()[0])
    col = [x for x in P.all_particles() if L.name(x) != "gluon" and properties.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(x.root) for x in col if x.charge == F(2, 3)]
    dn = [tuple(x.root) for x in col if x.charge == F(-1, 3)]
    t3 = next((a, b, c) for a in up for b in up if b > a for c in dn
              if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton))

    def spread(pl: MP.Raster) -> int:
        c = pl.places().astype(int)
        return max(int(np.abs(c[i] - c[j]).sum()) for i in range(3) for j in range(i + 1, 3))

    for meet in (False, True, "pass", "fuse"):
        pl = MP.Raster(L=512)
        pl.add([[256, 256], [257, 256], [256, 257]], [e8.INDEX[q] for q in t3])
        pl.meet = meet
        lp = Lp.Loop(pl, [Lp.Snapshot("spread", Lp.YEAR, f=spread)]).run(4 * Lp.YEAR)
        s = [v for _, v in lp.reading("spread")]
        assert abs(s[0] - 60) <= 2 and abs(s[-1] - 240) <= 2, (meet, s)


def _proton_triples() -> list[tuple[tuple[int, ...], ...]]:
    from physics.observer.nuclei import seesaws as S
    proton = S.proton(S.all_slots()[0])
    col = [x for x in P.all_particles() if L.name(x) != "gluon" and properties.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(int(v) for v in x.root) for x in col if x.charge == F(2, 3)]
    dn = [tuple(int(v) for v in x.root) for x in col if x.charge == F(-1, 3)]
    return [(a, b, c) for a in up for b in up if b > a for c in dn
            if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton)]


def test_on_the_holons_the_left_handed_proton_moves_as_one() -> None:
    """Run 2409 (CRY-NEW-199): chronons crossing their own edges on E8's lattice (modem.screen.quasicrystal.Holons). Of the 90 quark
    triples summing to the proton root, exactly the 18 Q Q Q (three left-handed quarks, Y = 1/6 each) are back
    together at the end of every day, under each of the three crossing rules; the 72 others (Q d u, X u u) part. With
    crossing on every tick a day's move is 30 P_1 alpha, the steady part (hypercharge)."""
    from collections import Counter
    from physics.modem.screen import quasicrystal as H
    from physics.modem import modulation as Mo
    names = {tuple(int(v) for v in x.root): L.name(x) for x in P.all_particles()}
    trip = _proton_triples()
    for rule in H.Holons.RULES:
        together = []
        for t3 in trip:
            net = H.Holons(t3, rule=rule)
            lp = Lp.Loop(net, [Lp.Snapshot("spread", Lp.DAY, f=lambda e: e.spread())]).run(2 * Lp.DAY)
            if all(v == 0 for _, v in lp.reading("spread")):
                together.append(t3)
        assert Counter(tuple(sorted(names[q] for q in t3)) for t3 in together) == Counter({("Q", "Q", "Q"): 18}), rule
    u = next(tuple(int(v) for v in x.root) for x in P.all_particles() if L.name(x) == "u")
    net = H.Holons([u], rule="every")
    net.step(Lp.DAY)
    assert net.x[0] == tuple(30 * v for v in Mo.piece(u, 1))


def test_meetings_on_the_holons_do_not_hold_the_mixed_triples() -> None:
    """Run 2410 (CRY-NEW-203): meetings on the screen (modem.screen.quasicrystal_meetings.Holons, meet = reflect or pass, on one holon or
    across an edge) hold none of the 72 mixed-hand proton triples (Q d u, X u u); across an edge they fire, they do
    not bind. One setting is tested here, the one with most meetings in the run (edge, reflect, signed)."""
    from physics.modem.screen import quasicrystal_meetings as HM
    names = {tuple(int(v) for v in x.root): L.name(x) for x in P.all_particles()}
    mixed = [t for t in _proton_triples() if tuple(sorted(names[q] for q in t)) != ("Q", "Q", "Q")]
    assert len(mixed) == 72
    held, met = 0, 0
    for t3 in mixed:
        net = HM.Holons(t3, rule="signed", meet="reflect", where="edge")
        lp = Lp.Loop(net, [Lp.Snapshot("s", Lp.DAY, f=lambda e: e.spread())]).run(4 * Lp.YEAR)
        s = [v for _, v in lp.reading("s")]
        held += s[-1] <= max(s[:4])
        met += net.met
    assert held == 0 and met > 0


def test_the_lattices_own_window_is_a_regular_decagon_and_every_shown_holon_shows_two_of_each_pentagon() -> None:
    """Run 2272 (CRY-NEW-56): the window A4's Voronoi cell casts on V(5,2) is a regular decagon of circumradius 1.0233
    and area 3.0777 (no radius put in). Shown holons, uniform in it: every one shows at least two of the five
    chronons' ends and two of their opposites', and (2, 2) is the commonest ring, about 0.237 of them."""
    import math
    from physics.modem.screen import quasicrystal as H
    W = H.window()
    radii = [math.hypot(x, y) for x, y in W]
    assert len(W) == 10 and max(radii) - min(radii) < 1e-9 and abs(radii[0] - 1.0233) < 1e-4
    assert abs(H.area(W) - 3.0777) < 1e-4
    rings = H.ring_shares(n=20_000)
    assert min(a for a, _ in rings) == 2 and min(b for _, b in rings) == 2
    assert max(rings, key=lambda k: rings[k]) == (2, 2) and abs(rings[(2, 2)] - 0.237) < 0.01


def test_the_electrons_mass_loops_are_shown_on_a_share_of_order_one() -> None:
    """Run 2272 (CRY-NEW-57): the electron's shortest mass loops (run 2271), x -> x + e_L -> ... -> x, 30 of one link
    and 240 of two, are shown (every holon they pass shown) on 0.37 to 0.75 and 0.17 to 0.75 of the shown holons. Two
    holons whose hidden parts lie further apart than the window is wide are never shown together."""
    from physics.modem.screen import quasicrystal as H
    from physics.modem import screen
    W = H.window()
    shares: dict[int, list[float]] = {1: [], 2: []}
    for lp in H.loops():
        shares[lp["L"]].append(H.shown_share(lp["offsets"], W))
    assert (len(shares[1]), len(shares[2])) == (30, 240)
    assert 0.37 < min(shares[1]) and max(shares[1]) < 0.76
    assert 0.17 < min(shares[2]) and max(shares[2]) < 0.76
    far = tuple(4 * v for v in screen.five_chi()[0])
    assert H.shown_share([far]) == 0.0


def main() -> int:
    for t in (test_a_day_brings_every_root_back, test_the_readers_close_once_a_window,
              test_a_quark_shows_colour_by_the_hour_and_none_by_the_day, test_a_nucleon_is_colourless_at_every_tick,
              test_windows_are_whole_ticks, test_the_raster_runs_in_the_loop,
              test_meetings_on_one_pixel_do_not_hold_a_nucleon, test_on_the_holons_the_left_handed_proton_moves_as_one,
              test_meetings_on_the_holons_do_not_hold_the_mixed_triples,
              test_the_lattices_own_window_is_a_regular_decagon_and_every_shown_holon_shows_two_of_each_pentagon,
              test_the_electrons_mass_loops_are_shown_on_a_share_of_order_one):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
