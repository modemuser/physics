"""The loop (physics.modem.modulation.loop): the engine steps tick by tick, readers close once a window."""
from __future__ import annotations

import sys
from fractions import Fraction as F

from physics.observer import dictionary as L
from physics.math import kind as P
from physics.modem.modulation import loop as Lp
from physics.machine import tick
from physics.modem.screen import raster_meetings as MP
from physics.tests.targets import expected_failure, run_module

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
    out = L.colour_by_window([g])
    assert [len(out[n]) for n in ("tick", "hour", "day", "year")] == [120, 12, 4, 1]
    assert [t for t, _ in out["hour"]][:3] == [10, 20, 30] and out["year"][0][0] == 120


def test_a_quark_shows_colour_by_the_hour_and_none_by_the_day() -> None:
    """Run 2407 through the loop: every coloured non-gluon root (all 162 roots of Q, Qbar, u, u^c, d, d^c, X) shows
    nonzero colour averaged over an hour, and the three hours of a day turn round by a third of a turn and add to
    nought; over a day and a year it is nought."""
    quarks = [tuple(int(x) for x in p.root) for p in P.all_particles()
              if L.name(p) != "gluon" and L.hour_pair(tuple(p.root)) != (0, 0)]
    assert len(quarks) == 162
    for q in quarks:
        out = L.colour_by_window([q])
        hours = [v for _, v in out["hour"]]
        assert all(v != (0, 0) for v in hours)
        for k in range(0, 12, 3):
            h = hours[k:k + 3]
            assert tuple(sum(c[i] for c in h) for i in range(2)) == (0, 0)
        assert all(v == (0, 0) for _, v in out["day"]) and out["year"][0][1] == (0, 0)


def test_a_nucleon_is_colourless_at_every_tick() -> None:
    """Run 2407 through the loop: all 90 quark triples summing to each of the 10 proton slots are colourless at every
    tick."""
    from physics.observer.nuclei import seesaws as S
    coloured = [x for x in P.all_particles() if L.name(x) != "gluon" and L.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(int(v) for v in x.root) for x in coloured if x.charge == F(2, 3)]
    dn = [tuple(int(v) for v in x.root) for x in coloured if x.charge == F(-1, 3)]
    for slot in S.all_slots():
        proton = tuple(int(v) for v in S.proton(slot))
        triples = [(a, b, c) for a in up for b in up if b > a for c in dn
                   if tuple(x + y + z for x, y, z in zip(a, b, c)) == proton]
        assert len(triples) == 90
        for triple in triples:
            out = L.colour_by_window(triple, ticks=tick.DAY)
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
    a = Lp.Loop(pl, [Lp.Mean("hour", Lp.HOUR, f=L.raster_colour)]).run(tick.DAY)
    b = Lp.Loop(Lp.Roots(qs), [Lp.Mean("hour", Lp.HOUR, f=L.colour)]).run(tick.DAY)
    assert a.reading("hour") == b.reading("hour") and pl.t == tick.DAY


@expected_failure("one-pixel raster meetings act only when two share a pixel: three proton quarks on neighbouring "
                  "pixels part to spread [60, 120, 180, 240] over four years under none, reflect, pass, and fuse; no "
                  "neighbour interaction holds them")
def test_target_raster_meetings_hold_a_nucleon() -> None:
    """Target (Gell-Mann 1964; Zweig 1964; PDG: quark confinement): three quark roots summing to the proton root,
    started on three neighbouring pixels of the raster, stay bound as one nucleon (final spread at most 2) under at
    least one of the raster's one-pixel meeting rules."""
    import numpy as np
    from physics.math import e8
    from physics.observer.nuclei import seesaws as S
    proton = S.proton(S.all_slots()[0])
    col = [x for x in P.all_particles() if L.name(x) != "gluon" and L.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(x.root) for x in col if x.charge == F(2, 3)]
    dn = [tuple(x.root) for x in col if x.charge == F(-1, 3)]
    t3 = next((a, b, c) for a in up for b in up if b > a for c in dn
              if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton))

    def spread(pl: MP.Raster) -> int:
        c = pl.places().astype(int)
        return max(int(np.abs(c[i] - c[j]).sum()) for i in range(3) for j in range(i + 1, 3))

    held = 0
    for meet in (False, True, "pass", "fuse"):
        pl = MP.Raster(L=512)
        pl.add([[256, 256], [257, 256], [256, 257]], [e8.INDEX[q] for q in t3])
        pl.meet = meet
        lp = Lp.Loop(pl, [Lp.Snapshot("spread", Lp.YEAR, f=spread)]).run(4 * Lp.YEAR)
        s = [v for _, v in lp.reading("spread")]
        held += s[-1] <= 2
    assert held > 0


def _proton_triples() -> list[tuple[tuple[int, ...], ...]]:
    from physics.observer.nuclei import seesaws as S
    proton = S.proton(S.all_slots()[0])
    col = [x for x in P.all_particles() if L.name(x) != "gluon" and L.hour_pair(tuple(x.root)) != (0, 0)]
    up = [tuple(int(v) for v in x.root) for x in col if x.charge == F(2, 3)]
    dn = [tuple(int(v) for v in x.root) for x in col if x.charge == F(-1, 3)]
    return [(a, b, c) for a in up for b in up if b > a for c in dn
            if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton)]


def test_on_the_holons_the_left_handed_proton_moves_as_one() -> None:
    """Run 2409 (ONE-199): chronons crossing their own edges on E8's lattice (modem.screen.quasicrystal.Holons). Of the 90 quark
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


@expected_failure("on the screen's lattice (edge, reflect, signed: 96 meetings across the 72 mixed-hand triples over four "
                  "years) 0 of 72 mixed-hand proton triples (66 Q d u, 6 X u u) hold; different hypercharges part them "
                  "within a day before edge meetings can bind them")
def test_target_meetings_on_the_holons_hold_mixed_proton_triples() -> None:
    """Target (PDG; Standard Model u u d proton): meetings on the screen's lattice (modem.screen.quasicrystal_meetings.Holons,
    edge, reflect, signed) hold at least one of the 72 mixed-hand quark triples (Q d u, X u u) summing to the proton
    root over four years."""
    from physics.modem.screen import quasicrystal_meetings as HM
    names = {tuple(int(v) for v in x.root): L.name(x) for x in P.all_particles()}
    mixed = [t for t in _proton_triples() if tuple(sorted(names[q] for q in t)) != ("Q", "Q", "Q")]
    assert len(mixed) == 72
    held = 0
    for t3 in mixed:
        net = HM.Holons(t3, rule="signed", meet="reflect", where="edge")
        lp = Lp.Loop(net, [Lp.Snapshot("s", Lp.DAY, f=lambda e: e.spread())]).run(4 * Lp.YEAR)
        s = [v for _, v in lp.reading("s")]
        held += s[-1] <= max(s[:4])
    assert held > 0


def test_the_lattices_own_window_is_a_regular_decagon_and_every_shown_holon_shows_two_of_each_pentagon() -> None:
    """Run 2272 (ONE-056): the five chi project onto V(5,2) to a regular pentagon of radius sqrt(2/5). The 30
    Voronoi corners are sums of 1..4 of them; the outer 10 vertices are sums of two adjacent (and complementary three
    consecutive) chi, giving a regular decagon of circumradius R = 2 cos(pi/5) sqrt(2/5) = phi sqrt(2/5) and area
    5 R^2 sin(pi/5) = 2 phi^2 sin(pi/5) (no radius put in). Shown holons (Monte Carlo n = 20_000, seed = 0): every one
    shows at least two of the five chronons' ends and two of their opposites', and (2, 2) is the commonest ring,
    about 0.237."""
    import math
    from physics.math import alphabet
    from physics.modem.screen import quasicrystal as H
    W = H.window()
    phi = alphabet.phi()
    half_turn = alphabet.half_turn()
    r_exact = 2 * math.cos(half_turn / 5) * math.sqrt(2 / 5)
    area_exact = 5 * r_exact ** 2 * math.sin(half_turn / 5)
    assert abs(r_exact - phi * math.sqrt(2 / 5)) < 1e-12
    assert abs(area_exact - 2 * phi ** 2 * math.sin(half_turn / 5)) < 1e-12
    radii = [math.hypot(x, y) for x, y in W]
    assert len(W) == 10 and max(radii) - min(radii) < 1e-9 and abs(radii[0] - r_exact) < 1e-9
    assert abs(H.area(W) - area_exact) < 1e-9
    rings = H.ring_shares(n=20_000)
    assert min(a for a, _ in rings) == 2 and min(b for _, b in rings) == 2
    assert max(rings, key=lambda k: rings[k]) == (2, 2) and abs(rings[(2, 2)] - 0.237) < 0.01


def test_the_electrons_mass_loops_are_shown_on_a_share_of_order_one() -> None:
    """Run 2272 (ONE-057): the electron's shortest mass loops (run 2271), x -> x + e_L -> ... -> x, 30 of one link
    and 240 of two, are shown (every holon they pass shown) on exact golden-ratio shares of order one:
    L = 1 spans [3/(5 phi), 1 - 2/(5 phi)], L = 2 spans [3/(5 phi) - 1/5, 1 - 2/(5 phi)]. Two holons whose hidden
    parts lie further apart than the window is wide are never shown together."""
    from physics.math import alphabet
    from physics.modem.screen import quasicrystal as H
    from physics.modem import screen
    W = H.window()
    phi = alphabet.phi()
    shares: dict[int, list[float]] = {1: [], 2: []}
    for lp in H.loops():
        shares[lp["L"]].append(H.shown_share(lp["offsets"], W))
    assert (len(shares[1]), len(shares[2])) == (30, 240)
    lo1, lo2, hi = 3 / (5 * phi), 3 / (5 * phi) - 1 / 5, 1 - 2 / (5 * phi)
    assert abs(min(shares[1]) - lo1) < 1e-9 and abs(max(shares[1]) - hi) < 1e-9
    assert abs(min(shares[2]) - lo2) < 1e-9 and abs(max(shares[2]) - hi) < 1e-9
    assert 0 < lo2 < lo1 < hi < 1
    far = tuple(4 * v for v in screen.five_chi()[0])
    assert H.shown_share([far]) == 0.0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
