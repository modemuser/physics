"""The chronons (modem.screen.chronons, E12's tick) as a ladder: antimatter, the arrow, then bodies added the way nature adds them.
Run 2411 on the old chronons (the walk in E8 on the screen); rerun on E12's tick on 14 Dec (run 2426), when the old
chronons was retired; since run 2428 the places are the modem's (modem.screen.places): a place moves by the summed bit of what is
at it, and the chronons keeps none."""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.math import e8, kind as P
from physics.math.e8 import Root
from physics.modem.modulation import loop as Lp
from physics.machine import tick
from physics.math.e8 import orbits
from physics.math.e8 import coxeter
from physics.modem.screen import chronons as chronons
from physics.modem.stack import links as L
from physics.modem.screen.places import Places
from physics.observer.nuclei import seesaws as S
from physics.observer import dictionary

ROOTS = [Root(r) for r in e8.ROOTS]
NAME = {r: dictionary.name(P.particle(r)) for r in ROOTS}
SLOTS = S.all_slots()
K0 = SLOTS[0]
REVERSED = tuple(reversed(tick.STANDARD_ORDER))
SPAN = Lp.YEAR                       # a year: the day and the link order realign
# a year run back visits the links in the mirror of the order: L(SPAN - 1 - s) = MIRROR_LINKS[L(s)] (0 <-> 2, 1 <-> 3
# under the balanced order; under 't mod 4' it was 0 <-> 3, 1 <-> 2 over a year, 0 <-> 1, 2 <-> 3 over a day)
MIRROR_LINKS = tuple(L.link(SPAN - 1 - next(s for s in range(SPAN) if L.link(s) == j)) for j in range(4))
assert all(L.link(SPAN - 1 - s) == MIRROR_LINKS[L.link(s)] for s in range(SPAN))


def triples(which: str) -> tuple[tuple[Root, Root, Root], ...]:
    """The quark triples of the proton or neutron root on slot K0 (observer.nuclei.seesaws.quark_triples)."""
    return S.quark_triples(K0, which)


def _mirror(c) -> tuple[int, ...]:
    return tuple(c[j] for j in MIRROR_LINKS)


def _new(meeting: str = "annihilate", order: tuple[int, ...] = tick.STANDARD_ORDER) -> Places:
    return Places(chronons.Chronons(meeting=meeting, order=order))


# ---------------------------------------------------------------- rung 0: the arrow


def test_the_ring_tables_are_the_tick_matrix_on_every_root() -> None:
    """The chronons read the tick from its ring tables, built once per tick (chronon._ring_tables) and shared by every
    chronons: for the standard order and two others, on all 240 roots, next is w a, prev is w^-1 a and the bit is
    <w a, theta>, each from the matrix; w w^-1 = 1; and a second chronons of one order holds the same tables."""
    G, theta = np.array(e8.CARTAN, dtype=np.int64), np.array(e8.THETA, dtype=np.int64)
    for order in (tick.STANDARD_ORDER, coxeter.all_orders()[0], coxeter.all_orders()[-1]):
        a, b = chronons.Chronons(order=order), chronons.Chronons(order=order)
        assert a._next is b._next and a._bitof is b._bitof
        w = tick.tick_matrix(order)
        assert np.array_equal(w @ a.w_inv, np.eye(8, dtype=np.int64))
        for r in e8.ROOTS:
            v = np.array(r, dtype=np.int64)
            assert a._next[Root(r)] == Root(int(x) for x in w @ v)
            assert a._prev[Root(r)] == Root(int(x) for x in a.w_inv @ v)
            assert a._bitof[Root(r)] == int((w @ v) @ G @ theta)

def test_the_chronons_runs_back_exactly() -> None:
    """A proton (three quarks) and an electron run a year forward and a year back return to where they started: the
    step is one-to-one; the loop's direction is only its count of ticks and its readers' records."""
    w = _new()
    w.add(triples("p")[0], tag="p")
    w.add([S.electron(K0)], at=(1, 0, 0, 0), tag="e")
    start = [list(p.c) for p in w.places]
    roots = [c.root for c in w.chronons.chronons]
    w.step(Lp.YEAR)
    assert [list(p.c) for p in w.places] != start
    w.unstep(Lp.YEAR)
    assert [list(p.c) for p in w.places] == start and w.t == 0 and [c.root for c in w.chronons.chronons] == roots


def test_running_back_is_the_other_hand_running_forward() -> None:
    """Each reflection is its own inverse, so w^-1 is the tick's reflections in the reverse order."""
    w, wr = tick.tick_matrix(), tick.tick_matrix(REVERSED)
    assert np.array_equal(wr @ w, np.eye(8, dtype=np.int64))


def test_backward_is_the_antiparticle_forward_in_the_mirror_hand() -> None:
    """CPT on E12's tick: on all 240 roots, a chronon a run back for a year visits exactly the places that -w a_end
    visits forward for a year with the reflections in the reverse order and the links mirrored (MIRROR_LINKS).
    Time reversal = charge conjugation x the reversed hand x the mirrored links. And -a forward lands at minus a's place."""
    w = tick.tick_matrix()
    for a in ROOTS:
        b = _new()
        b.add([a])
        b.step(SPAN)
        c_end, a_end = tuple(b.places[0].c), b.chronons.chronons[0].root
        back = []
        for _ in range(SPAN):
            b.unstep(1)
            back.append(tuple(b.places[0].c))
        m = _new(order=REVERSED)
        m.add([-Root(int(v) for v in w @ np.array(a_end, dtype=np.int64))], at=_mirror(c_end))
        fwd = []
        for _ in range(SPAN):
            m.step(1)
            fwd.append(_mirror(m.places[0].c))
        assert fwd == back, a
        f = _new()
        f.add([-a])
        f.step(SPAN)
        assert tuple(f.places[0].c) == tuple(-v for v in c_end)


# ---------------------------------------------------------------- rungs 1 to 4: antimatter

def test_a_chronon_and_its_opposite_annihilate_where_they_meet() -> None:
    """Placed to meet at tick 7 (the opposite one 2 sum_(s<7) g_s n_L(s) away, L the modem's link order), every one of
    the 240 pairs annihilates at its first meeting, exactly once: 104 at tick 7, the rest earlier (54, 30, 20, 18, 8,
    6 at ticks 6 to 1; under 't mod 4': 106, then 52, 32, 20, 12, 10, 8). The positron's root is the proton's, Lbar."""
    wd = chronons.Chronons()
    first = Counter()
    for a in ROOTS:
        d = [0, 0, 0, 0]
        for s in range(7):
            d[L.link(s)] += 2 * wd.bit(Root(int(v) for v in np.linalg.matrix_power(wd.w, s) @ np.array(a, dtype=np.int64)))
        w = _new()
        w.add([a], tag="+")
        w.add([-a], at=tuple(d), tag="-")
        w.step(10)
        assert len(w.chronons.events) == 1 and not w.chronons.alive and not w.live
        first[w.chronons.events[0][0]] += 1
    assert first == Counter({7: 104, 6: 54, 5: 30, 4: 20, 3: 18, 2: 8, 1: 6})
    assert NAME[Root(S.proton(K0))] == "Lbar" and P.particle(S.proton(K0)).charge == 1


def test_a_proton_and_an_electron_never_annihilate() -> None:
    """No quark of any of the 90 proton triples is the opposite of any of the ten electrons: hydrogen never
    annihilates."""
    assert all(q != -Root(S.electron(k)) for t in triples("p") for q in t for k in SLOTS)
    w = _new()
    w.add(triples("p")[0], tag="p")
    w.add([S.electron(K0)], tag="e")
    w.step(2 * Lp.YEAR)
    assert w.chronons.events == []


def test_a_proton_and_an_antiproton_sent_to_one_place() -> None:
    """The failure on antimatter's side: of the 8100 pairs of a proton triple and an antiproton triple sent to one place,
    over a year none meets. Each moves as its whole root, the proton (-9, 6, -9, 6) a period and the antiproton the
    opposite, so they part at once and stay two places. (With a place for each chronon, until run 2428, 381 pairs
    lost a pair of quarks; on the old chronons 90 annihilated whole.) Nothing yet draws them together."""
    count = Counter()
    for t1 in triples("p"):
        for t2 in triples("p"):
            w = _new()
            w.add(t1, tag="p")
            w.add([-q for q in t2], tag="pbar")
            w.step(Lp.YEAR)
            count[(len(w.chronons.events), len(w.live))] += 1
    assert count == Counter({(0, 2): 8100})


def test_the_tick_never_turns_a_quark_into_a_lepton() -> None:
    """The tick keeps the name of every one of the 240 roots, so no chronon of a proton ever becomes a lepton: in the
    chronons a proton does not decay (measured lifetime above 1e34 years, from memory, a guide)."""
    w = tick.tick_matrix()
    assert all(NAME[Root(int(v) for v in w @ np.array(a, dtype=np.int64))] == NAME[a] for a in ROOTS)


# ---------------------------------------------------------------- rungs 5 and 6: bodies, and antimatter apart

def test_the_proton_holds_and_the_electron_leaves() -> None:
    """A Q Q Q proton and its electron (on a slot sharing one index, p + e a ring root) sent to one place as two bodies:
    the proton holds as one place at (-3, -3, -3, -3) y after y years, the electron at (3, 3, 3, 3) y: one point of
    space, parting along time only (under 't mod 4' until run 2436 the electron left in space: (-18, 12, -18, 12) y
    and (18, -12, 18, -12) y). No meeting. (With a place for each chronon, until run 2428, the proton's quarks parted too.) As one body, hydrogen
    stays at rest (tests/modem/screen/test_places.py); what binds the electron when it comes as its own body is open."""
    k_h = next(k for k in SLOTS if len(k & K0) == 1)
    assert NAME[Root(S.proton(K0)) + Root(S.electron(k_h))] == "ring"
    qqq = [t for t in triples("p") if all(NAME[q] == "Q" for q in t)]
    assert len(qqq) == 18
    w = _new()
    w.add(qqq[0], tag="p")
    w.add([S.electron(k_h)], tag="e")
    for y in range(1, 4):
        w.step(Lp.YEAR)
        assert w.points("p") == [(-3 * y,) * 4]
        assert w.points("e") == [(3 * y,) * 4]
    assert w.chronons.events == []


def test_antimatter_started_apart_never_meets() -> None:
    """A proton triple and its exact antiproton sent one step apart (20 offsets of -1, 0, 1 on the links, the first 10
    triples, four years): no pair ever meets. They drift apart by their opposite hypercharges."""
    offsets = [o for o in np.ndindex(3, 3, 3, 3) if any(x != 1 for x in o)][:20]
    met = Counter()
    for t in triples("p")[:10]:
        for o in offsets:
            w = _new()
            w.add(t, tag="p")
            w.add([-q for q in t], at=tuple(int(x) - 1 for x in o), tag="pbar")
            w.step(4 * Lp.YEAR)
            met[len(w.chronons.events)] += 1
    assert met == Counter({0: 200})



def test_the_tick_is_a_permutation_of_the_roots_in_its_rings() -> None:
    """The chronons' tick tables (run 2445) are the matrix's action on the 240 roots: a permutation whose cycles are the
    tick's rings (orbits(tick_matrix()): 23 rings, lengths 15 x 6, 5 x 6, 10 x 4, 30 x 2, 6 x 2, 3 x 2, 2 x 1), its inverse the
    back table, and the bit table <w a, theta> on each root."""
    import numpy as np
    w = chronons.Chronons()
    seen, rings = set(), []
    for r in e8.ROOTS:
        r = Root(r)
        assert w._next[r] == Root(int(v) for v in w.w @ np.array(r)) and w._prev[w._next[r]] == r
        assert w._bitof[r] == int(np.array(e8.THETA) @ np.array(e8.CARTAN) @ w.w @ np.array(r))
        if r in seen:
            continue
        ring, x = [], r
        while x not in seen:
            seen.add(x); ring.append(x); x = w._next[x]
        rings.append(len(ring))
    assert sorted(rings) == sorted(len(r) for r in orbits(tick.tick_matrix()))


def main() -> int:
    tests = [v for k, v in globals().items() if k.startswith("test_")]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
