"""The world (machine.world) as a ladder: antimatter, the arrow, then bodies added the way nature adds them (run 2411)."""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import numpy as np

from physics import e8, labels as L, particles as P
from physics.e8 import Root
from physics.machine import loop as Lp, tick, world
from physics.nuclei import seesaws as S

ROOTS = [Root(r) for r in e8.ROOTS]
NAME = {r: P.particle(r).name for r in ROOTS}
SLOTS = S.all_slots()
K0 = SLOTS[0]
REVERSED = tuple(reversed(tick.STANDARD_ORDER))


@lru_cache(maxsize=None)
def triples(which: str) -> tuple[tuple[Root, Root, Root], ...]:
    """The quark triples of the proton root (charges 2/3, 2/3, -1/3) or the neutron root (2/3, -1/3, -1/3) on slot K0."""
    target, charges = {"p": (S.proton(K0), (F(2, 3), F(2, 3), F(-1, 3))),
                       "n": (S.neutron(K0), (F(2, 3), F(-1, 3), F(-1, 3)))}[which]
    col = [Root(x.root) for x in P.all_particles() if x.name != "gluon" and L.hour_pair(tuple(x.root)) != (0, 0)]
    a_s, b_s, c_s = ([r for r in col if P.particle(r).charge == q] for q in charges)
    found = {tuple(sorted((a, b, c))) for a in a_s for b in b_s for c in c_s
             if len({a, b, c}) == 3 and a + b + c == Root(target)}
    return tuple(sorted(found))


# ---------------------------------------------------------------- rung 0: the arrow

def test_the_world_runs_back_exactly() -> None:
    """A proton and an electron run a year forward and a year back return to where they started: the step is
    one-to-one; the loop's direction is only its count of ticks and its readers' records."""
    w = world.World()
    w.add(triples("p")[0], tag="p")
    w.add([S.electron(K0)], tag="e")
    start = [c.x for c in w.chronons]
    w.step(Lp.YEAR)
    assert [c.x for c in w.chronons] != start
    w.unstep(Lp.YEAR)
    assert [c.x for c in w.chronons] == start and w.t == 0


def test_running_back_is_the_other_hand_running_forward() -> None:
    """Each reflection is its own inverse, so W^-1 is the tick's reflections in the reverse order."""
    W, Wr = tick.tick_matrix(), tick.tick_matrix(REVERSED)
    assert np.array_equal(Wr @ W, np.eye(8, dtype=np.int64))


def test_backward_is_the_antiparticle_forward_in_the_mirror_hand() -> None:
    """Run 2411 (CRY-NEW-204), CPT in the machine: on all 240 roots, a chronon run backward for a day walks exactly the
    holons that its opposite, -W^-1 of its root, walks forward for a day when the tick's reflections act in the reverse
    order. Time reversal = charge conjugation x the reversed hand. And a day of -a forward moves as a day of a back."""
    Wr = tick.tick_matrix(REVERSED)
    for a in ROOTS:
        b = world.World()
        b.add([a])
        b.step(Lp.DAY)
        x_end, a_end = b.chronons[0].x, b.chronons[0].root
        back = []
        for _ in range(Lp.DAY):
            b.unstep(1)
            back.append(b.chronons[0].x)
        m = world.World(order=REVERSED)
        m.add([-Root(int(v) for v in Wr @ np.array(a_end, dtype=np.int64))], at=x_end)
        fwd = []
        for _ in range(Lp.DAY):
            m.step(1)
            fwd.append(m.chronons[0].x)
        assert fwd == back, a
        f = world.World()
        f.add([-a])
        f.step(Lp.DAY)
        assert f.chronons[0].x == tuple(-v for v in x_end)


# ---------------------------------------------------------------- rungs 1 to 4: antimatter

def test_a_chronon_and_its_opposite_annihilate_where_they_meet() -> None:
    """Placed to meet at tick 7 (the opposite one 2 sum_(s<7) W^s a away), every one of the 240 pairs annihilates at its
    first meeting: 212 at tick 7, 28 earlier (8 at tick 1, 20 at tick 2). The positron's root is the proton's, Lbar."""
    W = tick.tick_matrix()
    first = Counter()
    for a in ROOTS:
        d = 2 * sum(np.linalg.matrix_power(W, s) @ np.array(a, dtype=np.int64) for s in range(7))
        w = world.World()
        w.add([a], tag="+")
        w.add([-a], at=tuple(int(v) for v in d), tag="-")
        w.step(10)
        assert len(w.annihilations) == 1 and not w.chronons
        first[w.annihilations[0][0]] += 1
    assert first == Counter({7: 212, 2: 20, 1: 8})
    assert NAME[Root(S.proton(K0))] == "Lbar" and P.particle(S.proton(K0)).charge == 1


def test_a_proton_and_an_electron_never_annihilate() -> None:
    """No quark of any of the 90 proton triples is the opposite of any of the ten electrons: hydrogen is stable."""
    assert all(q != -Root(S.electron(k)) for t in triples("p") for q in t for k in SLOTS)
    w = world.World()
    w.add(triples("p")[0], tag="p")
    w.add([S.electron(K0)], tag="e")
    w.step(2 * Lp.YEAR)
    assert w.annihilations == []


def test_a_proton_and_an_antiproton_on_one_holon() -> None:
    """Of the 8100 pairs of a proton triple and an antiproton triple, 90 annihilate whole (the exact opposites), 1710 lose
    one pair, 6300 none; never two pairs. What is left keeps its quarks and antiquarks."""
    count = Counter()
    for t1 in triples("p"):
        for t2 in triples("p"):
            w = world.World()
            w.add(t1, tag="p")
            w.add([-q for q in t2], tag="pbar")
            count[len(w.annihilations)] += 1
    assert count == Counter({0: 6300, 1: 1710, 3: 90})


def test_the_tick_never_turns_a_quark_into_a_lepton() -> None:
    """The tick keeps the name of every one of the 240 roots, so no chronon of a proton ever becomes a lepton: in the
    world a proton does not decay (measured lifetime above 1e34 years, from memory, a guide)."""
    W = tick.tick_matrix()
    assert all(NAME[Root(int(v) for v in W @ np.array(a, dtype=np.int64))] == NAME[a] for a in ROOTS)


# ---------------------------------------------------------------- rungs 5 and 6: bodies, and antimatter apart

def test_hydrogen_the_electron_leaves_its_proton() -> None:
    """The first failure on the ladder, as predicted: a Q Q Q proton holds (spread 0), but its electron, on a slot sharing
    one index (p + e is a ring root), drifts away at a steady speed: separation^2 = 69120 y^2 after y years. The mixed
    proton itself parts. A binding is missing."""
    k_h = next(k for k in SLOTS if len(k & K0) == 1)
    assert NAME[Root(S.proton(K0)) + Root(S.electron(k_h))] == "ring"
    qqq = [t for t in triples("p") if all(NAME[q] == "Q" for q in t)]
    assert len(qqq) == 18
    w = world.World()
    w.add(qqq[0], tag="p")
    w.add([S.electron(k_h)], tag="e")
    for y in range(1, 3):
        w.step(Lp.YEAR)
        assert w.spread("p") == 0 and w.separation("p", "e") == 69120 * y * y


def test_antimatter_started_apart_seldom_meets() -> None:
    """A proton triple and its exact antiproton, two edges apart: in 77 of 1800 placements (30 triples x 60 offsets, four
    years) one pair meets and annihilates, never more; a chronon and its opposite: 176 of 14400. They drift apart by
    their opposite hypercharges and meet only when placed head on (CRY-NEW-205). Here the first 10 triples x 20 offsets."""
    met = Counter()
    for t in triples("p")[:10]:
        for d in ROOTS[:20]:
            w = world.World()
            w.add(t, tag="p")
            w.add([-q for q in t], at=tuple(2 * v for v in d), tag="pbar")
            w.step(4 * Lp.YEAR)
            met[len(w.annihilations)] += 1
    assert set(met) <= {0, 1} and met[0] > 9 * met[1]


def main() -> int:
    tests = [test_the_world_runs_back_exactly, test_running_back_is_the_other_hand_running_forward,
             test_backward_is_the_antiparticle_forward_in_the_mirror_hand,
             test_a_chronon_and_its_opposite_annihilate_where_they_meet, test_a_proton_and_an_electron_never_annihilate,
             test_a_proton_and_an_antiproton_on_one_holon, test_the_tick_never_turns_a_quark_into_a_lepton,
             test_hydrogen_the_electron_leaves_its_proton, test_antimatter_started_apart_seldom_meets]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
