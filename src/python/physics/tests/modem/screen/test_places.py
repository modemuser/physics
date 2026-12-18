"""Places are the modem's (modem.screen.places, run 2428): a place moves by the summed bit of what is at it. Experiments."""
from __future__ import annotations

import sys

import numpy as np
from collections import Counter

from physics.math import kind as P
from physics.math.e8 import Root
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.screen import chronons as chronons
from physics.modem.modulation.loop import YEAR
from physics.modem.demodulation import durations as D
from physics.modem.screen import places as PL
from physics.observer.nuclei import seesaws as S
from physics.observer import dictionary
from physics.tests.targets import expected_failure, run_module

SLOTS = S.all_slots()
K0 = SLOTS[0]
K_H = next(k for k in SLOTS if len(k & K0) == 1)
QQQ = [t for t in S.quark_triples(K0, "p") if all(dictionary.name(P.particle(q)) == "Q" for q in t)][0]


def test_a_proton_is_one_place_and_moves_as_its_root() -> None:
    """A Q Q Q proton (whose quarks part when each keeps its own place, CRY-NEW-219) is one place for ever and moves
    (-3, -3, -3, -3) a year, along time only, the proton root's own move under the balanced link order (run 2436;
    under 't mod 4' it was (-9, 6, -9, 6) a period, faster than light): what each quark is inside does not move it."""
    m = PL.Places()
    m.add(QQQ, tag="p")
    for k in range(1, 6):
        m.step(YEAR)
        assert m.places[0].c == [-3 * k] * 4 and len(m.live) == 1
    old = PL.Places(links="t mod 4")
    old.add(QQQ, tag="p")
    old.step(60)
    assert tuple(D.per_link(S.proton(K0), 60, order="t mod 4")) == (-9, 6, -9, 6) == tuple(old.places[0].c)


def test_hydrogen_as_one_body_is_at_rest() -> None:
    """A proton and an electron (slots sharing one index) as one body move as p + e, a ring root: back at the start
    after every year (the year realigns the day and the link order)."""
    m = PL.Places()
    m.add([S.proton(K0), S.electron(K_H)], tag="H")
    for _ in range(5):
        m.step(YEAR)
        assert m.places[0].c == [0, 0, 0, 0]


def test_a_proton_and_an_electron_sent_to_one_point_merge_or_never_meet() -> None:
    """As two bodies at one point, over a year: 12 of the 60 slot pairs merge at tick 1 (as CRY-NEW-212), 2 at tick 8,
    46 never (under 't mod 4': 12 at tick 1, 48 never)."""
    first = Counter()
    for k in SLOTS:
        for l in SLOTS:
            if len(k & l) != 1:
                continue
            m = PL.Places(chronons.Chronons(meeting="fuse"))
            m.add([S.proton(k)], tag="p")
            m.add([S.electron(l)], tag="e")
            t = next((t for t in range(1, 121) if (m.step(1) or len(m.live) == 1)), None)
            first[t] += 1
    assert first == Counter({None: 46, 1: 12, 8: 2})


def test_what_a_body_is_inside_does_not_move_it() -> None:
    """The machine's labels stay in the machine: a Q Q Q proton and the proton root sent as one chronon (an Lbar, the
    positron's root) have the same total root and leave the same track, tick by tick for a year; so do all 90
    triples of the proton root on K0, whatever their quarks' T3, Y and colour."""
    tracks = []
    for t in [QQQ] + list(S.quark_triples(K0, "p")) + [(S.proton(K0),)]:
        m = PL.Places()
        m.add(t, tag="p")
        m.step(YEAR)
        tracks.append(m.places[0].path)
    assert all(tr == tracks[-1] for tr in tracks)


UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
STARTS = UNIT + [tuple(-v for v in u) for u in UNIT]


def _bonded(roots_a, roots_b) -> bool:
    w = chronons.Chronons()
    a, b = w.add(roots_a), w.add(roots_b)
    from physics.bus import BondFrame
    return bool(w.bonds(BondFrame(0, (tuple(a), tuple(b)))))


def test_e8_bonds_what_nature_binds() -> None:
    """The machine's bond (run 2432): two units are bonded when their summed roots add to a root or to zero. A proton
    and an electron are bonded on the six electron slots whose sum with the proton is the ring root (1 to 6 against
    K0) and on K0 itself, where the electron is the proton root's opposite (sum zero); two positrons, or two electrons,
    never (all 100 slot pairs); a proton and an antiproton always (sum zero). For a proton and a neutron: on the same
    slot K0 (all 90 x 84 quark triples) and on all 70 overlapping slot pairs they never bond; on the 30 disjoint slot
    pairs (seesaws.deuterons) their sum is the root seesaws.place(k, l), so they do bond."""
    p = [S.proton(K0)]
    assert [l for l in range(10) if _bonded(p, [S.electron(SLOTS[l])])] == [0, 1, 2, 3, 4, 5, 6]
    assert not any(_bonded([S.proton(a)], [S.proton(b)]) or _bonded([S.electron(a)], [S.electron(b)])
                   for a in SLOTS for b in SLOTS)
    assert _bonded(QQQ, [-Root(q) for q in QQQ])
    assert not any(_bonded(tp, tn) for tp in S.quark_triples(K0, "p") for tn in S.quark_triples(K0, "n"))
    deuterons = set(S.deuterons())
    assert len(deuterons) == 30
    assert all(_bonded([S.proton(a)], [S.neutron(b)]) == ((a, b) in deuterons) for a in SLOTS for b in SLOTS)


def _hydrogen_held(level: int) -> dict:
    out = Counter()
    side = 1 << level
    for l in range(10):
        for st in STARTS:
            m = PL.Places(blocks="overlap", level=level)
            m.add(QQQ, tag="p")
            m.add([S.electron(SLOTS[l])], at=tuple(side // 2 * v for v in st), tag="e")
            far = 0
            for _ in range(2 * YEAR):
                m.step(1)
                far = max(far, max(abs(x - y) for x, y in zip(*(p.c for p in m.places))))
            out[(l in (1, 2, 3, 4, 5, 6), far <= side - 1)] += 1
    return out


def test_blocks_held_by_the_bond_keep_hydrogen_and_nest() -> None:
    """Overlapping blocks of side 2^K held by the bond (modem.screen.places blocks='overlap'): a Q Q Q proton with an
    electron on a ring slot, started half a block apart in any of the eight link directions, stays within one block
    for two years in all 48 cases, at level 1 and, twice as far apart, at level 2. Of the 32 on the other slots the 8
    on K0 are held too (the electron there is the proton root's opposite: bonded, sum zero, frozen); of the other 24,
    all part at level 1 and 22 at level 2 (23 under 't mod 4'). Parting here is on the links: under the balanced order
    (run 2436) what parts is a proton and an electron of opposite f drifting apart along time."""
    assert _hydrogen_held(1) == Counter({(True, True): 48, (False, False): 24, (False, True): 8})
    assert _hydrogen_held(2) == Counter({(True, True): 48, (False, False): 22, (False, True): 10})


@expected_failure("bonded (sum zero) in an overlap block of side 2, proton and antiproton one step apart move together "
                  "with summed bit zero: frozen at [0, 0, 0, 0] and [1, 0, 0, 0] for a year with no meeting; nothing "
                  "annihilates a whole body")
def test_target_a_proton_and_an_antiproton_one_step_apart_annihilate() -> None:
    """Target (Chamberlain et al. 1955; PDG): a proton and its antiproton one step apart in an overlap block meet and
    annihilate rather than freezing side by side."""
    m = PL.Places(blocks="overlap", level=1)
    m.add(QQQ, tag="p")
    m.add([-Root(q) for q in QQQ], at=(1, 0, 0, 0), tag="pbar")
    m.step(120)
    assert m.chronons.events and not m.live


def test_places_run_back_exactly() -> None:
    m = PL.Places(chronons.Chronons(meeting="fuse"))
    m.add(QQQ, tag="p")
    m.add([S.electron(K_H)], at=(3, 0, 0, 0), tag="e")
    m.step(2 * YEAR)
    m.unstep(2 * YEAR)
    assert m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [3, 0, 0, 0]]
    assert all(p.merged_into is None for p in m.places)


@expected_failure("two positrons sent to one point hop identically, merge at tick 1, and stay one place for five years; "
                  "no Coulomb repulsion or emitted light parts like charges")
def test_target_two_positrons_at_one_point_repel() -> None:
    """Target (Coulomb 1785): two positrons sent to one point repel and part into two separate places."""
    m = PL.Places()
    m.add([S.proton(K0)], tag="e+")
    m.add([S.proton(K0)], tag="e+")
    m.step(601)
    assert len(m.live) == 2 and m.separation(0, 1) != (0, 0, 0, 0)


def test_places_read_the_chronons_only_through_the_bus() -> None:
    """The places fold TickFrames, hand MeetFrames and read EventFrames: of the chronons they use only adding roots (the
    modem's way in), the tick, running back and the clock; the meeting is the modem's own (modem.screen.chronon_meetings, run
    2743), handed the chronons and a MeetFrame. Never a chronon, a root or a log."""
    import ast
    import inspect
    tree = ast.parse(inspect.getsource(PL))
    used = {n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute)
            and isinstance(n.value, ast.Attribute) and n.value.attr == "chronons"}
    assert used == {"add", "tick", "bonds", "unstep", "t"}, used



def test_a_reflection_parts_two_places() -> None:
    """Run 2446: two lone chronons added at one point that meet after the next tick, under the 'reflect' meeting with
    one elastic hand-over, exchange it and stay two places (no merge); under 'annihilate' the same pair merges. The
    summed root is kept, and unstep restores both places and roots."""
    from physics.modem.screen import reflect as F
    from physics.modem.screen.chronons import Chronons
    w0 = Chronons()
    pair = next((a, b) for a in F._ROOTS for b in F._ROOTS
                if b not in (a, -a) and w0.bit(a) == w0.bit(b) and len(F.elastic(Root(w0._next[a]), Root(w0._next[b]))) == 1)
    for meeting, merges in (("reflect", False), ("annihilate", True)):
        m = PL.Places(chronons=Chronons(meeting=meeting))
        pa, pb = m.add([pair[0]], tag="light"), m.add([pair[1]], tag="body")
        before = sum((np.array(r) for r in (m.chronons.chronons[0].root, m.chronons.chronons[1].root)), np.zeros(8, dtype=int))
        m.step()
        assert (m.places[pb].merged_into is not None) == merges
        if not merges:
            assert [e[1] for e in m.chronons.events] == ["reflect"] and m.places[pa].c == m.places[pb].c
            after = np.array(m.chronons.chronons[0].root) + np.array(m.chronons.chronons[1].root)
            assert (after == np.array(tick_root(before, m.chronons))).all()
        m.unstep()
        assert m.places[pa].c == m.places[pb].c == [0, 0, 0, 0] and m.places[pb].merged_into is None
        assert (m.chronons.chronons[0].root, m.chronons.chronons[1].root) == tuple(Root(r) for r in pair)


def tick_root(v, w):
    """w v: the summed root after one tick (the tick is linear)."""
    return w.w @ np.array(v)


def test_CRY_NEW_323_distance_of_two_holons() -> None:
    """Holds. Two places apart drift only by the difference of their roots: after a year (120 ticks) the separation
    has moved (f_a - f_b)(1, 1, 1, 1), f the day sum, along time only, as the modem's durations say (pair_drift). The
    pair keeps its distance exactly when f_a = f_b."""
    from physics.math.e8 import ROOTS
    S = [Root(r) for r in ROOTS][::10]
    kept = drift = 0
    for a in S:
        for b in S:
            if a == b:
                continue
            m = PL.Places()
            m.add([a], at=(0, 0, 0, 0), tag="a")
            m.add([b], at=(1000, 0, 0, 0), tag="b")
            s0 = m.separation(0, 1)
            m.step(D.PERIOD)
            move = tuple(x - y for x, y in zip(m.separation(0, 1), s0))
            f = day_sums.day_sum(a) - day_sums.day_sum(b)
            assert move == (f,) * 4 == tuple(D.pair_drift(a, b))
            if f == 0:
                kept += 1
            else:
                drift += 1
    assert kept > 0 and drift > 0


def test_every_place_sits_in_one_block_at_every_level() -> None:
    """The blocks (modem.screen.places, run 2432): at every level k and every tick, under the tiling (offset 2^(k-1) on odd
    half-periods, none at level 0) and under the overlap, the live places fall into blocks that hold each place once;
    the nesting holds each place id once, and the bodies (tiling) do too."""
    def ids(tree) -> list:
        return [tree] if isinstance(tree, int) else [i for sub in tree for i in ids(sub)]
    m = PL.Places(blocks="tiling", level=2)
    m.add(QQQ, tag="p")
    m.add([S.electron(SLOTS[1])], at=(1, 0, 0, 0), tag="e")
    m.add([S.electron(SLOTS[7])], at=(5, 0, 0, 0), tag="e")
    live = sorted(p.id for p in m.live)
    for t in range(4):
        assert m.offset(0) == 0 and m.offset(1) == (t & 1) and m.offset(2) == 2 * ((t >> 1) & 1)
        for k in range(3):
            for how in ("tiling", "overlap"):
                assert sorted(p.id for g in m.blocks_at(k, how) for p in g) == live, (t, k, how)
        assert sorted(ids(m.nesting())) == live
        assert sorted(p.id for ps, _ in m.bodies() for p in ps) == live
        m.step(1)
        live = sorted(p.id for p in m.live)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
