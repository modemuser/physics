"""Places are the modem's (modem.places, run 2428): a place moves by the summed bit of what is at it. Experiments."""
from __future__ import annotations

import sys
from collections import Counter

from physics import particles as P
from physics.machine import world
from physics.modem import durations as D, places as PL
from physics.nuclei import seesaws as S

SLOTS = S.all_slots()
K0 = SLOTS[0]
K_H = next(k for k in SLOTS if len(k & K0) == 1)
QQQ = [t for t in S.quark_triples(K0, "p") if all(P.particle(q).name == "Q" for q in t)][0]


def test_a_proton_is_one_place_and_moves_as_its_root() -> None:
    """A Q Q Q proton (whose quarks part when each keeps its own place, CRY-NEW-219) is one place for ever and moves
    (-9, 6, -9, 6) a period, the proton root's own move: what each quark is inside does not move it apart."""
    m = PL.Places()
    m.add(QQQ, tag="p")
    assert tuple(D.per_link(S.proton(K0), D.PERIOD)) == (-9, 6, -9, 6)
    for k in range(1, 11):
        m.step(D.PERIOD)
        assert m.places[0].c == [-9 * k, 6 * k, -9 * k, 6 * k] and len(m.live) == 1


def test_hydrogen_as_one_body_is_at_rest() -> None:
    """A proton and an electron (slots sharing one index) as one body move as p + e, a ring root: back at the start
    after every period, five years long."""
    m = PL.Places()
    m.add([S.proton(K0), S.electron(K_H)], tag="H")
    for _ in range(10):
        m.step(D.PERIOD)
        assert m.places[0].c == [0, 0, 0, 0]


def test_a_proton_and_an_electron_sent_to_one_point_merge_or_never_meet() -> None:
    """As two bodies at one point, over a year: 12 of the 60 slot pairs merge at tick 1 (as CRY-NEW-212), 48 never."""
    first = Counter()
    for k in SLOTS:
        for l in SLOTS:
            if len(k & l) != 1:
                continue
            m = PL.Places(world.World(meeting="fuse"))
            m.add([S.proton(k)], tag="p")
            m.add([S.electron(l)], tag="e")
            t = next((t for t in range(1, 121) if (m.step(1) or len(m.live) == 1)), None)
            first[t] += 1
    assert first == Counter({None: 48, 1: 12})


def test_what_a_body_is_inside_does_not_move_it() -> None:
    """The machine's labels stay in the machine: a Q Q Q proton and the proton root sent as one chronon (an Lbar, the
    positron's root) have the same total root and leave the same track, tick by tick for a year; so do all 90
    triples of the proton root on K0, whatever their quarks' T3, Y and colour."""
    tracks = []
    for t in [QQQ] + list(S.quark_triples(K0, "p")) + [(S.proton(K0),)]:
        m = PL.Places()
        m.add(t, tag="p")
        m.step(120)
        tracks.append(m.places[0].path)
    assert all(tr == tracks[-1] for tr in tracks)


def test_places_run_back_exactly() -> None:
    m = PL.Places(world.World(meeting="fuse"))
    m.add(QQQ, tag="p")
    m.add([S.electron(K_H)], at=(3, 0, 0, 0), tag="e")
    m.step(240)
    m.unstep(240)
    assert m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [3, 0, 0, 0]]
    assert all(p.merged_into is None for p in m.places)


def test_nothing_leaves_a_place_yet() -> None:
    """The gap, as an experiment: two positrons sent to one point merge at tick 1 and share a place for five years;
    in nature they repel. What parts things (light sent off) is not built."""
    m = PL.Places()
    m.add([S.proton(K0)], tag="e+")
    m.add([S.proton(K0)], tag="e+")
    m.step(1)
    assert len(m.live) == 1
    m.step(600)
    assert len(m.live) == 1


def test_places_read_the_world_only_through_the_bus() -> None:
    """The places fold TickFrames, hand MeetFrames and read EventFrames: of the world they use only adding roots (the
    modem's way in), the tick, the meeting, running back and the clock. Never a chronon, a root or a log."""
    import ast
    import inspect
    tree = ast.parse(inspect.getsource(PL))
    used = {n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute)
            and isinstance(n.value, ast.Attribute) and n.value.attr == "world"}
    assert used == {"add", "tick", "meet", "unstep", "t"}, used


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
