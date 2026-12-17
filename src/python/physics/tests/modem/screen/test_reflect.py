"""Light reflected off a body (modem.screen.reflect, the chronons' 'reflect' meeting; run 2446). Experiments."""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8, kind as P
from physics.bus import MeetFrame
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.screen import chronons as chronons
from physics.modem.screen import chronon_meetings as WM
from physics.observer import dictionary

ROOTS = F._ROOTS


def test_a_reflection_is_a_hand_over_that_keeps_the_sum() -> None:
    """s_c(a) = a - <a, c> c with the body taking the rest is a hand-over of h: a' = a - h, b' = b + h, both roots,
    a' + b' = a + b. Their number depends only on <a, b>: 27 at -1, 12 at 0, 1 at +1 (the one at +1 is h = a - b: the
    two swap). Checked for 20 lights against every body."""
    seen = Counter()
    for a in ROOTS[::12]:
        for b in ROOTS:
            if b in (a, -a):
                continue
            hs = F.hand_overs(a, b)
            for h, a2, b2 in hs:
                assert a2 in ROOTS and b2 in ROOTS and a2 + b2 == a + b
            seen[(a @ b, len(hs))] += 1
            if a @ b == 1:
                assert hs[0][1:] == (b, a)
    assert set(seen) == {(-1, 27), (0, 12), (1, 1)}


def test_who_is_the_light_does_not_matter() -> None:
    """a giving b the root h is b giving a the root -h: the outcomes are the same, so the meeting needs no rule for
    which chronon is the light."""
    for a in ROOTS[::30]:
        for b in ROOTS[::7]:
            if b in (a, -a):
                continue
            ab = {(a2, b2) for _, a2, b2 in F.hand_overs(a, b)}
            ba = {(a2, b2) for _, b2, a2 in F.hand_overs(b, a)}
            assert ab == ba


def test_an_elastic_reflection_keeps_both_day_sums_and_turns_the_light() -> None:
    """When the light and the body stay the same particles, both day sums are kept (the moves along time are
    unchanged) and the light's root turns: along its own ring (a phase) or to another member of its name."""
    turns = Counter()
    for a in ROOTS[::6]:
        for b in ROOTS:
            if b in (a, -a):
                continue
            for _, a2, b2 in F.elastic(a, b):
                assert day_sums.day_sum(a2) == day_sums.day_sum(a) and day_sums.day_sum(b2) == day_sums.day_sum(b)
                turns[F.turn(a, a2).split()[0]] += 1
    assert set(turns) == {"phase", "member"}


def test_a_quark_off_an_antiquark_comes_back_half_a_turn_on() -> None:
    """For every Q light and Qbar body with exactly one elastic reflection, the light comes back on its own ring of
    thirty, shifted by fifteen ticks: half a turn."""
    Q = [r for r in ROOTS if dictionary.name(P.particle(r)) == "Q"]
    Qb = [r for r in ROOTS if dictionary.name(P.particle(r)) == "Qbar"]
    got = Counter()
    for a in Q:
        for b in Qb:
            if b == -a:
                continue
            e = F.elastic(a, b)
            if len(e) == 1:
                got[F.turn(a, e[0][1])] += 1
    assert set(got) == {"phase 15/30"} and sum(got.values()) > 0


def test_the_chronons_reflects_when_one_elastic_hand_over_exists_and_unsteps() -> None:
    """In the 'reflect' meeting two chronons with exactly one elastic hand-over exchange it: the sum is kept, both
    stay their particles, the bits that follow are the new roots', and unstep gives the roots back."""
    pair = next((a, b) for a in ROOTS for b in ROOTS
                if b not in (a, -a) and a @ b != -1 and len(F.elastic(a, b)) == 1)
    w = chronons.Chronons(meeting="reflect")
    ia, ib = w.add([pair[0]], "light")[0], w.add([pair[1]], "body")[0]
    w.tick()
    a, b = w.chronons[ia].root, w.chronons[ib].root
    ev = WM.meet(w, MeetFrame(w.t, (ia, ib)))
    assert ev is not None and ev.kind == "reflect"
    a2, b2 = w.chronons[ia].root, w.chronons[ib].root
    assert a2 + b2 == a + b and (a2, b2) != (a, b)
    assert dictionary.name(P.particle(a2)) == dictionary.name(P.particle(a)) and dictionary.name(P.particle(b2)) == dictionary.name(P.particle(b))
    frame = w.tick()
    assert dict(frame.bits)[ia] == w.bit(a2) and dict(frame.bits)[ib] == w.bit(b2)
    assert w.bits(0, 2)[ia]["turned"] == (1,)
    w.unstep(2)
    assert (w.chronons[ia].root, w.chronons[ib].root) == tuple(Root(r) for r in pair)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
