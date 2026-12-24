"""Two halves apart on the stack, tick by tick (run 2838; modem.stack.halves_apart).

The picture under test: light is two halves, a root at one level of the stack and its opposite at another, and
they can sit far apart; a neutrino is a single frame. Here both are followed tick by tick: where each half is,
how the distance between them changes, when they sit at one level (a meeting: there the pair adds to nothing at
one level), and how many levels lie between. The gap is the opposite's level less the root's. Targets are
established observation, without a number.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8
from physics.modem import kind as P
from physics.modem.readout import bits
from physics.modem.stack import halves_apart as HA
from physics.modem.stack import levels
from physics.modem.stack import ring_five as RF
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
neg = lambda a: tuple(-x for x in a)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
TIME = {r: sum(RF.address(r)[4:]) for r in ROOTS}                     # the time part: the corners' total
DAYS = 45


def name(r: tuple) -> str:
    k = P.particle(r).kind
    if k in ((1, 0, 1), (-1, 0, 1)):
        return "neutrino" if RF.address(r)[:3] != (0, 0, 0) else "left charged lepton"
    return {(2, 0, 2): "right charged lepton", (-2, 0, 2): "right charged lepton", (0, 0, 0): "ring root",
            (0, 0, 2): "W", (0, 2, 0): "gluon", (0, 1, 1): "twelve"}.get(k, "quark")


NEUTRINOS = [r for r in ROOTS if name(r) == "neutrino"]
OTHERS_OPPOSITE = [(a, b) for a in NEUTRINOS for b in NEUTRINOS             # a and the opposite of another, b
                   if a != b and e8.inner(add(a, neg(b)), add(a, neg(b))) == 2]


def test_the_path_is_the_stacks_own_action() -> None:
    """A root's level after t ticks is the stack's own (levels.stack_level_after), for two days on every root;
    each tick it steps by minus the next bit, and never by more than two; the opposite's path is the path
    reversed in sign, so the two halves move as mirror images about the middle between them."""
    for r in ROOTS:
        g = bits(r)
        path = [HA.level(r, t) for t in range(61)]
        assert path == [levels.stack_level_after(r, t) for t in range(61)]
        assert all(path[t + 1] - path[t] == -g[(t + 1) % 30] for t in range(60))
        assert [HA.level(neg(r), t) for t in range(61)] == [-x for x in path]


def test_the_gap_changes_by_twice_the_time_part_a_day() -> None:
    """Two halves, a root and its opposite at any distance: each day the gap changes by twice the root's time
    part, day after day, whatever the starting gap. By kind: lepton doublets (neutrinos, left-handed charged
    leptons) 6 levels a day, right-handed charged leptons 12, quarks 2, 4 or 8, the X-like twelve 10; the W, the
    gluons and the neutral ring roots 0. Inside a day the gap is never further from its day's start than twice
    the root's own swing (at most 12 levels)."""
    a_day = Counter()
    for r in ROOTS:
        assert HA.gap_change_a_day(r, neg(r)) == 2 * TIME[r]
        for start in (0, 1, 7, 1000):
            gaps = HA.gaps(r, neg(r), start, 30 * 4)
            assert [gaps[30 * k] for k in range(5)] == [start + 2 * TIME[r] * k for k in range(5)]
        a_day[name(r), abs(HA.gap_change_a_day(r, neg(r)))] += 1
        assert max(abs(x) for x in HA.gaps(r, neg(r), 0, 30)) <= 12
    assert a_day == {("neutrino", 6): 20, ("left charged lepton", 6): 20, ("right charged lepton", 12): 10,
                     ("quark", 2): 60, ("quark", 4): 60, ("quark", 8): 30, ("twelve", 10): 12,
                     ("W", 0): 2, ("gluon", 0): 6, ("ring root", 0): 20}


def test_halves_without_a_time_part_keep_their_distance_and_meet_every_day_or_never() -> None:
    """The W, the gluons and the neutral ring roots with their own opposites: the gap is the same at the start
    of every day and swings by exactly two levels inside it. Started at one level they meet again every day, for
    15 ticks a day (W), 10 or 20 (gluons), 6, 12, 18 or 24 (ring roots); started two levels apart they meet every
    day on one side (the rest of the thirty ticks) and never on the other; started any other distance apart they
    never meet."""
    together = Counter()
    for r in ROOTS:
        if TIME[r]:
            continue
        gaps = HA.gaps(r, neg(r), 0, 30 * 3)
        assert set(gaps) in ({0, 2}, {0, -2})
        side = 2 if 2 in gaps else -2
        at_one = len(HA.meetings(r, neg(r), 0, 29))
        together[name(r), at_one] += 1
        for day in range(3):
            assert sum(1 for t in range(30 * day, 30 * day + 30) if gaps[t] == 0) == at_one
        assert len(HA.meetings(r, neg(r), -side, 29)) == 30 - at_one
        for start in (side, 1, -1, 3, -3, 4, -4, 12, -12):
            assert HA.meetings(r, neg(r), start, 30 * DAYS) == ()
    assert together == {("W", 15): 2, ("gluon", 10): 2, ("gluon", 20): 4,
                        ("ring root", 6): 2, ("ring root", 12): 4, ("ring root", 18): 6, ("ring root", 24): 8}


def test_halves_with_a_time_part_meet_once_and_pass() -> None:
    """A root with a time part and its opposite: from an odd gap they never meet. From an even gap on the closing
    side (the gap's sign against the time part's) they meet from every distance tried (to 40 levels), at the
    level half way; they sit together for one stretch, 30 / |time part| ticks in all (10 for the lepton doublets,
    5 for the right-handed charged leptons, 6 for the twelve, 30, 15 and 7 or 8 for the quarks), then pass and
    part for good. From the parting side, four levels or more, they never meet."""
    for r in ROOTS:
        T = TIME[r]
        if not T:
            continue
        closing = 1 if T < 0 else -1
        for start in range(1, 41, 2):
            assert HA.meetings(r, neg(r), closing * start, 30 * DAYS) == ()
        for start in range(2, 41, 2):
            met = HA.meetings(r, neg(r), closing * start, 30 * DAYS)
            assert met, (name(r), start)
            assert HA.level(r, met[0]) * 2 == closing * start                       # the level half way
            if start >= 12:
                assert 30 // abs(T) <= len(met) <= -(-30 // abs(T))
                assert met[-1] - met[0] < 60
            after = HA.gaps(r, neg(r), closing * start, 30 * DAYS)[met[-1] + 1:]
            assert all(x * closing < 0 for x in after)                              # passed, and parting
        for start in range(4, 41):
            assert HA.meetings(r, neg(r), -closing * start, 30 * DAYS) == ()


def test_when_the_halves_meet() -> None:
    """The first tick at one level, from a gap of 12 and of 24 levels: neutrinos and left-handed charged leptons
    between ticks 43 and 60, and 103 and 120 (ten ticks a level, the level half way); right-handed charged
    leptons between 26 and 30, and 56 and 60 (five ticks a level). A right-handed charged lepton never steps
    back; a lepton doublet's root steps back six times a day."""
    for r in ROOTS:
        closing = 1 if TIME[r] < 0 else -1
        first = [HA.meetings(r, neg(r), closing * start, 30 * DAYS)[0] for start in (12, 24)] if TIME[r] else None
        back = sum(1 for t in range(30) if (HA.level(r, t + 1) - HA.level(r, t)) * TIME[r] > 0)
        if name(r) in ("neutrino", "left charged lepton"):
            assert 43 <= first[0] <= 60 and first[1] == first[0] + 60 and back == 6
        if name(r) == "neutrino":
            assert 48 <= first[0] <= 60
        if name(r) == "right charged lepton":
            assert 26 <= first[0] <= 30 and first[1] == first[0] + 30 and back == 0


def test_a_single_neutrino_frame_moves_three_levels_a_day() -> None:
    """One neutrino's root: three levels a day, the same way every day (ten roots up, ten down); it steps back
    six times a day and spans three or four levels inside a day; far from its start it sits ten ticks on every
    level. It does not stay anywhere: no level holds it after the day it passes."""
    ways = Counter()
    for r in NEUTRINOS:
        path = [HA.level(r, t) for t in range(30 * 6 + 1)]
        assert [path[30 * k] for k in range(7)] == [-TIME[r] * k for k in range(7)] and abs(TIME[r]) == 3
        ways[-TIME[r]] += 1
        assert max(path[:31]) - min(path[:31]) in (3, 4)
        far = 9 if TIME[r] < 0 else -9
        assert path.count(far) == 10
        assert not HA.stays(r)
    assert ways == {3: 10, -3: 10}


def test_a_neutrino_and_the_opposite_of_another() -> None:
    """The 120 ordered pairs of a neutrino and the opposite of another that add to a neutral ring root: the gap
    changes by six levels a day, exactly as for a neutrino and its own opposite; on the closing side they meet
    from gaps of either parity (5, 6 and 7 levels all meet), on the parting side never. Their two frames
    together are that ring root's frame at every tick: its level stays within one of where it started and is
    back every day."""
    assert len(OTHERS_OPPOSITE) == 120
    for a, b in OTHERS_OPPOSITE:
        ring = add(a, neg(b))
        assert name(ring) == "ring root"
        assert abs(HA.gap_change_a_day(a, neg(b))) == 6 == abs(HA.gap_change_a_day(a, neg(a)))
        closing = 1 if TIME[a] < 0 else -1
        for start in (5, 6, 7):
            assert HA.meetings(a, neg(b), closing * start, 30 * 20)
            assert HA.meetings(a, neg(b), -closing * start, 30 * 20) == ()
        for t in range(0, 91):
            fa, fb = HA.frame_after(a, 0, t), HA.frame_after(neg(b), 9, t)
            assert (add(fa[0], fb[0]), fa[1] + fb[1]) == HA.frame_after(ring, 9, t)
            assert abs(fa[1] + fb[1] - 9) <= 1


def test_the_levels_between_the_halves() -> None:
    """The levels strictly between two halves are the gap's size less one (none when they are at one level or
    next to each other). For halves with a time part on the parting side the count grows by twice the time part
    a day without end; for halves without one it is the same every day. Another frame put on a level between
    changes nothing of the two: each frame is carried by the tick alone, and the three frames' sum less the
    third's own frame is the pair's sum."""
    assert [HA.between(g) for g in (0, 1, -1, 2, -7, 1000)] == [0, 0, 0, 1, 6, 999]
    third = ROOTS[17]
    for r in ROOTS:
        T = TIME[r]
        parting = (-1 if T < 0 else 1) * 5
        counts = [HA.between(HA.gaps(r, neg(r), parting, 30 * 4)[30 * k]) for k in range(5)]
        assert counts == [4 + 2 * abs(T) * k for k in range(5)]
        for t in (0, 13, 47):
            a, b, c = HA.frame_after(r, 0, t), HA.frame_after(neg(r), 9, t), HA.frame_after(third, 4, t)
            assert (add(add(a[0], b[0]), c[0]), a[1] + b[1] + c[1]) == (c[0], 9 + c[1])


def test_target_light_crosses_any_distance_unchanged() -> None:
    """Target (established: light crosses any distance unchanged): a root at level m and its opposite at level
    m'. At every tick, for three days, on every root and whatever the gap (0, 1, 7, 1000 levels), the two frames
    add to no root at level m + m': nothing of E8, the same whole number of steps of the stack's null direction
    (CRY-1930), though each half moves and the gap between them changes."""
    for r in ROOTS:
        for m, m2 in ((0, 0), (3, 4), (-2, 5), (0, 1000)):
            for t in range(0, 91, 1 if m2 == 4 else 7):
                a, b = HA.frame_after(r, m, t), HA.frame_after(neg(r), m2, t)
                assert add(a[0], b[0]) == (0,) * 8 and a[1] + b[1] == m + m2


def test_what_stays_and_what_travels() -> None:
    """What the stack's line tells apart: a frame without a time part never leaves the two levels it starts on
    (the W, the gluons, the neutral ring roots: 28 roots); every frame with a time part travels on without
    bound, the same number of levels every day. So on the line the carriers of the short-range forces stay
    where they are, and every lepton and quark frame, the neutrino's among them, goes on for ever."""
    stay = Counter()
    for r in ROOTS:
        window = {HA.level(r, t) for t in range(30 * 6 + 1)}
        assert HA.stays(r) == (TIME[r] == 0) == (len(window) == 2 and max(window) - min(window) == 1)
        if HA.stays(r):
            stay[name(r)] += 1
        else:
            assert HA.level(r, 30 * 6) == -6 * TIME[r] and len(window) > 6
    assert stay == {"W": 2, "gluon": 6, "ring root": 20}


def _the_line_gives_both_the_same_reach() -> str:
    a, b = OTHERS_OPPOSITE[0]
    closing = 1 if TIME[a] < 0 else -1
    light = sum(1 for g in range(2, 41, 2) if HA.meetings(a, neg(a), closing * g, 30 * DAYS))
    other = sum(1 for g in range(2, 41) if HA.meetings(a, neg(b), closing * g, 30 * DAYS))
    return ("on the stack's line a neutrino and the opposite of another close by six levels a day exactly as the "
            "two halves of light do, and meet from every gap tried (%d of 39 gaps to 40 levels; the two halves of "
            "light from %d of the 20 even ones): nothing on the line cuts the neutrino's reach short. What stays "
            "within a level is a frame without a time part (the W, the gluons, the ring roots). Missing: a measure "
            "of how strongly a pair acts across the levels between, which falls off for the one and not the other"
            % (other, light))


@expected_failure(_the_line_gives_both_the_same_reach)
def test_target_light_reaches_far_and_a_neutrinos_action_does_not() -> None:
    """Target (established: light acts over any distance; what a neutrino does, it does only at very short
    range): the two halves of light meet from every even gap, and there is a gap beyond which a neutrino and the
    opposite of another no longer meet."""
    for a, b in OTHERS_OPPOSITE[::10]:
        closing = 1 if TIME[a] < 0 else -1
        assert all(HA.meetings(a, neg(a), closing * g, 30 * DAYS) for g in range(2, 41, 2))
        assert any(not HA.meetings(a, neg(b), closing * g, 30 * DAYS) for g in range(2, 41)), \
            _the_line_gives_both_the_same_reach()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
