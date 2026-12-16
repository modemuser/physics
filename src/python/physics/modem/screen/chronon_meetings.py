"""The chronons' meetings, the modem's (run 2416; moved out of the machine by run 2743).

The chronons (modem.screen.chronons.Chronons) only tick: alpha -> w alpha, and each living chronon's bit crosses. Where a
chronon is belongs to the modem (modem.screen.places), and so does the meeting: the modem finds chronons at one place after a
tick (a MeetFrame, physics.bus) and acts on them here; exactly two meet, more pass. The rule is a put-in, the chronons'
`meeting` (config chronons_meeting):
    'annihilate'   exact opposites, a = -b, leave the chronons together (both kept, with the tick, among the dead)
    'fuse'         as 'annihilate', and two whose roots add up to a root of one wave only (<a, b> = -1, the sum in one
                   of the tick's three clocks; the raster's rule, CRY-973) become one: the first takes the sum, the other
                   goes to the empty place and meets nothing more
    'reflect'      opposites radiate (run 2448); otherwise the one elastic hand-over, when there is one (run 2446)
    'recoil'       opposites radiate; otherwise the one hand-over that keeps energy and momentum (run 2449)
or, with config meeting_rules = 'found', the found meeting (runs 2725 to 2731). What a meeting changed is carried by
the chronons that met (run 2726): each keeps, on its own stack `undo`, its age at the meeting, the partner's id and its
root before; the chronons' step back pops them (the machine undoes what its chronons carry). The chronons' `events` is the
observer's log: written here, trimmed by a step back, never read to undo.
"""
from __future__ import annotations

from physics import config
from physics.math import e8
from physics.bus import EventFrame, MeetFrame
from physics.math.e8 import Root
from physics.machine import tick
from physics.modem.screen.chronons import Chronon, Chronons

MEETINGS = ("annihilate", "fuse", "reflect", "recoil")


def meet(chronons: Chronons, frame: MeetFrame) -> EventFrame | None:
    """A meeting the modem found: the chronons at one place after this tick. Returns what it did, by ids (no root
    crosses), or None."""
    assert frame.t == chronons.t
    return meet_two(chronons, [chronons.chronons[i] for i in frame.ids if chronons.chronons[i].died is None])


def meetings(chronons: Chronons, t0: int, n: int) -> tuple[tuple[int, str, tuple[str, str]], ...]:
    """The meetings of the window: (tick, kind, the two tags)."""
    return tuple((t, kind, tuple(chronons.chronons[i].tag for i in ids))
                 for t, kind, ids, _ in chronons.events if t0 <= t < t0 + n)


def _met(chronons: Chronons, kind: str, a: Chronon, b: Chronon) -> None:
    """A meeting of a and b, before it changes them: each carries its age, the partner and its root before; the
    observer's log gets the event."""
    a.undo.append((chronons.t - a.born, b.id, a.root))
    b.undo.append((chronons.t - b.born, a.id, b.root))
    chronons.events.append((chronons.t, kind, (a.id, b.id), (a.root, b.root)))


def _met_found(chronons: Chronons, kind: str, a: Chronon, b: Chronon) -> None:
    a.undo.append((chronons.t - a.born, b.id, a.root, a.pol))
    b.undo.append((chronons.t - b.born, a.id, b.root, b.pol))
    chronons.events.append((chronons.t, kind, (a.id, b.id), (a.root, b.root)))


def meet_found(chronons: Chronons, cs: list[Chronon]) -> EventFrame | None:
    """The found meeting (runs 2725 to 2728, modem.screen.meeting_rule.meet; run 2731), exactly two at one place:
        both bare, b = -a:   the two lights, roots w^t (e u2) and w^t (-e u2), polarisations a0 and -a0 (tick-0 frame),
                             e = the raster's sign of a0 (modem.stack.signs); event 'light', nothing ends;
        two lights shown opposite, polarisations opposite, the first's move the sign of its polarisation: the pair
                             back, event 'pair';
        both bare, a + b a root:   the bracket's fusion (run 2743): the first takes a + b, the other ends ('fuse');
        anything else passes. Each keeps on its stack its root and polarisation before, so a step back undoes it."""
    if len(cs) != 2:
        return None
    from physics.modem.screen import raster as E
    a, b = cs
    ia, ib = e8.INDEX.get(a.root), e8.INDEX.get(b.root)
    if ia is None or ib is None:
        return None
    if a.root != -b.root:
        if a.pol is None and b.pol is None and a.root @ b.root == -1:
            # the bracket's fusion (run 2743; modem.screen.meeting.fuse): [E_a, E_b] = N E_(a+b), the first takes the sum and
            # the other ends; its stack keeps its root, so a step back gives both again
            _met_found(chronons, "fuse", a, b)
            a.root, b.died = a.root + b.root, chronons.t
            return EventFrame(chronons.t, "fuse", (a.id, b.id), (b.id,))
        return None
    a0 = int(E.at_tick_zero(int(ia), chronons.t))
    w = E.TICK_POW[chronons.t % tick.DAY]
    if a.pol is None and b.pol is None:
        e = int(E._SIGN[a0])
        up = E.U2POS if e > 0 else E.U2NEG
        _met_found(chronons, "light", a, b)
        a.pol, b.pol = Root(e8.ROOTS[a0]), Root(e8.ROOTS[int(E.NEG[a0])])
        a.root, b.root = Root(e8.ROOTS[int(w[up])]), Root(e8.ROOTS[int(w[E.NEG[up]])])
        return EventFrame(chronons.t, "light", (a.id, b.id), ())
    if a.pol is not None and b.pol is not None and a.pol == -b.pol and a0 in (E.U2POS, E.U2NEG):
        pa = int(e8.INDEX[a.pol])
        if (1 if a0 == E.U2POS else -1) == int(E._SIGN[pa]):
            _met_found(chronons, "pair", a, b)
            a.root, b.root = Root(e8.ROOTS[int(w[pa])]), Root(e8.ROOTS[int(w[E.NEG[pa]])])
            a.pol = b.pol = None
            return EventFrame(chronons.t, "pair", (a.id, b.id), ())
    return None


def meet_two(chronons: Chronons, cs: list[Chronon]) -> EventFrame | None:
    """The chronons' rule on the chronons found at one place (exactly two meet)."""
    assert chronons.meeting in MEETINGS, chronons.meeting
    if config.get('meeting_rules') == 'found':
        return meet_found(chronons, cs)
    if len(cs) == 2:
        a, b = cs
        if a.root == -b.root and chronons.meeting in ("reflect", "recoil"):
            # opposites radiate (run 2448): both go on, unchanged, as two lights; the modem gives the headings.
            # The event lists first the one positive now (run 2750): which light is which is read from the roots,
            # not from the order the modem handed them in
            if not _positive(a.root):
                a, b = b, a
            _met(chronons, "radiate", a, b)
            return EventFrame(chronons.t, "radiate", (a.id, b.id), ())
        if a.root == -b.root:
            _met(chronons, "annihilate", a, b)
            a.died = b.died = chronons.t
            return EventFrame(chronons.t, "annihilate", (a.id, b.id), (a.id, b.id))
        if chronons.meeting == "fuse" and a.root @ b.root == -1 and one_wave(a.root + b.root):
            _met(chronons, "fuse", a, b)
            a.root, b.died = a.root + b.root, chronons.t
            return EventFrame(chronons.t, "fuse", (a.id, b.id), (b.id,))
        if chronons.meeting == "recoil":
            # energy and momentum kept (run 2449): the one hand-over that keeps both sides of the pair's seesaw;
            # a recoil when it moves energy between the two, a reflection when it does not
            from physics.modem.screen import reflect
            ways = reflect.seesaw_kept(a.root, b.root)
            if len(ways) == 1:
                _, a2, b2 = ways[0]
                kind = "recoil" if reflect.sides(a2) != reflect.sides(a.root) else "reflect"
                _met(chronons, kind, a, b)
                a.root, b.root = a2, b2
                return EventFrame(chronons.t, kind, (a.id, b.id), ())
        if chronons.meeting == "reflect":
            from physics.modem.screen import reflect
            ways = reflect.elastic(a.root, b.root)
            if len(ways) == 1:                 # one elastic hand-over: no choice to make (run 2446)
                _, a2, b2 = ways[0]
                _met(chronons, "reflect", a, b)
                a.root, b.root = a2, b2
                return EventFrame(chronons.t, "reflect", (a.id, b.id), ())
    return None


def one_wave(r: Root) -> bool:
    """A root of one wave only: it lies in one of the tick's three clocks (periods 2, 3, 5; CRY-973)."""
    from physics.modem.screen import raster as raster
    i = e8.INDEX.get(r)
    return i is not None and int(raster.PURE[i]) > 0


def _positive(r: Root) -> bool:
    """r is in the positive system the tick fixes (run 2750; modem.stack.signs): height <r, rho> = the sum of its
    coefficients on the simple roots above zero. The tick's eight reflections fix the simple roots up to one sign for
    all of them, and the hop g = <w a, theta> reads theta, the highest root of exactly one of the two systems: of a and
    -a exactly one is positive, with no label and no listing order read."""
    return sum(int(v) for v in r) > 0

