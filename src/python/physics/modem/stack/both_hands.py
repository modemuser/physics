"""The electron's two hands on the stack (run 2847).

The left-handed electron frames (left-handed charged lepton roots of charge -1) and the right-handed ones, their
corners on the pentagon (ring_five.address: the corners holding the frame's largest corner number), what joins
them (a root b - a) and what a switch does to the levels a day.

Nothing is put in.

Side: the modem.
"""
from __future__ import annotations

from fractions import Fraction
from collections import Counter
from typing import Sequence

from physics.cache import tick_cache
from physics.math import counts
from physics.modem.stack import halves_charge, own_turn, ring_five

Root = tuple


def _electrons(sort: str) -> tuple[Root, ...]:
    q = halves_charge.charge_thrice()
    return tuple(r for r in halves_charge.of_sorts(sort) if halves_charge.product(q, r) == -3)


@tick_cache()
def left() -> tuple[Root, ...]:
    return _electrons(halves_charge.S101_OFF)


@tick_cache()
def right() -> tuple[Root, ...]:
    return _electrons(halves_charge.S202)


def corners_of(r: Sequence[int]) -> frozenset:
    """the corners that hold the frame's largest corner number"""
    c = ring_five.address(r)[4:]
    top = max(c)
    return frozenset(j for j, x in enumerate(c) if x == top)


def joining_frame(a: Sequence[int], b: Sequence[int]) -> Root:
    return tuple(y - x for x, y in zip(a, b))


@tick_cache()
def joins() -> tuple[tuple[Root, Root], ...]:
    """every (left, right) whose difference is a root"""
    have = set(halves_charge.roots())
    return tuple((a, b) for a in left() for b in right() if joining_frame(a, b) in have)


def partners(a: Sequence[int]) -> tuple[Root, ...]:
    a = tuple(a)
    return tuple(b for x, b in joins() if x == a)


def quantum_a_level(r: Sequence[int]) -> int:
    """the frequency of one level given off, in turns a day: thirty over the frame's own period"""
    return counts.DAY // own_turn.period(r)


def levels_a_day_switching(right_share: Fraction) -> Fraction:
    """an electron right-handed for that share of its days"""
    return own_turn.levels_a_day(left()[0]) * (1 - right_share) + own_turn.levels_a_day(right()[0]) * right_share


# ---- a left electron's three switches (run 2848) ----------------------------------------------------------------------

def role(a: Sequence[int], b: Sequence[int]) -> tuple[str, str]:
    """the right partner's corner relative to the left frame's three, in the tick's order of the corners"""
    corners, j = set(corners_of(a)), min(corners_of(b))
    for s in range(5):
        if corners == {s, (s + 1) % 5, (s + 2) % 5}:
            return "row", {s: "first", (s + 1) % 5: "middle", (s + 2) % 5: "last"}[j]
        if corners == {s, (s + 1) % 5, (s + 3) % 5}:
            return "split", {s: "pair first", (s + 1) % 5: "pair second", (s + 3) % 5: "lone"}[j]
    raise ValueError("not a left frame's partner")


def _wiggle(a: Sequence[int], b: Sequence[int]) -> list[int]:
    """ten times the gap (right less left, both from level 0) plus the ticks: the gap with its drift taken out,
    over the left hand's own period"""
    from physics.modem.stack import halves_apart
    period = own_turn.period(a)
    gaps = halves_apart.gaps(tuple(a), tuple(b), 0, 2 * period)
    out = [period * gaps[t] + t for t in range(period)]
    if any(period * gaps[t + period] + t + period != out[t] for t in range(period)):
        raise ValueError("the gap does not come back after the left hand's period")
    return out


def _canonical(w: Sequence[int]) -> tuple[int, ...]:
    n = len(w)
    shifts = []
    for k in range(n):
        r = [w[(i + k) % n] for i in range(n)]
        shifts.append(tuple(x - min(r) for x in r))
    return min(shifts)


def wiggle_shape(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    """the gap's shape over a period, up to where one starts"""
    return _canonical(_wiggle(a, b))


def mirrored_shape(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    """the same read backwards in time and turned round"""
    return _canonical([-x for x in reversed(_wiggle(a, b))])


def ticks_ahead(a: Sequence[int], b: Sequence[int]) -> int:
    """of the left hand's own period, the ticks in which the right hand is a level ahead (the gap above its drift)"""
    period = own_turn.period(a)
    w = _wiggle(a, b)
    base = min(w)
    return sum(1 for x in w if x - base >= period)


# ---- the shape twice: the mirrors that fix a left electron, and the partner's hand (run 2849) --------------------------

def fixing_mirrors(a: Sequence[int]) -> tuple:
    """the mirrors (the day read backwards, keeping every kind) that leave the left frame as it is"""
    from physics.modem.stack import halves_mirror
    a = tuple(a)
    return tuple(g for g in halves_mirror.keeping() if halves_mirror.apply(g, a) == a)


def partner_hand(a: Sequence[int], b: Sequence[int]) -> int:
    """which way round the partner's corner sits from the left frame's centre in the tick's order: the sign of
    Im[z(b) conj z(a)], z(r) = sum_j c_j zeta^j (light_hand.harmonic)"""
    from physics.modem.stack import light_hand
    za, zb = light_hand.harmonic(a, 1), light_hand.harmonic(b, 1)
    conjugate = (za[0], za[4], za[3], za[2], za[1])
    return light_hand.sign_of_imaginary(light_hand.times(zb, conjugate))


# ---- the start of the day as an arrow (run 2850) -----------------------------------------------------------------------

def reversal_point(g) -> int:
    """the tick s about which a mirror reads the day backwards: bit t of g(r) is bit s - t of r, on every root"""
    from physics.math import e8
    from physics.modem.readout import bits
    from physics.modem.stack import halves_mirror
    points = set(range(counts.DAY))
    for r in e8.ROOTS:
        x, y = bits(tuple(int(v) for v in r)), bits(halves_mirror.apply(g, r))
        points = {s for s in points if all(y[t] == x[(s - t) % counts.DAY] for t in range(counts.DAY))}
        if len(points) <= 1:
            break
    (s,) = points
    return s


def anchored_gaps(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    """the right hand's level less the left hand's at ticks 0 .. 30, both at level 0 at the day's start"""
    from physics.modem.stack import halves_apart
    return halves_apart.gaps(tuple(a), tuple(b), 0, counts.DAY)


def first_tick_apart(a: Sequence[int], b: Sequence[int]) -> tuple[int, int]:
    """counted forward from the day's start: the first tick at which the two hands are at different levels, and
    the sign of the gap then"""
    g = anchored_gaps(a, b)
    t = next(t for t in range(1, counts.DAY + 1) if g[t])
    return t, 1 if g[t] > 0 else -1


# ---- four classes kept in time and in a mirror (run 2851) --------------------------------------------------------------

def mean_lead(a: Sequence[int], b: Sequence[int]) -> Fraction:
    """the mean over the left hand's own period of the gap above its floor, the drift taken out: the right hand's
    mean phase lead, in levels"""
    period = own_turn.period(a)
    w = _wiggle(a, b)
    floor = min(w)
    return Fraction(sum((x - floor) // period for x in w), period)


def switch_class(a: Sequence[int], b: Sequence[int]) -> tuple:
    """(the left frame's shape, the mean lead, the size of the partner's hand)"""
    return role(a, b)[0], mean_lead(a, b), abs(partner_hand(a, b))


# ---- the one arrow at the switch (run 2852) ----------------------------------------------------------------------------

def _raster():
    from physics.modem.screen import raster
    return raster


def _index(r: Sequence[int]) -> int:
    from physics.math import e8
    return int(e8.INDEX[tuple(int(x) for x in r)])


def product(a: Sequence[int], b: Sequence[int]) -> int:
    return int(_raster().PROD[_index(a), _index(b)])


def pure(r: Sequence[int]) -> bool:
    """a root of the clocks the tick turns (W pair, gluons, ring; CRY-973): its bits add to nought over the day and
    repeat with period 2, 3 or 5"""
    return bool(_raster().PURE[_index(r)])


def bit_pairs(a: Sequence[int], b: Sequence[int]) -> Counter:
    """the pairs (bit of a, bit of b) read on theta at ticks 0 .. 29"""
    ra = _raster()
    i, j = _index(a), _index(b)
    return Counter((int(ra.BIT[ra.TICK_POW[t][i]]), int(ra.BIT[ra.TICK_POW[t][j]])) for t in range(counts.DAY))


def meetings_in_a_day(a: Sequence[int], b: Sequence[int], rule: str) -> int:
    """the ticks of the day at which the meeting rule acts on (w^t a, w^t b): 'pass' (opposite bits on theta),
    'pass_both' (opposite bits on the boundary's root), 'fuse' (<a, b> = -1 and a + b pure)"""
    ra = _raster()
    i, j = _index(a), _index(b)
    n = 0
    for t in range(counts.DAY):
        x, y = int(ra.TICK_POW[t][i]), int(ra.TICK_POW[t][j])
        if rule == 'fuse':
            if int(ra.PROD[x, y]) == -1:
                from physics.math import e8
                s = tuple(int(u) + int(v) for u, v in zip(e8.ROOTS[x], e8.ROOTS[y]))
                n += bool(ra.PURE[_index(s)])
        else:
            v = ra.THETA if rule == 'pass' else ra.BOUNDARY
            ga, gb = int(ra.PROD[x, v]), int(ra.PROD[y, v])
            n += ga + gb == 0 and abs(ga) == 1
    return n


def first_fusion(a: Sequence[int], b: Sequence[int], phase: int, ticks: int = 5 * counts.DAY, size: int = 256):
    """A left electron a and its joining frame h = b - a alone on one pixel of a raster (size pixels a side) at tick
    `phase` of the day, stepped forward with the fusion meeting (any root, run 2853): (the tick after the start at
    which they fuse, the root shown, read at tick zero), or None if they do not within `ticks`."""
    import numpy as np
    from physics.modem.screen import raster_meetings
    ra = _raster()
    h = joining_frame(a, b)
    p = raster_meetings.Raster(size, 'ii')
    p.meet, p.track = 'fuse', True
    p.add(np.array([[size // 2, size // 2]] * 2),
          np.array([ra.TICK_POW[phase][_index(a)], ra.TICK_POW[phase][_index(h)]], dtype=np.int16))
    p.t = phase
    for k in range(ticks):
        p.step(1)
        if p.log:
            t, _, _, _, _, made, _ = p.log[0]
            from physics.math import e8
            return k + 1, tuple(int(x) for x in e8.ROOTS[int(ra.at_tick_zero_arr(made, t)[0])])
    return None
