"""The day of sixty ticks and E9's own shift (run 2930).

Thirty ticks write a frame on the stack, and every root is back. A state of a weak doublet is then minus itself; after
sixty ticks, a day of two frames, everything is itself again. A year is two days, where the second loop of twenty-four
ticks is back as well. Light needs one frame, the left half of an electron two.

The sign after thirty ticks is a place on the coil: the equation's seven mirrors have it, and so have all nine with the
closing mirror half a round on; with the closing mirror at the coil's start the nine have the states back after thirty.
What needs the sixty either way is the shift: alpha and omega unequal, one frame leaves it open (body_matrix).

Loops: a storey's own, without the hub, has its states back after 12 ticks (E4, E5, E6), 24 (E7), 60 (E8). Leaving out
E8's hub, the next node on the long arm or the one after gives 30, 20 and 24 ticks, on the states 60, 40, 24; the last has
the ticks of the second loop. All three meet after 120, a year.

E9's bracket, with E_a(z) the sum of E_a t^m z^-m, a state of root a at the place z on the coil:

    [h t^n, E_a t^m] = <h, a> E_a t^(m+n),    [h t^n, E_a(z)] = <h, a> z^n E_a(z).

A state shifts every still direction by its own root, once, at the place where it stands: that is the vertex operator
(Frenkel and Kac 1980, Segal 1981) and nothing to put in. Two shifts by r, at z and z', of shares u and v leave the turn
u v <r, r> sin(phi' - phi), half their commutator: E9's own size, sqrt2 in q and in p of a shift one root long there.

In a day a body stands at the four quarters of the coil, one_plane, with its ticks' squares over the day's sum as shares,

    alpha/2,  i omega/2,  -alpha/2,  -i omega/2.

All ticks that stand at one quarter are gathered first, and the day goes round the coil once. The shares add up to
nought, and the turn is alpha omega <r, r>/2: delta for matter. Each frame adds half of it, and the second
frame's shift is minus the first's, there and back. One frame alone leaves the state shifted.

In the ticks' own order the sixty go round fifteen times: that path closes too, and its turn is not delta, 10/243 or
2/243 for an electron where delta is 2/9 (in_the_ticks_order, 23 Dec). The central equation takes neither path: its
step turns by a count over pairs of ticks, which has no order (pairs_of_ticks.py, run 2949).

Put in, for the path alone: that a body counts at each place by its ticks' squares, all ticks of one place together.
One frame at a time along the stack is what is left when a tick's reach, two frames, meets the return: an even number
of frames at a time does not come back (one_frame.py, run 2931).
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("a body counts at each place of its day by its ticks' squares, all ticks of one place together",)
BORROWED_LAWS: tuple[str, ...] = ()
Left = tuple[Fraction, Fraction]                                           # what is left of the shift, in q and in p


def _bm():
    from physics.observer.particles import body_matrix as BM
    return BM


# ------------------------------------------------------------------------------------------------ the names

@mass_cache()
def names() -> Mapping[str, int]:
    """ticks until every root is back; every state; every state and the second loop"""
    from physics.observer.particles import two_loops as TL
    loops = _bm()._oe().lifted_ticks()
    return {"frame": TL._ticks(_bm()._oe()._day()), "day": loops["day"], "year": math.lcm(*loops.values())}


def frames_to_return(name: str) -> set[int]:
    """after how many frames these states are themselves again; the photon is a still direction, and has no root"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    BM, frame = _bm(), names()["frame"]
    if name == "photon":
        still = sorted(set(range(len(BM._lifted(1)))) - {LW._idx(r) for r in BM._roots()})
        block = np.ix_(still, still)
        return {next(n for n in (1, 2) if np.array_equal(BM._lifted(n * frame)[block], np.eye(len(still))))}
    roots = ML._named(name) if name in ("gluon", "W") else [r for g in LW.generation_roots(name) for r in g]
    return {BM._days(tuple(int(x) for x in r)) for r in roots}              # body_matrix counts in thirties


@mass_cache()
def _arms() -> tuple[int, tuple[tuple[int, ...], ...]]:
    """E8's hub and its three arms, each from the hub outwards, the shortest first"""
    form = _bm()._ht()._form()
    joined = {i: [j for j in range(len(form)) if form[i, j] == -1] for i in range(len(form))}
    (hub,) = [i for i, js in joined.items() if len(js) > 2]                 # number: more than a chain has
    arms = []
    for first in joined[hub]:
        arm, before = [first], hub
        while further := [j for j in joined[arm[-1]] if j != before]:
            before = arm[-1]
            arm.append(further[0])
        arms.append(tuple(arm))
    return hub, tuple(sorted(arms, key=len))


def _simple(i: int) -> tuple[int, ...]:
    return tuple(int(i == j) for j in range(len(_bm()._ht()._form())))


def _back(mirrors) -> tuple[int, int]:
    """ticks until a loop of mirrors has the roots back, and the states"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import two_loops as TL
    on_roots = functools.reduce(np.matmul, [TL._mirror(np.array(a)) for a in mirrors])
    on_states = functools.reduce(np.matmul, [HM._lift(a) for a in mirrors])
    return TL._ticks(on_roots), TL._ticks(np.round(on_states).astype(int))


def nine_mirrors(half_a_round_on: bool) -> int:
    """ticks until the states are back under E8's eight mirrors and the closing one. The closing mirror's two halves stand
    a frame up and a frame down, so half a round on the coil turns both over and makes of its lift the lift undone"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import two_loops as TL
    top = _bm()._ht()._reader()
    closing = np.round(HM._lift(top)).astype(int)
    if half_a_round_on:
        closing = np.linalg.matrix_power(closing, 3)                        # number: a lift's fourth power is one
    eight = [np.round(HM._lift(_simple(i))).astype(int) for i in range(len(top))]
    return TL._ticks(functools.reduce(np.matmul, [*eight, closing]))


@mass_cache()
def storeys() -> Mapping[int, tuple[int, int]]:
    """E4 to E8: the two short arms and more and more of the long one"""
    _, (one, two, long) = _arms()
    return {len(one + two) + 1 + n: _back([_simple(i) for i in one + two + long[:n]]) for n in range(len(long) + 1)}


@mass_cache()
def along_the_arm() -> tuple[tuple[int, int], ...]:
    """leave out the hub, or the first or the second node of the long arm"""
    hub, (*_, long) = _arms()
    everything = range(len(_simple(0)))
    return tuple(_back([_simple(i) for i in everything if i != out]) for out in (hub, *long[:2]))


def all_three_are_back() -> tuple[int, int]:
    return tuple(math.lcm(*ticks) for ticks in zip(*along_the_arm()))


def rounds_a_year() -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(names()["year"] // t for t in ticks) for ticks in zip(*along_the_arm()))


# ------------------------------------------------------------------------------------------------ E9's own shift

def bracket_shifts_by_the_own_root() -> bool:
    """on the package's bracket; the centre's part is the form (h, E_a), nought"""
    from physics.math import e8
    from physics.math.e8 import bracket as B
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import shift_order as SO
    form, ad = SO._signed_form(), B.ad_matrices()
    still = sorted(set(range(len(form))) - {LW._idx(r) for r in e8.ROOTS})
    where = [LW._idx(r) for r in e8.ROOTS]
    for i, h in enumerate(still):
        unit = e8.Root(tuple(int(i == j) for j in range(len(still))))
        by = np.zeros(len(form))
        by[where] = [e8.inner(unit, r) for r in e8.ROOTS]
        if not np.array_equal(ad[h][:, where], np.diag(by)[:, where]) or form[h, where].any():
            return False
    return True


# ------------------------------------------------------------------------------------------------ the day

@mass_cache()
def places(sector: str) -> tuple[Fraction, ...]:
    """the shares of the coil's quarters, all of a day's ticks counted, each where the quarter turns have got to"""
    BM, day = _bm(), names()["day"]
    found = set()
    for v in BM._ht()._bodies(sector):
        g = BM._ht().values(v)
        squares = [sum(g[t % len(g)] ** 2 for t in range(k, day, 4)) for k in range(4)]   # number: quarters in a round
        found.add(tuple(Fraction(x, sum(squares)) for x in squares))
    (out,) = found
    return out


def _directions(many: int, frames: int) -> list[tuple[int, int]]:
    """z^n at the coil's quarters, in q and p"""
    quarter = _bm()._quarter()
    return [tuple(int(x) for x in np.linalg.matrix_power(quarter, k * frames)[:, 0]) for k in range(many)]


def _path(shares, frames: int = 1, length: int = 2, start: int = 0) -> tuple[Left, Fraction]:
    """shifts one after the other from a place on: (what is left, the turn)"""
    at = _directions(start + len(shares), frames)[start:]
    q = p = turn = Fraction(0)
    for u, (x, y) in zip(shares, at):
        turn += (q * y - p * x) * u * Fraction(length, frames)
        q, p = q + u * x, p + u * y
    return (q, p), turn


def day(sector: str, frames: int = 1, length: int = 2) -> tuple[Left, Fraction]:
    return _path(places(sector), frames, length)


def in_the_ticks_order(sector: str) -> set[tuple[bool, Fraction]]:
    """(does it close, the turn), a body each: every tick a shift of its own, one after the other, none gathered"""
    out, many = set(), names()["day"]
    for v in _bm()._ht()._bodies(sector):
        g = _bm()._ht().values(v)
        squares = [Fraction(g[t % len(g)] ** 2) for t in range(many)]
        left, turn = _path([x / sum(squares) for x in squares])
        out.add((not any(left), turn))
    return out


def own_order_angle(sector: str) -> Fraction:
    """the larger of the turns in the ticks' own order"""
    return max(abs(turn) for _, turn in in_the_ticks_order(sector))


def report_order() -> str:
    return "; ".join(f"{s} {sorted(str(t) for _, t in in_the_ticks_order(s))}" for s in ("leptons", "down", "up"))


def frame_alone(sector: str) -> tuple[Left, Fraction]:
    """thirty ticks with their own shares"""
    half = places(sector)[:2]
    return _path([x / sum(half) for x in half])


def two_frames(sector: str) -> tuple[tuple[Left, Fraction], tuple[Left, Fraction]]:
    shares = places(sector)
    half = len(shares) // 2
    return _path(shares[:half]), _path(shares[half:], start=half)


def step(r, sector: str):
    """a day's shift by r, as shift_order writes it, its turn from the pairs of ticks (pairs_of_ticks.py, run 2949); half a
    frame on the part of r on the clock of two is turned over (flipping_step.py, run 2944)"""
    from physics.observer.particles import flipping_step as FS
    from physics.observer.particles import shift_order as SO
    from physics.observer.particles import pairs_of_ticks as PT
    if not PT.closes(sector):
        raise ValueError("a day leaves the state shifted")
    return SO._nought(r), SO._nought(r), PT.turn(sector, length=SO._inner(r, FS.partner(r)))


def as_matrices_error(sector: str, levels: int = 40) -> float:              # number: the cut
    """the four shifts as matrices on an oscillator cut at some level, along a step one root long, read on its lowest"""
    from physics.math import alphabet
    low, i = np.diag(np.sqrt(np.arange(1, levels)), 1), alphabet.i()
    out = np.eye(levels)
    for u, (x, y) in zip(places(sector), _directions(4, 1)):                # number: quarters in a round
        z = math.sqrt(2) * float(u) * (x + i * y)
        w, v = np.linalg.eigh(i * (z * low.T - np.conj(z) * low))
        out = v @ np.diag(np.exp(-i * w)) @ v.conj().T @ out
    return float(abs(out[0, 0] - np.exp(i * float(day(sector)[1]))))
