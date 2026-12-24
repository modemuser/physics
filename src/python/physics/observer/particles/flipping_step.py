"""One rule for the turn of one mirror and of two (run 2944).

THE TURN IS AN AREA. A state shifts by its own root at the four quarters of the coil, alpha/2, i omega/2, -alpha/2, -i omega/2
(day_of_sixty.py). The quarters lie half a frame apart, fifteen ticks, and in fifteen ticks the clock of three and the clock of
five are home and the clock of two is over: half a frame is the weak mirror. So a step d of the state stands at the second and
fourth quarter as d', its part on the clock of two turned over, and the shifts, which close, turn the state by

    alpha omega <d, d'>/2 = delta (|d|^2 - 2 w^2)/2.

A step of the generations lies in the ring, d' = d, and turns by delta as before. A mass step of n mirrors has |d|^2 = 2 n and
w^2 = 1/2 whatever n (mass_in_ticks.py), so it turns by

    (n - 1/2) delta:    delta/2 for one mirror, 3 delta/2 for two.

It adds up mirror by mirror: one with a part on the clock of two turns by delta/2, one without by delta, and two in one go are
one of each. There and back that leaves |cos(n quarter + (n - 1/2) delta)|, sin(delta/2) for electrons, down quarks and the two
lighter up quarks, cos(3 delta/2) for the heaviest.

In run 2940 a mirror had been given the turn of a generation's step because it is as long.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _ds():
    from physics.observer.particles import day_of_sixty as DS
    return DS


def _inner(a, b) -> int:
    from physics.observer.particles import by_the_clocks as BC
    return int(np.array(a) @ BC._form() @ np.array(b))


@mass_cache()
def _weak() -> Vec:
    from physics.observer.particles import one_exchange as OE
    (w,) = [r for kind, r in OE._seven() if kind == "weak"]
    return w


def partner(d) -> Vec:
    """d with its part on the clock of two turned over: the mirror in the weak root"""
    k = _inner(d, _weak())
    return tuple(int(x) - k * y for x, y in zip(d, _weak()))


def half_a_frame_is_the_weak_mirror() -> bool:
    from physics.math import e8
    from physics.observer.particles import one_exchange as OE
    half = np.linalg.matrix_power(np.rint(OE._day()).astype(int), _ds().names()["frame"] // 2)
    return all(tuple(int(x) for x in half @ np.array(r)) == partner(r) for r in e8.ROOTS)


def left_halves_become_their_weak_partners() -> bool:
    """on the lifted states, up to a sign; the right halves stay"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import one_exchange as OE
    half = np.linalg.matrix_power(np.round(OE._lifted()["day"]).astype(int), _ds().names()["frame"] // 2)
    return all(abs(half[LW._idx(partner(a)), LW._idx(a)]) == 1 and (partner(a) == a) == (side == 1)
               for s in ("leptons", "down", "up") for side in (0, 1) for a in FP._halves(s)[side])


# ------------------------------------------------------------------------------------------------ the area

def _round(d, sector: str) -> tuple[bool, Fraction]:
    """the four shifts one after the other, each by the step as it stands there: (do they close, the turn in units where a step
    of |d|^2 = 2 that stays as it is turns by delta)"""
    DS, still = _ds(), len(d)
    q, p, turn = [Fraction(0)] * still, [Fraction(0)] * still, Fraction(0)
    shares = DS.places(sector)
    unit = np.eye(still, dtype=int)
    form = np.array([[_inner(a, b) for b in unit] for a in unit])

    def product(a, b) -> Fraction:
        return sum((a[i] * int(form[i, j]) * b[j] for i in range(still) for j in range(still) if form[i, j]), Fraction(0))
    for k, (u, (x, y)) in enumerate(zip(shares, DS._directions(len(shares), 1))):
        at = d if k % 2 == 0 else partner(d)
        dq, dp = [u * x * c for c in at], [u * y * c for c in at]
        turn += product(q, dp) - product(p, dq)
        q, p = [a + b for a, b in zip(q, dq)], [a + b for a, b in zip(p, dp)]
    return not any(q) and not any(p), turn


def _in_delta(d, sector: str) -> Fraction:
    from physics.observer.particles import mass_in_ticks as MT
    closes_, turn = _round(d, sector)
    assert closes_ and abs(turn) == abs(MT.delta(sector) * Fraction(_inner(d, partner(d)), 2))
    return abs(turn) / MT.delta(sector)


def _mass_steps(sector: str) -> list[Vec]:
    from physics.observer.particles import mass_in_ticks as MT
    return [tuple(int(x) for x in d) for same in (True, False) for d in MT._differences(sector, same)]


def _generation_steps(sector: str) -> list[Vec]:
    from physics.observer.particles import fewer_put_ins as FP
    return [tuple(x - y for x, y in zip(a, b)) for half in FP._halves(sector) for a in half for b in half if a != b]


def closes(sector: str) -> bool:
    return all(_round(d, sector)[0] for d in _mass_steps(sector) + _generation_steps(sector))


def generation_step_in_delta(sector: str) -> Fraction:
    (one,) = {_in_delta(d, sector) for d in _generation_steps(sector)}
    return one


def mass_step_in_delta(sector: str) -> dict[int, Fraction]:
    """mirrors in the step -> its turn over delta, one answer each"""
    found = {(_inner(d, d) // 2, _in_delta(d, sector)) for d in _mass_steps(sector)}
    assert len(found) == len({n for n, _ in found})
    return dict(sorted(found))


@mass_cache()
def of_a_mirror(i: int) -> Fraction:
    """the i-th still turn's own, over delta: one for all the mirrors it is made of"""
    from physics.observer.particles import still_turns as ST
    (one,) = {Fraction(_inner(h, partner(h)), 2) for h in ST.turns()[i].mirrors}
    return one


def still_turns_in_delta() -> dict[str, set[Fraction]]:
    from physics.observer.particles import still_turns as ST
    out: dict[str, set[Fraction]] = {"weak": set(), "step": set()}
    for i, t in enumerate(ST.turns()):
        out["weak" if _inner(t.mirrors[0], _weak()) else "step"].add(of_a_mirror(i))
    return out


def pairs_in_delta() -> set[Fraction]:
    """the up quarks' two in one go"""
    from physics.observer.particles import two_in_one_go as TG
    return {of_a_mirror(i) + of_a_mirror(j) for i, j in TG._joining("up")}
