"""The body matrix in the central equation (run 2928).

Lifted from the roots to the states, half a day is a quarter turn J on a weak doublet: up to down to minus up. So the
doublets come back after two days, everything else after one. Every tick t puts the square of the state's value g(t)
(hub_ticks) on the end e the quarter turns have reached, and the day's sum is a two by two matrix,

    M = sum g(t)^2 (J^t e)(J^t e)^T = diag(even, odd),
    tr M = E,    M_11 - M_22 = p,    4 det M = m^2,    delta = det M / (tr M)^2 = det rho,    rho = M / tr M.

Half a day turns M into J M J^T, the weak partner's. A square has no sign, and a sum no order.

The two ends lie on the coil that the ticks make round the stack's straight line, x = e^(i phi) apart. In two days the
shifts of a state add up to (alpha + omega x)(1 + x^2). With alpha and omega unequal that is nought only for x = +-i: a
state comes back with its shift when its ends are a quarter round apart, so a day is half a round, or an odd number of them.
With equal ends, no weak charge or a whole one, one day closes at x = -1.

The shift by a root r is made through rho: rho takes the unit square on the coil's plane (q, p) to a figure of area
det rho, whichever two directions at right angles span the square, and Weyl's relation turns the state by that area,
<r, r>/2 det rho. No way and no order of the ticks is named; the sign is the hand of J, the way the day goes round.
E9's own size of the shift, over the sixty ticks after which all states are back, is in day_of_sixty.py (run 2930); here
'day' is the thirty ticks of a frame.
"""
from __future__ import annotations

import collections
import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
Table = tuple[tuple, tuple]                                                # two rows of two


def _ht():
    from physics.observer.particles import hub_ticks as HT
    return HT


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


def _roots() -> list[Vec]:
    return [r for r, _ in _ht()._table()]


def _day_ticks() -> int:
    return len(_ht()._going_round())


# ------------------------------------------------------------------------------------------------ the quarter turn

@mass_cache()
def _lifted(ticks: int) -> np.ndarray:
    """so many ticks of the lifted day, on the 248"""
    return np.linalg.matrix_power(np.round(_oe()._lifted()["day"]).astype(int), ticks)


def _partner(v) -> Vec:
    """the weak mirror"""
    from physics.observer.particles import two_loops as TL
    return tuple(int(x) for x in TL._mirror(np.array(_oe()._weak())) @ np.array(v))


def _on_two_ends(r: Vec) -> Table:
    """half a day on a state and on what half a day makes of it, in these two"""
    from physics.observer.particles import lifted_wheel as LW
    a, b = LW._idx(r), LW._idx(_partner(r))
    J = _lifted(_day_ticks() // 2)
    there = int(J[b, a])
    return (int(J[a, a]), int(J[a, b]) * there), (int(J[b, a]) * there, int(J[b, b]))


def _is_a_doublets(r: Vec) -> bool:
    return abs(_ht()._tb()._inner(r, _oe()._weak())) == 1


def quarter_turns() -> dict[Table, int]:
    return dict(collections.Counter(_on_two_ends(r) for r in _roots() if _is_a_doublets(r)))


@mass_cache()
def _quarter() -> np.ndarray:
    (J,) = quarter_turns()
    return np.array(J)


@mass_cache()
def _days(r: Vec) -> int:
    from physics.observer.particles import lifted_wheel as LW
    i = LW._idx(r)
    return next(d for d in range(1, len(_quarter()) ** 2 + 1) if _lifted(d * _day_ticks())[i, i] == 1)


def days_to_return() -> dict[int, int]:
    """after how many days a state is itself again, sign and all"""
    return dict(collections.Counter(_days(r) for r in _roots()))


def two_days_means_unequal_ends() -> bool:
    ends = {r: _ht()._even_odd(r) for r in _roots()}
    return all((_days(r) == 1) == (a == b) for r, (a, b) in ends.items())


# ------------------------------------------------------------------------------------------------ the matrix

def _ends_at(ticks: int) -> list[np.ndarray]:
    """J^t e for t = 0, 1, ..."""
    out = [np.array((1, 0))]
    for _ in range(ticks - 1):
        out.append(_quarter() @ out[-1])
    return out


def matrix(v) -> Table:
    """the day's squares on the two ends"""
    M = sum(g * g * np.outer(z, z) for g, z in zip(_ht().values(v), _ends_at(_day_ticks())))
    return tuple(tuple(int(x) for x in row) for row in M)


def matrix_of(sector: str) -> Table:
    """one for all of the sector's bodies"""
    (M,) = {matrix(v) for v in _ht()._bodies(sector)}
    return M


def _trace(M: Table):
    return M[0][0] + M[1][1]


def _det(M: Table):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def rho(sector: str) -> Table:
    M = matrix_of(sector)
    return tuple(tuple(Fraction(x, _trace(M)) for x in row) for row in M)


def delta(sector: str) -> Fraction:
    return _det(rho(sector))


def _tried() -> list[tuple[Vec, Table]]:
    return [(v, matrix(v)) for v in _ht()._tried()]


def half_a_day_is_the_weak_partner() -> bool:
    J = _quarter()
    vs = _roots() + [v for s in _sectors() for v in _ht()._bodies(s)]
    return all(np.array_equal(J @ np.array(matrix(v)) @ J.T, matrix(_partner(v))) for v in vs)


def _sectors() -> tuple[str, ...]:
    from physics.observer.particles import one_formula as F
    return F.SECTORS


def trace_is_the_energy() -> bool:
    from physics.observer.particles import one_formula as F
    return all(_trace(M) == F.energy(v) for v, M in _tried())


def difference_is_the_momentum() -> bool:
    """up to one sign for all, which end is called the first"""
    from physics.observer.particles import one_formula as F
    pairs = [(M[0][0] - M[1][1], F.momentum(v)) for v, M in _tried()]
    return any(all(d == s * p for d, p in pairs) for s in (1, -1))


def determinant_is_the_mass() -> bool:
    from physics.observer.particles import one_formula as F
    return all(4 * _det(M) == F.energy(v) ** 2 - F.momentum(v) ** 2 and M[0][1] == M[1][0] == 0 for v, M in _tried())


# ------------------------------------------------------------------------------------------------ the coil

def quarters_that_close(M: Table, days: int) -> set[int]:
    """how many quarter rounds the ends may be apart, for the shifts of so many days to add up to nought. The shifts are
    alpha, omega, alpha, omega ... each one step x further round; a root of that polynomial must lie on the circle, and
    here such a root is a power of i or there is none"""
    ends = [M[0][0], M[1][1]] * days
    out = set()
    for x in np.roots(ends[::-1]):
        if abs(abs(x) - 1) < 1e-9:
            quarters = np.angle(x) / (alphabet.half_turn() / 2)
            if abs(quarters - round(quarters)) > 1e-9:
                raise ValueError("closes at another angle")
            out.add(round(quarters) % 4)
    return out


# ------------------------------------------------------------------------------------------------ the shift

def _shift(r, z):
    """by r, so much in q and so much in p"""
    from physics.observer.particles import shift_order as SO
    return SO._scaled(z[0], r), SO._scaled(z[1], r), Fraction(0)


def _frames() -> list[Table]:
    """pairs of directions at right angles, in fractions"""
    sides = [(1, 0, 1), (3, 4, 5), (5, 12, 13), (0, 1, 1), (-8, 15, 17)]    # number: some right triangles
    return [((Fraction(a, c), Fraction(b, c)), (Fraction(-b, c), Fraction(a, c))) for a, b, c in sides]


def step(r, table: Table, frame: Table | None = None):
    """the shift by r through rho: what rho makes of the one direction, then of the other, a quarter turn on"""
    from physics.observer.particles import shift_order as SO
    one, other = ([sum(x * y for x, y in zip(row, e)) for row in table] for e in frame or _frames()[0])
    return SO.then(_shift(r, other), _shift(r, one))


def turns_in_any_frame(sector: str) -> set[Fraction]:
    """what the figure adds to the straight way: Weyl's turn of the two sides"""
    return {step(_ht()._step(sector), rho(sector), f)[2] for f in _frames()}


def two_days(sector: str) -> tuple[bool, Fraction]:
    """(does the path close, its turn): the four sides, rho times J^k e"""
    from physics.observer.particles import shift_order as SO
    r, table, total = _ht()._step(sector), np.array(rho(sector)), None
    for z in _ends_at(4):                                                  # number: quarters in a round
        s = _shift(r, table @ z)
        total = s if total is None else SO.then(s, total)
    return not any(total[0]) and not any(total[1]), total[2]


def two_days_tick_by_tick(sector: str) -> set[tuple[bool, Fraction]]:
    """the same with each tick's square on its own, in the order of time"""
    from physics.observer.particles import shift_order as SO
    r, out, ticks = _ht()._step(sector), set(), 2 * _day_ticks()
    for squares in {tuple(x * x for x in _ht().values(v)) for v in _ht()._bodies(sector)}:
        q = p = turn = 0
        for t, (a, b) in enumerate(_ends_at(ticks)):
            size = squares[t % len(squares)]
            turn += q * size * b - p * size * a
            q, p = q + size * a, p + size * b
        out.add((not q and not p, Fraction(int(turn), 2 * sum(squares) ** 2) * SO._inner(r, r)))
    return out


# ------------------------------------------------------------------------------------------------ the year

def rounds_until_both_are_back() -> tuple[int, dict[str, int]]:
    """(ticks, rounds of each loop) until the lifted day and the lifted second loop are both back"""
    loops = _oe().lifted_ticks()
    both = math.lcm(*loops.values())
    return both, {k: both // n for k, n in loops.items()}
