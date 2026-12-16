"""Why the families' phase reads the sides and the observer's angle the ticks (tests/modem/modulation/test_why_sides.py).

A vector v has its day of bits g_t = <w^t v, theta>, and the tick splits it into the modem's carriers d = 1, 2, 3, 5
(modem.modulation): g_t = sum_d <w^t P_d v, theta>. The two pairs of counts of modem.demodulation.two_pairs read this day
differently:

    the sides are quadratic in the carriers (Parseval on the day):
        E_e - E_o = 2 DAY c_1 c_2,             c_d = <P_d v, theta>, c_1 = -Y/5, c_2 = T3   (the beat: -12 Y T3)
        E_e + E_o = DAY sum_d b_d(v) b_d(theta)/rank_d                                        (the power)
        u_s = 2 c_1 c_2 / (B/DAY)             the steady-two beat over the mean power a tick;
    the ticks count where the bits are (E zeros, Q non-zeros): not a function of the carriers' brightness once two
    roots meet (8 classes of the sums of two roots carry several tick pairs).

Only the steady carrier and the carrier of two beat at the period of two (k/d + k'/d' = 1/2 needs d, d' = 1, 2), so the
clock of two in the squared bits is exactly hypercharge times weak isospin: the charge mechanism and the period-two
mechanism are one. A pair's phase (the families' rule fuses a Yukawa pair a + b) reads the sides because the sides add
with the meeting's interference, (E_e, E_o)(a + b) = sides(a) + sides(b) + 2 (<g_a, g_b>_even, <g_a, g_b>_odd); the
tick counts have no such term.

The 2/9 at the thirds: on the roots it is one fact, the clock of three seen on each half of the clock of two (the
gluons light only the carrier of three, one empty tick in three; the X roots light 1, 2, 3, and their half days have a
third and two thirds of their ticks with a bit: the 18 roots lighting three and not five). The leptons' 2/9 (the
fused pair, period 10, no carrier of three) is a second fact: the beat at a third of the mean power, u_s = -9/27.

Side: the modem (reads e8, machine, particles' labels, the modem).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Callable, Iterable, Sequence

from physics.math import kind as P
from physics.math.e8 import CARTAN, Root
from physics.math.e8 import THETA as _THETA
from physics.machine import tick
from physics.modem import readout
from physics.modem import modulation as M
from physics.modem.demodulation import two_pairs as TP

STEADY, TWO, THREE, FIVE = M.CARRIERS
THETA = Root(_THETA)
HALF = tick.DAY // TWO                                # ticks in a half day (the even, or the odd, ticks)


def _vec(v: Sequence[int]) -> tuple[int, ...]:
    return tuple(int(x) for x in v)


# ---- the carriers' amplitudes and powers ----------------------------------------------------------------------------

@lru_cache(maxsize=None)
def amplitude(v: Sequence[int], d: int) -> Fraction:
    """c_d = <P_d v, theta>: the carrier d's bit at t = 0. For d = 1 the steady value of every tick, for d = 2 the
    value at the even ticks (minus it at the odd)."""
    P_ = M.projector(d)
    v = _vec(v)
    n = len(v)
    piece = [sum((P_[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]
    return sum((piece[i] * int(CARTAN[i, k]) * THETA[k] for i in range(n) for k in range(n)), Fraction(0))


@lru_cache(maxsize=None)
def brightness(v: Sequence[int], d: int) -> Fraction:
    """b_d(v) = |P_d v|^2 (modulation.brightness_of)."""
    return M.brightness_of(_vec(v), d)


def brightnesses(v: Sequence[int]) -> tuple[Fraction, ...]:
    return tuple(brightness(_vec(v), d) for d in M.CARRIERS)


def lit(v: Sequence[int]) -> set[int]:
    """The carriers v lights (non-zero brightness)."""
    return {d for d in M.CARRIERS if brightness(_vec(v), d)}


def beat(v: Sequence[int]) -> Fraction:
    """2 DAY c_1 c_2: the steady carrier times the carrier of two, the squared bits' wave of period two over a day."""
    v = _vec(v)
    return TWO * tick.DAY * amplitude(v, STEADY) * amplitude(v, TWO)


def mean_power(v: Sequence[int]) -> Fraction:
    """B/DAY = sum_d b_d(v) b_d(theta)/rank_d: the day's power a tick, carrier by carrier."""
    v = _vec(v)
    return sum((brightness(v, d) * brightness(THETA, d) / M.rank(d) for d in M.CARRIERS), Fraction(0))


def side_u_from_the_carriers(v: Sequence[int]) -> Fraction:
    """u_s = 2 c_1 c_2 / (B/DAY): the beat over the mean power."""
    v = _vec(v)
    return TWO * amplitude(v, STEADY) * amplitude(v, TWO) / mean_power(v)


def carriers_beating_at_two() -> set[tuple[int, int]]:
    """The pairs of different carriers d < d' with primitive frequencies k/d, k'/d' adding to half a turn (mod 1)."""
    def freqs(d: int) -> set[Fraction]:
        return {Fraction(k, d) for k in range(d) if gcd(k, d) == 1} if d > 1 else {Fraction(0)}
    half = Fraction(1, 2)
    out = set()
    for i, d in enumerate(M.CARRIERS):
        for e in M.CARRIERS[i + 1:]:
            if any((x + y) % 1 == half for x in freqs(d) for y in freqs(e)):
                out.add((d, e))
    return out


# ---- the charges ------------------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _simple_charges() -> tuple[tuple[Fraction, Fraction], ...]:
    n = len(THETA)
    out = []
    for i in range(n):
        p = P.particle(Root(tuple(1 if j == i else 0 for j in range(n))))
        out.append((p.Y, p.T3))
    return tuple(out)


def charges(v: Sequence[int]) -> tuple[Fraction, Fraction]:
    """(Y, T3) of any lattice vector, linear from the simple roots' labels."""
    sc = _simple_charges()
    v = _vec(v)
    return (sum((x * y for x, (y, _) in zip(v, sc)), Fraction(0)), sum((x * t for x, (_, t) in zip(v, sc)), Fraction(0)))


def interference(a: Sequence[int], b: Sequence[int]) -> tuple[int, int]:
    """2 (<g_a, g_b> over the even ticks, over the odd ticks): what the meeting adds to the sides of a + b."""
    ga, gb = readout.bits(_vec(a)), readout.bits(_vec(b))
    ev = sum(x * y for t, (x, y) in enumerate(zip(ga, gb)) if t % TWO == 0)
    od = sum(x * y for t, (x, y) in enumerate(zip(ga, gb)) if t % TWO)
    return TWO * ev, TWO * od


# ---- the half days ----------------------------------------------------------------------------------------------------

def half_day_ticks(v: Sequence[int]) -> tuple[int, int]:
    """(Q_e, Q_o): the ticks with a bit among the even and among the odd ticks of the day."""
    g = readout.bits(_vec(v))
    return (sum(1 for t, x in enumerate(g) if x and t % TWO == 0), sum(1 for t, x in enumerate(g) if x and t % TWO))


def half_day_products(v: Sequence[int]) -> tuple[Fraction, Fraction]:
    """The share product on each half day: (Q_h/HALF)(1 - Q_h/HALF)."""
    return tuple(Fraction(q, HALF) * (1 - Fraction(q, HALF)) for q in half_day_ticks(v))  # type: ignore[return-value]


# ---- maps on E8 -------------------------------------------------------------------------------------------------------

def holds_a_root_sum(roots: Iterable[Sequence[int]]) -> bool:
    """Whether a, b and a + b are all in the set for some a, b."""
    s = {_vec(r) for r in roots}
    return any(tuple(x + y for x, y in zip(a, b)) in s for a in s for b in s)


def ticked(a: Sequence[int]) -> Root:
    """w a: the root one tick on."""
    w = tick.tick_matrix()
    v = _vec(a)
    return Root(tuple(int(sum(int(w[i, k]) * v[k] for k in range(len(v)))) for i in range(len(v))))


# ---- what the carriers fix --------------------------------------------------------------------------------------------

def side_reading(v: Sequence[int]) -> tuple[int, int]:
    """(B, |E_e - E_o|): the sides up to the swap a tick makes."""
    ev, od = TP.sides(_vec(v))
    return ev + od, abs(ev - od)


def _classes(vectors: Iterable[Sequence[int]], reading: Callable) -> dict:
    out: dict = {}
    for v in vectors:
        out.setdefault(brightnesses(v), set()).add(reading(v))
    return out


def fixed_by_the_carriers(vectors: Iterable[Sequence[int]], reading: Callable) -> bool:
    """Whether the brightness (b_1, b_2, b_3, b_5) fixes the reading on the vectors."""
    return all(len(s) == 1 for s in _classes(vectors, reading).values())


def classes_not_fixed(vectors: Iterable[Sequence[int]], reading: Callable) -> int:
    """The number of brightness classes on which the reading takes two values or more."""
    return sum(1 for s in _classes(vectors, reading).values() if len(s) > 1)
