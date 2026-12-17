"""Readings of the bit as a velocity (run 2768): is the bit a half of the One?

Every root has <alpha, alpha> = 2, so the One of a chronon is its half-norm, <alpha, alpha>/2 = 1. The bit
g_t = <w^t alpha, theta> [L CRY-1480] read in that unit is the part of the chronon along the reader theta:

    w^t alpha = h_t theta + x_perp,   h_t = <w^t alpha, theta>/<theta, theta> = g_t/2,
    1 = <w^t alpha, w^t alpha>/2 = h_t^2 + <x_perp, x_perp>/2,   so tau_t^2 := 1 - h_t^2 = <x_perp, x_perp>/2 >= 0.

The reflection s_0 = s_theta moves the chronon by g theta = 2 h theta, twice its distance to the mirror: the whole bit g is
the reflection's integer (and the stack's level jump, modem.stack.levels.stack_level_after), the half h the distance to the
mirror (the mirror level of modem.stack.size_two moves in halves). |h| = 1 only on the tick the chronon is +-theta.

Three readings of the bit as a velocity v_t, each with own time tau_t = sqrt(1 - v_t^2) a tick (CRY-1557's reading):

    whole    v = g        tau^2 in {1, 0, -3}: -3 on the 60 roots' size-two tick (CRY-1651)
    cosine   v = g/2      tau^2 in {1, 3/4, 0}: h, the cosine of the angle between the chronon and the reader (every root
                          has norm 2); tau the part across the reader; never negative
    sign     v = sgn g    tau^2 in {1, 0}: every carrying tick at the fastest

The counts (E, Q), alpha = E/30, omega = Q/30 and the clock N = alpha/omega do not depend on the reading (v = 0 iff g = 0).
The reading is the ledger's setting bit_reading (config, run 2770; value "whole", an interpretation; the cosine is a
candidate ansatz that turned law tests red as the default): every function here, the places
(modem.screen.places.Places) and modem.stack.size_two take their default from it, and an explicit reading= overrides it.
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt

import numpy as np

from physics import config
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.math.e8 import CARTAN, ROOTS, THETA, Root, inner

BORROWED_LAWS: tuple[str, ...] = ("law_the_bit_is_twice_spin",)

READINGS = ("whole", "cosine", "sign")

_THETA_NORM = inner(THETA, THETA)            # 2


def velocity(g: int | Fraction, reading: str | None = None) -> int | Fraction:
    """The bit (or a place's summed bit) read as a velocity on one line, in units of the fastest; with no reading given,
    the ledger's (setting: bit_reading, whole since run 2770)."""
    if reading is None:
        reading = config.get("bit_reading")
    if reading == "whole":
        return g
    if reading == "cosine":
        return Fraction(g, _THETA_NORM)
    if reading == "sign":
        return (g > 0) - (g < 0)
    raise ValueError(f"unknown reading {reading!r}; one of {READINGS}")


def own_time_squared(g: int, reading: str | None = None) -> Fraction:
    """tau^2 = 1 - v^2 for one tick."""
    v = velocity(g, reading)
    return 1 - Fraction(v) ** 2


def _form(u, v) -> Fraction:
    """<u, v> = u^T C v for vectors with fractional entries (simple-root coordinates)."""
    return sum((Fraction(u[i]) * int(CARTAN[i, j]) * Fraction(v[j]) for i in range(8) for j in range(8)), Fraction(0))


def along_and_across(root: Root, t: int) -> tuple[Fraction, Fraction]:
    """(h, <x_perp, x_perp>/2) for x = w^t alpha: the part along theta in units of theta and the half-norm of the part
    across, computed from the vector itself (not from 1 - h^2)."""
    w = tick.tick_matrix()
    x = np.array(root, dtype=np.int64)
    for _ in range(t):
        x = w @ x
    h = Fraction(inner(x, THETA), _THETA_NORM)
    perp = [Fraction(int(a)) - h * b for a, b in zip(x, THETA)]
    return h, _form(perp, perp) / 2


def _sqrt(q: Fraction) -> tuple[Fraction, Fraction]:
    """sqrt(q) = a + b sqrt3 exactly for q >= 0 a rational square or three times one; ValueError otherwise."""
    if q < 0:
        raise ValueError(f"tau^2 = {q} < 0: no real own time")
    for k, out in ((1, lambda r: (r, Fraction(0))), (3, lambda r: (Fraction(0), r))):
        n, d = (q / k).numerator, (q / k).denominator
        rn, rd = isqrt(n), isqrt(d)
        if rn * rn == n and rd * rd == d:
            return out(Fraction(rn, rd))
    raise ValueError(f"sqrt({q}) is not in Q(sqrt3)")


def day_own_time(root: Root, reading: str | None = None) -> tuple[Fraction, Fraction]:
    """sum_t tau_t over a day as (a, b), the sum being a + b sqrt3; ValueError where a tick has no real own time."""
    a = b = Fraction(0)
    for g in readout.bits(root):
        x, y = _sqrt(own_time_squared(g, reading))
        a, b = a + x, b + y
    return a, b


def drift(root: Root, reading: str | None = None) -> Fraction:
    """sum_t v_t over a day: the day's drift on one line."""
    return sum((Fraction(velocity(g, reading)) for g in readout.bits(root)), Fraction(0))


def day_squares(root: Root, reading: str | None = None) -> tuple[Fraction, Fraction]:
    """(sum_t v_t^2, sum_t tau_t^2) over a day; they add to the day, 30."""
    v2 = sum((Fraction(velocity(g, reading)) ** 2 for g in readout.bits(root)), Fraction(0))
    return v2, tick.DAY - v2


def the_one_on_both_levels(reading: str) -> dict[str, bool]:
    """Over the 240 roots: (per tick) tau^2 >= 0 on every tick; (share of own time) sum_t tau_t = E, so alpha = E/30 is
    the share of own time; (linear drift) sum_t v_t = c <alpha, b> with one c for all roots (b = modem.day_sums.day_vector)."""
    b = day_sums.day_vector()
    per_tick = all(own_time_squared(g, reading) >= 0 for r in ROOTS for g in readout.bits(r))
    share = per_tick and all(day_own_time(r, reading) == (readout.counts(r)[0], 0) for r in ROOTS)
    ratios = {drift(r, reading) / inner(r, b) for r in ROOTS if inner(r, b) != 0}
    zero_ok = all(drift(r, reading) == 0 for r in ROOTS if inner(r, b) == 0)
    return {"per tick": per_tick, "share of own time": share, "linear drift": len(ratios) == 1 and zero_ok}


_S2 = Fraction(3, 4)   # number: |eps_i/2|^2 = 3 (1/2)^2, the screen's corner (CRY-656); |s_i|^2 for the screen's corners s_i = eps_i/2 (CRY-656)


def screen_step_split(g: int) -> tuple[Fraction, Fraction]:
    """The step g e_j on the four links split as CRY-656 splits sum a^2 = |x|^2 + (T/2)^2 (T = sum a, x = sum a_i s_i):
    (|x|^2, (T/2)^2) = (3/4 g^2, g^2/4). The same for every link j."""
    return _S2 * g * g, Fraction(g, 2) ** 2
