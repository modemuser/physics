"""The alphabet: the machine's four durations as Hebrew letters, and the shares of a chronon (14 Dec).

The durations, each from the one before:

    ALEPH   ℵ  the tick     1      one step of time, one turn of the nine reflections of affine E8; its thing is the
                                   chronon chi, with its two shares alpha (the empty ticks) and omega (the ticks that
                                   carry a bit), alpha + omega = 1
    GIMEL   ℷ  the hour    10      a third of a day, ℸ/3; its thing is colour, the pair mu, xi on the tick's carrier of
                                   three (labels.hour_pair)
    DALETH  ℸ  the day     30      thirty ticks, the order of the tick on E8 (E8's Coxeter number); one frame, one
                                   level of the stack; its thing is the holon rho
    BETH    ℶ  the year   120      four days, one frame on each of E12's four links (and the sum of E9's squared
                                   marks); its thing is the body delta

The shares' formulas, for any two shares of one whole, written in alpha and omega:

    alpha + omega = 1
    u = omega - alpha,  N = alpha/omega = (1-u)/(1+u),  psi = 2 omega = 1 + u,  psi^2 = (1+u)^2,
    4 alpha omega = N psi^2 = 1 - u^2,  1/T = ln(alpha/omega)

A root has two pairs of whole counts over a day (modem.demodulation.two_pairs, tests/modem/demodulation/test_two_pairs.py), and alpha, omega
name only the first (the owner's rule, 15 Dec, ONE-418): its ticks (E, Q), alpha = E/(E+Q) the empty ticks,
omega = Q/(E+Q) the ticks with a bit (alpha(), omega(), tick_shares(); E + Q = DAY on a root), alpha omega the
observer's angle per tick. Its sides (E_e, E_o), B = E_e + E_o, have the side shares sigma_e = E_e/B,
sigma_o = E_o/B (sigma_e(), sigma_o(), side_shares(); side_shares_from_u() the way down), u_s = sigma_e - sigma_o;
the formulas read them in the alpha, omega slots as (sigma_o, sigma_e) (N = sigma_o/sigma_e, psi = 2 sigma_e,
4 sigma_e sigma_o = 1 - u_s^2).

The full turn (15 Dec, run 2596): the 2 pi is one shared object, the full turn, together with i, e and 1:

    turn()          TURN = config "turn" (the given, the modem's unit), read at call time and never captured
    half_turn()     pi = TURN/2, the half turn (half_turn_exact() for sympy; turn_atoms() the symbols the turn is made of)
    quarter_turn()  i = e^(i TURN/4):  i^2 = -1, four quarter turns are the turn
    Euler           e^(i TURN) = 1: the counted day S^DAY = 1 read through the modem, each tick an angle TURN/DAY,
                    S^u = sum_j P_j e^(i TURN j u/DAY) (observer.particles.anomalous_moment.continuous_power)
    turn_exact()    the same turn as an exact sympy number, (TURN/pi) pi = 2 pi

The chronon's i, the base e and the golden phi (15 Dec, run 2601): one shared object each.

    i()             the chronon's own i: a chronon is a quaternion (CHRONON_UNITS 1, e_x, e_y, e_z, chronon_product
                    Hamilton's, in whole numbers); its first unit with square -1, e_x, read in the chronon's complex form
                    q = (q0 + q1 i) + (q2 + q3 i) j as q0 + q1 i (i_exact() for sympy). The day does not hold it:
                    w^DAY = 1 puts the tick's eigenvalues among the DAY-th roots of unity, which hold -1 (DAY even) and
                    not i (4 does not divide DAY); E8 holds it as its icosians, 30 roots x with x x = -1
    spiral(x)       e^(i TURN x), x a fraction of the turn: the chronon's spiral, the phase of complex time;
                    quarter_turn() = spiral(1/4) = i is Euler's link between the turn and the chronon's i
    e()             e, the base of the modem's continuous power (e_exact() for sympy): the machine counts no e
    phi()           the golden ratio, forced and not given: 2 cos(TURN/10) = phi, phi^2 = phi + 1, a number of the day's
                    field Q(zeta_DAY); sqrt5 = 2 phi - 1 (phi_exact() for sympy)

The machine (E8, the tick, the stack) uses whole numbers, fractions, phi, -1 and i; the turn, pi and e enter at the
modem (tests/math/test_turn.py: the storeys' guard and its allowlist).

Only the full turn is counted: the tick's half day S^15 is not -1 (it negates 2 of the 240 roots), while E8's Coxeter
element has c^15 = -1 (tests/math/test_turn.py). Every 2 pi of the package reads turn(), and since run 2598 every pi is a
fraction of it (pi the half turn, pi/2 the quarter, pi/4 the eighth); tests/math/test_turn.py guards both.

Exact Fractions wherever the value is rational; 1/T is a logarithm (a float). This module reads nothing of the
package but the counts (physics.math.counts, which reads E8 alone: the day, the hour and the year are computed there, never
typed here) and the settings (config, read inside turn()): every side may read it (physics.sides puts it with the
math).
"""
from __future__ import annotations

import cmath
import functools
import math
from fractions import Fraction
from typing import Any, Callable, Sequence

from physics.math import counts

ALEPH = 1                 # ℵ, the tick: one step of time
DALETH = counts.DAY       # ℸ, the day: thirty ticks, the order of the tick on E8 (physics.math.counts)
GIMEL = counts.HOUR       # ℷ, the hour: a third of a day, ten ticks
BETH = counts.YEAR        # ℶ, the year: four days, one frame on each of the four links (E9's squared marks)

LETTERS: dict[str, int] = {"ℵ": ALEPH, "ℷ": GIMEL, "ℸ": DALETH, "ℶ": BETH}


def turn() -> float:
    """TURN, the full turn: config "turn" (the given, the modem's unit), read at call time. Euler: e^(i TURN) = 1, the
    counted day S^DAY = 1 read through the modem with each tick an angle TURN/DAY. Read it once per call of a
    function, never at import."""
    from physics import config
    return float(config.get("turn"))


def half_turn() -> float:
    """pi, the half turn: TURN/2 (exactly math.pi at the given; halving is exact in floating point). The tick does not
    count a half turn (S^15 negates 2 of the 240 roots); E8's Coxeter element does (c^15 = -1)."""
    return turn() / 2


# ---- the chronon's i (run 2601)

CHRONON_UNITS: tuple[tuple[int, int, int, int], ...] = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
"""The chronon's quaternion units 1, e_x, e_y, e_z (q = q0 + q1 e_x + q2 e_y + q3 e_z)."""


def chronon_product(a: Sequence, b: Sequence) -> tuple:
    """Hamilton's product of two chronons q = (q0, q1, q2, q3), exact on whole numbers and Fractions:
    e_x^2 = e_y^2 = e_z^2 = -1, e_x e_y = e_z (the walk's quaternion on the four links, observer.quantum.walk)."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


def _chronon_unit() -> tuple[int, int, int, int]:
    """The chronon's first unit with square -1 (e_x)."""
    one = CHRONON_UNITS[0]
    return next(u for u in CHRONON_UNITS if chronon_product(u, u) == tuple(-c for c in one))


@functools.lru_cache(maxsize=1)
def i() -> complex:
    """The chronon's own i: its first unit with square -1, e_x, in the chronon's complex form
    q = (q0 + q1 i) + (q2 + q3 i) j read as q0 + q1 i. i^2 = -1. Nothing sets it (it is no setting): read it once per
    call of a function, never at import and never inside a loop."""
    u = _chronon_unit()
    return complex(u[0], u[1])


@functools.lru_cache(maxsize=1)
def i_exact():
    """The chronon's i as an exact sympy number (sympy's imaginary unit, the same complex form as i())."""
    import sympy as sp
    u = _chronon_unit()
    return sp.Integer(u[0]) + sp.Integer(u[1]) * sp.I


def spiral(x: Any) -> Any:
    """e^(i TURN x), x a fraction of the turn (a number, a Fraction or a numpy array): the chronon's spiral, the phase
    of complex time. spiral(1/4) = i, spiral(1/2) = -1, spiral(1) = 1. Reads the turn and the i once per call."""
    z = i() * turn()
    if hasattr(x, "shape"):
        import numpy as np
        return np.exp(z * x)
    return cmath.exp(z * x)


def quarter_turn() -> complex:
    """e^(i TURN/4) = spiral(1/4): the quarter turn of the shared turn, Euler's link to the chronon's i (equal to i at
    the given); four quarter turns are the turn."""
    return spiral(Fraction(1) / 4)                 # one turn over four


# ---- the base e and the golden phi (run 2601)

def e() -> float:
    """e, the base of the modem's continuous power: ln e = 1. Transcendental, so no storey builds it; the machine
    counts no e (it enters where the projection reads a fraction u as a rapidity, e^(2 phi) = (1 + u)/(1 - u))."""
    return math.exp(1)


def e_exact():
    """e as an exact sympy number, exp(1)."""
    import sympy as sp
    return sp.exp(1)


def phi() -> float:
    """The golden ratio, forced and not given: the root > 1 of x^2 = x + 1, 2 cos(TURN/10) (the clock of five's
    eigenvalue, a number of the day's field Q(zeta_DAY)). sqrt5 = 2 phi - 1."""
    return (1 + math.sqrt(5)) / 2


@functools.lru_cache(maxsize=1)
def phi_exact():
    """The golden ratio as an exact sympy number, (1 + sqrt5)/2; 2 phi_exact() - 1 is sympy's sqrt(5)."""
    import sympy as sp
    return (1 + sp.sqrt(5)) / 2


def turn_cache(maxsize: int | None = None) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """lru_cache keyed on the turn as well: a cached law that reads turn() is recomputed when the turn is turned
    (config.override), so no cache captures it."""
    def deco(f: Callable[..., Any]) -> Callable[..., Any]:
        @functools.lru_cache(maxsize=maxsize)
        def at(_turn: float, *args: Any, **kwargs: Any) -> Any:
            return f(*args, **kwargs)

        @functools.wraps(f)
        def read(*args: Any, **kwargs: Any) -> Any:
            return at(turn(), *args, **kwargs)
        read.cache_clear = at.cache_clear          # type: ignore[attr-defined]
        read.cache_info = at.cache_info            # type: ignore[attr-defined]
        return read
    return deco


@turn_cache(maxsize=4)
def turn_exact():
    """The full turn as an exact sympy number: (TURN/pi) pi, TURN/pi read as a ratio of whole numbers (2 at the given)."""
    import sympy as sp
    return sp.nsimplify(turn() / math.pi, rational=True) * sp.pi


def half_turn_exact():
    """The half turn as an exact sympy number, turn_exact()/2 (sympy's pi at the given)."""
    return turn_exact() / 2


def turn_atoms() -> frozenset:
    """The transcendental number symbols the exact turn is made of ({pi}): what an exact expression carries when it
    carries a turn, read off the turn and not typed."""
    import sympy as sp
    return frozenset(turn_exact().atoms(sp.NumberSymbol))


def alpha(E: int, Q: int) -> Fraction:
    """alpha = E/(E+Q): the share of empty ticks, of E empty ticks and Q ticks with a bit (E + Q = DAY on a root)."""
    return Fraction(E, E + Q)


def omega(E: int, Q: int) -> Fraction:
    """omega = Q/(E+Q): the share of ticks that carry a bit."""
    return Fraction(Q, E + Q)


def tick_shares(E: int, Q: int) -> tuple[Fraction, Fraction]:
    """(alpha, omega) = (E, Q)/(E+Q): the tick shares, the only alpha, omega; alpha omega the angle per tick."""
    return alpha(E, Q), omega(E, Q)


def sigma_e(E_e: int, E_o: int) -> Fraction:
    """sigma_e = E_e/B, B = E_e + E_o: the side share of the squared bits on even ticks."""
    return Fraction(E_e, E_e + E_o)


def sigma_o(E_e: int, E_o: int) -> Fraction:
    """sigma_o = E_o/B, B = E_e + E_o: the side share of the squared bits on odd ticks."""
    return Fraction(E_o, E_e + E_o)


def side_shares(E_e: int, E_o: int) -> tuple[Fraction, Fraction]:
    """(sigma_e, sigma_o) = (E_e, E_o)/B: the side shares (as modem.demodulation.two_pairs.side_shares), not the tick shares; the
    shares' formulas read them in the alpha, omega slots as (sigma_o, sigma_e), so u_s = sigma_e - sigma_o."""
    return sigma_e(E_e, E_o), sigma_o(E_e, E_o)


def side_shares_from_u(u_s: Fraction) -> tuple[Fraction, Fraction]:
    """Down on the sides: (sigma_e, sigma_o) = ((1 + u_s)/2, (1 - u_s)/2), u_s = sigma_e - sigma_o."""
    so, se = alpha_omega_from_u(u_s)
    return se, so


def u_from_shares(alpha: Fraction, omega: Fraction) -> Fraction:
    """u = omega - alpha (requires alpha + omega = 1)."""
    assert alpha + omega == 1
    return omega - alpha


def alpha_omega_from_u(u: Fraction) -> tuple[Fraction, Fraction]:
    """Down: omega = (1+u)/2, alpha = 1 - omega."""
    omega = (1 + Fraction(u)) / 2
    return 1 - omega, omega


def clock(u: Fraction) -> Fraction:
    """N = alpha/omega = (1-u)/(1+u)."""
    return (1 - Fraction(u)) / (1 + Fraction(u))


def psi(u: Fraction) -> Fraction:
    """psi = 2 omega = 1 + u."""
    return 1 + Fraction(u)


def ruler(u: Fraction) -> Fraction:
    """psi^2 = (2 omega)^2 = (1+u)^2."""
    return psi(u) ** 2


def interval(u: Fraction) -> Fraction:
    """N psi^2 = 4 alpha omega = 1 - u^2, as the product (1 - u)(1 + u): the clock's N = (1 - u)/(1 + u) has no value
    for a light running back (u = -1), the interval has: 0, as for u = +1."""
    return (1 - Fraction(u)) * (1 + Fraction(u))


def inv_T(alpha: Fraction, omega: Fraction) -> float:
    """1/T = ln(alpha/omega) = ln N: the holon's inverse temperature (a logarithm; alpha, omega > 0)."""
    return math.log(Fraction(alpha) / Fraction(omega))
