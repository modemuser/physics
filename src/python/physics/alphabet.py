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

The shares of a chronon with sides E_e, E_o (whole counts), B = E_e + E_o:

    alpha = E_o/B,  omega = E_e/B,  alpha + omega = 1
    u = omega - alpha,  N = alpha/omega = (1-u)/(1+u),  psi = 2 omega = 1 + u,  psi^2 = (1+u)^2,
    4 alpha omega = N psi^2 = 1 - u^2,  1/T = ln(alpha/omega)

The full turn (15 Dec, run 2596): the 2 pi is one shared object, the full turn, together with i, e and 1:

    turn()          TURN = config "turn" (the given, the modem's unit), read at call time and never captured
    half_turn()     pi = TURN/2, the half turn (half_turn_exact() for sympy; turn_atoms() the symbols the turn is made of)
    quarter_turn()  i = e^(i TURN/4):  i^2 = -1, four quarter turns are the turn
    Euler           e^(i TURN) = 1: the counted day S^DAY = 1 read through the modem, each tick an angle TURN/DAY,
                    S^u = sum_j P_j e^(i TURN j u/DAY) (particles.anomalous_moment.continuous_power)
    turn_exact()    the same turn as an exact sympy number, (TURN/pi) pi = 2 pi

Only the full turn is counted: the tick's half day S^15 is not -1 (it negates 2 of the 240 roots), while E8's Coxeter
element has c^15 = -1 (tests/test_turn.py). Every 2 pi of the package reads turn(), and since run 2598 every pi is a
fraction of it (pi the half turn, pi/2 the quarter, pi/4 the eighth); tests/test_turn.py guards both.

Exact Fractions wherever the value is rational; 1/T is a logarithm (a float). This module reads nothing of the
package but the settings (config, read inside turn()): every side may read it (physics.sides puts it with the math).
"""
from __future__ import annotations

import cmath
import functools
import math
from fractions import Fraction
from typing import Any, Callable

ALEPH = 1                 # ℵ, the tick: one step of time
DALETH = 30 * ALEPH       # ℸ, the day: thirty ticks, the order of the tick on E8
GIMEL = DALETH // 3       # ℷ, the hour: a third of a day, ten ticks
BETH = 4 * DALETH         # ℶ, the year: four days, one frame on each of the four links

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


def quarter_turn() -> complex:
    """i = e^(i TURN/4): the quarter turn of the shared turn; i^2 = -1 and four quarter turns are the turn."""
    return cmath.exp(1j * turn() / 4)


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


def shares(E_e: int, E_o: int) -> tuple[Fraction, Fraction]:
    """(alpha, omega) of a chronon with sides E_e, E_o: alpha = E_o/B, omega = E_e/B, B = E_e + E_o."""
    B = E_e + E_o
    return Fraction(E_o, B), Fraction(E_e, B)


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
    """N psi^2 = 4 alpha omega = 1 - u^2."""
    return clock(u) * ruler(u)


def inv_T(alpha: Fraction, omega: Fraction) -> float:
    """1/T = ln(alpha/omega) = ln N: the holon's inverse temperature (a logarithm; alpha, omega > 0)."""
    return math.log(Fraction(alpha) / Fraction(omega))
