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

Exact Fractions wherever the value is rational; 1/T is a logarithm (a float). This module reads nothing of the
package: every side may read it (physics.sides puts it with the math).
"""
from __future__ import annotations

import math
from fractions import Fraction

ALEPH = 1                 # ℵ, the tick: one step of time
DALETH = 30 * ALEPH       # ℸ, the day: thirty ticks, the order of the tick on E8
GIMEL = DALETH // 3       # ℷ, the hour: a third of a day, ten ticks
BETH = 4 * DALETH         # ℶ, the year: four days, one frame on each of the four links

LETTERS: dict[str, int] = {"ℵ": ALEPH, "ℷ": GIMEL, "ℸ": DALETH, "ℶ": BETH}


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
