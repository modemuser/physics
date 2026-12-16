"""Horizons as published targets: the cube's corner hbar G k_B (run 2595).  Chapter: tests/observer/spacetime/test_horizons.py.

A horizon is the standard one: a black hole's (in the model's terms the dark sphere's, where the clock N = alpha/omega
stops at areal radius 2M), an accelerated reader's, the cosmological one. Everything here is read
from the package's objects: the clock N = alpha/omega and the ruler psi^2 (observer.spacetime.gravity), the surface gravity
kappa = 1/(4M) (modem.dictionary), the modem's carriers (modem.modulation) and projection (modem.projection), the
cosmos (observer.cosmos).

    the full turn         TURN = turn(), one shared object (config "turn", the modem's unit)
    Hawking               T_H = kappa/TURN = 1/(8 pi M) at TURN = 2 pi
    Unruh                 T = a/TURN;   Gibbons-Hawking  T = H/TURN
    thermal share         1/(e^(TURN E/kappa) + 1)
    peel rate             lim (N/psi^2)/(rho - M/2) = kappa: outgoing light leaves the clock's stop as e^(kappa t)
    reader's weight       a reader whose pitch falls as e^(-g t) demodulates a steady outside turn; with the damped
                          power integral int_0^inf x^(a-1) e^(-r x) dx = Gamma(a) r^(-a) (complex r, old map PRJ-013)
                          the weight of -W against +W is exp(-2 pi W/g); the 2 pi is four quarter turns, the phase of
                          i, computed and not typed (old map WAL-042)
    proper acceleration   a = N'/(N psi^2) of a static reader;  N a -> kappa at the stop (Tolman)
    area coefficient      dM = T d(eta A), A = 4 pi R^2 at R = 2M:  eta = TURN/(8 pi) = 1/4
    de Sitter             S = eta A/l_P^2 at R = c/H;  a dark sphere of N proton masses: S = 16 pi eta N^2 alpha_G
    demodulation          the four carriers' pieces add back to the root (lossless)
    read-out back         (u, B) -> (E, Q) = (B (1 - u)/2, B (1 + u)/2)

What a reader at the horizon finds is what the horizon shows (old map WAL-049) is the step that ties the reader's
weight to Hawking's T_H; in the procedure's terms it is an interpretation held by the chapter's expected failure.
The crowd's 1/T = ln(alpha/omega) does not give T_H (the chapter's expected failure): it depends on the shares alone,
and at the clock's stop (alpha = 0) it sits at the crowd's heat-death end for every M.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.math import alphabet
from physics.math.e8 import Root
from physics.modem import translation, modulation
from physics.observer import cosmos
from physics.observer.spacetime import gravity


def turn() -> float:
    """TURN, the full turn: one shared object for every horizon law, read at call time (physics.math.alphabet.turn)."""
    return alphabet.turn()


_turn = turn


# ---------------------------------------------------------------- the temperatures, through the one turn

def hawking_temperature(M: Fraction) -> float:
    """T_H = kappa/TURN, kappa = translation.surface_gravity(M) = 1/(4M)."""
    return float(translation.surface_gravity(M)) / _turn()


def unruh_temperature(a: float) -> float:
    """T = a/TURN for a reader of proper acceleration a."""
    return a / _turn()


def gibbons_hawking_temperature(H: float) -> float:
    """T = H/TURN at the cosmological horizon R = c/H (units of H)."""
    return H / _turn()


def thermal_share(E: float, kappa: float) -> float:
    """1/(e^(TURN E/kappa) + 1): the share of Fermi's count at energy E on a horizon of surface gravity kappa."""
    return 1 / (math.exp(_turn() * E / kappa) + 1)


# ---------------------------------------------------------------- the clock's stop

def clock_stop(M: Fraction) -> Fraction:
    """The isotropic radius where the clock N = (2 rho - M)/(2 rho + M) stops: rho = M/2."""
    return Fraction(M) / 2


def stop_shares(M: Fraction) -> tuple[Fraction, Fraction]:
    """(alpha, omega) at the clock's stop, from gravity.shares."""
    return gravity.shares(M, clock_stop(M))


def peel_rate(M: Fraction, eps: Fraction) -> Fraction:
    """(N/psi^2)/(rho - M/2) at rho = M/2 + eps: the rate at which outgoing light leaves the stop; -> kappa as eps -> 0."""
    return gravity.light_speed(M, clock_stop(M) + eps) / eps


def proper_acceleration(M: Fraction, rho: Fraction) -> Fraction:
    """a = (dN/dl)/N with dl = psi^2 d rho: a static reader's proper acceleration, N'/(N psi^2)."""
    return gravity.static_acceleration(M, rho) / (gravity.ruler(M, rho) * gravity.clock(M, rho))


# ---------------------------------------------------------------- the reader's weight (computed: the 2 pi comes out)

def _read(nu: float, g: float, eps: float = 1e-30) -> complex:
    """F(nu) = int dt e^(i nu t) exp(i e^(-g t)): a steady outside turn read by a reader whose pitch falls as e^(-g t).
    With x = e^(-g t): F = (1/g) int_0^inf x^(-i nu/g - 1) e^(i x) dx = (1/g) Gamma(a) r^(-a), a = eps - i nu/g,
    r = eps - i (the damped power integral with complex rate, principal branch). The i is the shared quarter turn,
    i = e^(i TURN/4) (alphabet.quarter_turn): the phase of r is -TURN/4, so the weight's exponent is four quarter
    turns, the turn itself."""
    import mpmath
    i = alphabet.quarter_turn()
    a = mpmath.mpc(eps, -nu / g)
    r = mpmath.mpc(eps + i.real, -i.imag)
    return complex(mpmath.gamma(a) * mpmath.power(r, -a) / g)


def reader_weight(nu: float, g: float) -> float:
    """|F(-nu)|^2/|F(+nu)|^2: the weight of the reader's negative pitch against its positive one."""
    return abs(_read(-nu, g)) ** 2 / abs(_read(nu, g)) ** 2


def reader_temperature(g: float) -> float:
    """T with reader_weight(nu, g) = exp(-nu/T), read at nu = g (the same at every nu)."""
    return -g / math.log(reader_weight(g, g))


# ---------------------------------------------------------------- areas and entropies

def area_over_pi(M: Fraction) -> Fraction:
    """A/pi = 4 R^2 with R the package's areal radius at the clock's stop (R = 2M)."""
    return 4 * gravity.areal_radius(M, clock_stop(M)) ** 2


def area_coefficient(M: Fraction) -> float:
    """eta from the first law dM = T d(eta A), T = hawking_temperature(M): eta = 1/(T dA/dM). A/pi is quadratic in M,
    so the central difference of the exact A/pi is exact."""
    h = Fraction(1, 10 ** 3)
    dA = alphabet.half_turn() * float((area_over_pi(M + h) - area_over_pi(M - h)) / (2 * h))     # pi, the half turn
    return 1 / (hawking_temperature(M) * dA)


def de_sitter_entropy(H: float, G: float, hbar: float, c: float) -> float:
    """S/k_B = eta A/l_P^2 at the cosmological horizon R = c/H, A = 4 pi R^2 (two turns R^2), l_P^2 = hbar G/c^3."""
    R = c / H
    return area_coefficient(Fraction(1)) * 2 * alphabet.turn() * R * R / (hbar * G / c ** 3)


def sphere_entropy_of_count(alpha_G: float | Fraction) -> float:
    """S/k_B of a dark sphere of N = cosmos.count(alpha_G) proton masses: eta A/l_P^2 = 16 pi eta N^2 alpha_G (16 pi: eight
    turns, the sphere's two turns times A = 4 R^2 at R = 2M)."""
    N = cosmos.count(alpha_G)
    return 4 * 2 * alphabet.turn() * area_coefficient(Fraction(1)) * N * N * float(alpha_G)


# ---------------------------------------------------------------- the modem both ways

def demodulate(root: Root) -> tuple[Fraction, ...]:
    """The sum of a root's pieces on the four carriers (modulation.piece over modulation.CARRIERS)."""
    pieces = [modulation.piece(root, d) for d in modulation.CARRIERS]
    return tuple(sum((p[i] for p in pieces), Fraction(0)) for i in range(len(root)))


def counts_from_read_out(u: Fraction, B: int) -> tuple[int, int]:
    """(E, Q) = (B (1 - u)/2, B (1 + u)/2): the projection read back, given the tick count B."""
    E, Q = Fraction(B) * (1 - Fraction(u)) / 2, Fraction(B) * (1 + Fraction(u)) / 2
    if E.denominator != 1 or Q.denominator != 1:
        raise ValueError("u is not a read-out of B whole ticks")
    return int(E), int(Q)
