"""The quantum of action: where a period closes and the action over it is whole (run 2533).

hbar is the exchange rate between a phase and an action. Where something turns and comes back, every mode turns a
whole number m of full turns over a period, an action m h with h = 2 pi hbar (Bohr and Sommerfeld); hbar = 1 is the
unit of turn. Followed through the package:

    storey_turns(n)        E_n's Coxeter element: (period h, the whole turns m of its modes), the returning part only;
                           (None, ()) where nothing returns (E10, E16)
    day_action(root)       S = sum_t g_t^2 over a day = E_e + E_o: whole, at least one squared bit a tick
    action_over(root, k)   the same over k ticks, ticked out one by one
    handed_over(as, bs)    the action (a day) moved in every meeting that keeps both sides and recoils
    carrier_period(d)      the least k with w^k P_d = P_d on the tick's carrier d
    carrier_turns(d)       the whole turns j a period of carrier d (j coprime to d; 0 for the steady part)
    cyclotomic_kills(d)    Phi_d(w) P_d = 0
    window_action(k, mc2)  E_k k for a window of k ticks: DALETH m c^2 for every k
    planck_h(mc2)          h = DALETH m c^2: the rest energy turns once a day
    orbit_quanta(n, alpha) the action of one circular orbit read by the lens, in units of h: alpha/u = n
    orbit_si(n, ...)       (L, r) of that orbit in SI units from given hbar, m, c, alpha
    momentum_to_energy_scale_squared()   b^2/a^2 that keeps m^2 = 4 E_e E_o when E -> aE, p -> bp, over the moving roots

Nothing is put in here: the tick (physics.machine.tick), the storeys' Coxeter elements (physics.math.e8.series), the
carriers' projectors (physics.modem.modulation), the window law (physics.modem.modulation.tick_laws), the lens's level speed
(physics.modem.projection.lens) and the orbit's balance m u^2/r = alpha/r^2 (Coulomb and Newton, the textbook law).
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd, lcm
from typing import Iterable

import numpy as np

from physics.math import e8
from physics.math.alphabet import DALETH
from physics.math.e8 import Root
from physics.modem.screen import reflect
from physics.machine import tick
from physics.modem import readout


def storey_turns(n: int) -> tuple[int | None, tuple[int, ...]]:
    """(h, m's): the period h of the returning part of E_n's Coxeter element (the lcm of its clocks Phi_d) and, for every
    eigenvalue exp(2 pi i j/d) of a clock Phi_d (j coprime to d, with the clock's multiplicity), its whole turns
    m = j h/d over the period. (None, ()) when the polynomial has no clock."""
    from physics.math.e8 import series as S
    cl = S.clocks(n)
    if not cl:
        return None, ()
    h = 1
    for d in cl:
        h = lcm(h, d)
    ms: list[int] = []
    for d, mult in cl.items():
        js = [0] if d == 1 else [j for j in range(1, d) if gcd(j, d) == 1]
        ms += [j * h // d for j in js] * mult
    return h, tuple(sorted(ms))


def day_action(root: Root) -> int:
    """S = sum over a day of g_t^2, the squared bits (modem.readout.bits)."""
    return sum(g * g for g in readout.bits(root))


def action_over(root: Root, ticks: int) -> int:
    """sum of g_t^2 over the given number of ticks, applying w tick by tick (no use of the day's period)."""
    w = tick.tick_matrix()
    row = np.array(e8.THETA, dtype=np.int64) @ e8.CARTAN
    v = np.array(root, dtype=np.int64)
    S = 0
    for _ in range(ticks):
        g = int(row @ v)
        S += g * g
        v = w @ v
    return S


def handed_over(lights: Iterable[Root], bodies: Iterable[Root]) -> list[int]:
    """Delta S = S(a) - S(a') for every recoil (reflect.recoils) of a light a on a body b; each one is also checked to be
    taken exactly by the body, S(b') - S(b) = Delta S."""
    bodies = list(bodies)
    out: list[int] = []
    for a in lights:
        Sa = sum(reflect.sides(a))
        for b in bodies:
            Sb = sum(reflect.sides(b))
            for _h, a2, b2 in reflect.recoils(a, b):
                dS = Sa - sum(reflect.sides(a2))
                assert sum(reflect.sides(b2)) - Sb == dS
                out.append(dS)
    return out


def _matmul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def _projector(d: int) -> list[list[Fraction]]:
    from physics.modem import modulation
    return [list(r) for r in modulation.projector(d)]


def _tick_rows() -> list[list[Fraction]]:
    return [[Fraction(int(x)) for x in r] for r in tick.tick_matrix()]


def carrier_period(d: int) -> int:
    """The least k >= 1 with w^k P_d = P_d (exact)."""
    P = _projector(d)
    w = _tick_rows()
    M = P
    for k in range(1, DALETH + 1):
        M = _matmul(w, M)
        if M == P:
            return k
    raise ValueError(f"carrier {d} does not return within a day")


def cyclotomic_kills(d: int) -> bool:
    """Phi_d(w) P_d = 0 (exact): the tick's eigenvalues on carrier d are primitive d-th roots of unity."""
    import sympy as sp
    x = sp.Symbol("x")
    coeffs = [int(c) for c in sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs()][::-1]   # c_0, c_1, ...
    P = _projector(d)
    w = _tick_rows()
    n = len(P)
    acc = [[Fraction(0)] * n for _ in range(n)]
    M = P
    for c in coeffs:
        acc = [[acc[i][j] + c * M[i][j] for j in range(n)] for i in range(n)]
        M = _matmul(w, M)
    return all(v == 0 for r in acc for v in r) and any(v != 0 for r in P for v in r)


def carrier_turns(d: int) -> tuple[int, ...]:
    """The whole turns j a period of the modes on carrier d: j coprime to d, 0 for the steady part."""
    return (0,) if d == 1 else tuple(j for j in range(1, d) if gcd(j, d) == 1)


def window_action(k: int, rest_energy: float) -> float:
    """E_k k: the energy of a window of k ticks times its length (tick_laws.window_energy)."""
    from physics.modem.modulation import tick_laws
    return tick_laws.window_energy(k, rest_energy) * k


def planck_h(rest_energy: float) -> float:
    """h = DALETH m c^2 in tick units: E_k = h/k for every window."""
    return DALETH * rest_energy


def orbit_quanta(n: int, alpha: float) -> float:
    """The action of one circular orbit (n_r = 0, j = n - 1/2) in units of h: with u = level_speed and the balance
    m u^2/r = alpha/r^2 (hbar = c = 1), 2 pi m u r/(2 pi) = alpha/u."""
    from physics.modem.projection import lens
    u = lens.level_speed(n, n - 0.5, alpha)
    return alpha / u


def orbit_si(n: int, alpha: float, hbar: float, m: float, c: float) -> tuple[float, float]:
    """(L, r) of the circular orbit n in SI: v = u c, r = alpha hbar/(m c u^2), L = m v r."""
    from physics.modem.projection import lens
    u = lens.level_speed(n, n - 0.5, alpha)
    r = alpha * hbar / (m * c * u * u)
    return m * u * c * r, r


def momentum_to_energy_scale_squared() -> set[Fraction]:
    """{(E^2 - 4 E_e E_o)/p^2} over the roots with p = E_e - E_o != 0: the b^2/a^2 that keeps the mass when E -> aE,
    p -> bp."""
    out = set()
    for r in e8.ROOTS:
        e, o = reflect.sides(Root(r))
        if e != o:
            out.add(Fraction((e + o) ** 2 - 4 * e * o, (e - o) ** 2))
    return out
