"""The quarks' phase from the colour-singlet object (run 2892).

A mass term is a colour singlet. The electrons' phase object (ONE-624), the generation's left and right fused, is one;
a single coloured quark pair is not. The same object as a singlet: the generation's left and right roots of all
colours fused; the phase its side product (1 - u^2)/4, u = D/E of its sides. On the lifted wheel the ratio of the two
lighter masses is the phase's alone (ONE-627): the down quarks' m_s/m_d and the up quarks' m_t/m_c, both
(lambda_2/lambda_1)^2 with lambda_k = 1 + sqrt2 cos(delta + 2 pi k / 3). Put in: nothing.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def singlet() -> dict:
    """sector -> (sides, side product) of a generation's left and right roots of all colours fused (one value for
    the three generations, checked)"""
    from physics.observer.particles import composites as C
    from physics.observer.particles import lifted_wheel as LW
    out = {}
    for s, (ln, rn) in LW.SECTORS.items():
        seen = set()
        for g in range(3):
            a, b = C.sides(C.vsum(list(LW.generation_roots(ln)[g]) + list(LW.generation_roots(rn)[g])))
            lo, hi = sorted((int(a), int(b)))
            u = Fraction(hi - lo, hi + lo)
            seen.add(((lo, hi), (1 - u * u) / 4))
        (out[s],) = seen
    return out


def lighter_ratio(delta: float) -> float:
    m = sorted((1 + math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3)) ** 2 for k in range(3))
    return m[1] / m[0]


def _window(sector: str) -> tuple[float, float]:
    from physics.observer.particles import phase_power as PP
    return PP.window(sector)[0 if sector == "down" else 1]


def hits(sector: str) -> bool:
    lo, hi = _window(sector)
    return lo <= lighter_ratio(float(singlet()[sector][1])) <= hi


def report(sector: str) -> str:
    sides, d = singlet()[sector]
    lo, hi = _window(sector)
    name = "m_s/m_d" if sector == "down" else "m_t/m_c"
    return (f"{sector}: the singlet's sides {sides[0]} : {sides[1]}, phase {d} = {float(d):.4f}; {name} = "
            f"{lighter_ratio(float(d)):.2f} against {lo:.1f}-{hi:.1f}")
