"""A root's thirty bits as a polynomial (run 2809).

    P_a(z) = sum_(t<30) g_t(a) z^t,      g_t the modem's read-out (physics.modem.readout)

One object at different z: P(1) the day sum, P(-1) the wave of period two (modem.day_sums), on the circle |z| = 1 the
carriers of the modulation, at z = 1/lambda the growing part of the turn above E8 (CRY-1760), and at |z| = 1/2 the
halvings: each tick weighs half the one before. The tick delays a pattern by one, g_t(w a) = g_(t+1)(a).

Rules that read a mass from a left and a right pattern at one z are kept here; observer.particles.lepton_patterns tries
them against the charged leptons (PDG). They are candidates, none is the package's mass law.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Callable, Sequence

from physics.math import alphabet
from physics.machine.tick import DAY
from physics.modem.readout import bits

Pattern = Sequence[int]


def of_pattern(g: Pattern, z):
    """sum_t g_t z^t (exact for a Fraction z)"""
    return sum(x * z ** t for t, x in enumerate(g))


def value(root, z):
    return of_pattern(bits(root), z)


def is_a_delay_of(g: Pattern, h: Pattern) -> bool:
    """is g the pattern h turned by some number of ticks round the day?"""
    g, h = tuple(g), tuple(h)
    return any(g == h[k:] + h[:k] for k in range(len(h)))


RULES: dict[str, Callable[[Pattern, Pattern, complex], float]] = {
    "right": lambda left, right, z: abs(of_pattern(right, z)),
    "left": lambda left, right, z: abs(of_pattern(left, z)),
    "left times right": lambda left, right, z: abs(of_pattern(left, z) * of_pattern(right, z)),
    "left plus right": lambda left, right, z: abs(of_pattern(left, z) + of_pattern(right, z)),
    "meeting": lambda left, right, z: abs(of_pattern([a * b for a, b in zip(left, right)], z)),
}


def machine_z() -> dict[str, complex]:
    """the z the machine has: size 1/2 (a halving a tick) or 1 (the carriers); angle 0, the half turn, a third and a
    fifth of a turn, one tick of the day, 2/9 of a turn, 2/9 radian"""
    turn = alphabet.turn()
    angles = {"0": 0.0, "half turn": turn / 2, "third": turn / 3, "fifth": turn / 5, "tick": turn / DAY,
              "2/9 turn": turn * 2 / 9, "2/9 radian": 2 / 9}  # number: the published phase 2/9, the reading compared
    return {f"{size} at {name}": float(size) * cmath.exp(alphabet.i() * a)
            for size in (Fraction(1, 2), 1) for name, a in angles.items()}
