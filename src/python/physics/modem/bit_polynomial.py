"""A root's thirty bits as a polynomial (run 2809).

    P_a(z) = sum_(t<30) g_t(a) z^t,      g_t the modem's read-out (physics.modem.readout)

One object at different z: P(1) the day sum, P(-1) the wave of period two (modem.day_sums), on the circle |z| = 1 the
carriers of the modulation, at z = 1/lambda the growing part of the turn above E8 (CRY-1760), and at |z| = 1/2 the
halvings: each tick weighs half the one before. The tick delays a pattern by one, g_t(w a) = g_(t+1)(a).

Rules that read a mass from a left and a right pattern at one z are tried here against the charged leptons (PDG); they
are candidates, none is the package's mass law.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Callable, Sequence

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


def pattern(name: str, hand: int) -> tuple[int, ...]:
    """the thirty bits of a charged lepton's root (reading A, observer.dictionary.numbers.fermion_roots): hand +1 the
    left-handed doublet member, -1 the right-handed"""
    from physics.observer.dictionary import numbers
    (root,) = numbers.fermion_roots(name, hand)
    return bits(root)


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
    turn = 2 * math.pi
    angles = {"0": 0.0, "half turn": turn / 2, "third": turn / 3, "fifth": turn / 5, "tick": turn / DAY,
              "2/9 turn": turn * 2 / 9, "2/9 radian": 2 / 9}
    return {f"{size} at {name}": float(size) * cmath.exp(1j * a)
            for size in (Fraction(1, 2), 1) for name, a in angles.items()}


def ratios(rule: str, z: complex) -> tuple[float, float] | None:
    """(muon/electron, tau/muon) by a rule at z; None where a mass comes out zero"""
    m = [RULES[rule](pattern(n, +1), pattern(n, -1), z) for n in ("e", "mu", "tau")]
    if min(m) < 1e-12:
        return None
    return m[1] / m[0], m[2] / m[1]


def nearest_rule_at_a_z_of_the_machine(mu_e: float, tau_mu: float) -> tuple[str, str, tuple[float, float]]:
    """the rule and the machine's z whose two ratios are nearest the given ones (by the sum of the logarithms'
    distances)"""
    best: tuple[float, str, str, tuple[float, float]] | None = None
    for rule in RULES:
        for name, z in machine_z().items():
            got = ratios(rule, z)
            if got is None:
                continue
            d = abs(math.log(got[0] / mu_e)) + abs(math.log(got[1] / tau_mu))
            if best is None or d < best[0]:
                best = (d, rule, name, got)
    assert best is not None
    return best[1], best[2], best[3]
