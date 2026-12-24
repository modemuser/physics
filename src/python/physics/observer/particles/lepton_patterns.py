"""The charged leptons' bit patterns (run 2809; moved from modem.bit_polynomial on 21 Dec, run 2875, so that the
modem does not read the observer's names).

A lepton's root by name (observer.dictionary.numbers.fermion_roots, reading A) and its thirty bits; the rules of
modem.bit_polynomial read at the machine's z and compared with given ratios.
"""
from __future__ import annotations

import math

from physics.modem.bit_polynomial import RULES, machine_z
from physics.modem.readout import bits


def pattern(name: str, hand: int) -> tuple[int, ...]:
    """the thirty bits of a charged lepton's root (reading A, observer.dictionary.numbers.fermion_roots): hand +1 the
    left-handed doublet member, -1 the right-handed"""
    from physics.observer.dictionary import numbers
    (root,) = numbers.fermion_roots(name, hand)
    return bits(root)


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
