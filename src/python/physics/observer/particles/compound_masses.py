"""The charged-lepton masses as a composite (run 2880).

Koide's wheel sqrt m_k = d + 2|c| cos(delta + k turn/3) split into its pieces, each read from its own source: the
three partners of a left electron (observer.particles.switch_wheel), the cycle's sense from the tick's first return
(observer.particles.family_selector), the amplitude from the event of two's half share (koide_table.half_share), the
phase from the fused pair's side product (hand_pairing.fused_u), and the square. The bracket's shape on reading A's
families (observer.dictionary.generations) for the comparison with the phase off. Put in: nothing here.
"""
from __future__ import annotations

import math
import random
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("Koide's form (Koide 1982): sqrt m_k = d + 2|c| cos(delta + k turn/3)",)


def electrons():
    from physics.observer.particles import switch_wheel as SW
    return SW.electrons()


def wheel(delta, amplitude_squared=Fraction(1, 2)) -> list[float]:
    """the three sqrt m of the circulant d 1 + c P + conj(c) P^-1, d = 1, |c| = sqrt(amplitude^2), arg c = delta rad"""
    a = math.sqrt(float(amplitude_squared))
    return sorted(1 + 2 * a * math.cos(float(delta) + 2 * math.pi * k / 3) for k in range(3))


def wheel_turns(fraction_of_a_turn) -> list[float]:
    return wheel(2 * math.pi * float(fraction_of_a_turn))


def equal_pairs(values, tol: float = 1e-9) -> int:
    v = sorted(abs(x) for x in values)
    return sum(1 for x, y in zip(v, v[1:]) if abs(x - y) < tol)


def bracket_three(seed: int) -> list[float]:
    """singular values of the bracket's coupling on three of reading A's families, random doublet values"""
    from physics.observer.dictionary import generations as G
    rnd = random.Random(seed)
    Ms = list(G.old_families_coupling().values())
    M = sum(rnd.uniform(-1, 1) * m for m in Ms)[:3, :3].astype(float)
    return sorted(np.linalg.svd(M, compute_uv=False))


def _circulant(delta) -> np.ndarray:
    c = math.sqrt(0.5) * complex(math.cos(float(delta)), math.sin(float(delta)))
    P = np.roll(np.eye(3), 1, axis=0)
    return np.eye(3) + c * P + np.conj(c) * P.T


def mirror_averaged_phase(delta) -> float:
    """the mirror carries P to P^-1 (the wheel at delta to the wheel at -delta); arg c of the average"""
    T = (_circulant(delta) + _circulant(-float(delta))) / 2
    return float(np.angle(T[1, 0]))


def partner_gram(a) -> tuple:
    from physics.math.e8 import inner
    from physics.observer.particles import switch_wheel as SW
    b = SW.partners(a)
    return tuple(tuple(int(inner(x, y)) for y in b) for x in b)


def amplitude_squared() -> Fraction:
    """s^2 of the event of two (koide_table.half_share is s = 1/sqrt2)"""
    import sympy as sp
    from physics.observer.particles import koide_table as KT
    return Fraction(str(sp.nsimplify(KT.half_share() ** 2)))


def koide_q(root_masses) -> float:
    s = sum(root_masses)
    return sum(x * x for x in root_masses) / s ** 2


def arrow_sign(a) -> int:
    """+1 if the tick's first return goes round the partners as P = s_(b1-b2) s_(b2-b3), -1 if as P^-1"""
    from physics.observer.particles import family_selector as FS
    from physics.observer.particles import switch_wheel as SW
    _, _, P = SW.switch_cycle(a)
    fr = {b: x for b, (x, _) in FS.first_return(a).items()}
    if all(P(b) == x for b, x in fr.items()):
        return 1
    if all(P(x) == b for b, x in fr.items()):
        return -1
    return 0


def side_product() -> Fraction:
    from physics.observer.particles import switch_wheel as SW
    (s,) = SW.switch_side_products()
    return s


def composed_ratio_miss() -> float:
    from physics.data import pdg
    a = electrons()[0]
    if partner_gram(a) != ((2, 1, 1), (1, 2, 1), (1, 1, 2)):
        return math.inf
    delta = arrow_sign(a) * side_product()
    r = wheel(delta, amplitude_squared())
    m = [x * x for x in r]
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def _sense(items, P) -> int:
    """+1 if the ring step's first return on `items` is P, -1 if P^-1, 0 if neither"""
    from physics.observer.particles import family_selector as FS
    items = list(items)
    S = set(items)
    fr = {}
    for x in items:
        y, n = FS._step(x), 1
        while y not in S and n < 60:
            y, n = FS._step(y), n + 1
        fr[x] = y
    if all(P(x) == fr[x] for x in items):
        return 1
    if all(P(fr[x]) == x for x in items):
        return -1
    return 0


def half_senses(a) -> tuple[int, int]:
    """the two halves of the electron (the owner's picture): the first half reads the wheel on the three partners,
    the second on their CP images (the negated roots); the sense of the tick's first return on each"""
    from physics.observer.particles import switch_wheel as SW
    b = SW.partners(a)
    _, _, P = SW.switch_cycle(a)
    return _sense(b, P), _sense([tuple(-x for x in r) for r in b], P)


def halves_mass(delta, sense_1: int, sense_2: int, amplitude_squared=Fraction(1, 2)) -> list[float]:
    """the square read as the two halves: M = T_1 T_2^dagger, T_i the wheel with phase sense_i * delta; the masses
    the singular values of M (same sense: |lambda_k|^2; opposite: lambda_k lambda_-k)"""
    a = math.sqrt(float(amplitude_squared))
    P = np.roll(np.eye(3), 1, axis=0)

    def T(d):
        c = a * complex(math.cos(d), math.sin(d))
        return np.eye(3) + c * P + np.conj(c) * P.T

    M = T(sense_1 * float(delta)) @ T(sense_2 * float(delta)).conj().T
    return sorted(np.linalg.svd(M, compute_uv=False))


def square_from_the_hands() -> bool:
    """the masses from the two halves, each half's sense read on the switches, equal the squares of the wheel"""
    senses = {half_senses(a) for a in electrons()}
    if len(senses) != 1:
        return False
    (s1, s2), = senses
    if 0 in (s1, s2):
        return False
    m = halves_mass(side_product(), s1, s2, amplitude_squared())
    w = sorted(x * x for x in wheel(side_product(), amplitude_squared()))
    return all(abs(x - y) < 1e-12 for x, y in zip(m, w))


def halves_ratio_miss() -> float:
    from physics.data import pdg
    (s1, s2), = {half_senses(a) for a in electrons()}
    m = halves_mass(side_product(), s1, s2, amplitude_squared())
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def partner_side_products() -> set:
    """(1 - u^2)/4 of the fused pair of two partners (the wheel's hops)"""
    from physics.observer.particles import hand_pairing as HP
    from physics.observer.particles import switch_wheel as SW
    out = set()
    for a in electrons():
        b = SW.partners(a)
        for i in range(3):
            for j in range(i + 1, 3):
                u = HP.fused_u(b[i], b[j])
                out.add((1 - u * u) / 4)
    return out


def phase_read_on_the_partners():
    s = partner_side_products()
    return next(iter(s)) if len(s) == 1 else s


def why_not_the_partners_phase() -> str:
    return ("the fused pair of two partners has side product " + ", ".join(str(x) for x in sorted(partner_side_products()))
            + " (|u| = 0), the fused pair of a left electron and a partner " + str(side_product()) + ": the phase sits "
            "on the switch, left to right, not on the wheel's hops between partners")
