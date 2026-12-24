"""Koide's wheel on the electron's three switches (run 2877).

The switches a -> b_k (modem.stack.both_hands); the reflections in the partners' differences b_i - b_j (roots
perpendicular to a) generate the permutations of the partners that keep a; the package's family cycle is the fused
hour w* (modem.translation.trinification), and its wheel the lepton table of observer.particles.koide_table
(d 1 + c P + conj(c) P^-1). The fused pair's |u| from observer.particles.hand_pairing.fused_u. Exact integers except
the 3 x 3 eigenvalues. Put in: nothing here (the table's interpretations are koide_table's, counted there).
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


def electrons() -> tuple[Root, ...]:
    from physics.modem.stack import both_hands as BH
    return tuple(_t(a) for a in BH.left())


def partners(a) -> tuple[Root, ...]:
    from physics.modem.stack import both_hands as BH
    return tuple(_t(b) for b in BH.partners(a))


def _reflect(v, r) -> Root:
    from physics.math.e8 import inner
    return _t(np.array(v) - inner(v, r) * np.array(r))


def switch_cycle_works(a) -> bool:
    """P = s_(b1 - b2) s_(b2 - b3): P a = a, P is a 3-cycle on the partners, the differences are roots"""
    from physics.math.e8 import ROOTS
    roots = {_t(r) for r in ROOTS}
    b = partners(a)
    d12, d23 = _t(np.array(b[0]) - b[1]), _t(np.array(b[1]) - b[2])
    if d12 not in roots or d23 not in roots:
        return False
    P = lambda v: _reflect(_reflect(v, d23), d12)
    img = [P(x) for x in b]
    return P(a) == a and set(img) == set(b) and all(i != x for i, x in zip(img, b))


@tick_cache()
def switch_side_products() -> frozenset:
    from physics.observer.particles import hand_pairing as HP
    out = set()
    for a in electrons():
        for b in partners(a):
            u = HP.fused_u(a, b)
            out.add((1 - u * u) / 4)
    return frozenset(out)


@tick_cache()
def _turn_powers() -> tuple:
    from physics.modem.translation import trinification as TR
    w = np.asarray(TR.fused_hour(), dtype=np.int64)
    return (w, w @ w)


def _cycled_by(a, w) -> tuple | None:
    """the order (b_0, w b_0, w^2 b_0) if w keeps a and carries its partners round, else None"""
    b = partners(a)
    if _t(w @ np.array(a)) != a:
        return None
    img = {x: _t(w @ np.array(x)) for x in b}
    if set(img.values()) != set(b) or any(img[x] == x for x in b):
        return None
    return (b[0], img[b[0]], img[img[b[0]]])


def electrons_whose_switches_the_family_turn_cycles() -> list:
    return [(a, p) for a in electrons() for p, w in enumerate(_turn_powers(), start=1) if _cycled_by(a, w)]


def where_the_turn_sends() -> dict:
    """for each electron: where w* sends it, and whether its partners go to the image's partners"""
    w = _turn_powers()[0]
    out = {}
    for a in electrons():
        wa = _t(w @ np.array(a))
        out[a] = (wa == a, wa in electrons(), {_t(w @ np.array(x)) for x in partners(a)} == set(partners(wa))
                  if wa in electrons() else False)
    return out


def ratio_miss_on_the_switches() -> float:
    from physics.data import pdg
    from physics.observer.particles import koide_table as K
    hits = electrons_whose_switches_the_family_turn_cycles()
    if not hits:
        return math.inf
    T = np.array(K.table("leptons").evalf(), dtype=complex)
    Pf = np.array(K.family_cycle(), dtype=float)
    i, j = map(int, np.argwhere(Pf == 1)[0])
    d, c = T[0, 0], T[i, j]
    P = np.roll(np.eye(3), 1, axis=0)                    # b_0 -> b_1 -> b_2 -> b_0, the order the turn gives
    W = d * np.eye(3) + c * P + np.conj(c) * P.T
    m = np.sort(np.linalg.eigvalsh((W + W.conj().T) / 2) ** 2)
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def _names(r) -> tuple:
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    p = P.particle(r)
    return D.name(p), p.charge


def switch_cycle(a):
    b = partners(a)
    d12, d23 = _t(np.array(b[0]) - b[1]), _t(np.array(b[1]) - b[2])
    return d12, d23, (lambda v: _reflect(_reflect(v, d23), d12))


def switch_cycle_keeps_every_name(a) -> bool:
    """P keeps every root's name and charge, and is two reflections in ring roots"""
    from physics.math.e8 import ROOTS
    d12, d23, P = switch_cycle(a)
    return (_names(d12)[0], _names(d23)[0]) == ("ring", "ring") and all(_names(r) == _names(P(r)) for r in ROOTS)


def ring_roots_are_the_pool() -> bool:
    """the ring roots are the 20 roots of the A4 beside the forces (modem.stack.family_d5.pool): their reflections give
    W(A4), all 120 permutations of the five ring places"""
    from physics.math.e8 import ROOTS
    from physics.modem.stack import family_d5 as FD
    ring = {_t(r) for r in ROOTS if _names(r)[0] == "ring"}
    return len(ring) == 20 and ring == {_t(r) for r in FD.pool()}  # number: the ring's twenty roots


def family_turn_keeps_names() -> int:
    from physics.math.e8 import ROOTS
    w = _turn_powers()[0]
    return sum(1 for r in ROOTS if _names(r) == _names(_t(w @ np.array(r))))


def _wheel_masses() -> np.ndarray:
    from physics.observer.particles import koide_table as K
    T = np.array(K.table("leptons").evalf(), dtype=complex)
    Pf = np.array(K.family_cycle(), dtype=float)
    i, j = map(int, np.argwhere(Pf == 1)[0])
    d, c = T[0, 0], T[i, j]
    P = np.roll(np.eye(3), 1, axis=0)
    W = d * np.eye(3) + c * P + np.conj(c) * P.T
    return np.sort(np.linalg.eigvalsh((W + W.conj().T) / 2) ** 2)


def ratio_miss_on_the_own_cycle() -> float:
    """the wheel with the switches' own name-keeping cycle as P (on b_0, P b_0, P^2 b_0), the phase the switches'
    side product, d and |c| the package's lepton table"""
    from physics.data import pdg
    a = electrons()[0]
    if not (switch_cycle_works(a) and switch_cycle_keeps_every_name(a) and switch_side_products() == {Fraction(2, 9)}):  # number: the electron's angle, compared
        return math.inf
    m = _wheel_masses()
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def why_not_the_turn() -> str:
    from collections import Counter
    w = _turn_powers()[0]
    sent = Counter(_names(_t(w @ np.array(a)))[0] for a in electrons())
    return ("the package's family turn w* keeps the name of " + str(family_turn_keeps_names()) + " of 240 roots and sends "
            "the ten left electrons to " + str(dict(sent)) + ": it cycles three family weights, not the dictionary's "
            "families; the name-keeping cycle of an electron's switches is two reflections in ring roots instead")
