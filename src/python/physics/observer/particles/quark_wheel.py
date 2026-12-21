"""The quarks' wheels, built as the electron's (run 2881).

Partners by joining (observer.dictionary.generations.joins: the difference a colourless root). A right down quark d
on a pair joins the three left down quarks Q on the places outside it; an up quark joins four on either hand. The
pieces of the electron's construction (observer.particles.compound_masses) read on them: the partners' Gram, the
name-keeping cycle of two reflections, the tick's sense on both halves, the switch's side product as the phase, the
event of two's half share as the amplitude. Compared with the measured triples (quark_angle, one scale, two errors as
koide_table's T5 and T6). Put in: nothing here.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("Koide's form (Koide 1982), Brannen's r and delta",)
N_SIGMA = 2
Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@lru_cache(maxsize=None)
def _roots(name: str, charge: str) -> tuple[Root, ...]:
    from physics.math import kind as P
    from physics.observer import dictionary as D
    return tuple(p.root for p in P.all_particles() if (D.name(p), str(p.charge)) == (name, charge))


def right_downs():
    return _roots("d", "-1/3")


def right_ups():
    return _roots("u", "2/3")


def left_ups():
    return _roots("Q", "2/3")


def partners(r, sector: str) -> tuple[Root, ...]:
    """the left partners of a right quark"""
    from physics.observer.dictionary import generations as G
    left = _roots("Q", "-1/3" if sector == "down" else "2/3")
    return tuple(a for a in left if G.joins(a, r))


def left_partners_of_up(a) -> tuple[Root, ...]:
    from physics.observer.dictionary import generations as G
    return tuple(b for b in right_ups() if G.joins(a, b))


def partner_gram(r) -> tuple:
    from physics.math.e8 import inner
    b = partners(r, "down")
    return tuple(tuple(int(inner(x, y)) for y in b) for x in b)


def _cycle(r):
    from physics.observer.particles import switch_wheel as SW
    b = partners(r, "down")
    d12, d23 = _t(np.array(b[0]) - b[1]), _t(np.array(b[1]) - b[2])
    return b, d12, d23, (lambda v: SW._reflect(SW._reflect(v, d23), d12))


def down_cycle_keeps_every_name(r) -> bool:
    from physics.math.e8 import ROOTS
    from physics.observer.particles import switch_wheel as SW
    b, d12, d23, P = _cycle(r)
    return (P(r) == _t(r) and [P(x) for x in b] != list(b) and set(P(x) for x in b) == set(b)
            and all(SW._names(x) == SW._names(P(x)) for x in ROOTS))


def half_senses(r) -> tuple[int, int]:
    from physics.observer.particles import compound_masses as CM
    b, _, _, P = _cycle(r)
    return CM._sense(b, P), CM._sense([tuple(-x for x in q) for q in b], P)


def side_products(sector: str) -> set:
    from physics.observer.particles import hand_pairing as HP
    rights = right_downs() if sector == "down" else right_ups()
    out = set()
    for r in rights:
        for a in partners(r, sector):
            u = HP.fused_u(a, r)
            out.add((1 - u * u) / 4)
    return out


def construction(sector: str) -> tuple[float, float]:
    """(r, delta) of the electron's construction on the sector: r^2 = 2 amplitude^2 (the half share: r = 1), delta the
    switch's side product"""
    from physics.observer.particles import compound_masses as CM
    (s,) = side_products(sector)
    return math.sqrt(2 * float(CM.amplitude_squared())), float(s)


def _hits(sector: str) -> list:
    from physics.observer.particles import hand_pairing as HP
    from physics.observer.particles import quark_angle as QA
    r, d = construction(sector)
    out = []
    for branch in HP.BRANCHES[sector]:
        t = QA.triple(branch, "common")
        out.append((branch, abs(r - t.r) <= N_SIGMA * t.r_err, abs(d - t.delta) <= N_SIGMA * t.delta_err, t.r, t.delta))
    return out


def down_hits() -> bool:
    return any(a and b for _, a, b, _, _ in _hits("down"))


def up_hits() -> bool:
    return any(a and b for _, a, b, _, _ in _hits("up"))


def _report(sector: str) -> str:
    r, d = construction(sector)
    rows = "; ".join(f"{b}: measured r {tr:.3f}, delta {td:.4f}" for b, _, _, tr, td in _hits(sector))
    return f"the construction gives r = {r:.3f}, delta = {d:.4f}; {rows}"


def down_report() -> str:
    return _report("down")


def up_report() -> str:
    return _report("up") + "; and an up quark has four partners, not three: no wheel of three on them"
