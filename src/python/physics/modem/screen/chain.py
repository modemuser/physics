"""Chains of meetings in E8: how a root becomes another by meeting roots one at a time.

A meeting: root a meets root c and becomes a + c when a + c is a root. A chain of length L from a to t is a sequence
c_1..c_L of roots with a + c_1 + ... + c_k a root for every k and the full sum t. The electron's mass needs its left
root to become the conjugate of its right one, so the chains from e_k to -e^c_k are what a mass can run through.
Each meeting is weighed by the share of the day on which both roots carry a bit (`modem.readout.bits`); a chain
weighs the product. That weight is a guide for the statistics of meetings, not a derived probability.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from typing import Any

from physics.cache import tick_cache
from physics.math.e8 import ROOTS, Root, inner, neg
from physics.modem.kind import KIND_10_WEAK, KIND_5B_WEAK, particle, with_kind
from physics.machine.tick import DAY
from physics.modem.readout import bits
from physics.machine import tick
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

ROOTSET = frozenset(ROOTS)


def add(a: Root, b: Root) -> Root:
    return Root(a) + b


@tick_cache()
def _bits(r: Root) -> tuple[int, ...]:
    return bits(r)


def shared_ticks(a: Root, c: Root) -> tuple[int, int]:
    """(same, opposite): ticks of the day on which both carry a bit, with the same or the opposite sign."""
    ga, gc = _bits(a), _bits(c)
    same = sum(1 for x, y in zip(ga, gc) if x * y > 0)
    opp = sum(1 for x, y in zip(ga, gc) if x * y < 0)
    return same, opp


def meeting_share(a: Root, c: Root) -> Fraction:
    s, o = shared_ticks(a, c)
    return Fraction(s + o, DAY)


def chains(a: Root, t: Root, max_len: int = 4) -> list[tuple[Root, ...]]:
    """All chains c_1..c_L from a to t with L <= max_len, shortest length only."""
    frontier: list[tuple[Root, tuple[Root, ...]]] = [(a, ())]
    for _ in range(max_len):
        nxt: list[tuple[Root, tuple[Root, ...]]] = []
        found: list[tuple[Root, ...]] = []
        for x, path in frontier:
            for c in ROOTS:
                y = add(x, c)
                if y == t:
                    found.append(path + (c,))
                elif y in ROOTSET:
                    nxt.append((y, path + (c,)))
        if found:
            return found
        frontier = nxt
    return []


def chain_weight(a: Root, path: tuple[Root, ...]) -> Fraction:
    w, x = Fraction(1), a
    for c in path:
        w *= meeting_share(x, c)
        x = add(x, c)
    return w


def kinds(path: tuple[Root, ...]) -> tuple[str, ...]:
    """The particle names (physics.math.kind) of the roots met along a chain."""
    return tuple(dictionary.name(particle(c), order=tick.order_in_use()) for c in path)


def electrons() -> list[tuple[Any, Root, Root]]:
    """(places, left electron, right partner e^c) pairs: every left electron (L, charge -1) with every e^c, the
    generation left as the pair of ring places (physics.math.kind)."""
    left = [p for p in with_kind(KIND_5B_WEAK) if p.charge == -1]
    right = with_kind(KIND_10_WEAK)
    return [((str(a.places), str(b.places)), a.root, b.root) for a in left for b in right]


def survey(max_len: int = 3) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for gen, eL, ec in electrons():
        t = neg(ec)
        d = -Root(add(eL, ec))
        found = chains(eL, t, max_len)
        L = len(found[0]) if found else None
        ws = sorted((chain_weight(eL, p) for p in found), reverse=True)
        kc = Counter(tuple(sorted(kinds(p))) for p in found)
        rows.append({"gen": gen, "d2": inner(d, d), "L": L, "n_chains": len(found),
                     "best_weight": ws[0] if ws else None, "kinds": kc.most_common(6),
                     "left_share_with_right": meeting_share(eL, ec)})
    return rows
