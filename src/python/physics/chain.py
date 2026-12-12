"""Chains of meetings in E8: how a root becomes another by meeting roots one at a time.

A meeting: root a meets root c and becomes a + c when a + c is a root. A chain of length L from a to t is a sequence
c_1..c_L of roots with a + c_1 + ... + c_k a root for every k and the full sum t. The electron's mass needs its left
root to become the conjugate of its right one, so the chains from e_k to -e^c_k are what a mass can run through.
Each meeting is weighed by the share of the day on which both roots carry a bit (`physics.tick.bits`); a chain
weighs the product. That weight is a guide for the statistics of meetings, not a derived probability.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Any

from .e8 import ROOTS, Root, inner, neg
from .labels import old_label, tick_frame_label
from .tick import bits

ROOTSET = frozenset(ROOTS)


def add(a: Root, b: Root) -> Root:
    return tuple(x + y for x, y in zip(a, b))


@lru_cache(maxsize=None)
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
    return Fraction(s + o, 30)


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


def kinds(path: tuple[Root, ...], reading: str) -> tuple[str, ...]:
    lab = old_label if reading == "old" else tick_frame_label
    out: list[str] = []
    for c in path:
        L = lab(c)
        g = f"[{L.generation}]" if L.generation is not None and reading == "old" else ""
        out.append(f"{L.kind}{g}")
    return tuple(out)


def electrons(reading: str) -> list[tuple[Any, Root, Root]]:
    """(generation, left electron, right partner e^c) pairs. Old labels: by copy. Tick's frame: every left electron
    (kind L, charge -1) with every e^c, the generation left as the pair of turning labels."""
    out: list[tuple[Any, Root, Root]] = []
    if reading == "old":
        left = {old_label(r).generation: r for r in ROOTS if old_label(r).kind == "e"}
        right = {old_label(r).generation: r for r in ROOTS if old_label(r).kind == "e^c"}
        for j in sorted(left):
            for k in sorted(right):
                out.append(((j, k), left[j], right[k]))
    else:
        left = [r for r in ROOTS if tick_frame_label(r).kind == "L" and tick_frame_label(r).charge == -1]
        right = [r for r in ROOTS if tick_frame_label(r).kind == "e^c"]
        for a in left:
            for b in right:
                out.append(((str(tick_frame_label(a).generation), str(tick_frame_label(b).generation)), a, b))
    return out


def survey(reading: str, max_len: int = 3) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for gen, eL, ec in electrons(reading):
        t = neg(ec)
        d = tuple(-x for x in add(eL, ec))
        found = chains(eL, t, max_len)
        L = len(found[0]) if found else None
        ws = sorted((chain_weight(eL, p) for p in found), reverse=True)
        kc = Counter(tuple(sorted(kinds(p, reading))) for p in found)
        rows.append({"gen": gen, "d2": inner(d, d), "L": L, "n_chains": len(found),
                     "best_weight": ws[0] if ws else None, "kinds": kc.most_common(6),
                     "left_share_with_right": meeting_share(eL, ec)})
    return rows
