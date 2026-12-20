"""A body spread over k frames: meetings of the electron's left with its right counted over several frames (run 2274).

A meeting on tick t: M_t(a, c) = <w^t a, c> = -1 (the turned left and the right add to a root) [C CRY-1575].
Three ways to spread a body over frames, each put in for the exploration, none derived:
    D1  frames by the turn of four C4 (CRY-1470): frame i holds C4^i of the pair (both turned, left only, right only);
    D2  holons on the screen: right on the neighbour x + h; they meet across the link when w^t a + h + c is a root;
    D3  frames as levels of E9's stack: the left's level moves level_(t+1) = level_t - g_t over all t in Z; the right
        sits unturned in frame n; m_n counts meetings while the left is in frame n.
"""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from physics.modem import screen
from physics.math.counts import ROOT_COUNT
from physics.math.e8 import ROOTS, Root, act, inner
from physics.machine.tick import DAY, tick_matrix
from physics.modem.readout import bits
from physics.modem.day_sums import day_sum
from physics.math.e8.turns import turn_of_four
from physics.math.e8.series import spectral

ROOTSET = frozenset(ROOTS)
_C4 = turn_of_four()


def turned(a: Root, t: int) -> Root:
    x = a
    for _ in range(t % DAY):
        x = act(tick_matrix(), x)
    return x


def meeting_ticks(a: Root, c: Root) -> list[int]:
    """Ticks t of the day with <w^t a, c> = -1."""
    out, x = [], a
    for t in range(DAY):
        if inner(x, c) == -1:
            out.append(t)
        x = act(tick_matrix(), x)
    return out


def m(a: Root, c: Root) -> int:
    return len(meeting_ticks(a, c))


def c4_images(r: Root) -> list[Root]:
    out, x = [], r
    for _ in range(4):
        out.append(x)
        x = act(_C4, x)
    return out


def c4_orbit_size(r: Root) -> int:
    return len(set(c4_images(r)))


def d1_counts(eL: Root, ec: Root, mode: str, distinct: bool = False) -> list[int]:
    """c_k, k = 1..4: frame i holds C4^i of the pair ('both'), of the left only ('left') or of the right only ('right').
    distinct: frames only over the distinct images of the turned root(s); later k repeat the last value."""
    A, C = c4_images(eL), c4_images(ec)
    per = [m(A[i] if mode in ("both", "left") else eL, C[i] if mode in ("both", "right") else ec) for i in range(4)]
    if distinct:
        size = max(c4_orbit_size(eL) if mode != "right" else 1, c4_orbit_size(ec) if mode != "left" else 1)
        per = per[:size] + [0] * (4 - size)
    return [sum(per[:k]) for k in range(1, 5)]


def ring_links() -> list[Root]:
    five = list(screen.five_chi())
    return five + [-Root(h) for h in five]


def d2_count(eL: Root, ec: Root, h: Root, link_turns: bool) -> int:
    """Ticks on which left (holon x), link h and right (holon x + h) close a square: w^t eL + h + ec is a root.
    Ticks with h + ec = 0 (the link is the right reversed: no second holon) are not counted."""
    n, a, hh = 0, eL, h
    for _ in range(DAY):
        s = tuple(p + q + r for p, q, r in zip(a, hh, ec))
        n += s in ROOTSET and any(q + r for q, r in zip(hh, ec))
        a = act(tick_matrix(), a)
        if link_turns:
            hh = act(tick_matrix(), hh)
    return n


def d3_levels(eL: Root, ec: Root, days: int = 60) -> dict[int, int] | None:
    """m_n: meetings while the left is in frame n, over t in [-days*30, days*30); None when the left does not drift."""
    g = bits(eL)
    if sum(g) == 0:
        return None
    mt = set(meeting_ticks(eL, ec))
    out: dict[int, int] = {}
    lev = 0
    for t in range(days * DAY):                       # forward: level_t before tick t's step
        if t % DAY in mt:
            out[lev] = out.get(lev, 0) + 1
        lev -= g[t % DAY]
    lev = 0
    for t in range(-1, -days * DAY - 1, -1):          # backward: level_t = level_(t+1) + g_t
        lev += g[t % DAY]
        if t % DAY in mt:
            out[lev] = out.get(lev, 0) + 1
    return dict(sorted(out.items()))


def d3_counts(eL: Root, ec: Root, kmax: int = 4) -> list[int] | None:
    """c_k = sum of m_n over the k frames 0, -s, -2s.. along the left's drift (s = sign of f)."""
    lv = d3_levels(eL, ec)
    if lv is None:
        return None
    s = -1 if day_sum(eL) > 0 else 1                   # level drifts by -f a day
    return [sum(lv.get(s * n, 0) for n in range(k)) for k in range(1, kmax + 1)]


_LAMBDA12: float | None = None


def _lambda12() -> float:
    global _LAMBDA12
    if _LAMBDA12 is None:
        _LAMBDA12 = spectral(12)[0]
    return _LAMBDA12


def __getattr__(name: str):
    if name == "LAMBDA12":
        return _lambda12()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def n_add(c: int) -> int:
    return ROOT_COUNT - c


def n_mult(c: int, k: int) -> float:
    return ROOT_COUNT - c - math.log(k) / math.log(_lambda12())


def summary(rows: Sequence[Sequence[int]]) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for r in rows:
        out[tuple(r)] = out.get(tuple(r), 0) + 1
    return dict(sorted(out.items(), key=lambda kv: -kv[1]))


_ = np
