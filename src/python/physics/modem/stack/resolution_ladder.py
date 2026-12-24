"""The ladder of resolution (run 2861).

The tick w (physics.machine.tick.tick_matrix, order 30) is three commuting clocks, w^15, w^10, w^6, of orders 2, 3, 5
(CRY-1014). Read in groups of 30/p ticks only the clock of p moves:
    links (modem.stack.still_five.links_of, the tick on them still_five.turned, order 6):
        15 ticks = turned^3: the electron's and the neutrino's landings swap;
        10 ticks = turned^4: the three colour links cycle, link four stays;
         6 ticks: the identity;
    the pentagon (modem.stack.ring_five.corners, five roots the tick turns in a ring): it steps g mod 5 corners.
What a clock keeps still is a storey: w^15 keeps E7 (CRY-1033), w^10 E6 (CRY-1075), w^6 the still A4 = E4 (CRY-1078);
the roots at right angles to all it keeps are its turning part, A1, A2, A4, which it moves (CRY-973).
Put in: nothing here.
"""
from __future__ import annotations


import numpy as np

from physics.cache import tick_cache
from physics.math import counts
from physics.math.e8 import ROOTS, act, inner

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

_UNITS = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def _w(power: int = 1) -> np.ndarray:
    from physics.machine.tick import tick_matrix
    return np.linalg.matrix_power(np.asarray(tick_matrix(), dtype=np.int64), power)


def _t(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


def _turned(c, times: int):
    from physics.modem.stack import still_five as F
    for _ in range(times):
        c = F.turned(c)
    return tuple(c)


def links_follow_the_tick() -> bool:
    from physics.modem.stack import still_five as F
    w = _w()
    return all(tuple(F.links_of(_t(act(w, r)))) == tuple(F.turned(F.links_of(_t(r)))) for r in ROOTS)


def order_on_links() -> int:
    for p in range(1, counts.DAY + 1):
        if all(_turned(u, p) == u for u in _UNITS):
            return p
    raise ValueError("no order up to thirty")


def _pentagon_step(g: int) -> int | None:
    from physics.modem.stack import ring_five
    corners = [_t(c) for c in ring_five.corners()]
    w = _w(g)
    image = [_t(act(w, c)) for c in corners]
    for s in range(5):
        if all(image[i] == corners[(i + s) % 5] for i in range(5)):
            return s
    return None


def what_moves(g: int) -> dict:
    """what a group of g ticks does to the links and to the pentagon"""
    links = [_turned(u, g) for u in _UNITS]
    if links == list(_UNITS):
        name = "still"
    elif _turned((0, 0, 0, 1), g) == (1, 1, 1, -1) and all(_turned(u, g) == u for u in _UNITS[:3]):
        name = "electron and neutrino swap"
    elif links[3] == (0, 0, 0, 1) and sorted(links[:3]) == sorted(_UNITS[:3]) and all(links[i] != _UNITS[i] for i in range(3)):
        name = "colour links cycle"
    else:
        name = "mixed"
    return {"links": name, "pentagon": _pentagon_step(g)}


@tick_cache()
def _kept_roots(g: int) -> tuple[tuple[int, ...], ...]:
    w = _w(g)
    return tuple(_t(r) for r in ROOTS if _t(act(w, r)) == _t(r))


def _count_rank(roots) -> tuple[int, int]:
    return len(roots), (int(np.linalg.matrix_rank(np.array(roots, dtype=float))) if roots else 0)


def kept(g: int) -> tuple[int, int]:
    """(how many roots W^g keeps, their rank)"""
    return _count_rank(_kept_roots(g))


def _turning_roots(p: int) -> tuple[tuple[int, ...], ...]:
    keep = _kept_roots(counts.DAY // p)
    return tuple(_t(r) for r in ROOTS if all(inner(_t(r), k) == 0 for k in keep))


def turning(p: int) -> tuple[int, int]:
    """(how many roots lie at right angles to all the clock of p keeps, their rank)"""
    return _count_rank(_turning_roots(p))


def clock_moves_all_its_turning_roots(p: int) -> bool:
    """the clock of p (w^(30/p)) moves every root of its turning part and has order p on them"""
    w = _w(counts.DAY // p)
    roots = _turning_roots(p)
    moved = all(_t(act(w, r)) != _t(r) for r in roots)
    wp = np.linalg.matrix_power(w, p)
    return moved and all(_t(act(wp, r)) == r for r in roots)
