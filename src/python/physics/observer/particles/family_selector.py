"""What selects the switches' three-cycle (run 2878).

The ring step w^6 (w the tick, machine.tick.tick_matrix) on the five right electrons e (dictionary name 'e'); the first
return of the ring step to an electron's three partners; the switches' name-keeping cycle from
observer.particles.switch_wheel; the other turn H (math.e8.icosian.hubless_turn) and its powers, read for whether
they keep every root's name and charge and how they move the five ring places. Exact integers. Put in: nothing here.
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np

from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


def electrons() -> tuple[Root, ...]:
    from physics.observer.particles import switch_wheel as SW
    return SW.electrons()


def _names(r) -> tuple:
    from physics.observer.particles import switch_wheel as SW
    return SW._names(r)


@tick_cache()
def _ring_step() -> np.ndarray:
    from physics.machine.tick import tick_matrix
    return np.linalg.matrix_power(np.asarray(tick_matrix(), dtype=np.int64), 6)


@tick_cache()
def right_electrons() -> tuple[Root, ...]:
    from physics.math.e8 import ROOTS
    return tuple(_t(r) for r in ROOTS if _names(r) == ("e", -1))


def _step(r) -> Root:
    return _t(_ring_step() @ np.array(r))


def ring_step_is_a_five_cycle_on_the_right_electrons() -> bool:
    es = right_electrons()
    x, seen = es[0], []
    for _ in range(5):
        seen.append(x)
        x = _step(x)
    return len(es) == 5 and x == es[0] and set(seen) == set(es)


def _first_return(b, targets) -> tuple[Root, int]:
    x, n = _step(b), 1
    while x not in targets:
        x, n = _step(x), n + 1
    return x, n


def first_return(a) -> dict:
    from physics.observer.particles import switch_wheel as SW
    ps = set(SW.partners(a))
    return {b: _first_return(b, ps) for b in ps}


def waits(a) -> tuple[int, ...]:
    return tuple(n for _, n in first_return(a).values())


def first_return_is_the_switch_cycle(a) -> bool:
    from physics.observer.particles import switch_wheel as SW
    _, _, P = SW.switch_cycle(a)
    fr = {b: x for b, (x, _) in first_return(a).items()}
    forward = all(P(b) == x for b, x in fr.items())
    backward = all(P(x) == b for b, x in fr.items())
    return forward or backward


@lru_cache(maxsize=None)
def _other_turn_powers() -> tuple:
    from physics.math.e8.icosian import hubless_turn
    H = np.asarray(hubless_turn(), dtype=np.int64)
    out, M = [], np.eye(8, dtype=np.int64)
    for _ in range(counts.YEAR):
        M = H @ M
        if np.array_equal(M, np.eye(8, dtype=np.int64)):
            break
        out.append(M.copy())
    return tuple(out)


def other_turn_report() -> list:
    """(power, keeps every name, permutation of the right electrons' ring places or None)"""
    from physics.math.e8 import ROOTS
    from physics.modem import kind as P
    es = right_electrons()
    place = {e: P.particle(e).ring for e in es}
    out = []
    for k, M in enumerate(_other_turn_powers(), start=1):
        keeps = all(_names(r) == _names(_t(M @ np.array(r))) for r in ROOTS)
        perm = None
        imgs = {e: _t(M @ np.array(e)) for e in es}
        if set(imgs.values()) == set(es):
            perm = tuple(sorted((place[e], place[imgs[e]]) for e in es))
        out.append((k, keeps, perm))
    return out


def other_turn_three_cycles() -> bool:
    for _, keeps, perm in other_turn_report():
        if keeps and perm and sum(1 for p, q in perm if p == q) == 2:
            return True
    return False


def why_not() -> str:
    from collections import Counter
    w = Counter(tuple(sorted(waits(a))) for a in electrons())
    r = other_turn_report()
    return ("the tick selects the cycle and its direction (the first return of the ring step is the switches' cycle, "
            "the loop one day) but not equal hops: the waits are " + str(dict(w)) + " ring steps, each mirror-symmetric, "
            "so a hop that follows its wait brings back 2 + 1; the other turn H (order " + str(len(r) + 1) + ") keeps "
            "every name at none of its powers and keeps the right electrons at none: it reads the other labels")
