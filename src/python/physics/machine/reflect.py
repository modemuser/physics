"""Light reflected off a body: a meeting in the machine (run 2446).

Light is a lone chronon (root a); it meets a chronon of a body (root b). The reflection of a in a root c is
s_c(a) = a - <a, c> c, always a root of E8. For the summed root to be kept the body takes the rest,
b' = b + <a, c> c: its recoil. With k = <a, c> = +-1 that is a hand-over of the root h = k c from the light to the body:

    a' = a - h,    b' = b + h,    <a, h> = 1,  <b, h> = -1     (then a' and b' are roots, a' + b' = a + b)

The fuse meeting is the case h = -b (the body becomes nothing, the light a + b). A reflection is elastic when the light
stays the same particle and so does the body (names from physics.particles); then both day sums are kept: the light's
move along time is unchanged, only its root turns, along its own ring (a phase) or to another member of its multiplet.
"""
from __future__ import annotations

from functools import lru_cache

from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick

_ROOTS: tuple[Root, ...] = tuple(Root(r) for r in e8.ROOTS)


def hand_overs(a: Root, b: Root) -> list[tuple[Root, Root, Root]]:
    """Every (h, a', b') with <a, h> = 1, <b, h> = -1: the light a gives the body b the root h."""
    a, b = Root(a), Root(b)
    return [(h, a - h, b + h) for h in _ROOTS if a @ h == 1 and b @ h == -1]


@lru_cache(maxsize=None)
def elastic(a: Root, b: Root) -> tuple[tuple[Root, Root, Root], ...]:
    """The hand-overs after which the light and the body are the same particles they were."""
    na, nb = P.particle(a).name, P.particle(b).name
    return tuple((h, a2, b2) for h, a2, b2 in hand_overs(a, b)
                 if P.particle(a2).name == na and P.particle(b2).name == nb)


def turn(a: Root, a2: Root) -> str:
    """How the light turned: 'phase k/L' along its own ring of length L, or 'member' (another root of its name)."""
    for ring in _rings():
        if a in ring:
            if a2 in ring:
                L = len(ring)
                return f"phase {(ring.index(a2) - ring.index(a)) % L}/{L}"
            return "member"
    raise ValueError(a)


@lru_cache(maxsize=None)
def _rings() -> tuple[tuple[Root, ...], ...]:
    return tuple(tuple(Root(r) for r in ring) for ring in tick.rings())


# ---- the seesaw and recoil (run 2449) -----------------------------------------------------------------------------------
# A chronon's day of squared bits splits by the tick's parity into two sides, E_even + E_odd = E (its energy); their
# difference is its momentum (the one form the tick negates), their product its mass (modem.momentum.seesaw). A meeting
# that keeps energy and momentum keeps both sides of the pair.

@lru_cache(maxsize=None)
def sides(a: Root) -> tuple[int, int]:
    """(E_even, E_odd): the squared bits of the next day on even and on odd ticks (ticks counted from the meeting)."""
    W = tick.tick_matrix()
    row = [sum(e8.THETA[i] * e8.CARTAN[i][k] for i in range(8)) for k in range(8)]
    v, ev, od = list(a), 0, 0
    for t in range(1, 31):
        v = [sum(W[i][k] * v[k] for k in range(8)) for i in range(8)]
        g = sum(row[k] * v[k] for k in range(8))
        if t % 2 == 0:
            ev += g * g
        else:
            od += g * g
    return int(ev), int(od)


@lru_cache(maxsize=None)
def seesaw_kept(a: Root, b: Root) -> tuple[tuple[Root, Root, Root], ...]:
    """The hand-overs (h, a', b') that keep both sides of the pair: energy and momentum kept."""
    sa, sb = sides(a), sides(b)
    out = []
    for h, a2, b2 in hand_overs(a, b):
        s2, t2 = sides(a2), sides(b2)
        if s2[0] + t2[0] == sa[0] + sb[0] and s2[1] + t2[1] == sa[1] + sb[1]:
            out.append((h, a2, b2))
    return tuple(out)


def recoils(a: Root, b: Root) -> tuple[tuple[Root, Root, Root], ...]:
    """Of those, the ones that move energy between the two (a recoil): a's sides change."""
    sa = sides(a)
    return tuple(x for x in seesaw_kept(a, b) if sides(x[1]) != sa)
