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
