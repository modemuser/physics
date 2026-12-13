"""Slots of the five places and how nucleons fill them (run 2348): the neutrino-layer lead put into code.

The ten neutral lepton-doublet roots (the neutrinos) sit one on each pair of the five places; so do the ten proton
and the ten neutron roots. A root's slot is read from the roots: the two places where its place-charge <a, P_k>, P_k = h_k - s5/5, differs
from the other three (CRY-1933). Nothing is typed in.

    slot(root)              the frozenset of two places (indices 0..4) a doublet root sits on
    neutrinos()             the ten neutral lepton-doublet roots
    disjoint(S, T)          the two slots share no place
    layers(start, roots)    breadth-first layers from one root under 'product 0' among the given roots
    cost(multiset)          |S|^2 = sum over all ordered pairs of members (self included) of <a, b>
    day_cost(multiset)      the same with the members' days: sum <V_a, V_b> (CRY-1910)
    lowest(kind, n, k)      least cost over all multisets of n roots of one kind, each root at most k times

Put in: two a slot (each root may be taken twice, as for spin) when k = 2; the cost is the framework's pair form.
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics import e8
from physics import particles as P
from physics.light import nucleus as light_nucleus
from physics.machine.tick import bits
from physics.matter import nucleon_force as nf

Root = tuple[int, ...]


@lru_cache(maxsize=1)
def places() -> tuple[Root, ...]:
    return tuple(tuple(h) for h in light_nucleus.nucleus_objects()["places"])


def slot(root: Root) -> frozenset[int]:
    """The two places where the root's place-charge <a, h_k - s5/5> differs from the other three (-3/5 against 2/5
    for a nucleon root, +3/5 against -2/5 for a neutrino root)."""
    hs = places()
    s5 = tuple(sum(h[i] for h in hs) for i in range(8))
    q = [Fraction(e8.inner(root, h)) - Fraction(e8.inner(root, s5), 5) for h in hs]
    vals = sorted(set(q), key=q.count)
    out = frozenset(k for k in range(5) if q[k] == vals[0])
    assert len(out) == 2, (root, q)
    return out


@lru_cache(maxsize=1)
def neutrinos() -> tuple[Root, ...]:
    return tuple(p.root for p in P.all_particles() if p.name == "L" and p.charge == 0)


def disjoint(s: frozenset[int], t: frozenset[int]) -> bool:
    return not (s & t)


def layers(start: Root, roots: tuple[Root, ...]) -> list[int]:
    """Sizes of the breadth-first layers from start in the graph 'product 0' on the given roots."""
    seen = {start}
    front = [start]
    sizes = [1]
    while True:
        nxt = [b for b in roots if b not in seen and any(e8.inner(a, b) == 0 for a in front)]
        nxt = list(dict.fromkeys(nxt))
        if not nxt:
            return sizes
        seen.update(nxt)
        sizes.append(len(nxt))
        front = nxt


def gram(roots: tuple[Root, ...]) -> np.ndarray:
    return np.array([[e8.inner(a, b) for b in roots] for a in roots], dtype=np.int64)


def day_gram(roots: tuple[Root, ...]) -> np.ndarray:
    V = np.array([bits(r) for r in roots], dtype=np.int64)
    return V @ V.T


def lowest(roots: tuple[Root, ...], n: int, k: int = 2, day: bool = False) -> tuple[int, tuple[int, ...]]:
    """Least cost x^T G x over multiplicity vectors x (0..k each, sum n) on the given roots; exact by enumeration."""
    G = day_gram(roots) if day else gram(roots)
    best: tuple[int, tuple[int, ...]] | None = None
    for x in itertools.product(range(k + 1), repeat=len(roots)):
        if sum(x) != n:
            continue
        v = np.array(x)
        c = int(v @ G @ v)
        if best is None or c < best[0]:
            best = (c, x)
    assert best is not None
    return best


def protons() -> tuple[Root, ...]:
    return tuple(nf.protons())


def neutrons() -> tuple[Root, ...]:
    return tuple(nf.neutrons())
