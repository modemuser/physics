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


# ---------------------------------------------------------------- run 2350: shells by places, links to the filled
def eight_places() -> list[list[Root]]:
    """The two sets of eight places: the tick's five with three added roots of product +1 with all (CRY-1834)."""
    R = [tuple(r) for r in e8.ROOTS]
    five = list(places())
    sets = {frozenset(five)}
    for _ in range(3):
        sets = {s | {r} for s in sets for r in R if r not in s and all(e8.inner(r, h) == 1 for h in s)}
    assert len(sets) == 2
    return [five + sorted(set(s) - set(five)) for s in sorted(sets, key=sorted)]


def root_type(r: Root, eight: list[Root]) -> tuple[str, frozenset[Root]]:
    """A root's type and name on a set of eight places: place, six-filler (its two empty places), three-filler (its
    three filled places) or mover (its two places); an opposite takes its root's name."""
    s = tuple(sum(h[i] for h in eight) for i in range(8))
    g = e8.inner(r, s) // 3
    p = {h: e8.inner(r, h) for h in eight}
    if g < 0:
        return root_type(tuple(-x for x in r), eight)
    if g == 3:
        return "place", frozenset([r])
    if g == 2:
        return "six", frozenset(h for h in eight if p[h] == 0)
    if g == 1:
        return "three", frozenset(h for h in eight if p[h] == 1)
    return "mover", frozenset(h for h in eight if p[h] != 0)


def shell_links(order: list[Root]) -> list[dict[tuple[str, int], int]]:
    """Places added in the given order; shell n = roots named within the first n places and not n - 1; for each
    new root, the number of already filled roots b with a + b a root. Returns, per shell, (type, links) -> count."""
    R = [tuple(r) for r in e8.ROOTS]
    names = {r: root_type(r, order) for r in R}
    filled: list[Root] = []
    out = []
    for n in range(1, len(order) + 1):
        Sn = set(order[:n])
        shell = [r for r in R if r not in filled and names[r][1] <= Sn]
        cnt: dict[tuple[str, int], int] = {}
        for r in shell:
            L = sum(1 for b in filled if e8.inner(r, b) == -1)
            cnt[(names[r][0], L)] = cnt.get((names[r][0], L), 0) + 1
        out.append(cnt)
        filled += shell
    return out


def carrier_closures(eight: list[Root], counted: tuple[str, ...]) -> list[int]:
    """Run 2351: places added in order; in each shell a new root's level is the number of filled roots b with
    c = a + b a root whose type is in `counted`; fewer is lower (a sign put in). Returns the running closures."""
    R = [tuple(r) for r in e8.ROOTS]
    Rset = set(R)
    names = {r: root_type(r, eight) for r in R}
    filled: list[Root] = []
    clos: list[int] = []
    tot = 0
    for n in range(1, len(eight) + 1):
        Sn = set(eight[:n])
        shell = [r for r in R if r not in filled and names[r][1] <= Sn]
        lev: dict[int, int] = {}
        for a in shell:
            e = sum(1 for b in filled
                    if (c := tuple(x + y for x, y in zip(a, b))) in Rset and names[c][0] in counted)
            lev[e] = lev.get(e, 0) + 1
        for e in sorted(lev):
            tot += lev[e]
            clos.append(tot)
        filled += shell
    return clos
