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
    hop_sign, hop_levels    the bracket's signed hop between disjoint slots and its levels (run 2348)
    hopdist, linked_deuterons, core_order   hop distance; the 30 linked deuterons; slots ordered by the core's field
                            <a, p0 + n0> and by hop distance (run 2349)
    link_profile, RULES, rule_closures      links by carrier type and filled/open, and each rule's closures (2352)
    swap_gain, gain_by_pairing, binding_closures, free_filling   the swap's path gain and what it binds (2353, 2355)
    carrier_kinds, higgs_relation_holds     carriers between nucleon roots by kind; e^c + e + nu = 0 (run 2358)

Put in: two a slot (each root may be taken twice, as for spin) when k = 2; the cost is the framework's pair form.
"""
from __future__ import annotations

import itertools
import collections
from collections.abc import Mapping
import math
from fractions import Fraction
from functools import lru_cache
from typing import Callable

import numpy as np

from physics.math import alphabet
from physics.math import e8
from physics.cache import freeze
from physics.math import kind as P
from physics.observer.nuclei import census as light_nucleus
from physics.modem.readout import bits
from physics.observer.nuclei.force import exchange as nf
from physics.math.e8 import Root
from physics.math.counts import RANK



@lru_cache(maxsize=1)
def places() -> tuple[Root, ...]:
    return tuple(tuple(h) for h in light_nucleus.nucleus_objects()["places"])


def slot(root: Root) -> frozenset[int]:
    """The two places where the root's place-charge <a, h_k - s5/5> differs from the other three (-3/5 against 2/5
    for a nucleon root, +3/5 against -2/5 for a neutrino root)."""
    hs = places()
    s5 = tuple(sum(h[i] for h in hs) for i in range(RANK))
    q = [Fraction(e8.inner(root, h)) - Fraction(e8.inner(root, s5), 5) for h in hs]
    vals = sorted(set(q), key=q.count)
    out = frozenset(k for k in range(5) if q[k] == vals[0])
    assert len(out) == 2, (root, q)
    return out


@lru_cache(maxsize=1)
def neutrinos() -> tuple[Root, ...]:
    from physics.observer import dictionary
    return tuple(p.root for p in P.all_particles() if dictionary.name(p) == "L" and p.charge == 0)


def disjoint(s: frozenset[int], t: frozenset[int]) -> bool:
    return not (s & t)


def hopdist(roots: tuple[Root, ...], start: Root) -> dict[Root, int]:
    """Hop distance from start to every root reachable among the given roots, a hop being 'product 0' (run 2349)."""
    d = {start: 0}
    front = [start]
    step = 0
    while front:
        step += 1
        nxt = []
        for a in front:
            for b in roots:
                if b not in d and e8.inner(a, b) == 0:
                    d[b] = step
                    nxt.append(b)
        front = nxt
    return d


def layers(start: Root, roots: tuple[Root, ...]) -> list[int]:
    """Sizes of the breadth-first layers from start in the graph 'product 0' on the given roots (1, 3, 6 for ten)."""
    d = hopdist(roots, start)
    return [sum(1 for v in d.values() if v == k) for k in range(max(d.values()) + 1)]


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
    s = tuple(sum(h[i] for h in eight) for i in range(RANK))
    g = e8.inner(r, s) // 3
    p = {h: e8.inner(r, h) for h in eight}
    if g < 0:
        return root_type(-Root(r), eight)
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
    return rule_closures(link_profile(eight), lambda ct, f: ct in counted)


# ---------------------------------------------------------------- run 2348 step 6: hops between disjoint slots
def hop_sign(a: Root, b: Root) -> int:
    """The bracket's hop from root a to root b on disjoint slots, through the place h outside both slots:
    a -> h by d1 = h - a, h -> b by d2 = b - h; the sign is eps(d1, a) eps(d2, h) when both steps are roots and 0
    otherwise (so 0 for slots that share a place). Read from the roots; nothing typed in."""
    from physics.modem.screen.feynman import eps
    sa, sb = slot(a), slot(b)
    if a == b or not disjoint(sa, sb):
        return 0
    k = ({0, 1, 2, 3, 4} - sa - sb).pop()
    h = places()[k]
    d1 = tuple(x - y for x, y in zip(h, a))
    d2 = tuple(x - y for x, y in zip(b, h))
    if d1 not in e8.INDEX or d2 not in e8.INDEX:
        return 0
    return eps(d1, a) * eps(d2, h)


def hop_matrix(roots: tuple[Root, ...], signed: bool = True) -> np.ndarray:
    """The hop on the given roots: 1 on every pair of disjoint slots (unsigned, the Petersen graph's adjacency), or
    the bracket's signs (symmetrised: the signed hop is symmetric wherever it is nonzero)."""
    n = len(roots)
    M = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if i != j and disjoint(slot(roots[i]), slot(roots[j])):
                M[i, j] = hop_sign(roots[i], roots[j]) if signed else 1
    return (M + M.T) / 2 if signed else M


def hop_levels(roots: tuple[Root, ...], signed: bool = True) -> dict[int, int]:
    """{level: multiplicity} of the hop. Ten proton roots: unsigned 3, 1, -2 (1, 5, 4); with the bracket's signs
    -3, -1, 2 (1, 5, 4). Ten neutrino roots: unsigned the same, with the signs 0 on all ten (the hop leaves them)."""
    w = np.round(np.linalg.eigvalsh(hop_matrix(roots, signed)), 6)
    return {int(round(x)): int((w == x).sum()) for x in sorted(set(w))}


# ---------------------------------------------------------------- run 2349: a linked deuteron core
def linked_deuterons() -> list[tuple[Root, Root]]:
    """The (proton root, neutron root) pairs whose sum is a place: 30 of them, all on disjoint slots."""
    hs = set(places())
    return [(p, n) for p in protons() for n in neutrons() if Root(p) + n in hs]


def core_field(a: Root, core: tuple[Root, Root]) -> int:
    """The deuteron core's field on a root: <a, p0 + n0> (0 on a slot holding the core's place, +1 otherwise)."""
    return e8.inner(a, tuple(x + y for x, y in zip(*core)))


def core_order(roots: tuple[Root, ...], own: Root, core: tuple[Root, Root]) -> dict[str, list]:
    """How the ten slots of one kind order about a linked deuteron core: sizes by field (lowest first), by hop
    distance from the core's own slot, and by (field, distance) as ((field, distance), count) pairs."""
    field = {a: core_field(a, core) for a in roots}
    dist = hopdist(roots, own)
    both = collections.Counter((field[a], dist[a]) for a in roots)
    vals = sorted(set(field.values()))
    return {
        "field": [sum(1 for a in roots if field[a] == v) for v in vals],
        "distance": [sum(1 for a in roots if dist[a] == d) for d in sorted(set(dist.values()))],
        "both": [(k, v) for k, v in sorted(both.items())],
    }


def closures_two_a_slot(sizes: list[int]) -> list[int]:
    """Running closures when every slot may be taken twice: 2 x the running sum of the sizes (put in: two a slot)."""
    return [2 * int(x) for x in np.cumsum(sizes)]


# ---------------------------------------------------------------- run 2352: the table of rules for the links
def link_profile(eight: list[Root]) -> list[list[tuple[str, collections.Counter]]]:
    """Places added in order; per shell, for each new root a: (its type, Counter over (type of c, c already filled))
    for every filled root b with c = a + b a root."""
    R = [tuple(r) for r in e8.ROOTS]
    Rset = set(R)
    names = {r: root_type(r, eight) for r in R}
    filled: list[Root] = []
    out = []
    for n in range(1, len(eight) + 1):
        Sn = set(eight[:n])
        fset = set(filled)
        shell = [r for r in R if r not in fset and names[r][1] <= Sn]
        rows = []
        for a in shell:
            cnt: collections.Counter = collections.Counter()
            for b in filled:
                c = Root(a) + b
                if c in Rset:
                    cnt[(names[c][0], c in fset)] += 1
            rows.append((names[a][0], cnt))
        out.append(rows)
        filled += shell
    return out


RULES: dict[str, Callable[[str, bool], bool]] = {
    "into a filled root (Pauli)": lambda ct, f: f,
    "into an open root": lambda ct, f: not f,
    "carried by a place": lambda ct, f: ct == "place",
    "into a filled place": lambda ct, f: ct == "place" and f,
    "into the open (new) place": lambda ct, f: ct == "place" and not f,
    "into a filled filler": lambda ct, f: ct in ("six", "three") and f,
    "into a filled place or filler": lambda ct, f: ct != "mover" and f,
}


def rule_closures(profile: list[list[tuple[str, collections.Counter]]], rule: Callable[[str, bool], bool]) -> list[int]:
    """The running closures when a root's level is the number of its links the rule counts (fewer is lower; the sign
    is put in), shell by shell. 'Carried by a place' and 'into the open place' give 2, 8, 20, 28, 50, 82, 126, 184
    among their closures; no other rule does (run 2352)."""
    clos: list[int] = []
    tot = 0
    for rows in profile:
        lev: collections.Counter = collections.Counter()
        for _t, cnt in rows:
            lev[sum(m for (ct, f), m in cnt.items() if rule(ct, f))] += 1
        for e in sorted(lev):
            tot += lev[e]
            clos.append(tot)
    return clos


# ---------------------------------------------------------------- runs 2353 and 2355: the swap's path gain
def swap_gain(a: Root, b: Root, contents: set[Root] | None = None) -> float:
    """Sum over the 240 roots r of the top eigenvalue 2 cos(pi/(L + 1)) of the swap along the chain of length L through
    the pair (a, b): a -> a -+ r and b -> b +- r in both directions, every step staying inside `contents` (all roots
    when None). One function for a shell's contents (run 2353) and for all roots (run 2355)."""
    pool = contents if contents is not None else set(e8.ROOTS)
    tot = 0.0
    half = alphabet.half_turn()                          # 2 cos(pi/(L+1)): the path's top eigenvalue, pi the half turn
    for r in e8.ROOTS:
        L = 1
        for sgn in (1, -1):
            x, y = a, b
            while True:
                x2 = tuple(p - sgn * q for p, q in zip(x, r))
                y2 = tuple(p + sgn * q for p, q in zip(y, r))
                if x2 in pool and y2 in pool:
                    L += 1
                    x, y = x2, y2
                else:
                    break
        tot += 2 * math.cos(half / (L + 1))
    return tot


@alphabet.turn_cache(maxsize=1)
def gain_by_pairing() -> Mapping[int, float]:
    """swap_gain over all roots as a function of <a, b>: {-2: 112, -1: 54, 0: 24, 1: 2, 2: 0}. Read off one root
    against all (the Weyl group is transitive on pairs of roots of equal product); each class has one value."""
    a = tuple(e8.ROOTS[0])
    out: dict[int, set[float]] = collections.defaultdict(set)
    for b in e8.ROOTS:
        out[e8.inner(a, b)].add(round(swap_gain(a, tuple(b)), 9))
    assert all(len(v) == 1 for v in out.values())
    return freeze({k: next(iter(v)) for k, v in sorted(out.items())})


def binding_closures(eight: list[Root], shells: int | None = None) -> tuple[list[dict[str, list[float]]], list[int]]:
    """Places added in order; a new root's binding is the sum of swap_gain with every filled root, the path staying in
    the filled roots and the shell. Returns (per shell: type -> sorted binding values; running closures, greatest
    binding first). `shells` stops after that many (all eight when None). Run 2353: 2, 6, 8, 20, 40, 50, 70, 82, 112,
    126, 168, 224, 240; misses 28 and 184."""
    R = [tuple(r) for r in e8.ROOTS]
    names = {r: root_type(r, eight) for r in R}
    filled: list[Root] = []
    per_shell: list[dict[str, list[float]]] = []
    clos: list[int] = []
    tot = 0
    for n in range(1, (shells or len(eight)) + 1):
        Sn = set(eight[:n])
        fset = set(filled)
        shell = [r for r in R if r not in fset and names[r][1] <= Sn]
        C = fset | set(shell)
        E = {a: round(sum(swap_gain(a, b, C) for b in filled), 6) for a in shell}
        lev = collections.Counter(E.values())
        bytype: dict[str, set[float]] = collections.defaultdict(set)
        for a, e in E.items():
            bytype[names[a][0]].add(e)
        for e in sorted(lev, reverse=True):
            tot += lev[e]
            clos.append(tot)
        per_shell.append({t: sorted(v) for t, v in bytype.items()})
        filled += shell
    return per_shell, clos


def free_filling(core: tuple[Root, Root] | None = None) -> list[tuple[int, float | None]]:
    """Run 2355: from a linked deuteron (the first when None) fill the 240 roots by the greatest binding, each level
    being the roots with the top summed gain_by_pairing against the filled; no order of places, no sign. Returns
    (roots added, binding per filled partner), the first level (2, None). Running counts 2, 4, 60, 168, 240."""
    R = [tuple(r) for r in e8.ROOTS]
    idx = {r: i for i, r in enumerate(R)}
    f = gain_by_pairing()
    A = np.array(R, dtype=np.int64)
    IP = A @ e8.CARTAN @ A.T
    G = np.vectorize(lambda p: f[int(p)])(IP)
    p0, n0 = core if core is not None else linked_deuterons()[0]
    filled = [idx[p0], idx[n0]]
    levels: list[tuple[int, float | None]] = [(2, None)]
    while len(filled) < len(R):
        fs = set(filled)
        rest = [i for i in range(len(R)) if i not in fs]
        E = G[np.ix_(rest, filled)].sum(1)
        top = E.max()
        cls = [rest[k] for k in range(len(rest)) if abs(E[k] - top) < 1e-9]
        levels.append((len(cls), float(top / len(filled))))
        filled += cls
    return levels


# ---------------------------------------------------------------- run 2358: carriers by kind, the Higgs-type relation
@lru_cache(maxsize=1)
def _names_and_charges() -> Mapping[Root, tuple[str, Fraction]]:
    from physics.observer import dictionary
    return freeze({tuple(p.root): (dictionary.name(p), Fraction(p.charge)) for p in P.all_particles()})


def carrier_kinds() -> dict[tuple[str, str], int]:
    """Ordered pairs of nucleon roots (a, b), a != b, whose difference a - b is a root, counted by that root's kind
    (name, charge): 120 'ring' roots (charge 0) and 10 + 10 W roots (charge +1, -1)."""
    nuc = list(protons()) + list(neutrons())
    names = _names_and_charges()
    out: collections.Counter = collections.Counter()
    for a in nuc:
        for b in nuc:
            d = tuple(x - y for x, y in zip(a, b))
            if a != b and d in names:
                nm, q = names[d]
                out[(nm, str(q))] += 1
    return dict(out)


def higgs_relation_holds(p: Root, n: Root) -> bool:
    """For a linked deuteron (p + n = h_k, a place): e^c_k + e + nu = 0, with nu = -n the neutrino on n's slot and
    e = -p the electron on p's slot; and the slots of nu and of nu' (the neutrino on e's slot) are disjoint, e is nu''s
    charged partner (they differ by the W root), the place is an e^c root and one place is left over. All read from the
    roots (CRY-1627); true on all 30 linked deuterons."""
    names = _names_and_charges()
    W = tuple(light_nucleus.nucleus_objects()["changer"])
    h = Root(p) + n
    if h not in set(places()):
        return False
    nu = -Root(n)
    e = -Root(p)
    nu2 = next(v for v in neutrinos() if slot(v) == slot(e))
    rest = {0, 1, 2, 3, 4} - slot(nu) - slot(nu2)
    partner = tuple(x - y for x, y in zip(e, nu2)) in (W, -Root(W))
    rel = tuple(x + y + z for x, y, z in zip(h, e, nu)) == (0,) * RANK
    return bool(partner and rel and disjoint(slot(nu), slot(nu2)) and len(rest) == 1 and names[h][0] == "e^c")


# ---------------------------------------------------------------- run 2396: charge symmetry
def charge_swap(r: Root) -> Root:
    """The reflection in the changer c (a W root): r - <r, c> c. It carries the ten proton roots onto the ten neutron
    roots and back, and keeps every inner product (it is in E8's Weyl group): the machine's charge symmetry (CRY-1925)."""
    _, _, _, c = nf._objects()
    k = e8.inner(r, c)
    return tuple(x - k * y for x, y in zip(r, c))
