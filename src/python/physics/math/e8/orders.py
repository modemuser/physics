"""The order of the nine reflections (run 2775): the 256 ticks of E9's diagram, what they share, what the order puts in.

The tick is the nine reflections of E9's diagram once each. Two orders that agree on which end of each join comes
first give the same tick (CRY-258), so the ticks are the 2^8 = 256 orientations of E9's tree. Every one is the
standard tick turned by an element g of E8's isometries that fixes theta (CRY-1560):

    w_o = g w g^-1,   g theta = theta,   bits_o(a) = <w_o^t a, theta> = <w^t g^-1 a, theta> = bits(g^-1 a).

So every fact read off bits, rings and counts alone is the same in all 256 (`label_free_facts`), and a root a in order
o reads exactly what g^-1 a reads in the standard order (`reading`, `carried_kind`). The names (math.kind) are read
off fixed directions, CS5 and CSB5, set in the standard order; they do not move with g: that is where the order is
put in. `order_names` names every root by what its own order's tick reads (no carrying by g), `label_scan` tabulates
how those names move over the 256.

The orders the diagram names by its shape alone: the bipartite element (Steinberg 1959, Kostant 1959: the product of
one class of commuting nodes, then the other), and for each node v the one order with v the only source (`out_from`)
or the only sink (`in_to`). The order in use is out from the hub; the paper's literal s_0 s_1 ... s_8 (as a matrix) is
out from node 8; the storeys' numbering 1 .. 8 then 0 is in to the closing node.

Conventions as in physics.math.e8: an order lists the reflections as applied, the first applied first; node 0 is
E9's closing node, s_0 = s_theta on E8.
"""
from __future__ import annotations

import itertools
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from types import MappingProxyType
from math import gcd
from typing import Any, NamedTuple, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import kind
from physics.math.counts import DAY, HALF_DAY, RANK, REFLECTIONS
from physics.math.e8 import CARTAN, EDGES, I8, INDEX, ROOT_ARRAY, ROOTS, S, THETA, Root, inner, matrix_order, orbits, word

Order = tuple[int, ...]
_THETA = np.array(THETA, dtype=np.int64)
_TH_ROW = _THETA @ CARTAN                                 # <a, theta> = _TH_ROW @ a


def _joins() -> tuple[tuple[int, int], ...]:
    """E9's eight joins: E8's seven, and node 0 joined to the node theta pairs with (<theta, a_k> != 0)."""
    closing = tuple((0, k) for k in range(1, RANK + 1) if int(_TH_ROW[k - 1]) != 0)
    return closing + tuple(EDGES)


JOINS: tuple[tuple[int, int], ...] = _joins()


def _neighbours() -> dict[int, tuple[int, ...]]:
    out: dict[int, list[int]] = {n: [] for n in range(REFLECTIONS)}
    for u, v in JOINS:
        out[u].append(v)
        out[v].append(u)
    return {n: tuple(sorted(m)) for n, m in out.items()}


NEIGHBOURS = _neighbours()


def _two_classes() -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The tree's two classes of nodes, no join inside a class; the first holds the closing node 0."""
    colour, todo = {0: 0}, [0]
    while todo:
        n = todo.pop()
        for m in NEIGHBOURS[n]:
            if m not in colour:
                colour[m] = 1 - colour[n]
                todo.append(m)
    return (tuple(n for n in range(REFLECTIONS) if colour[n] == 0), tuple(n for n in range(REFLECTIONS) if colour[n] == 1))


CLASSES = _two_classes()


def hub() -> int:
    """The one node of E9's tree with three joins."""
    (h,) = [n for n, m in NEIGHBOURS.items() if len(m) == 3]
    return h


# ---------------------------------------------------------------- orders and orientations

def join_signs(order: Sequence[int]) -> tuple[int, ...]:
    """For each join (u, v): +1 if u is applied before v, -1 if after."""
    pos = {n: i for i, n in enumerate(order)}
    return tuple(1 if pos[u] < pos[v] else -1 for u, v in JOINS)


def _order_of_signs(signs: Sequence[int]) -> Order:
    """The order (smallest node first among those ready) with the given join signs."""
    succ: dict[int, list[int]] = {n: [] for n in range(REFLECTIONS)}
    indeg = {n: 0 for n in range(REFLECTIONS)}
    for (u, v), s in zip(JOINS, signs):
        a, b = (u, v) if s == 1 else (v, u)
        succ[a].append(b)
        indeg[b] += 1
    out: list[int] = []
    ready = sorted(n for n in indeg if indeg[n] == 0)
    while ready:
        n = ready.pop(0)
        out.append(n)
        for m in succ[n]:
            indeg[m] -= 1
            if indeg[m] == 0:
                ready.append(m)
        ready.sort()
    return tuple(out)


@lru_cache(maxsize=None)
def orientations() -> tuple[Order, ...]:
    """The 256 application orders, one per orientation of E9's eight joins."""
    return tuple(sorted({_order_of_signs(s) for s in itertools.product((1, -1), repeat=len(JOINS))}))


def canonical(order: Sequence[int]) -> Order:
    """The listed representative of an order's orientation."""
    return _order_of_signs(join_signs(order))


def reverse(order: Sequence[int]) -> Order:
    """The reverse order: the inverse tick."""
    return canonical(tuple(reversed(tuple(order))))


def same_tick(a: Sequence[int], b: Sequence[int]) -> bool:
    return join_signs(a) == join_signs(b)


def sources(order: Sequence[int]) -> tuple[int, ...]:
    """The nodes applied before all their neighbours."""
    s = join_signs(order)
    out = []
    for n in range(REFLECTIONS):
        if all((s[i] == 1) == (u == n) for i, (u, v) in enumerate(JOINS) if n in (u, v)):
            out.append(n)
    return tuple(out)


def sinks(order: Sequence[int]) -> tuple[int, ...]:
    return sources(reverse(order))


def out_from(v: int) -> Order:
    """The one order with v the only source: every join points away from v."""
    dist, todo = {v: 0}, [v]
    while todo:
        n = todo.pop()
        for m in NEIGHBOURS[n]:
            if m not in dist:
                dist[m] = dist[n] + 1
                todo.append(m)
    return canonical(sorted(range(REFLECTIONS), key=lambda n: (dist[n], n)))


def in_to(v: int) -> Order:
    """The one order with v the only sink."""
    return reverse(out_from(v))


def bipartite(first: int = 0) -> Order:
    """The bipartite element: all of one class (the one holding node `first`), then all of the other."""
    a, b = CLASSES if first in CLASSES[0] else CLASSES[::-1]
    return canonical(a + b)


def is_bipartite(order: Sequence[int]) -> bool:
    """Every node a source or a sink."""
    return len(sources(order)) + len(sinks(order)) == REFLECTIONS


def is_hub_then_arms(order: Sequence[int]) -> bool:
    """The tick is the hub's reflection, then the three arms' Coxeter elements (each arm out from the hub), then the
    closing node: w = s_0 (c_A4 c_A2 c_A1) s_4 (CRY-1634)."""
    h = hub()
    arms = []
    for m in NEIGHBOURS[h]:
        arm, prev, n = [], h, m
        while True:
            arm.append(n)
            nxt = [x for x in NEIGHBOURS[n] if x != prev and x != 0]
            if not nxt:
                break
            prev, n = n, nxt[0]
        arms.append(tuple(arm))
    w = S[0] @ np.linalg.multi_dot([word(a) for a in arms]) @ S[h]
    return bool((tick(order) == w).all())


# ---------------------------------------------------------------- the tick of an order and what it reads

@lru_cache(maxsize=None)
def _tick(signs: tuple[int, ...]) -> NDArray[np.int64]:
    w = word(_order_of_signs(signs))
    w.setflags(write=False)
    return w


def tick(order: Sequence[int]) -> NDArray[np.int64]:
    return _tick(join_signs(order))


def inverse(M: NDArray[np.int64]) -> NDArray[np.int64]:
    """The inverse of an isometry of E8's form: C^-1 M^T C."""
    inv = np.round(np.linalg.inv(CARTAN) @ M.T @ CARTAN).astype(np.int64)
    assert (inv @ M == I8).all()
    return inv


@lru_cache(maxsize=None)
def _bits(signs: tuple[int, ...]) -> NDArray[np.int64]:
    w = _tick(signs)
    out = np.zeros((len(ROOTS), DAY), dtype=np.int64)
    X = ROOT_ARRAY.T.copy()
    for t in range(DAY):
        out[:, t] = _TH_ROW @ X
        X = w @ X
    out.setflags(write=False)
    return out


def bits_table(order: Sequence[int]) -> NDArray[np.int64]:
    """240 x 30: row i the thirty bits <w^t a_i, theta> of ROOTS[i], t = 0 .. 29."""
    return _bits(join_signs(order))


def day_vector(order: Sequence[int]) -> tuple[int, ...]:
    """b = sum_{t<30} w^-t theta, f(a) = <a, b> (machine.tick.day_vector)."""
    winv = inverse(tick(order))
    x, b = _THETA.copy(), np.zeros(RANK, dtype=np.int64)
    for _ in range(DAY):
        b += x
        x = winv @ x
    return tuple(int(v) for v in b)


def stack_sign(order: Sequence[int]) -> int:
    """+1 if the stack's level of a root moves by -f over a day, -1 if by +f (machine.tick.stack_level_after: s_0
    sends (a, n) to (s_theta a, n + <a, theta>), the others act on a only); read on theta."""
    a, n = _THETA.copy(), 0
    for _ in range(DAY):
        for k in order:
            if k == 0:
                n += int(_TH_ROW @ a)
            a = S[k] @ a
    f = inner(THETA, day_vector(order))
    assert n in (f, -f) and f != 0
    return -n // f


# ---------------------------------------------------------------- the conjugator g

@lru_cache(maxsize=None)
def _conjugators(start: tuple[int, ...]) -> MappingProxyType[tuple[int, ...], NDArray[np.int64]]:
    """For every orientation, g with w_o = g w_base g^-1, g theta = theta: flipping a source or a sink k != 8 is
    conjugation by s_k (s_1 .. s_7 fix theta; for k = 0 by -s_theta, which also fixes theta)."""
    step = {k: (-S[0] if k == 0 else S[k]) for k in range(REFLECTIONS) if int(_TH_ROW[k - 1] if k else 0) == 0}

    out = {start: I8.copy()}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        o = _order_of_signs(s)
        for k in set(sources(o)) | set(sinks(o)):
            if k not in step:
                continue
            new = tuple(-x if k in JOINS[i] else x for i, x in enumerate(s))
            if new not in out:
                out[new] = step[k] @ out[s]
                todo.append(new)
    for g in out.values():
        g.flags.writeable = False
    return MappingProxyType(out)


def conjugator(order: Sequence[int], base: Sequence[int] = (4, 2, 3, 5, 1, 6, 7, 8, 0)) -> NDArray[np.int64]:
    """g fixing theta, keeping the form, with tick(order) = g tick(base) g^-1 (base: out from the hub)."""
    return _conjugators(join_signs(base))[join_signs(order)]


@lru_cache(maxsize=None)
def _carried_index(signs: tuple[int, ...]) -> NDArray[np.int64]:
    gi = inverse(conjugator(_order_of_signs(signs)))
    return np.array([INDEX[Root(int(x) for x in gi @ np.array(r))] for r in ROOTS], dtype=np.int64)


def carried_index(order: Sequence[int]) -> NDArray[np.int64]:
    """i -> the index of g^-1 ROOTS[i]."""
    return _carried_index(join_signs(order))


def carried_kind(r: Root, order: Sequence[int]) -> kind.Kind:
    """The standard kind of g^-1 r: the name carried by g."""
    return kind.particle(ROOTS[int(carried_index(order)[INDEX[Root(r)]])]).kind


# ---------------------------------------------------------------- readings of an order

class Reading(NamedTuple):
    """What an order's tick reads off a root (the dictionary's Reading, read in that order): Y = -(E + O)/6,
    T3 = (E - O)/30, Q = -(2E + 3O)/15 from the bits on even and odd ticks; colour |P_3 a|^2 on the tick's carrier of
    three, P_3 = (2 - w^10 - w^20)/3. The hand and the triality (3 or 3bar) are carried by g: the package reads them
    off math.kind's grading, not off the tick."""
    hypercharge: Fraction
    weak_isospin: Fraction
    charge: Fraction
    colour: Fraction
    hand: int
    triality: int


@lru_cache(maxsize=None)
def _colour_form(signs: tuple[int, ...]) -> NDArray[np.int64]:
    w = _tick(signs)
    w10 = np.linalg.matrix_power(w, DAY // 3)
    P3x3 = 2 * I8 - w10 - w10 @ w10                         # 3 P_3
    return CARTAN @ P3x3                                    # a^T (C 3P_3) a = 3 |P_3 a|^2


def reading(r: Root, order: Sequence[int]) -> Reading:
    s = join_signs(order)
    i = INDEX[Root(r)]
    g = _bits(s)[i]
    E, O = int(g[0::2].sum()), int(g[1::2].sum())
    a = np.array(r, dtype=np.int64)
    colour = Fraction(int(a @ _colour_form(s) @ a), 3)
    p = kind.particle(ROOTS[int(_carried_index(s)[i])])
    return Reading(Fraction(-(E + O), 6), Fraction(E - O, DAY), Fraction(-(2 * E + 3 * O), HALF_DAY), colour, p.hand,
                   p.triality)


def _signature(x: Reading) -> tuple[Fraction, Fraction, Fraction]:
    return (x.hypercharge, abs(x.weak_isospin), x.colour)


@lru_cache(maxsize=None)
def _kind_of_signature() -> MappingProxyType[tuple[Fraction, Fraction, Fraction], kind.Kind]:
    """(Y, |T3|, colour) -> kind, as the standard order reads it; one kind for each signature."""
    std = (4, 2, 3, 5, 1, 6, 7, 8, 0)
    out: dict[tuple[Fraction, Fraction, Fraction], kind.Kind] = {}
    for r in ROOTS:
        sig, k = _signature(reading(r, std)), kind.particle(r).kind
        assert out.setdefault(sig, k) == k, (sig, k, out[sig])
    return MappingProxyType(out)


def order_kinds(order: Sequence[int]) -> tuple[kind.Kind, ...]:
    """Every root's kind as its own order's tick reads it, with no carrying by g: the kind whose standard roots read
    the same (Y, |T3|, colour). Index as ROOTS."""
    table = _kind_of_signature()
    return tuple(table[_signature(reading(r, order))] for r in ROOTS)


# ---------------------------------------------------------------- what holds in every order

def theta_rings(order: Sequence[int]) -> tuple[list[Root], list[Root]]:
    """The rings of the order's tick through theta and through -theta."""
    rings = orbits(tick(order))
    neg = Root(-x for x in THETA)
    return (next(r for r in rings if Root(THETA) in r), next(r for r in rings if neg in r))


def count_classes(order: Sequence[int]) -> tuple[tuple[int, int], ...]:
    """(E, Q) of every root (empty ticks, ticks with a bit), index as ROOTS."""
    b = bits_table(order)
    empty = (b == 0).sum(axis=1)
    return tuple((int(e), DAY - int(e)) for e in empty)


def partition(order: Sequence[int]) -> frozenset[frozenset[int]]:
    """The roots (as indices) by their class of counts."""
    by: dict[tuple[int, int], set[int]] = {}
    for i, c in enumerate(count_classes(order)):
        by.setdefault(c, set()).add(i)
    return frozenset(frozenset(v) for v in by.values())


def _charpoly(M: NDArray[np.int64]) -> tuple[int, ...]:
    return tuple(int(round(c)) for c in np.poly(M.astype(float)))


def _phi(n: int, M: NDArray[np.int64]) -> NDArray[np.int64]:
    coeffs = {1: (1, -1), 2: (1, 1), 3: (1, 1, 1), 5: (1, 1, 1, 1, 1)}[n]
    acc = np.zeros_like(M)
    for c in coeffs:
        acc = acc @ M + c * I8
    return acc


def label_free_facts(order: Sequence[int]) -> dict[str, Any]:
    """Facts read off counts, rings and bits only, each tested in the standard order where its note says."""
    w = tick(order)
    bits = bits_table(order)
    b = day_vector(order)
    f = np.array([inner(r, b) for r in ROOTS])
    cls = count_classes(order)
    rings = orbits(w)
    ring_len = Counter(len(r) for r in rings)
    p, m = theta_rings(order)
    sixty = {ROOTS[i] for i in range(len(ROOTS)) if (np.abs(bits[i]) == 2).any()}
    fft = np.fft.fft(bits, axis=1)
    forbidden = [k for k in range(DAY) if gcd(k, DAY) in (1, 2, 3, 5)]
    half = np.linalg.matrix_power(w, DAY // 2)
    gamma = [r for r in ROOTS if (half @ np.array(r) == -np.array(r)).all() and (w @ np.array(r) == -np.array(r)).all()]
    nine = tuple(k for k in order if k != 2)
    alt = Counter(int(sum(x if t % 2 == 0 else -x for t, x in enumerate(row))) for row in bits)
    f_zero_classes = tuple(sorted(Counter(cls[i] for i in range(len(ROOTS)) if f[i] == 0).values()))
    by_abs: dict[int, set[tuple[int, int]]] = {}
    for i in range(len(ROOTS)):
        if f[i]:
            by_abs.setdefault(abs(int(f[i])), set()).add(cls[i])
    return {
        "order": matrix_order(w),                                                     # tests/math/test_counts.py
        "characteristic polynomial": _charpoly(w),                                    # test_two_coxeter_elements (d)
        "ring lengths": tuple(sorted((k, k * v) for k, v in ring_len.items())),       # test_two_coxeter_elements (b)
        "rings": len(rings),                                                          # machine.tick.rings: 23
        "count classes": tuple(sorted(Counter(cls).items())),                         # CRY-1508
        "<b, b>": inner(b, b),                                                        # machine.tick.day_vector
        "w b = b": bool((w @ np.array(b) == np.array(b)).all()),
        "b primitive": gcd(*b) == 1,                                                  # CRY-1685
        "counts of theta": cls[INDEX[Root(THETA)]],                                   # CRY-1560 (2)
        "day sum of theta": inner(THETA, b),
        "bit histogram": tuple(sorted(Counter(bits.ravel().tolist()).items())),
        "mean square bit": Fraction(int((bits ** 2).sum()), bits.size),               # machine.tick.mean_square_bit
        "gain histogram": tuple(sorted(Counter(int(_TH_ROW @ w @ np.array(r)) for r in ROOTS).items())),   # CRY-1100
        "size two: 60 on theta's rings": len(sixty) == len(p) + len(m) and sixty == set(p) | set(m),   # modem.stack.size_two
        "size two: one tick a day each": all(int((np.abs(row) == 2).sum()) == 1 for row in bits if (np.abs(row) == 2).any()),
        "day sums": tuple(sorted(Counter(f.tolist()).items())),
        "straight movers": int(sum(1 for i in range(len(ROOTS)) if abs(f[i]) == cls[i][1])),   # CRY-1560 (6)
        "f = 0 by class": f_zero_classes,                                             # 2 + 6 + 20
        "class a function of |f|": all(len(v) == 1 for v in by_abs.values()),         # CRY-1560 (3)
        "bits: steady and periods 2, 3, 5 only": bool(np.abs(fft[:, forbidden]).max() < 1e-9),   # CRY-1649
        "clock spaces hold 2, 6, 20 roots": tuple(sum(1 for r in ROOTS if not (_phi(n, w) @ np.array(r)).any()) for n in (1, 2, 3, 5)),
        "w^15 negates one root pair": len(gamma),                                     # CRY-1100: the closing root
        "closing root meets theta": sorted({abs(inner(g_, THETA)) for g_ in gamma}),
        "ring of nine": tuple(sorted(Counter(len(r) for r in orbits(word(nine))).items())),   # CRY-1616
        "ring of nine order": matrix_order(word(nine)),
        "alternating sums": tuple(sorted(alt.items())),                               # machine.tick.alternating_sum
    }


# ---------------------------------------------------------------- what the order changes

def written_kinds() -> tuple[kind.Kind, ...]:
    return tuple(kind.particle(r).kind for r in ROOTS)


def written_names_wrong(order: Sequence[int]) -> int:
    """Roots whose written kind differs from the kind its own order's tick reads."""
    return sum(1 for a, b in zip(written_kinds(), order_kinds(order)) if a != b)


def hypercharge_misses(order: Sequence[int]) -> int:
    """Roots whose written hypercharge differs from the one the order's tick reads."""
    return sum(1 for r in ROOTS if kind.particle(r).Y != reading(r, order).hypercharge)


def hypercharge_misses_range(base: Sequence[int] = (4, 2, 3, 5, 1, 6, 7, 8, 0)) -> str:
    vals = [hypercharge_misses(o) for o in orientations() if day_vector(o) != day_vector(base)]
    return f"{min(vals)} to {max(vals)}"


def obvious_orders() -> dict[str, Order]:
    return {"out from the hub": out_from(hub()), "bipartite": bipartite(0),
            "literal (out from node 8)": out_from(8), "in to the closing node": in_to(0)}


def obvious_table(base: Sequence[int]) -> dict[str, dict[str, Any]]:
    """For each obvious order, against base: same classes of counts as sets of roots, its day vector, the written
    names its tick gets wrong, its stack sign, its label-free facts."""
    std_facts, std_part = label_free_facts(base), partition(base)
    out = {}
    for name, o in obvious_orders().items():
        out[name] = {"order": o, "same classes": partition(o) == std_part, "day vector": day_vector(o),
                     "written names wrong": written_names_wrong(o), "hypercharge misses": hypercharge_misses(o),
                     "stack sign": stack_sign(o), "label-free facts as standard": label_free_facts(o) == std_facts,
                     "sources": sources(o), "sinks": sinks(o)}
    return out


def conjugate_kind(k: kind.Kind) -> kind.Kind:
    return (-k[0], k[1], k[2])


def label_scan(base: Sequence[int] = (4, 2, 3, 5, 1, 6, 7, 8, 0)) -> dict[str, Any]:
    """The owner's scan (16 Dec): every order names every root by what its own tick reads (order_kinds), no carrying by g.
    Per kind: orders that keep exactly base's roots, give other roots, give another count, give the conjugate's roots
    (particle and antiparticle swapped). Per order: the classes of counts against the written kinds (how many kinds
    are split across classes) and how many rings of the tick lie inside one written kind."""
    std = order_kinds(base)
    kinds = sorted(set(std))
    sets_std = {k: frozenset(i for i, x in enumerate(std) if x == k) for k in kinds}
    per_kind = {k: Counter() for k in kinds}
    per_order = {}
    stable_partitions: Counter = Counter()
    written = written_kinds()
    for o in orientations():
        ok = order_kinds(o)
        for k in kinds:
            s = frozenset(i for i, x in enumerate(ok) if x == k)
            per_kind[k]["same"] += s == sets_std[k]
            per_kind[k]["other roots"] += s != sets_std[k]
            per_kind[k]["other count"] += len(s) != len(sets_std[k])
            per_kind[k]["conjugate's roots"] += s == sets_std.get(conjugate_kind(k), frozenset()) and s != sets_std[k]
        part = partition(o)
        cls = count_classes(o)
        split = sum(1 for k in kinds if len({cls[i] for i in range(len(ROOTS)) if written[i] == k}) > 1)
        ring_in = sum(1 for ring in orbits(tick(o)) if len({written[INDEX[r]] for r in ring}) == 1)
        per_order[o] = {"written kinds split across classes": split, "rings inside one written kind": ring_in,
                        "written names wrong": sum(1 for a, b in zip(written, ok) if a != b),
                        "stack sign": stack_sign(o), "partition": part}
        stable_partitions[part] += 1
    return {"per kind": per_kind, "per order": per_order, "partitions": len(stable_partitions)}
