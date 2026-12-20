"""Two forms of the three clocks: the tick w (side by side, with the steady part) and E8's Coxeter element c (fused,
multiplied), read with the package's own labels (run 2599).

Run 2597 (tests/machine/test_two_coxeter_elements.py): w = 1 (+) w_2 (+) w_3 (+) w_5 on 1 + 1 + 2 + 4 directions, class
A4 + A2 + A1; c ~ w_2 (x) w_3 (x) w_5, class E8; w = s_theta c' with c' the eight reflections in the tick's order.
By the Chinese remainder theorem DAY = 2 x 3 x 5, a power of the fused clock is one clock on copies:

    c^15 = -1 = w_2 on eight copies,   c^10 ~ w_3 on four copies (Phi_3^4),   c^6 ~ w_5 on two copies (Phi_5^2).

What is read here:
  - the labels a power of c keeps (names, hypercharge); hypercharge's direction h_Y = -5 b is kept by every power of
    w and by no power of any Coxeter element (c^k has no fixed direction for 0 < k < DAY);
  - the hour as four turns of three (E8 > SU(3)^4): the frame forced by asking it to turn colour and the generations
    1 -> 2 -> 3, and a Coxeter element whose hour it is (hour_frame, colour_family_hour, coxeter_with_hour);
  - w's half turn w^15: the reflection in two roots (half_turn_roots);
  - the classes one reflection from c and from w (neighbours), the clock of five's centraliser, and which fusions of
    clocks exist (clock_parts, fusion, five_clock_polynomials);
  - the 23 rings of w against the 8 rings of c (ring_table) and c's rings in the Coxeter plane (coxeter_radii).

A characteristic polynomial is read as its cyclotomic factors, ((d, multiplicity), ...): Phi_d turns by the primitive
angles j/d of a turn; d | DAY keeps the day; a factor Phi_d with d = 6, 10, 15, 30 is a fusion of the clocks p | d.
"""
from __future__ import annotations

import itertools
from collections import Counter
from collections.abc import Mapping, Sequence
from functools import lru_cache

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics import config
from physics.math import counts
from physics.modem import kind as P
from physics.math.alphabet import DALETH as DAY, GIMEL as HOUR
from physics.cache import disk_cache, freeze
from physics.math.e8 import CARTAN, I8, INDEX, ROOT_ARRAY, ROOTS, Root, act, inner, reflection, word
from physics.machine import tick as TK
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

CLOCKS: tuple[int, ...] = counts.CLOCKS       # the primes of the day
RANK = len(CARTAN)
HALF = counts.HALF_DAY                        # the half day: w^HALF is the clock of two alone
FIFTH = DAY // counts.CLOCK_OF_FIVE           # w^FIFTH is the clock of five alone
X = sp.symbols("x")


# ---- the two elements ------------------------------------------------------------------------------------------------

def tick() -> NDArray[np.int64]:
    """w, the nine reflections (the tick), whatever config tick_element says."""
    with config.override(tick_element="nine reflections"):
        return TK.tick_matrix()


def fused_in_tick_order() -> NDArray[np.int64]:
    """c' = s_theta w: the eight reflections in the tick's own order (node 0 is applied last)."""
    return word([k for k in TK.order_in_use() if k != 0])


def fused_in_node_order() -> NDArray[np.int64]:
    """c = s_1 ... s_8 (s_1 applied first)."""
    return word(range(1, RANK + 1))


@disk_cache
def coxeter_elements() -> tuple[NDArray[np.int64], ...]:
    """E8's Coxeter elements: the eight simple reflections once each in every order, distinct (one per orientation of
    the tree, 2^7)."""
    seen: dict[bytes, NDArray[np.int64]] = {}
    for order in itertools.permutations(range(1, RANK + 1)):
        m = word(order)
        seen.setdefault(m.tobytes(), m)
    return freeze(tuple(seen.values()))


# ---- characteristic polynomials as clocks ----------------------------------------------------------------------------

@disk_cache
def _cyclotomic_table() -> Mapping[tuple[int, ...], tuple[tuple[int, int], ...]]:
    """Every product of cyclotomic polynomials of degree RANK, by its coefficients."""
    ds = [d for d in range(1, DAY + 1) if sp.totient(d) <= RANK]
    phi = {d: [int(a) for a in sp.Poly(sp.cyclotomic_poly(d, X), X).all_coeffs()] for d in ds}
    table: dict[tuple[int, ...], tuple[tuple[int, int], ...]] = {}

    def build(i: int, deg: int, acc: list[int], fac: dict[int, int]) -> None:
        if deg == RANK:
            table[tuple(acc)] = tuple(sorted(fac.items()))
            return
        for j in range(i, len(ds)):
            d = ds[j]
            if deg + len(phi[d]) - 1 <= RANK:
                build(j, deg + len(phi[d]) - 1, [int(v) for v in np.polymul(acc, phi[d])], {**fac, d: fac.get(d, 0) + 1})
    build(0, 0, [1], {})
    return freeze(table)


def clock_parts(M: NDArray[np.int64]) -> tuple[tuple[int, int], ...]:
    """The characteristic polynomial of an element of W(E8) as ((d, m), ...): the product of Phi_d^m."""
    coeffs = np.poly(np.asarray(M, dtype=float))
    whole = tuple(int(round(v)) for v in coeffs)
    assert max(abs(v - w) for v, w in zip(coeffs, whole)) < 1e-6
    return _cyclotomic_table()[whole]


def keeps_the_day(parts: tuple[tuple[int, int], ...]) -> bool:
    """Every factor Phi_d has d | DAY: the element returns within a day and turns only by the clocks 2, 3, 5."""
    return all(DAY % d == 0 for d, _ in parts)


def _primes(d: int) -> tuple[int, ...]:
    return tuple(p for p in CLOCKS if d % p == 0)


def fusion(parts: tuple[tuple[int, int], ...]) -> tuple[tuple[int, ...], ...]:
    """The fused sets of clocks: the primes of each factor Phi_d that holds two or more of them (6 -> (2, 3), ...)."""
    return tuple(sorted({_primes(d) for d, _ in parts if len(_primes(d)) > 1}))


def one_pair_fused_third_apart(parts: tuple[tuple[int, int], ...]) -> bool:
    """A factor fusing two clocks and another factor holding the third clock alone, all within the day: Phi_5 Phi_6,
    Phi_3 Phi_10, or Phi_2 with Phi_15."""
    if not keeps_the_day(parts):
        return False
    alone = {_primes(d)[0] for d, _ in parts if len(_primes(d)) == 1}
    return any(len(f) == 2 and (set(CLOCKS) - set(f)) <= alone for f in fusion(parts))


def fixed_dimension(M: NDArray[np.int64]) -> int:
    """The dimension of the directions M keeps."""
    return RANK - sp.Matrix((np.asarray(M) - I8).tolist()).rank()


# ---- labels ----------------------------------------------------------------------------------------------------------

def hypercharge_direction() -> NDArray[np.int64]:
    """h_Y = sum_i y_i CS5_i with y = (2, 2, 2, -3, -3): hypercharge's direction in the forces' frame, h_Y = -5 b with b
    the day vector (run 2597)."""
    y = (2, 2, 2, -3, -3)
    return sum((k * np.array(v, dtype=np.int64) for k, v in zip(y, P.frames()[0])), np.zeros(RANK, dtype=np.int64))


def root_map(M: NDArray[np.int64]) -> NDArray[np.int64]:
    """The permutation M makes of the 240 roots, by index."""
    img = (np.asarray(M) @ ROOT_ARRAY.T).T
    return np.array([INDEX[Root(v)] for v in img])


def kept_labels(M: NDArray[np.int64]) -> dict[str, int]:
    """How many roots keep their name, and their hypercharge, under M."""
    pm, ps = root_map(M), P.all_particles()
    return {"names": sum(ps[i].kind == ps[j].kind for i, j in enumerate(pm)),
            "hypercharge": sum(ps[i].Y == ps[j].Y for i, j in enumerate(pm))}


def hypercharge_hyperplane_roots(M: NDArray[np.int64]) -> int:
    """The roots orthogonal to M^-1 h_Y - h_Y: the only roots whose Y M can keep (all 240 when M keeps h_Y)."""
    hY = hypercharge_direction()
    Minv = np.rint(np.linalg.inv(np.asarray(M, dtype=float))).astype(np.int64)
    v = Minv @ hY - hY
    return sum(1 for r in ROOTS if inner(r, v) == 0)


def _generation(p: P.Particle, k0: int = 0) -> int | None:
    """The family of a family root (k0 set aside): its ring place, or the place other than k0 of its pair."""
    if not P.in_family(p, k0):
        return None
    return next(j for j in p.places if j != k0)


def next_family_steps(M: NDArray[np.int64], families: tuple[int, ...] = (1, 2, 3)) -> dict[str, int]:
    """name -> number of roots of the families that M sends to the same name in the next family (j -> the next of
    `families`, cyclically)."""
    ps, out = P.all_particles(), Counter()
    nxt = {j: families[(i + 1) % len(families)] for i, j in enumerate(families)}
    for i, j in enumerate(root_map(M)):
        g = _generation(ps[i])
        if g in nxt and ps[j].kind == ps[i].kind and _generation(ps[j]) == nxt[g]:
            out[dictionary.name(ps[i], order=TK.order_in_use())] += 1
    return dict(out)


# ---- the hour as four turns of three ---------------------------------------------------------------------------------

def _a2_components(roots: list[Root]) -> list[list[Root]]:
    """Split a set of roots closed under negation into its connected parts (the A2s of an orthogonal sum)."""
    left, out = set(roots), []
    while left:
        comp = {min(left)}
        grow = True
        while grow:
            grow = False
            for x in list(left - comp):
                if any(inner(x, y) != 0 for y in comp):
                    comp.add(x)
                    grow = True
        out.append(sorted(comp))
        left -= comp
    return out


@disk_cache
def hour_frame() -> tuple[tuple[Root, ...], tuple[Root, ...], tuple[Root, ...], tuple[Root, ...]]:
    """(colour, family, right, weak): the gluon A2; the A2 of ring roots on the places 1, 2, 3; and the two A2 into
    which the twelve roots orthogonal to both fall: right = e^c, e on places 0, 4 with the ring root between them,
    weak = W, L, Lbar on places 0, 4."""
    ps = P.all_particles()
    colour = [p.root for p in ps if p.kind == P.KIND_GAUGE_COLOUR]
    family = [p.root for p in ps if p.kind == P.KIND_RING and set(p.places) <= {1, 2, 3}]
    rest = [r for r in ROOTS if all(inner(r, x) == 0 for x in colour + family)]
    parts = _a2_components(rest)
    weak = next(s for s in parts if any(P.particle(r).kind == P.KIND_GAUGE_WEAK for r in s))
    right = next(s for s in parts if s is not weak)
    return freeze((colour, family, right, weak))


def _a2_turn(system: Sequence[Root], orient: int = 0) -> NDArray[np.int64]:
    """The Coxeter element of an A2 (two of its roots with product -1, in one of the two orders)."""
    a = system[0]
    b = next(x for x in system if inner(a, x) == -1)
    if orient:
        a, b = b, a
    return reflection(a) @ reflection(b)


def colour_family_hour(orient_right: int = 0, orient_weak: int = 0) -> NDArray[np.int64]:
    """w* = (colour turn as the tick's hour w^10 turns it)(the generations' turn 1 -> 2 -> 3)(a turn of the right A2)(a
    turn of the weak A2): an element of order 3 with Phi_3^4."""
    colour, family, right, weak = hour_frame()
    H = np.linalg.matrix_power(tick(), HOUR)
    col = next(m for m in (_a2_turn(colour, o) for o in (0, 1)) if all(act(m, r) == act(H, r) for r in colour))

    def place_root(i: int, j: int) -> Root:
        return next(r for r in family if P.particle(r).ring[i] == 1 and P.particle(r).ring[j] == -1)
    fam = next(m for m in (_a2_turn(family, o) for o in (0, 1)) if act(m, place_root(1, 2)) == place_root(2, 3))
    return col @ fam @ _a2_turn(right, orient_right) @ _a2_turn(weak, orient_weak)


def coxeter_with_hour(w: NDArray[np.int64]) -> NDArray[np.int64]:
    """A Coxeter element c with c^10 = w, for w with Phi_3^4 turning the four A2 of hour_frame: c = g c' g^-1, g a
    whole-number isometry of E8 (so in W(E8)) carrying four orthogonal turned A2 of c'^10 onto the frame, x -> y and
    c'^10 x -> w y. Raises if none of the matchings is whole."""
    cp = fused_in_tick_order()
    w0 = np.linalg.matrix_power(cp, HOUR)
    systems = list({frozenset(s for x in (r, act(w0, r), act(w0, act(w0, r))) for s in (x, -x)) for r in ROOTS})
    orth = [[all(inner(x, y) == 0 for x in s for y in t) for t in systems] for s in systems]
    quads = [q for q in itertools.combinations(range(len(systems)), 4)
             if all(orth[i][j] for i, j in itertools.combinations(q, 2))]
    ys = [sorted(s)[0] for s in hour_frame()]
    Y = sp.Matrix(np.array([v for y in ys for v in (y, act(w, y))]).T.tolist())
    for q in quads:
        for perm in itertools.permutations(q):
            for xs in itertools.product(*[sorted(systems[i]) for i in perm]):
                Xm = sp.Matrix(np.array([v for x in xs for v in (x, act(w0, x))]).T.tolist())
                if Xm.det() == 0:
                    continue
                g = Y * Xm.inv()
                if all(e.is_integer for e in g):
                    g = np.array(g.tolist(), dtype=np.int64)
                    gi = np.rint(np.linalg.inv(g.astype(float))).astype(np.int64)
                    return g @ cp @ gi
    raise ValueError("no whole-number matching of the hour's frames")


# ---- w's half turn ---------------------------------------------------------------------------------------------------

def half_turn_roots() -> list[Root]:
    """The roots w^15 negates."""
    wh = np.linalg.matrix_power(tick(), HALF)
    return [r for r in ROOTS if act(wh, r) == -r]


# ---- the classes one reflection away, and the clock of five's centraliser --------------------------------------------

def positive_roots() -> list[Root]:
    return [r for r in ROOTS if r > -r]


def neighbours(g: NDArray[np.int64]) -> Counter:
    """clock_parts of s_r g over the positive roots r, counted."""
    return Counter(clock_parts(reflection(r) @ g) for r in positive_roots())


def clock_space_roots(p: int) -> tuple[list[Root], list[Root]]:
    """(the roots lying in the space w^(DAY/p) turns, the roots it keeps): for p = 5 the ring A4 and the forces' A4."""
    a = np.linalg.matrix_power(tick(), DAY // p)
    avg = sum((np.linalg.matrix_power(a, t) for t in range(p)), np.zeros((RANK, RANK), dtype=np.int64))
    moving = [r for r in ROOTS if not (avg @ np.array(r)).any()]
    return moving, [r for r in ROOTS if act(a, r) == r]


def _flip(roots: list[Root]) -> sp.Matrix:
    """1 - 2 P on E8, P the orthogonal projector (E8's form) onto the span of the roots: -1 there, 1 beside."""
    cols: list[sp.Matrix] = []
    for r in roots:
        if sp.Matrix.hstack(*(cols + [sp.Matrix(r)])).rank() > len(cols):
            cols.append(sp.Matrix(r))
    B, G = sp.Matrix.hstack(*cols), sp.Matrix(CARTAN.tolist())
    return sp.eye(RANK) - 2 * B * (B.T * G * B).inv() * B.T * G


def minus_one_on_clock_space_in_weyl(p: int) -> bool:
    """Whether -1 on the clock p's moving space and 1 beside it is a whole-number matrix (then it would be in
    W(E8) = Aut(E8)). False ties the signs of the centraliser's two parts."""
    return all(e.is_integer for e in _flip(clock_space_roots(p)[0]))


def _group(gens: list[NDArray[np.int64]]) -> list[NDArray[np.int64]]:
    seen = {I8.tobytes(): I8}
    frontier = [I8]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = s @ g
                if h.tobytes() not in seen:
                    seen[h.tobytes()] = h
                    nxt.append(h)
        frontier = nxt
    return list(seen.values())


@disk_cache
def centraliser_of_the_clock_of_five() -> tuple[NDArray[np.int64], ...]:
    """+-w^(6k) y, k = 0 .. 4, y in the Weyl group of the forces' A4 (the roots w^6 keeps): the elements commuting with
    the clock of five, signs tied (minus_one_on_clock_space_in_weyl(5) is False)."""
    a = np.linalg.matrix_power(tick(), FIFTH)
    forces = _group([reflection(r) for r in clock_space_roots(5)[1]])
    return freeze(tuple(s * np.linalg.matrix_power(a, k) @ y for s in (1, -1) for k in range(5) for y in forces))


def five_clock_polynomials() -> set[tuple[tuple[int, int], ...]]:
    """The characteristic polynomials in the clock of five's centraliser with one factor Phi_5 or Phi_10."""
    out = set()
    for g in centraliser_of_the_clock_of_five():
        parts = clock_parts(g)
        if sum(m for d, m in parts if d in (5, 2 * 5)) == 1:
            out.add(parts)
    return out


# ---- the rings -------------------------------------------------------------------------------------------------------

def coxeter_radii(c: NDArray[np.int64]) -> list[float]:
    """The radius of each of c's rings in its Coxeter plane (the eigenvector of the day's first root zeta_DAY, found
    with no turn read: math.e8.lattice.first_root_of_the_day), over the smallest, in the order of e8.orbits(c)."""
    from physics.math.e8 import orbits
    from physics.math.e8.lattice import first_root_of_the_day
    vals, vecs = np.linalg.eig(np.asarray(c, dtype=float))
    u = vecs[:, first_root_of_the_day(vals)]
    G = CARTAN.astype(float)
    rad = [abs(np.conj(u) @ G @ np.array(o[0], dtype=float)) for o in orbits(c)]
    return [r / min(rad) for r in rad]


def ring_table(c: NDArray[np.int64]) -> list[dict]:
    """For each ring of the tick (by length, then name): its length, its name (the tick keeps names) and the number of
    its roots in each ring of c, those taken by radius m_1 < ... < m_8."""
    from physics.math.e8 import orbits
    c_rings = orbits(c)
    order = np.argsort(coxeter_radii(c))
    where = {r: int(np.where(order == k)[0][0]) for k, o in enumerate(c_rings) for r in o}
    rows = []
    for o in orbits(tick()):
        counts = [0] * len(c_rings)
        for r in o:
            counts[where[r]] += 1
        rows.append({"length": len(o), "name": dictionary.name(P.particle(o[0]), order=TK.order_in_use()), "counts": counts})
    return sorted(rows, key=lambda x: (x["length"], x["name"]))
