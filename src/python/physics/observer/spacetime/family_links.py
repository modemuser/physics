"""The family's copies on the links (run 2865).

The family SO(10)s of E8 (modem.stack.family_d5, ONE-598) each have four copies of the sixteen under an A3. The storey's
A3 (the roots perpendicular to nodes 1 to 5) has the copies tau_1..tau_4 that CRY-948's dictionary g (modem_links.g)
carries onto E12's four null links. A Weyl element w of E8, built as a product of reflections that maps a family's
carriers tau'_1 - tau'_2, tau'_2 - tau'_3, tau'_3 - tau'_4 onto the storey's -a_7, -a_8, theta one at a time (each step
fixing the roots already placed), carries the family onto the storey; g w then reads it on the links. A vector of E12 is
read on the links by its coefficients x on n_1..n_4: <y, n_i> = sum_j x_j <n_j, n_i>.
Put in: the order of a family's copies (sorted by their least root; any of the 24 orders gives a dictionary, the
storey's numbering of CRY-948 is put in there too).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import permutations

import numpy as np
import sympy

from physics.cache import tick_cache
from physics.math import e8
from physics.math.e8 import ROOTS, inner

PUT_IN = ("the order of a family's copies (sorted by least root)",)
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]
TAILS = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
STOREY_CHAIN = ((0, 0, 0, 0, 0, 0, -1, 0), (0, 0, 0, 0, 0, 0, 0, -1), (2, 3, 4, 6, 5, 4, 3, 2))


def _t(r) -> Root:
    return tuple(int(x) for x in r)


def _reflection(r: Root) -> np.ndarray:
    rv = np.array(r, dtype=np.int64)
    return np.eye(8, dtype=np.int64) - np.outer(rv, rv @ np.asarray(e8.CARTAN, dtype=np.int64))


def storey_copy(r: Root) -> int | None:
    """which of the storey's copies tau_j holds r (+j), or the opposite of which (-j); None if neither"""
    tail = tuple(r[5:8])
    for j, t in TAILS.items():
        if tail == t:
            return j
        if tail == tuple(-x for x in t):
            return -j
    return None


def _family(n: int):
    from physics.modem.stack import family_d5 as F
    return F.family_d5s()[n]


def electron_copies(n: int) -> list[frozenset]:
    """the four sixteens of family n that hold left electrons, in order of their least root"""
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import family_d5 as F
    pair = _family(n)
    lefts = {_t(a) for a in BH.left()}
    group = next(g for g in F.copy_sets(pair) if any(lefts & o for o in g))
    return sorted(group, key=lambda o: min(o))


def _carrier(pair, j: frozenset, k: frozenset) -> Root:
    """the A3 root c with <s, c> = <s, x_j> - <s, x_k> for the A3's simple roots s (x_j in copy j)"""
    from physics.modem.stack import family_d5 as F
    a3, _ = pair
    s = F._simple(a3)
    xj, xk = next(iter(j)), next(iter(k))
    want = tuple(inner(si, xj) - inner(si, xk) for si in s)
    return next(c for c in a3 if tuple(inner(si, c) for si in s) == want)


def _bfs(x: Root, y: Root, fixed: list[Root]) -> list[Root]:
    """reflections (in roots perpendicular to all of fixed) taking x to y, shortest"""
    allowed = [_t(r) for r in ROOTS if all(inner(_t(r), f) == 0 for f in fixed)]
    prev = {x: None}
    todo = [x]
    while todo:
        nxt = []
        for u in todo:
            if u == y:
                path = []
                while prev[u] is not None:
                    u, r = prev[u]
                    path.append(r)
                return path[::-1]
            for r in allowed:
                k = inner(r, u)
                if k:
                    v = tuple(a - k * b for a, b in zip(u, r))
                    if v not in prev:
                        prev[v] = (u, r)
                        nxt.append(v)
        todo = nxt
    raise AssertionError("no path")


@tick_cache()
def weyl_element(n: int) -> np.ndarray:
    """w in W(E8) with w(tau'_i - tau'_(i+1)) = the storey's chain, i = 1, 2, 3"""
    pair = _family(n)
    q = electron_copies(n)
    chain = [_carrier(pair, q[i], q[i + 1]) for i in range(3)]
    M = np.eye(8, dtype=np.int64)
    placed: list[Root] = []
    for c, target in zip(chain, STOREY_CHAIN):
        x = _t(M @ np.array(c))
        for r in _bfs(x, target, placed):
            M = _reflection(r) @ M
        placed.append(target)
    return M


def carry(n: int, r) -> Root:
    return _t(weyl_element(n) @ np.array(r, dtype=np.int64))


def carries_onto_the_storey(n: int) -> bool:
    """w keeps E8's form, sends the family's A3 onto the storey's, and copy i of the family into the storey's copy tau_i"""
    from physics.modem.stack import family_d5 as F
    M = weyl_element(n)
    C = np.asarray(e8.CARTAN, dtype=np.int64)
    if not np.array_equal(M.T @ C @ M, C):
        return False
    a3, _ = _family(n)
    storey_a3 = {_t(r) for r in ROOTS if all(inner(_t(r), tuple(int(i == k) for i in range(8))) == 0 for k in range(5))}
    if {carry(n, r) for r in a3} != storey_a3:
        return False
    return all({storey_copy(carry(n, r)) for r in o} == {i + 1} for i, o in enumerate(electron_copies(n)))


@lru_cache(maxsize=None)
def _link_gram_inverse() -> sympy.Matrix:
    from physics.observer.spacetime import modem_links as ML
    n = ML.links()
    G = sympy.Matrix(4, 4, lambda i, j: sympy.Rational(ML.ip(n[i], n[j])))
    return G.inv()


def on_the_links(n: int, v) -> tuple[Fraction, ...]:
    """the coefficients of g w (v) on the four links"""
    from physics.observer.spacetime import modem_links as ML
    y = ML.g(ML._ext(carry(n, v)))
    links = ML.links()
    b = sympy.Matrix([sympy.Rational(ML.ip(y, l)) for l in links])
    x = _link_gram_inverse() * b
    return tuple(Fraction(int(sympy.numer(c)), int(sympy.denom(c))) for c in x)


def carriers_are_steps(n: int) -> bool:
    from physics.observer.spacetime import modem_links as ML
    pair = _family(n)
    q = electron_copies(n)
    steps = ML.steps()
    for j in range(1, 5):
        for k in range(1, 5):
            if j != k:
                c = _carrier(pair, q[j - 1], q[k - 1])
                if ML.g(ML._ext(carry(n, c))) != steps[(5 - j, 5 - k)]:
                    return False
    return True


def switches(n: int) -> list[tuple[int, int, Root]]:
    """(copy j of the left electron, copy k of the partner, nu = b - a) for the switches inside family n"""
    from physics.modem.stack import both_hands as BH
    q = electron_copies(n)
    out = []
    for a in BH.left():
        a = _t(a)
        j = next((i + 1 for i, o in enumerate(q) if a in o), None)
        if j is None:
            continue
        for b in BH.partners(a):
            b = _t(b)
            k = -storey_copy(carry(n, b))
            out.append((j, k, tuple(x - y for x, y in zip(b, a))))
    return out


def neutrinos_on_their_links(n: int) -> bool:
    for j, k, nu in switches(n):
        x = on_the_links(n, nu)
        if any(x[i - 1] != 0 for i in range(1, 5) if i not in (5 - j, 5 - k)):
            return False
    return True


def neutrino_readings(n: int) -> list[tuple[int, int, tuple, Fraction]]:
    """(j, k, link coefficients of g w (nu), squared length of what is left in E12 beside the links)"""
    from physics.observer.spacetime import modem_links as ML
    out = []
    links = ML.links()
    for j, k, nu in switches(n):
        x = on_the_links(n, nu)
        y = ML.g(ML._ext(carry(n, nu)))
        rest = tuple(y[i] - sum(x[m] * links[m][i] for m in range(4)) for i in range(12))
        out.append((j, k, x, ML.ip(rest, rest)))
    return out


def space_part(n: int, v) -> tuple[Fraction, ...]:
    """the link coefficients of g w (v) with the time w = n_1 + ... + n_4 taken out: x - (sum x / 4)(1, 1, 1, 1)
    (<n_i, w> = -3, <w, w> = -12)"""
    x = on_the_links(n, v)
    t = sum(x) / 4
    return tuple(c - t for c in x)


def _links_form(x, y) -> Fraction:
    """<sum x_i n_i, sum y_j n_j> with <n_i, n_j> = -1 for i != j, 0 for i = j"""
    return -(sum(x) * sum(y) - sum(a * b for a, b in zip(x, y)))


def neutrinos_point_along_the_axis(n: int) -> bool:
    """the space part of every switch's neutrino is (n_l + n_m - n_j - n_k)/2, {l, m} the links of the other two copies"""
    for j, k, nu in switches(n):
        own = {5 - j, 5 - k}
        want = tuple(Fraction(-1, 2) if i in own else Fraction(1, 2) for i in range(1, 5))
        if space_part(n, nu) != want:
            return False
    return True


def time_parts(n: int) -> set[Fraction]:
    """the time coefficient (sum of the link coefficients / 4, in units of w) of each switch's neutrino"""
    return {sum(on_the_links(n, nu)) / 4 for _, _, nu in switches(n)}


def three_switches_are_three_perpendicular_axes(n: int) -> bool:
    """for each left electron, the space parts of its three switches' neutrinos have length squared 1 and are mutually
    perpendicular"""
    by: dict = {}
    for j, k, nu in switches(n):
        by.setdefault(j, []).append(space_part(n, nu))
    for vs in by.values():
        if len(vs) != 3:
            return False
        if any(_links_form(v, v) != 1 for v in vs):
            return False
        if any(_links_form(vs[a], vs[b]) != 0 for a in range(3) for b in range(a + 1, 3)):
            return False
    return True


def own_links_reason() -> str:
    out = []
    for n in range(5):
        x = {tuple(str(c) for c in on_the_links(n, nu)) for j, k, nu in switches(n) if (j, k) == (1, 2)}
        out.append(f"family {n}: switch 1 -> 2 on the links {sorted(x)}")
    return ("the neutrino of a switch j -> k lands on n_l + n_m, the links of the OTHER two copies (or on -(n_j + n_k), "
            "which differs by the time w), not on its own copies' links: " + "; ".join(out))
