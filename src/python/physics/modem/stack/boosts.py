"""Boosts from E12 (run 2788): the whole isometries of E12's form on its four links, E12's own discrete Lorentz group.

The links' lattice is L = Z^4 with E12's form (modem.stack.headings.form; modem.stack.e12_tick: G12 = E8's form
beside 1 - J):

    B(x, y) = x . y - (sum x)(sum y),     Q(d) = B(d, d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2 = -2 e_2(d)

an even lattice of signature (3, 1) and determinant -3. The rest frame is u = (1, 1, 1, 1) (Q = -12, x = 0); the space
at rest, sum d = 0, is the A3 (fcc) net with Q = |d|^2.

The group. O(L) = {g in GL_4(Z): g^T (1 - J) g = 1 - J}. Its reflections: in every r with Q(r) = 2 (s x = x - B(x, r)
r), and in r with Q(r) = 6 whose four entries agree mod 3 (then 2 B(e_i, r) / 6 = (r_i - sum r) / 3 is whole). Vinberg's
algorithm from the rest frame: the roots at right angles to u are A3's, e_i - e_j, with simple roots e_1 - e_2,
e_2 - e_3, e_3 - e_4 (the frames' exchanges); the first root off them is r_0 = (-2, 1, 1, 1), norm 6, at distance
B(r_0, u)^2 / Q(r_0) = 9/6. The four walls meet at pi/6 (r_0 with e_1 - e_2), pi/3 (the chain) and pi/2: the
Coxeter diagram [6, 3, 3], the Weyl group of the over-extended G2, the symmetry group of the hexagonal-tiling
honeycomb {6, 3, 3}, of finite covolume, with no diagram symmetry. So O(L) = W x {+-1}, W = [6, 3, 3] acting on the
future, -1 reversing time and space together. Checked, not proven: every whole isometry found by search (the four links'
images, null vectors with pairwise B = -1, time up to a bound) is +-1 times a word in the four reflections.

The chamber {x: B(x, r_i) <= 0} holds u (on the three S4 walls) and the ladder (1, 4, 7, 10) in its inside. Descent:
reflecting a future time-like x in a wall it lies beyond lowers its time T, so the chamber point of x's orbit is the
slowest the boosts make it; x reaches rest iff its chamber point is a multiple of u.

Boosts along a line n through the rest frame (sum n = 0): the pure boosts in the plane of u and n, the identity at right
angles to it, solve a Pell equation; along n = e_1 - e_2 the least is gamma = 5, u -> (17, -7, 5, 5), v^2 = 24/25.
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Any, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.cache import freeze
from physics.modem.day_sums import day_sum
from physics.math import e8
from physics.modem.stack import headings as H

REST = (1, 1, 1, 1)
Vector = tuple[int, ...]


# ================================================================================================ the form


@lru_cache(maxsize=1)
def gram() -> NDArray[np.int64]:
    """E12's form on the links: 1 - J."""
    return freeze(np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64))


def bilinear(x: Sequence[Any], y: Sequence[Any]) -> Any:
    """B(x, y) = x . y - (sum x)(sum y), exact for whole or Fraction entries."""
    return sum(a * b for a, b in zip(x, y)) - sum(x) * sum(y)


def form(d: Sequence[Any]) -> int:
    """Q(d) = B(d, d) = |d|^2 - (sum d)^2 (modem.stack.headings.form)."""
    return H.form(d)


def speed_squared(d: Sequence[Any]) -> Fraction:
    """v^2 = |x|^2 / ((3/4) T^2) = 1 + 4 Q / (3 T^2)."""
    T = sum(int(x) for x in d)
    return 1 + Fraction(4 * form(d), 3 * T * T)


def is_isometry(g: Any) -> bool:
    """Whether g maps whole vectors to whole vectors and keeps the form: g^T (1 - J) g = 1 - J."""
    g = np.asarray(g, dtype=float)
    if not np.allclose(g, np.round(g)):
        return False
    gi = np.round(g).astype(np.int64)
    return bool((gi.T @ gram() @ gi == gram()).all())


def space_inversion_matrix() -> NDArray[np.float64]:
    """Space's inversion at rest, P d = (sum d / 2)(1, 1, 1, 1) - d (modem.stack.links.parity), as a matrix: halves."""
    return np.full((4, 4), 0.5) - np.eye(4)


# ================================================================================================ the reflections


@lru_cache(maxsize=1)
def simple_roots() -> tuple[NDArray[np.int64], ...]:
    """Vinberg's simple roots from the rest frame: e_1 - e_2, e_2 - e_3, e_3 - e_4 (Q = 2) and r_0 = (-2, 1, 1, 1)
    (Q = 6)."""
    rows = ((1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1), (-2, 1, 1, 1))
    return tuple(freeze(np.array(r, dtype=np.int64)) for r in rows)


def reflection(r: Sequence[int]) -> NDArray[np.int64]:
    """s_r x = x - (2 B(x, r) / Q(r)) r as a whole matrix (ValueError if it is not whole)."""
    r = np.array([int(x) for x in r], dtype=np.int64)
    q = form(r)
    num = 2 * np.outer(r, r @ gram())
    if (num % q).any():
        raise ValueError(f"the reflection in {tuple(r)} is not whole")
    return np.eye(4, dtype=np.int64) - num // q


@lru_cache(maxsize=1)
def simple_reflections() -> tuple[NDArray[np.int64], ...]:
    return tuple(freeze(reflection(r)) for r in simple_roots())


def _order(g: NDArray[np.int64], cap: int = 12) -> int:
    x = np.eye(4, dtype=np.int64)
    for k in range(1, cap + 1):
        x = x @ g
        if (x == np.eye(4, dtype=np.int64)).all():
            return k
    return 0                                           # 0: infinite (no order up to cap)


def coxeter_matrix() -> tuple[tuple[int, ...], ...]:
    """The orders of s_i s_j among the four simple reflections (r_0 first): the Coxeter diagram."""
    S = simple_reflections()
    order = (3, 0, 1, 2)                              # r_0, e_1 - e_2, e_2 - e_3, e_3 - e_4
    return tuple(tuple(_order(S[i] @ S[j]) for j in order) for i in order)


# ================================================================================================ the chamber and descent


@lru_cache(maxsize=1)
def chamber_inside() -> Vector:
    """A whole point inside the chamber: c = (1, 4, 7, 10), B(c, r_i) = -3 on all four walls; a ladder F, F+1, F+2,
    F+3 with F = 1/3, taken whole."""
    c = (1, 4, 7, 10)
    assert all(bilinear(c, r.tolist()) < 0 for r in simple_roots()) and form(c) < 0 and sum(c) > 0
    return c


def _descend(x: Sequence[Any]) -> tuple[list[Any], list[int]]:
    """Reflect x in a wall it lies beyond (B(x, r_i) > 0) until it is in the chamber; the walls used, in order."""
    x = [Fraction(v) for v in x]
    roots = [r.tolist() for r in simple_roots()]
    used: list[int] = []
    while True:
        for i, r in enumerate(roots):
            b = bilinear(x, r)
            if b > 0:
                k = Fraction(2 * b, form(r))
                x = [a - k * c for a, c in zip(x, r)]
                used.append(i)
                break
        else:
            return x, used
        if len(used) > 100000:
            raise RuntimeError("descent did not end")


def chamber_point(d: Sequence[int]) -> Vector:
    """The point of a time-like d's orbit (its sign turned to the future) in the chamber: the least T the boosts give
    it, the slowest it can be made."""
    d = [int(x) for x in d]
    assert form(d) < 0, "time-like only"
    if sum(d) < 0:
        d = [-x for x in d]
    x, _ = _descend(d)
    return tuple(int(v) for v in x)


def word(g: Any) -> tuple[tuple[int, ...], int]:
    """g = sign * s_(i_1) s_(i_2) .. s_(i_k): the word (indices into simple_reflections) and the sign, by descent of g's
    image of the chamber's inside back to it (ValueError if g is not +-1 times a word: a symmetry of the chamber)."""
    g = np.asarray(g, dtype=np.int64)
    sign = 1 if sum(int(v) for v in g @ np.array(REST)) > 0 else -1
    h = sign * g
    c = chamber_inside()
    x, used = _descend((h @ np.array(c)).tolist())
    if tuple(int(v) for v in x) != c:
        raise ValueError("not in the chamber's orbit")
    w = tuple(used)                                   # s_(u_k) .. s_(u_1) h c = c, so h = s_(u_1) .. s_(u_k)
    if not (from_word(w) == h).all():
        raise ValueError("a symmetry of the chamber, not a word")
    return w, sign


def from_word(w: Sequence[int]) -> NDArray[np.int64]:
    S = simple_reflections()
    out = np.eye(4, dtype=np.int64)
    for i in w:
        out = out @ S[i]
    return out


# ================================================================================================ all whole isometries


@lru_cache(maxsize=None)
def isometries(tmax: int) -> tuple[NDArray[np.int64], ...]:
    """Every isometry of L that keeps the future, found from scratch: its columns are the images of the four links,
    future null vectors n_i (Q = 0, T = sum n_i from 1 to tmax) with B(n_i, n_k) = -1 for i != k (as the links have)."""
    nulls = np.concatenate([H.null_headings(T) for T in range(1, tmax + 1)])
    Bm = nulls @ gram() @ nulls.T
    adj = Bm == -1
    out = []
    for i in range(len(nulls)):
        js = np.nonzero(adj[i])[0]
        for j in js:
            ks = js[adj[j, js]]
            for k in ks:
                ls = ks[adj[k, ks]]
                for l in ls:
                    g = np.stack([nulls[i], nulls[j], nulls[k], nulls[l]], axis=1)
                    if abs(round(np.linalg.det(g))) == 1:
                        out.append(freeze(g))
    return tuple(out)


def rest_stabiliser() -> list[NDArray[np.int64]]:
    """The isometries keeping the rest frame (1, 1, 1, 1): their link images have T = 1 (B(g e_i, u) = B(e_i, u) = -3)."""
    u = np.array(REST)
    return [g for g in isometries(1) if (g @ u == u).all()]


# ================================================================================================ boosts along a line


def _plane_coordinates(d: Sequence[Any], n: Sequence[int]) -> tuple[Fraction, Fraction]:
    """d = a u + b n + (a part at right angles to both): a = B(d, u) / Q(u), b = B(d, n) / Q(n) (B(u, n) = 0)."""
    return Fraction(bilinear(d, REST), form(REST)), Fraction(bilinear(d, n), form(n))


def line_boost(n: Sequence[int], tmax: int = 2000) -> NDArray[np.int64] | None:   # number: the search bound in T
    """The least whole pure boost along the line n through the rest frame (sum n = 0): g u = a u + b n with a > 1, b > 0,
    the identity at right angles to u and n; the image of u with the least time T = 4 a for which g is whole, or None
    below tmax."""
    n = [int(x) for x in n]
    assert sum(n) == 0 and any(n)
    qn = form(n)
    for T in range(5, tmax + 1):
        a = Fraction(T, 4)
        b2 = Fraction(12) * (a * a - 1) / qn
        num, den = b2.numerator, b2.denominator
        rn, rd = int(round(num ** 0.5)), int(round(den ** 0.5))
        if rn * rn != num or rd * rd != den:
            continue
        b = Fraction(rn, rd)
        alpha = b * qn / 12                          # g n = alpha u + a n
        cols = []
        for e in np.eye(4, dtype=np.int64):
            x, y = _plane_coordinates(e.tolist(), n)
            gx = [Fraction(int(v)) + (x * (a - 1) + y * alpha) * 1 + (x * b + y * (a - 1)) * m
                  for v, m in zip(e, n)]
            cols.append(gx)
        if all(v.denominator == 1 for c in cols for v in c):
            g = np.array([[int(v) for v in c] for c in cols], dtype=np.int64).T
            assert is_isometry(g)
            return g
    return None


def rapidity_ratio(d: Sequence[Any], n: Sequence[int]) -> Fraction:
    """For d in the plane of u and n, d = a u + b n: b / a. Its velocity along n is (b / a) sqrt(Q(n) / 12)."""
    d = [int(x) for x in d]
    a, b = _plane_coordinates(d, n)
    assert all(Fraction(v) == a + b * m for v, m in zip(d, n)), "not in the plane"
    return b / a


# ================================================================================================ velocities from rest


def _primitive(d: Sequence[int]) -> Vector:
    g = 0
    for x in d:
        g = gcd(g, int(x))
    return tuple(int(x) // g for x in d)


@lru_cache(maxsize=1)
def _shown_time_like() -> tuple[Vector, ...]:
    """Every time-like four-vector four distinct chronons show, up to the frames' order and sign: every day sum value in
    -6 .. 6 is held by at least four roots, so every d in [-6, 6]^4."""
    values = [day_sum(r) for r in e8.ROOTS]
    top = max(abs(v) for v in values)
    assert all(values.count(v) >= 4 for v in range(-top, top + 1))
    out = set()
    for d in itertools.product(range(-top, top + 1), repeat=4):
        if form(d) < 0:
            s = tuple(sorted(d)) if sum(d) > 0 else tuple(sorted(-x for x in d))
            out.add(s)
    return tuple(sorted(out))


@lru_cache(maxsize=1)
def velocities_from_rest() -> Mapping[str, int]:
    """n: the time-like four-vectors four distinct chronons show (up to order and sign); r: those whose ray the boosts
    reach from the rest frame (the chamber point of the primitive vector is (1, 1, 1, 1))."""
    shown = _shown_time_like()
    reached = [d for d in shown if chamber_point(_primitive(d)) == REST]
    return freeze({"n": len(shown), "r": len(reached)})
