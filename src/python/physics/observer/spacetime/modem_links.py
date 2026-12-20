"""The dictionary between the modem's links and spacetime's links (run 1804, CRY-948; in the package from run 2405).

In the modem, E8s are linked frame to frame: the copies of the sixteen are joined by carriers, a carrier being the
difference of two copies' directions tau_j - tau_k, and the fourth copy stands one frame on (CRY-254). In spacetime,
E12's four null links n_1..n_4 have twelve steps n_a - n_b between them. A single element g of E12's Weyl group carries
one onto the other, exactly:

    g(tau_j - tau_k) = n_(5-j) - n_(5-k)        for all twelve ordered pairs j != k in 1..4,

so the link between neighbouring E8s in the modem, read by the observer, is a step of space. Here g = w0 t_beta (-1 on
E8): -1 on E8's part, then the translation t_beta = s_(delta_1 - beta) s_beta by a root beta of the fourth copy, then
w0, the longest element of the A6 on nodes 7..12. Exact rationals in E12's simple-root coordinates.

Put in: the numbering of the copies (tau_j as written below, as in runs 1788 and 1804) and the choice of beta within the
fourth copy (the first root of `copy4` in e8.ROOTS order); the equality is tested for that choice.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

from physics.math import e8
from physics.observer import spacetime
from physics.math.counts import RANK

N = 12
Vec = tuple[Fraction, ...]

_TAU8 = {1: (Fraction(1, 2), 1, 1, Fraction(3, 2), 1, 1, 0, 0),
         2: (Fraction(1, 2), 1, 1, Fraction(3, 2), 1, 1, 1, 0),
         3: (Fraction(1, 2), 1, 1, Fraction(3, 2), 1, 1, 1, 1),
         4: (Fraction(-3, 2), -2, -3, Fraction(-9, 2), -4, -3, -2, -1)}


@lru_cache(maxsize=1)
def _C() -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(r) for r in spacetime.cartan(N))


def ip(x: Sequence[Fraction | int], y: Sequence[Fraction | int]) -> Fraction:
    """E12's form in simple-root coordinates."""
    C = _C()
    return sum((Fraction(x[i]) * C[i][j] * Fraction(y[j]) for i in range(N) for j in range(N) if C[i][j]), Fraction(0))


def _vec(v: Sequence[Fraction | int]) -> Vec:
    return tuple(Fraction(a) for a in v)


def _ext(v8: Sequence[Fraction | int]) -> Vec:
    return _vec(tuple(v8) + (0,) * (N - RANK))


def _refl_node(k: int, x: Vec) -> Vec:
    C = _C()
    c = sum((C[k - 1][j] * x[j] for j in range(N)), Fraction(0))
    y = list(x)
    y[k - 1] -= c
    return tuple(y)


def _refl(r: Vec, x: Vec) -> Vec:
    c = ip(x, r) * 2 / ip(r, r)
    return tuple(x[i] - c * r[i] for i in range(N))


def links() -> list[Vec]:
    """E12's four null links n_1..n_4 (spacetime.null_links)."""
    return [_vec(n) for n in spacetime.null_links(N)]


def copies() -> list[Vec]:
    """The four copies' directions tau_1..tau_4 (E8 vectors in E12 coordinates)."""
    return [_ext(_TAU8[j]) for j in (1, 2, 3, 4)]


def carriers() -> dict[tuple[int, int], Vec]:
    """The twelve carriers between copies, tau_j - tau_k, keyed (j, k)."""
    t = copies()
    return {(j, k): tuple(a - b for a, b in zip(t[j - 1], t[k - 1]))
            for j in range(1, 5) for k in range(1, 5) if j != k}


def steps() -> dict[tuple[int, int], Vec]:
    """The twelve steps of space between links, n_a - n_b, keyed (a, b)."""
    n = links()
    return {(a, b): tuple(x - y for x, y in zip(n[a - 1], n[b - 1]))
            for a in range(1, 5) for b in range(1, 5) if a != b}


def _minus_e8(x: Vec) -> Vec:
    """-1 on E8's part of x, identity on its orthogonal complement in E12."""
    import sympy as sp
    C = sp.Matrix(_C())
    xm = sp.Matrix([sp.Rational(a.numerator, a.denominator) for a in x])
    pr = sp.Matrix(_C())[:RANK, :RANK].inv() * (C * xm)[:RANK, 0]
    out = xm - 2 * sp.Matrix(list(pr) + [0] * (N - RANK))
    return tuple(Fraction(int(sp.numer(v)), int(sp.denom(v))) for v in out)


@lru_cache(maxsize=1)
def _beta() -> Vec:
    copy4 = [r for r in e8.ROOTS if (r[5], r[6], r[7]) == (-3, -2, -1)]
    return _ext(tuple(-x for x in copy4[0]))


def _w0_word() -> list[int]:
    w: list[int] = []
    for k in range(7, N + 1):
        w += list(range(k, 6, -1))
    return w


def g(x: Sequence[Fraction | int]) -> Vec:
    """The dictionary g = w0 t_beta (-1 on E8), applied to a vector of E12."""
    beta = _beta()
    db = tuple(-a - b for a, b in zip(links()[0], beta))  # delta_1 - beta, with delta_1 = -n_1
    y = _minus_e8(_vec(x))
    y = _refl(db, _refl(beta, y))
    for k in reversed(_w0_word()):
        y = _refl_node(k, y)
    return y


def carriers_are_steps() -> dict[tuple[int, int], bool]:
    """For each carrier (j, k): is g(tau_j - tau_k) = n_(5-j) - n_(5-k)?"""
    st = steps()
    return {(j, k): g(c) == st[(5 - j, 5 - k)] for (j, k), c in carriers().items()}
