"""E8's days (run 2894): elements of its Weyl group with every eigenvalue a primitive d-th root of one.

A day of length d turns all eight directions by whole d-ths of a turn, none standing still: its characteristic
polynomial is the cyclotomic Phi_d, of degree phi(d) = 8, and d must be a degree of E8 (an elliptic regular number,
Springer 1974): d in {20, 24, 30}. The machine's day of 30 is one of three. Their powers:

    30: w^10 a third (Phi_3^4), w^6 a fifth (Phi_5^2), w^15 = -1                       triangle and pentagon
    24: w^8 a third, w^6 a quarter turn (Phi_4^4), w^3 an eighth turn (Phi_8^2), w^12 = -1   triangle and square
    20: w^5 a quarter turn, w^4 a fifth, w^10 = -1                                      square and pentagon

An eighth turn occurs in the day of 24 only. Its eigenvalues e^(+-i pi/4), e^(+-3i pi/4) come in fours (Phi_8 is
irreducible of degree 4), so it turns four directions at once and never a plane alone; cos of an eighth turn is
1/sqrt2. Elements are found by a seeded search over words of eight reflections (exact integer matrices,
physics.math.e8.reflection). Reads E8 only. Put in: nothing.
"""
from __future__ import annotations

import functools
import math

import numpy as np
from numpy.typing import NDArray

DEGREES = (2, 8, 12, 14, 18, 20, 24, 30)
RANK = 8


def _phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def day_lengths() -> tuple[int, ...]:
    return tuple(d for d in DEGREES if _phi(d) == RANK)


def _charpoly(M: NDArray[np.int64]) -> tuple[int, ...]:
    import sympy as sp
    x = sp.symbols("x")
    return tuple(int(c) for c in sp.Poly(sp.Matrix(M.tolist()).charpoly(x).as_expr(), x).all_coeffs())


def _cyclotomic(d: int) -> tuple[int, ...]:
    import sympy as sp
    x = sp.symbols("x")
    return tuple(int(c) for c in sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs())


@functools.lru_cache(maxsize=None)
def _found() -> dict[int, NDArray[np.int64]]:
    from physics.math import e8
    refl = [e8.reflection(r) for r in e8.ROOTS]
    targets = {d: _cyclotomic(d) for d in day_lengths()}
    rng = np.random.default_rng(1)
    out: dict[int, NDArray[np.int64]] = {}
    while len(out) < len(targets):
        W = np.eye(RANK, dtype=np.int64)
        for i in rng.choice(len(refl), RANK):
            W = refl[i] @ W
        c = tuple(int(v) for v in np.round(np.poly(W.astype(float))))
        for d, t in targets.items():
            if d not in out and c == t and _charpoly(W) == t:
                out[d] = W
    return out


def day(d: int) -> NDArray[np.int64]:
    return _found()[d].copy()


def order(M: NDArray[np.int64]) -> int:
    from physics.math import e8
    return e8.matrix_order(M)


def _factors(M: NDArray[np.int64]) -> tuple[tuple[int, int], ...]:
    """the characteristic polynomial as cyclotomic factors: ((n, multiplicity), ...)"""
    import sympy as sp
    x = sp.symbols("x")
    poly = sp.Poly(sp.Matrix(M.tolist()).charpoly(x).as_expr(), x)
    out = []
    for f, k in sp.factor_list(poly.as_expr())[1]:
        (n,) = [n for n in range(1, 61) if sp.expand(sp.cyclotomic_poly(n, x) - f) == 0]
        out.append((n, k))
    return tuple(sorted(out))


def powers(d: int) -> dict[int, tuple[tuple[int, int], ...]]:
    """{p: factors of w^p} for the prime-power orders of the day: w^(d/q) of order q, q a prime power dividing d"""
    W = day(d)
    out = {}
    for q in range(2, d + 1):
        if d % q == 0 and len({p for p in range(2, q + 1) if q % p == 0 and all(p % r for r in range(2, p))}) == 1:
            out[d // q] = _factors(np.linalg.matrix_power(W, d // q))
    return out
