"""E8's days and the layers' (run 2894, corrected the same day: 15 was missing).

A day of length d: an element of the Weyl group of E_n whose characteristic polynomial is one cyclotomic Phi_d, so its
eigenvalues are all the primitive d-th roots of one, each once. phi(d) is the rank n, and d divides a degree of E_n
(Springer 1974: a primitive d-th root is an eigenvalue in the group exactly then). E8: 15, 20, 24, 30, where 15 is the
square of the day of 30 and 20, 24, 30 hold -1 as their half. Their powers:

    30: w^10 a third (Phi_3^4), w^6 a fifth (Phi_5^2), w^15 = -1                             triangle and pentagon
    15: w^5 a third, w^3 a fifth                                                              the same two
    24: w^8 a third, w^3 an eighth turn (Phi_8^2), w^6 a quarter turn (Phi_4^4), w^12 = -1    triangle and square
    20: w^5 a quarter turn, w^4 a fifth, w^10 = -1                                            square and pentagon

Of these only the day of 24 has an eighth turn among its powers (the group has other elements of order 8). Phi_8 is
irreducible of degree 4: an eighth turn acts on four directions of the lattice at once. The layers below: E6 has the
day of 9 alone; E7 has none, since phi(d) is even for d > 2 and its rank is odd, so every element keeps or flips a
direction. Elements are found by a seeded search over words of n reflections (exact integer matrices). Reads E8 only.
Put in: nothing.
"""
from __future__ import annotations

import functools
import math

import numpy as np
from numpy.typing import NDArray

from collections.abc import Mapping
from physics.cache import setting_cache
from physics.math import counts

TRIES = 200000  # number: words drawn at most in a seeded search; a day turns up within some hundreds


def _phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def _coxeter(n: int) -> NDArray[np.int64]:
    from physics.math import e8
    W = np.eye(counts.RANK, dtype=np.int64)
    for k in range(1, n + 1):
        W = e8.S[k] @ W
    return W


@functools.lru_cache(maxsize=None)
def degrees(n: int) -> tuple[int, ...]:
    """the degrees of E_n's invariants: m + 1 for the exponents m, the Coxeter element's eigenvalues being
    e^(2 pi i m / h), h its order (Coxeter 1951)"""
    h = order(_coxeter(n))
    return tuple(sorted(m + 1 for d, k in coxeter_factors(n) for m in range(1, h) if h // math.gcd(m, h) == d
                        for _ in range(k)))


def day_lengths(n: int = 8) -> tuple[int, ...]:
    return tuple(d for d in range(1, max(degrees(n)) + 1)
                 if _phi(d) == n and any(g % d == 0 for g in degrees(n)))


def _charpoly(M: NDArray[np.int64]) -> tuple[int, ...]:
    import sympy as sp
    x = sp.symbols("x")
    return tuple(int(c) for c in sp.Poly(sp.Matrix(M.tolist()).charpoly(x).as_expr(), x).all_coeffs())


@functools.lru_cache(maxsize=None)
def _cyclotomic(d: int) -> tuple[int, ...]:
    import sympy as sp
    x = sp.symbols("x")
    return tuple(int(c) for c in sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs())


@setting_cache()
def _found(n: int) -> Mapping[int, NDArray[np.int64]]:
    """one element for each day of E_n, as 8 x 8 matrices in simple-root coordinates (E_n: the first n of them)"""
    from physics.math import e8
    refl = [e8.reflection(r) for r in e8.storey_roots(n)]
    targets = {d: _cyclotomic(d) for d in day_lengths(n)}
    rng = np.random.default_rng(1)
    out: dict[int, NDArray[np.int64]] = {}
    for _ in range(TRIES):
        if len(out) == len(targets):
            break
        W = np.eye(8, dtype=np.int64)
        for i in rng.choice(len(refl), n):
            W = refl[i] @ W
        c = tuple(int(v) for v in np.round(np.poly(W[:n, :n].astype(float))))
        for d, t in targets.items():
            if d not in out and c == t and _charpoly(W[:n, :n]) == t:
                out[d] = W
    return out


def day(d: int, n: int = 8) -> NDArray[np.int64]:
    return _found(n)[d].copy()


def order(M: NDArray[np.int64]) -> int:
    from physics.math import e8
    return e8.matrix_order(M)


def factors(M: NDArray[np.int64]) -> tuple[tuple[int, int], ...]:
    """the characteristic polynomial as cyclotomic factors: ((d, multiplicity), ...)"""
    import sympy as sp
    x = sp.symbols("x")
    out = []
    for f, k in sp.factor_list(sp.Matrix(M.tolist()).charpoly(x).as_expr())[1]:
        c = tuple(int(v) for v in sp.Poly(f, x).all_coeffs())
        (d,) = [d for d in range(1, counts.DAY + 1) if _cyclotomic(d) == c]   # phi(d) <= 8 only for d <= the day
        out.append((d, k))
    return tuple(sorted(out))


def powers(d: int) -> dict[int, tuple[tuple[int, int], ...]]:
    """{p: factors of w^p} for E8's day w of length d, over the powers of prime-power order"""
    from sympy import factorint
    W = day(d)
    return {d // q: factors(np.linalg.matrix_power(W, d // q))
            for q in range(2, d + 1) if d % q == 0 and len(factorint(q)) == 1}


def coxeter_factors(n: int) -> tuple[tuple[int, int], ...]:
    """the Coxeter element of E_n (its n simple reflections once each) on E_n's own n directions"""
    return factors(_coxeter(n)[:n, :n])
