"""How E8's days mesh (run 2895).

A layer's own tick, its simple reflections once each, returns after 12 (E6), 18 (E7) and 30 (E8). The day lengths 20,
24 and 30 are all E8's (math.e8.days), with the common period 120. The commutant of a day of length d (characteristic
polynomial Phi_d, irreducible) is the field Q(zeta_d) it generates, so the Weyl elements that commute with it are its
own powers and, for even d, no others. Two days can share the power they have in common: `meshed` builds the second
inside the centralizer of that power. The three cannot at once: 30 holds no quarter turn, 24 no fifth, 20 no third.
E9's group is E8's with shifts along delta; dropping the shift is a homomorphism, so E9 adds no meshing.
Put in: nothing.
"""
from __future__ import annotations

import itertools
import math

import numpy as np
from numpy.typing import NDArray
from sympy import factorint

from physics.cache import setting_cache
from physics.math import counts, e8
from physics.math.e8 import days

Matrix = NDArray[np.int64]
LENGTHS = tuple(sorted((d for d in days.day_lengths() if d % 2 == 0), reverse=True))      # 30, 24, 20
SHARED = {(a, b): max(q for q in range(2, b) if math.gcd(a, b) % q == 0 and len(factorint(q)) == 1)
          for a, b in itertools.combinations(LENGTHS, 2)}                                 # the largest prime power


def order(M: Matrix) -> int:
    return e8.matrix_order(M)


def tick_order(n: int) -> int:
    W = np.eye(8, dtype=np.int64)
    for k in range(1, n + 1):
        W = e8.S[k] @ W
    return order(W)


def year() -> tuple[int, dict[int, int]]:
    y = math.lcm(*LENGTHS)
    return y, {d: y // d for d in LENGTHS}


def day_length(M: Matrix) -> int:
    ((d, k),) = days.factors(M)
    assert k == 1
    return d


def _turns_that_commute(s: Matrix, q: int) -> list[Matrix]:
    """for each root a, the product of the reflections in a, s a, s^2 a, ... (phi(q) of them); those commuting with s"""
    r = sum(1 for k in range(1, q) if math.gcd(k, q) == 1)
    out: dict[bytes, Matrix] = {}
    for step in (s, s @ s):
        for a in e8.ROOTS:
            v, g = np.array(a, dtype=np.int64), np.eye(8, dtype=np.int64)
            for _ in range(r):
                g = g @ e8.reflection(v)
                v = step @ v
            if np.array_equal(g @ s, s @ g):
                out[g.tobytes()] = g
    return list(out.values())


@setting_cache()
def meshed(a: int, b: int) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """(day of length a, day of length b) with the power of order SHARED[a, b] in common"""
    q = SHARED[a, b]
    u = days.day(a)
    gens = _turns_that_commute(np.linalg.matrix_power(u, a // q), q)
    target = days._cyclotomic(b)
    rng = np.random.default_rng(1)
    for _ in range(days.TRIES):
        v = np.eye(8, dtype=np.int64)
        for i in rng.integers(0, len(gens), int(rng.integers(2, 7))):
            v = gens[i] @ v
        if tuple(int(c) for c in np.round(np.poly(v.astype(float)))) == target and days.factors(v) == ((b, 1),):
            return u, v
    raise LookupError(f"no day of {b} found beside the day of {a}")


def commutant_dimension(d: int) -> int:
    """the dimension of the matrices X with X w = w X, w the day of length d"""
    w = days.day(d)
    one = np.eye(8, dtype=np.int64)
    return counts.RANK ** 2 - int(np.linalg.matrix_rank((np.kron(one, w) - np.kron(w.T, one)).astype(float)))


def roots_of_unity_in_field(d: int) -> int:
    """how many roots of one Q(zeta_d) holds: d for even d, 2 d for odd"""
    return math.lcm(2, d)


def three_can_mesh() -> bool:
    """each day's powers would have to hold the power the other two share"""
    return all(roots_of_unity_in_field(d) % q == 0 for d in LENGTHS for pair, q in SHARED.items() if d not in pair)


def _affine(k: int) -> NDArray[np.int64]:
    """E9's reflection s_k on (alpha_1 .. alpha_8, delta); alpha_0 = delta - theta, delta kept"""
    M = np.eye(9, dtype=np.int64)
    M[:8, :8] = e8.S[k]
    if k == 0:
        M[8, :8] = [e8.inner(e8.THETA, e) for e in np.eye(8, dtype=np.int64)]
    return M


def dropping_the_shift_keeps_products() -> bool:
    """on each generator the E8 part is S[k], and delta, the last column, is kept: block triangular, so products go to
    products"""
    ok = all(np.array_equal(_affine(k)[:8, :8], e8.S[k]) and not _affine(k)[:8, 8].any() and _affine(k)[8, 8] == 1
             and np.array_equal(_affine(k) @ _affine(k), np.eye(9, dtype=np.int64)) for k in range(9))
    rng = np.random.default_rng(1)
    for _ in range(counts.DAY):
        A, B = np.eye(9, dtype=np.int64), np.eye(8, dtype=np.int64)
        for k in rng.integers(0, 9, 12):
            A, B = _affine(int(k)) @ A, e8.S[int(k)] @ B
        ok = ok and np.array_equal(A[:8, :8], B)
    return bool(ok)


def a_pure_shift_has_no_finite_order() -> bool:
    """the shift s_0 s_theta is 1 on E8 and its m-th power moves delta's share m times as far"""
    s_theta = np.eye(9, dtype=np.int64)
    s_theta[:8, :8] = e8.S[0]
    t = _affine(0) @ s_theta
    row = t[8, :8]
    return bool(np.array_equal(t[:8, :8], np.eye(8, dtype=np.int64)) and row.any()
                and all(np.array_equal(np.linalg.matrix_power(t, m)[8, :8], m * row) for m in (2, 3, 7)))
