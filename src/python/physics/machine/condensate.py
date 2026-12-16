"""What a condensed root does not see (run 2742): the massless directions, and the masses, from the bracket alone.

A root v condenses: the field takes the value E_v in its vacuum. The gauge directions T that move the vacuum,
[T, E_v] != 0, take a mass; the ones that do not stay massless. With E8's one form the mass matrix of a set of compact
generators T_A (orthonormal in -Killing/(2 h^v)) is

    M_AB = Re < [T_A, E_v], [T_B, E_v] >,        <X, Y> = sum_a conj(x_a) y_a + conj(x_H)^T C y_H,

and on the Cartan, [i H_h, E_v] = i <h, v> E_v, it is rank one: M_hk = <h, v><k, v>. So in any plane of the Cartan the
direction a condensed root leaves massless is the one orthogonal to it, unique when the root is not orthogonal to the
whole plane; and a vertex with the condensate, [E_v, E_a] = N E_(a+v), keeps exactly the charges <h, .> with <h, v> = 0.

The planes are the tick's own: on the Cartan the tick w has the characteristic polynomial (x - 1)(x + 1) Phi_3 Phi_5,
and the carrier space of period d is ker Phi_d(w) (ranks 1, 1, 2, 4; modem.modulation reads roots through the same
four). The gauge algebra the masses are read on is found the same way: the roots lying wholly in the period-2 and
period-3 spaces, with the Cartan of periods 1, 2 and 3 (the commutant of the fixed line inside what the ring of five
does not touch).

This module names nothing: which root condenses is the caller's (the dictionary names the roots). What it does not
read: why one root condenses and not another, the condensate's size, the running of the one coupling.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics import alphabet, e8
from physics.counts import RANK, ROOT_COUNT
from physics.e8 import bracket
from physics.machine import tick

Vec = tuple[Fraction, ...]
_C = e8.CARTAN
_I: complex = alphabet.i()
_CYCLOTOMIC = {1: (1, -1), 2: (1, 1), 3: (1, 1, 1), 5: (1, 1, 1, 1, 1)}   # number: Phi_d's coefficients, highest first


def form(u: Sequence, v: Sequence) -> Fraction:
    """E8's form <u, v> on vectors in simple-root coordinates (exact)."""
    return sum((Fraction(u[i]) * int(_C[i][j]) * Fraction(v[j]) for i in range(RANK) for j in range(RANK)), Fraction(0))


def _nullspace(rows: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    """an exact basis of {x : rows x = 0} (Gauss-Jordan on fractions)"""
    A = [list(r) for r in rows]
    piv: list[int] = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in (c for c in range(n) if c not in piv):
        x = [Fraction(0)] * n
        x[f] = Fraction(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        out.append(x)
    return out


@lru_cache(maxsize=None)
def carrier_space(d: int) -> tuple[Vec, ...]:
    """an exact basis of ker Phi_d(w) on the Cartan (simple-root coordinates), d = 1, 2, 3, 5"""
    w = tick.tick_matrix().astype(np.int64)
    m = np.zeros((RANK, RANK), dtype=np.int64)
    for c in _CYCLOTOMIC[d]:
        m = m @ w + c * np.eye(RANK, dtype=np.int64)
    rows = [[Fraction(int(x)) for x in row] for row in m]
    return tuple(tuple(x) for x in _nullspace(rows, RANK))


def _project(x: Sequence, space: Sequence[Vec]) -> Vec:
    """the C-orthogonal projection of x on span(space)"""
    G = [[form(a, b) for b in space] for a in space]
    rhs = [form(a, x) for a in space]
    k = len(space)
    M = [G[i] + [rhs[i]] for i in range(k)]
    for c in range(k):                                     # Gauss-Jordan on the Gram matrix (positive definite)
        p = next(i for i in range(c, k) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [y / M[c][c] for y in M[c]]
        for i in range(k):
            if i != c and M[i][c] != 0:
                M[i] = [y - M[i][c] * z for y, z in zip(M[i], M[c])]
    coef = [M[i][k] for i in range(k)]
    return tuple(sum((coef[i] * Fraction(space[i][j]) for i in range(k)), Fraction(0)) for j in range(RANK))


def piece_norm(r: Sequence, d: int) -> Fraction:
    """|P_d r|^2: the root's part on the carrier space of period d"""
    p = _project(r, carrier_space(d))
    return form(p, p)


def unseen(v: Sequence, space: Sequence[Vec]) -> list[Vec]:
    """a basis of the directions h in span(space) with <h, v> = 0: what a condensate along v leaves massless there"""
    row = [[form(s, v) for s in space]]
    return [tuple(sum((c[k] * Fraction(space[k][j]) for k in range(len(space))), Fraction(0)) for j in range(RANK))
            for c in _nullspace(row, len(space))]


def kept_by_every_vertex(v: Sequence, space: Sequence[Vec]) -> list[Vec]:
    """a basis of the directions h in span(space) whose charge <h, .> is the same before and after every vertex with
    the condensate, [E_v, E_a] = N E_(a+v) (read off the bracket)"""
    rows = []
    for a in e8.ROOTS:
        out = bracket.bracket_of_roots(tuple(int(x) for x in v), a)
        if out is not None:
            b = out[1]
            rows.append([form(s, b) - form(s, a) for s in space])
    return [tuple(sum((c[k] * Fraction(space[k][j]) for k in range(len(space))), Fraction(0)) for j in range(RANK))
            for c in _nullspace(rows, len(space))]


def roots_in(space: Sequence[Vec]) -> list[e8.Root]:
    """the roots lying wholly in span(space)"""
    return [r for r in e8.ROOTS if form(p := _project(r, space), p) == 2]


@lru_cache(maxsize=1)
def gauge_roots() -> tuple[e8.Root, ...]:
    """the roots lying in the period-2 and period-3 spaces"""
    return tuple(roots_in(carrier_space(2) + carrier_space(3)))


@lru_cache(maxsize=1)
def gauge_cartan() -> tuple[Vec, ...]:
    """the Cartan of periods 1, 2 and 3"""
    return carrier_space(1) + carrier_space(2) + carrier_space(3)


def cartan_mass_matrix(v: Sequence, directions: Sequence[Vec]) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """(M, G) for gauge fields along the given (unnormalised) Cartan directions h_i: the mass matrix
    M_ij = <h_i, v><h_j, v> and the kinetic Gram matrix G_ij = <h_i, h_j>; the masses squared are the roots of
    det(M - m^2 G) = 0 (exact)"""
    c = [form(h, v) for h in directions]
    return [[x * y for y in c] for x in c], [[form(a, b) for b in directions] for a in directions]


def _orthonormal(cartan: Sequence[Vec]) -> NDArray[np.float64]:
    """columns: an orthonormal basis (in C) of span(cartan), by Gram-Schmidt"""
    C = _C.astype(np.float64)
    out: list[NDArray[np.float64]] = []
    for h in cartan:
        x = np.array([float(t) for t in h])
        for u in out:
            x = x - (u @ C @ x) * u
        n = float(np.sqrt(x @ C @ x))
        if n > 1e-12:
            out.append(x / n)
    return np.array(out).T


def generators(roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> NDArray[np.complex128]:
    """columns: the compact generators, orthonormal: i H_h for an orthonormal basis of span(cartan), and for each
    pair +-a among the roots (E_a + E_-a)/sqrt2 and i (E_a - E_-a)/sqrt2"""
    cols = []
    for h in _orthonormal(cartan).T:
        x = np.zeros(bracket.DIM, dtype=complex)
        x[ROOT_COUNT:] = _I * h
        cols.append(x)
    seen: set[int] = set()
    for r in roots:
        i = e8.INDEX[e8.Root(tuple(int(t) for t in r))]
        j = e8.INDEX[e8.Root(tuple(-int(t) for t in r))]
        if i in seen or j in seen:
            continue
        seen.update((i, j))
        x, y = np.zeros(bracket.DIM, dtype=complex), np.zeros(bracket.DIM, dtype=complex)
        x[i], x[j] = 1, 1
        y[i], y[j] = _I, -_I
        cols += [x / np.sqrt(2), y / np.sqrt(2)]
    return np.array(cols).T


def _hermitian(x: NDArray[np.complex128], y: NDArray[np.complex128]) -> complex:
    C = _C.astype(np.float64)
    return complex(np.conj(x[:ROOT_COUNT]) @ y[:ROOT_COUNT] + np.conj(x[ROOT_COUNT:]) @ C @ y[ROOT_COUNT:])


def mass_matrix(v: Sequence[int], roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> NDArray[np.float64]:
    """M_AB = Re <[T_A, E_v], [T_B, E_v]> on the generators(roots, cartan), with |E_v| = 1 and one coupling"""
    iv = e8.INDEX[e8.Root(tuple(int(t) for t in v))]
    ad = bracket.ad_matrices()[iv].astype(np.float64)       # ad E_v on columns
    T = generators(roots, cartan)
    moved = -(ad @ T)                                        # [T_A, E_v] = -[E_v, T_A]
    n = T.shape[1]
    return np.array([[_hermitian(moved[:, a], moved[:, b]).real for b in range(n)] for a in range(n)])


def mass_spectrum(v: Sequence[int], roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> dict[Fraction, int]:
    """the eigenvalues of mass_matrix with their multiplicities, as fractions (checked to 1e-9)"""
    out: dict[Fraction, int] = {}
    for x in np.linalg.eigvalsh(mass_matrix(v, roots, cartan)):
        f = Fraction(float(x)).limit_denominator(1000)
        assert abs(float(f) - float(x)) < 1e-9, x
        out[f] = out.get(f, 0) + 1
    return out
