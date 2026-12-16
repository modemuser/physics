"""The icosahedral honeycomb {3,5,3} in E10's lattice (run 2734, CRY-NEW-530).

[3,5,3], the group of the {3,5,3} honeycomb of hyperbolic 3-space, is a Coxeter group over Z[phi]: its Cartan-like
matrix A (2 on the diagonal, -2 cos(pi/m) off it; 2 cos(pi/5) = phi) has signature (3, 1), its Galois conjugate (4, 0).
The icosians build E8 from H4 in the same way (math.e8.icosian): the Z[phi]-lattice with the form Tr((4 + 2 phi)/5 S(x y*)),
2 S = A, read over Q. The same weight on [3,5,3]'s A gives an even lattice L of rank 8, signature (7, 1), det -11.

- L, its discriminant form (Z/11), Nikulin's criterion and the complement K = [[2, 1], [1, 6]].
- L + K glued along A_L = -A_K: an even unimodular lattice of signature (9, 1), mapped explicitly onto E10's root
  lattice (an isotropic vector, its hyperbolic partner, the E8 left over found by its 240 roots and a simple system).
- [3,5,3]'s reflections on L, extended to E10's lattice, written as words in E10's simple reflections.
- The boundary: the seed icosahedron's group keeps every ring of vertex completion (physics.math.e8.bulk). The screen's
  side of the comparison (its turns, Sigma on its plane) is physics.modem.projection.screen_turns.
Pure mathematics of the diagrams, E8 and E10; no physics read in, no number put in.
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Any, Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math.e8 import bulk, en
from physics.math.e8 import matrix_order as _matrix_order
from physics.math.counts import ROOT_COUNT
from physics.cache import freeze

IntArray = NDArray[np.int64]
Gold = tuple[Fraction, Fraction]                     # a + b phi, phi^2 = phi + 1



# ---------------------------------------------------------------------------------------------- Z[phi]

def gmul(x: Gold, y: Gold) -> Gold:
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def gdiv(x: Gold, y: Gold) -> Gold:
    """x / y = x y' / N(y), y' = (a + b) - b phi the Galois conjugate"""
    c = (y[0] + y[1], -y[1])
    n = gnorm(y)
    p = gmul(x, c)
    return (p[0] / n, p[1] / n)


def gtrace(x: Gold) -> Fraction:
    """Tr(a + b phi) = 2a + b"""
    return 2 * x[0] + x[1]


def gnorm(x: Gold) -> Fraction:
    """N(a + b phi) = a^2 + ab - b^2"""
    return x[0] * x[0] + x[0] * x[1] - x[1] * x[1]


def _two_cos(m: int) -> Gold:
    """2 cos(pi/m) in Z[phi], from its minimal polynomial (bulk.two_cos_minpoly): linear, or x^2 - x - 1 (phi)"""
    f = bulk.two_cos_minpoly(m)
    if len(f) == 2:
        return (Fraction(-f[1]), Fraction(0))
    assert f == (1, -1, -1), (m, f)                 # only the golden labels (m = 5) are kept in Z[phi]
    return (Fraction(0), Fraction(1))


def golden_cartan(labels: Sequence[int]) -> list[list[Gold]]:
    """A = 2 on the diagonal, -2 cos(pi/m) between neighbours of the linear diagram"""
    r = len(labels) + 1
    A = [[(Fraction(2 if i == j else 0), Fraction(0)) for j in range(r)] for i in range(r)]
    for i, m in enumerate(labels):
        c = _two_cos(m)
        A[i][i + 1] = A[i + 1][i] = (-c[0], -c[1])
    return A


def golden_det(labels: Sequence[int]) -> tuple[int, int]:
    """det A over Z[phi], as (a, b) = a + b phi (Leibniz's sum)"""
    A = golden_cartan(labels)
    r = len(A)
    total: Gold = (Fraction(0), Fraction(0))
    for perm in itertools.permutations(range(r)):
        sgn = 1
        for i in range(r):
            for j in range(i + 1, r):
                if perm[i] > perm[j]:
                    sgn = -sgn
        p: Gold = (Fraction(sgn), Fraction(0))
        for i in range(r):
            p = gmul(p, A[i][perm[i]])
        total = (total[0] + p[0], total[1] + p[1])
    return int(total[0]), int(total[1])


PHI: Gold = (Fraction(0), Fraction(1))
SQRT5: Gold = (Fraction(-1), Fraction(2))            # sqrt5 = 2 phi - 1 (alphabet)
# The weight of the icosian form (math.e8.icosian.Icosians.form): Tr((4 + 2 phi)/5 S), S = A/2, and (4 + 2 phi)/5 = 2 phi/sqrt5.
ICOSIAN_WEIGHT: Gold = gdiv(gmul((Fraction(2), Fraction(0)), PHI), SQRT5)


def icosian_weight(a: Fraction, b: Fraction) -> Fraction:
    """Tr(w (a + b phi)/2), w the icosian weight: the Z-form of an entry a + b phi of A = 2 S; equals a + b"""
    return gtrace(gmul(ICOSIAN_WEIGHT, (Fraction(a) / 2, Fraction(b) / 2)))


def trace_gram(labels: Sequence[int]) -> IntArray:
    """The restriction of scalars: basis (e_1..e_r, phi e_1..phi e_r), entry Tr(w u v A_ij / 2) for u, v in {1, phi}."""
    A = golden_cartan(labels)
    r = len(A)
    units: list[Gold] = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    G = np.zeros((2 * r, 2 * r), dtype=np.int64)
    for (k, i), (l, j) in itertools.product(itertools.product(range(2), range(r)), repeat=2):
        x = gmul(gmul(units[k], units[l]), A[i][j])
        v = icosian_weight(*x)
        assert v.denominator == 1
        G[k * r + i, l * r + j] = int(v)
    return G


def phi_on_trace_lattice(r: int) -> IntArray:
    """multiplication by phi on (p; q), x_j = p_j + q_j phi: p + q phi -> q + (p + q) phi"""
    Z, I = np.zeros((r, r), dtype=np.int64), np.eye(r, dtype=np.int64)
    return np.block([[Z, I], [I, I]])


def reflections_on_trace_lattice(labels: Sequence[int]) -> list[IntArray]:
    """s_i x = x - B(x, a_i) a_i over Z[phi] (x_i -> x_i - sum_j A_ij x_j), as integer matrices on (p; q)"""
    A = golden_cartan(labels)
    r = len(A)
    out = []
    for i in range(r):
        M = np.eye(2 * r, dtype=np.int64)
        for j in range(r):
            a, b = int(A[i][j][0]), int(A[i][j][1])
            # (a + b phi)(p + q phi) = (a p + b q) + (a q + b p + b q) phi, subtracted from x_i
            M[i, j] -= a
            M[i, r + j] -= b
            M[r + i, j] -= b
            M[r + i, r + j] -= a + b
        out.append(M)
    return out


# ---------------------------------------------------------------------------------------------- integer lattices

def det(M: Sequence[Sequence[int]] | IntArray) -> int:
    return int(sp.Matrix(np.asarray(M).tolist()).det())


def is_even(G: IntArray) -> bool:
    return all(int(G[i, i]) % 2 == 0 for i in range(G.shape[0]))


def signature(G: IntArray, tol: float = 1e-9) -> tuple[int, int, int]:
    ev = np.linalg.eigvalsh(np.asarray(G, dtype=np.float64))
    return int((ev > tol).sum()), int((ev < -tol).sum()), int((abs(ev) <= tol).sum())


def eigenspace_signatures(G: IntArray, P: IntArray) -> dict[str, tuple[int, int, int]]:
    """the form on the two eigenspaces of a self-adjoint P with P^2 = P + 1 (phi and -1/phi)"""
    phi = bulk.two_cos(5)
    out = {}
    for name, lam in (("phi", phi), ("-1/phi", -1 / phi)):
        Pr = (P.astype(np.float64) - (1 - lam) * np.eye(P.shape[0])) / (2 * lam - 1)   # projector onto lam's space
        U, s, _ = np.linalg.svd(Pr)
        B = U[:, s > 1e-9]
        out[name] = signature(B.T @ G @ B)
    return out


def smith_invariants(M: IntArray) -> list[int]:
    from sympy.matrices.normalforms import smith_normal_form
    S = smith_normal_form(sp.Matrix(np.asarray(M).tolist()), domain=sp.ZZ)
    return [abs(int(S[i, i])) for i in range(min(S.shape))]


def _q(x: Any) -> Fraction:
    p, q = sp.fraction(sp.Rational(x))
    return Fraction(int(p), int(q))


def _inverse(G: IntArray) -> list[list[Fraction]]:
    Mi = sp.Matrix(np.asarray(G).tolist()).inv()
    return [[_q(Mi[i, j]) for j in range(Mi.cols)] for i in range(Mi.rows)]


def _dual_generator(Gi: list[list[Fraction]], n: int) -> tuple[list[Fraction], Fraction]:
    """a dual basis vector of order n in L*/L and its norm"""
    for c in range(len(Gi)):
        v = [Gi[i][c] for i in range(len(Gi))]
        order = 1
        for x in v:
            order = order * x.denominator // gcd(order, x.denominator)
        if order == n:
            return v, Gi[c][c]
    raise AssertionError("no generator among the dual basis")


def discriminant_form(G: IntArray) -> tuple[tuple[int, ...], Fraction]:
    """(the invariants of A = L*/L other than 1, q(g) mod 2 for a generator g), for a cyclic A"""
    inv = tuple(d for d in smith_invariants(G) if d != 1)
    assert len(inv) == 1, inv
    _, q = _dual_generator(_inverse(G), inv[0])
    return inv, q % 2


def forms_are_opposite(q: Fraction, qK: Fraction, n: int) -> bool:
    """q_K(k g) = -q_L(g) mod 2 for some unit k mod n"""
    return any(gcd(k, n) == 1 and (k * k * qK + q) % 2 == 0 for k in range(1, n))


def nikulin_embeds(t: tuple[int, int], l_A: int, target: tuple[int, int]) -> bool:
    """Nikulin 1980, Cor. 1.12.3: a sufficient condition for a primitive embedding into an even unimodular lattice"""
    (tp, tm), (lp, lm) = t, target
    return (lp - lm) % 8 == 0 and lp >= tp and lm >= tm and lp + lm - tp - tm > l_A


def even_binary_forms(d: int) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """the reduced positive even binary forms [[2a, b], [b, 2c]] of det 4ac - b^2 = d (Gauss: |b| <= a <= c, b >= 0
    if |b| = a or a = c)"""
    out = []
    a = 1
    while 3 * a * a <= d:
        for b in range(-a, a + 1):
            if (d + b * b) % (4 * a) == 0:
                c = (d + b * b) // (4 * a)
                if c >= a and not (b < 0 and (-b == a or a == c)):
                    out.append(((2 * a, b), (b, 2 * c)))
        a += 1
    return out


def reduced_binary(G2: IntArray) -> tuple[tuple[int, int], tuple[int, int]]:
    """Gauss reduction of a positive even binary form [[2a, b], [b, 2c]]"""
    A, B, C = int(G2[0, 0]) // 2, int(G2[0, 1]), int(G2[1, 1]) // 2
    while True:
        if A > C:
            A, C, B = C, A, -B
        elif abs(B) > A:
            k = (B + A) // (2 * A)                       # B -> B - 2kA into [-A, A)
            C, B = C - k * B + k * k * A, B - 2 * k * A
        else:
            break
    if B < 0 and (-B == A or A == C):
        B = -B
    return (2 * A, B), (B, 2 * C)


def count_norm(G: IntArray, n: int) -> int:
    return len(vectors_of_norm(G, n))


def vectors_of_norm(G: IntArray, n: int) -> list[tuple[int, ...]]:
    """all x with x^T G x = n, G positive definite (Fincke and Pohst, on the Cholesky factor)"""
    Gf = np.asarray(G, dtype=np.float64)
    d = Gf.shape[0]
    R = np.linalg.cholesky(Gf).T                          # G = R^T R, R upper
    out: list[tuple[int, ...]] = []
    x = [0] * d

    def rec(k: int, rest: float) -> None:
        if k < 0:
            v = np.array(x, dtype=np.int64)
            if int(v @ G @ v) == n:
                out.append(tuple(x))
            return
        s = sum(R[k, j] * x[j] for j in range(k + 1, d))
        r = R[k, k]
        lim = max(rest, 0.0) ** 0.5 / r
        centre = -s / r
        for xk in range(int(np.ceil(centre - lim - 1e-9)), int(np.floor(centre + lim + 1e-9)) + 1):
            x[k] = xk
            t = r * xk + s
            rec(k - 1, rest - t * t)
        x[k] = 0

    rec(d - 1, n + 1e-9)
    return out


def _row_basis(rows: list[list[int]]) -> list[list[int]]:
    """a Z-basis of the lattice spanned by integer rows (echelon by gcd steps)"""
    M = [list(r) for r in rows if any(r)]
    basis = []
    ncol = len(rows[0])
    for col in range(ncol):
        piv = [r for r in M if r[col] != 0]
        rest = [r for r in M if r[col] == 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col]))
            p = piv[0]
            new = [p]
            for r in piv[1:]:
                q = r[col] // p[col]
                r2 = [a - q * b for a, b in zip(r, p)]
                (new if r2[col] != 0 else rest).append(r2)
            piv = new
        if piv:
            basis.append(piv[0])
        M = [r for r in rest if any(r)]
    return basis


def _egcd(a: int, b: int) -> tuple[int, int, int]:
    """(s, t, g) with s a + t b = g = gcd(a, b) >= 0"""
    if b == 0:
        return (1 if a >= 0 else -1), 0, abs(a)
    s, t, g = _egcd(b, a % b)
    return t, s - (a // b) * t, g


def _solve_one(r: Sequence[int]) -> list[int]:
    """integer y with r . y = gcd(r)"""
    coef = [0] * len(r)
    g = 0
    for i, a in enumerate(r):
        s, t, g2 = _egcd(g, int(a))
        coef = [s * c for c in coef]
        coef[i] += t
        g = g2
    assert sum(int(a) * b for a, b in zip(r, coef)) == g
    return coef


# ---------------------------------------------------------------------------------------------- E10's lattice

def e10_cartan() -> IntArray:
    return np.array(en.cartan(10), dtype=np.int64)


def e9_null_root() -> IntArray:
    """delta: the null vector of E9's Cartan matrix with coefficient 1 on its last node (theta + a_9)"""
    ns = sp.Matrix(en.cartan(9)).nullspace()
    assert len(ns) == 1
    v = ns[0] / ns[0][8]
    return np.array([int(x) for x in v], dtype=np.int64)


def e8_plus_u_basis() -> IntArray:
    """columns a_1..a_8, delta, a_10 in E10's simple roots: E8 + U"""
    B = np.eye(10, dtype=np.int64)
    B[:, 8] = np.append(e9_null_root(), 0)
    return B


def e10_reflection(i: int) -> IntArray:
    C = e10_cartan()
    S = np.eye(10, dtype=np.int64)
    S[i, :] -= C[i, :]
    return S


def word_matrix(word: Sequence[int]) -> IntArray:
    M = np.eye(10, dtype=np.int64)
    for i in word:
        M = M @ e10_reflection(i)
    return M


@lru_cache(maxsize=1)
def _weyl_vector() -> IntArray:
    """rho with rho . a_i = 1 for every i: C^-1 (1, ..., 1), integral (det C = -1), time-like"""
    Ci = sp.Matrix(en.cartan(10)).inv()
    return freeze(np.array([int(x) for x in Ci * sp.ones(10, 1)], dtype=np.int64))


def keeps_future_cone(X: IntArray) -> bool:
    C, rho = e10_cartan(), _weyl_vector()
    assert int(rho @ C @ rho) < 0
    return int((X @ rho) @ C @ rho) < 0


def e10_word(X: IntArray, cap: int = 100000) -> list[int]:
    """reflect X rho back into the chamber {y : y . a_i >= 0}; X = s_(i1) ... s_(ik) for the reflections used"""
    C, rho = e10_cartan(), _weyl_vector()
    y = X @ rho
    used: list[int] = []
    while len(used) < cap:
        p = C @ y
        bad = [i for i in range(10) if p[i] < 0]
        if not bad:
            break
        y = e10_reflection(bad[0]) @ y
        used.append(bad[0])
    assert (y == rho).all()
    return used


def matrix_order(M: IntArray) -> int:
    return _matrix_order(np.asarray(M, dtype=np.int64))


# ---------------------------------------------------------------------------------------------- the embedding

@dataclass(frozen=True)
class Embedding:
    lattice: IntArray            # 10 x 8: L's basis in E10's simple roots
    complement: IntArray         # 10 x 2: K's basis


def _isotropic(G: IntArray, box: int = 1) -> IntArray:
    """a primitive x != 0 with x^T G x = 0, entries in [-box, box], the first in itertools' order"""
    d = G.shape[0]
    X = np.array(list(itertools.product(range(-box, box + 1), repeat=d)), dtype=np.int64)
    q = np.einsum("ni,ij,nj->n", X, G, X)
    for x in X[(q == 0) & (np.abs(X).sum(axis=1) > 0)]:
        if np.gcd.reduce(np.abs(x)) == 1:
            return x
    return _isotropic(G, box + 1)


def _match_e8(Gs: IntArray) -> list[int]:
    """an order of eight simple roots whose Gram is en.cartan(8)"""
    target = np.array(en.cartan(8), dtype=np.int64)
    deg = [int((Gs[i] == -1).sum()) for i in range(8)]
    tdeg = [int((target[i] == -1).sum()) for i in range(8)]
    for perm in itertools.permutations(range(8)):
        if any(deg[perm[k]] != tdeg[k] for k in range(8)):
            continue
        if (Gs[np.ix_(perm, perm)] == target).all():
            return list(perm)
    raise AssertionError("not E8's diagram")


def _as_int(M: sp.Matrix) -> IntArray:
    assert all(x.is_integer for x in M), "not integral"
    return np.array([[int(M[i, j]) for j in range(M.cols)] for i in range(M.rows)], dtype=np.int64)


@lru_cache(maxsize=None)
def _embedding(labels: tuple[int, ...]) -> Embedding:
    G = trace_gram(labels)
    n = abs(det(G))
    forms = even_binary_forms(n)
    assert len(forms) == 1
    K = np.array(forms[0], dtype=np.int64)
    d = G.shape[0]
    # the glue: g_L + k g_K, isotropic in A_L + A_K
    gL, qL = _dual_generator(_inverse(G), n)
    gK, qK = _dual_generator(_inverse(K), n)
    k = next(k for k in range(1, n) if (k * k * qK + qL) % 2 == 0)
    glue = gL + [k * x for x in gK]
    GN0 = sp.Matrix(np.block([[G, np.zeros((d, 2), dtype=np.int64)], [np.zeros((2, d), dtype=np.int64), K]]).tolist())
    rows = [[n * int(i == j) for j in range(d + 2)] for i in range(d + 2)] + [[int(n * x) for x in glue]]
    BN = sp.Matrix(_row_basis(rows)).T / n                    # columns: N's basis in L + K coordinates
    GN = _as_int(BN.T * GN0 * BN)
    assert abs(det(GN)) == 1 and is_even(GN)
    BNi = BN.inv()

    def in_N(v: Sequence[int]) -> IntArray:
        return _as_int(BNi * sp.Matrix(list(v)))[:, 0]

    # an isotropic vector of L, primitive in N, and its hyperbolic partner
    e = in_N(list(_isotropic(G)) + [0, 0])
    e = e // np.gcd.reduce(np.abs(e))
    y = np.array(_solve_one([int(a) for a in GN @ e]), dtype=np.int64)
    f = y - (int(y @ GN @ y) // 2) * e
    assert int(e @ GN @ e) == 0 and int(f @ GN @ f) == 0 and int(e @ GN @ f) == 1
    # U-perp: the projection x -> x - (x.f) e - (x.e) f of N's basis; its 240 roots; a simple system
    P = [[int(c) for c in (x - int(x @ GN @ f) * e - int(x @ GN @ e) * f)] for x in np.eye(d + 2, dtype=np.int64)]
    Ub = np.array(_row_basis(P), dtype=np.int64).T
    assert Ub.shape == (d + 2, 8)
    GU = Ub.T @ GN @ Ub
    assert det(GU) == 1 and signature(GU) == (8, 0, 0)
    roots = [np.array(r, dtype=np.int64) for r in vectors_of_norm(GU, 2)]
    assert len(roots) == ROOT_COUNT
    t = np.array([3 ** j for j in range(8)], dtype=np.int64)  # number: any functional nonzero on the roots will do
    lin = [int(r @ GU @ t) for r in roots]
    assert all(v != 0 for v in lin)
    pos = [r for r, v in zip(roots, lin) if v > 0]
    posset = {tuple(r) for r in pos}
    simple = [r for r in pos if not any(tuple(r - s) in posset for s in pos)]
    assert len(simple) == 8
    Gs = np.array([[int(a @ GU @ b) for b in simple] for a in simple], dtype=np.int64)
    order = _match_e8(Gs)
    MN = np.column_stack([Ub @ simple[i] for i in order] + [e, f])     # N's basis E8 + U
    assert abs(det(MN)) == 1
    d10 = np.append(e9_null_root(), 0)
    a10 = np.eye(10, dtype=np.int64)[9]
    ME = np.column_stack([np.eye(10, dtype=np.int64)[j] for j in range(8)] + [d10, -a10 - d10])
    assert (ME.T @ e10_cartan() @ ME == MN.T @ GN @ MN).all()
    T = _as_int(sp.Matrix(ME.tolist()) * sp.Matrix(MN.tolist()).inv())  # N -> E10's simple roots
    M = np.column_stack([T @ in_N([int(i == j) for i in range(d + 2)]) for j in range(d + 2)])
    return Embedding(lattice=M[:, :d], complement=M[:, d:])


def embedding_in_e10(labels: Sequence[int]) -> Embedding:
    return _embedding(tuple(labels))


def extend_to_e10(s: IntArray, emb: Embedding) -> IntArray:
    """s on L, +-1 on K (the sign that keeps the glue), in E10's simple roots"""
    M = sp.Matrix(np.hstack([emb.lattice, emb.complement]).tolist())
    Mi = M.inv()
    for eps in (1, -1):
        X = sp.zeros(10, 10)
        X[:8, :8] = sp.Matrix(s.tolist())
        X[8:, 8:] = eps * sp.eye(2)
        Y = M * X * Mi
        if all(x.is_integer for x in Y):
            return _as_int(Y)
    raise AssertionError("does not extend")


# ---------------------------------------------------------------------------------------------- the boundary

def ring_tiles(labels: Sequence[int], layers: int) -> list[IntArray]:
    """the rings of vertex completion from one tile (as bulk.honeycomb_rings), as arrays of group elements"""
    R, gens = bulk.coxeter_generators(labels)
    r = len(labels) + 1
    last = r - 1
    Hreps = bulk._coset_reps(R, gens, range(r - 1), 0)
    Kreps = bulk._coset_reps(R, gens, range(1, r), last)
    frontier = bulk._identity(R, r)[None]
    tiles = set(bulk._keys(frontier, last))
    patch_vertices: set[bytes] = set()
    rings = []
    for _ in range(layers):
        V = R.matmul(frontier[:, None], Hreps[None]).reshape(-1, r, r, R.D)
        new_vertices = []
        for key, v in zip(bulk._keys(V, 0), V):
            if key not in patch_vertices:
                patch_vertices.add(key)
                new_vertices.append(v)
        C = R.matmul(np.stack(new_vertices)[:, None], Kreps[None]).reshape(-1, r, r, R.D)
        new: dict[bytes, IntArray] = {}
        for key, c in zip(bulk._keys(C, last), C):
            if key not in tiles and key not in new:
                new[key] = c
        tiles.update(new)
        frontier = np.stack(list(new.values()))
        rings.append(frontier)
    return rings


def _word(labels: Sequence[int], word: Sequence[int]) -> tuple[bulk.Ring, IntArray]:
    R, gens = bulk.coxeter_generators(labels)
    g = bulk._identity(R, len(labels) + 1)
    for i in word:
        g = R.matmul(g, gens[i])
    return R, g


def ring_kept_by(labels: Sequence[int], rings: list[IntArray], word: Sequence[int]) -> bool:
    """the element (product of the generators in word), acting on the left, keeps the seed tile and every ring"""
    R, g = _word(labels, word)
    last = len(labels)
    seed = bulk._identity(R, last + 1)[None]
    if bulk._keys(R.matmul(g[None], seed), last) != bulk._keys(seed, last):
        return False
    for ring in rings:
        if set(bulk._keys(R.matmul(g[None], ring), last)) != set(bulk._keys(ring, last)):
            return False
    return True


def group_word_order(labels: Sequence[int], word: Sequence[int], cap: int = 1000) -> int:
    R, g = _word(labels, word)
    one = bulk._identity(R, len(labels) + 1)
    h = g
    for k in range(1, cap):
        if (h == one).all():
            return k
        h = R.matmul(h, g)
    raise AssertionError("order beyond cap")


def icosahedral_axes() -> dict[int, int]:
    """the rotation axes of [3,5] by order: rotations (det +1) counted by order, phi(k) rotations of order k an axis"""
    R, gens = bulk.coxeter_generators((3, 5))
    c5 = bulk.two_cos(5)
    elems = bulk._closure(R, gens)
    one = bulk._identity(R, 3)
    counts: dict[int, int] = {}
    for g in elems:
        if np.linalg.det(g[..., 0] + c5 * g[..., 1]) < 0:       # the ring Z[phi], basis (1, phi), read at phi
            continue
        k, h = 1, g
        while not (h == one).all():
            h, k = R.matmul(h, g), k + 1
        if k > 1:
            counts[k] = counts.get(k, 0) + 1
    totient = {k: sum(1 for j in range(1, k + 1) if gcd(j, k) == 1) for k in counts}
    return {k: v // totient[k] for k, v in sorted(counts.items(), reverse=True)}


@lru_cache(maxsize=None)
def ring_counts_from_bulk(labels: tuple[int, ...], layers: int) -> tuple[int, ...]:
    return tuple(sum(r.values()) for r in bulk.honeycomb_rings(labels, layers))
