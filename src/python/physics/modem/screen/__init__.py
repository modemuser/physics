"""The modem's screen: tick eigenspaces, symmetric sums Sigma and Lambda, nine-cells, Pi5/round to E12 links, and the 5-fold quasicrystal.

Implements runs 2246-2254 as exact Fraction/integer algebra where rational, and numpy float64 only where sqrt(5) enters
(always cross-checked against K^2 = 5 P_5 in rationals).

Records cited:
    CRY-1676  the day's five chi (sum = -b, mutual inner product +1)
    CRY-1836  Phi_5 intertwiner and Pi_5 : E8 -> M = span_Z(n_1..n_4)
    BOT-269   counting half of Landauer's principle (merging k states requires log2 k tape entries)
    CRY-1376  Landauer's energy per bit, the observer's reading (temperature named there, not here)
    ONE-001 cells on E8's lattice, nine-cells S_a and S_b, five chi as edges
    ONE-004 E8 = A4^still + A4 with glue Z/5Z, cut-and-project onto V_(5,1), inflation Sigma, Pisano periods
    ONE-005 Lambda = w^2 + w^-2 - I and Pi_5 o Lambda = A_round o Pi_5 with {4, 4, 4} covariance
    ONE-012 E8 / Lambda E8 = Z/2 x Z/2, M / A_round M, nine-cell A3 tetrahedron corners in all 4 cosets
    ONE-015 two-way modem (split/lift), fibre counting, odd half D = w - w^-1, phase-window heat reading
"""
from __future__ import annotations

import itertools
import math
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.cache import freeze, tick_cache
from physics.math.e8 import CARTAN, ROOTS, exact_inverse, inner
from physics.machine.tick import DAY, tick_matrix
from physics.modem.day_sums import day_vector

from physics.math import alphabet
from physics.math.counts import RANK, ROOT_COUNT
from physics.math.e8 import turns
from physics.modem import readout
from physics.modem import day_sums

BORROWED_LAWS: tuple[str, ...] = ()


def _order() -> tuple[int, ...]:
    return tuple(int(x) for x in config.get("reflection_order"))

U2: tuple[int, ...] = (1, 2, 2, 3, 2, 2, 1, 1)
PHI: float = alphabet.phi()          # the golden ratio, forced (no setting): 2 cos(turn/10)
LINKS: tuple[tuple[int, int, int, int], ...] = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
)
M_GRAM: tuple[tuple[int, int, int, int], ...] = (
    (0, -1, -1, -1),
    (-1, 0, -1, -1),
    (-1, -1, 0, -1),
    (-1, -1, -1, 0),
)
G5: tuple[tuple[int, int, int, int], ...] = (
    (0, 0, 1, 1),
    (1, 0, 0, 1),
    (0, 1, 0, 1),
    (0, 0, 0, -1),
)
A_ROUND: tuple[tuple[int, int, int, int], ...] = (
    (-1, 1, 1, 0),
    (1, -1, 1, 0),
    (1, 1, -1, 0),
    (0, 0, 0, 1),
)
S2_TAU: tuple[tuple[int, int, int], ...] = (
    (1, 1, 1),
    (1, -1, -1),
    (-1, 1, -1),
    (-1, -1, 1),
)


# ---- Exact linear algebra helpers (Fraction / integer, no external deps) ------------------------

def _mat_mul(A: Sequence[Sequence[Any]], B: Sequence[Sequence[Any]]) -> list[list[Fraction]]:
    m, k_len, n = len(A), len(B), len(B[0])
    return [
        [sum((Fraction(A[i][k]) * Fraction(B[k][j]) for k in range(k_len)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def _mat_mul_int(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> list[list[int]]:
    m, k_len, n = len(A), len(B), len(B[0])
    return [
        [sum(int(A[i][k]) * int(B[k][j]) for k in range(k_len)) for j in range(n)]
        for i in range(m)
    ]


def _mat_vec(A: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> tuple[Fraction, ...]:
    out = [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]
    return tuple(out)


mat_vec = _mat_vec


def _mat_T(A: Sequence[Sequence[Any]]) -> list[list[Any]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def _to_frac_mat(A: Sequence[Sequence[Any]]) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(tuple(Fraction(x) for x in row) for row in A)


def _to_int_mat(A: Sequence[Sequence[Any]]) -> tuple[tuple[int, ...], ...]:
    rows: list[tuple[int, ...]] = []
    for row in A:
        irow: list[int] = []
        for x in row:
            fx = Fraction(x)
            if fx.denominator != 1:
                raise ValueError(f"Expected integer matrix entry, got {fx}")
            irow.append(int(fx.numerator))
        rows.append(tuple(irow))
    return tuple(rows)


def matrix_det(M: Sequence[Sequence[Any]]) -> Fraction:
    """Exact determinant over Fraction by bare Gaussian elimination."""
    n = len(M)
    a_mat = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if a_mat[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            a_mat[c], a_mat[piv] = a_mat[piv], a_mat[c]
            det = -det
        pv = a_mat[c][c]
        det *= pv
        for r in range(c + 1, n):
            if a_mat[r][c] != 0:
                fac = a_mat[r][c] / pv
                for j in range(c, n):
                    a_mat[r][j] -= fac * a_mat[c][j]
    return det


def smith_normal_form(M: Sequence[Sequence[int]]) -> tuple[int, ...]:
    """Exact integer Smith normal form invariant factors (d_1 | d_2 | ... | d_k)."""
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[int(M[i][j]) for j in range(n)] for i in range(m)]
    k = 0
    limit = min(m, n)
    while k < limit:
        best = None
        bi = bj = k
        for i in range(k, m):
            for j in range(k, n):
                v = abs(A[i][j])
                if v != 0 and (best is None or v < best):
                    best = v
                    bi, bj = i, j
        if best is None:
            break
        if bi != k:
            A[k], A[bi] = A[bi], A[k]
        if bj != k:
            for i in range(m):
                A[i][k], A[i][bj] = A[i][bj], A[i][k]
        if A[k][k] < 0:
            A[k] = [-x for x in A[k]]
        piv = A[k][k]
        changed = False
        for i in range(k + 1, m):
            if A[i][k] != 0:
                q = A[i][k] // piv
                for j in range(k, n):
                    A[i][j] -= q * A[k][j]
                if A[i][k] != 0:
                    changed = True
        if changed:
            continue
        for j in range(k + 1, n):
            if A[k][j] != 0:
                q = A[k][j] // piv
                for i in range(k, m):
                    A[i][j] -= q * A[i][k]
                if A[k][j] != 0:
                    changed = True
        if changed:
            continue
        bad = None
        for i in range(k + 1, m):
            for j in range(k + 1, n):
                if A[i][j] % piv != 0:
                    bad = i
                    break
            if bad is not None:
                break
        if bad is not None:
            for j in range(k, n):
                A[k][j] += A[bad][j]
            continue
        k += 1
    return tuple(A[i][i] for i in range(limit))


# ---- 1. Tick powers, eigenspace projectors, K, and V_(5,1) / V_(5,2) planes ---------------------

@lru_cache(maxsize=8)
def _tick_powers_for(order: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], ...], ...]:
    w = [[int(x) for x in row] for row in tick_matrix(order)]
    eye = [[1 if i == j else 0 for j in range(RANK)] for i in range(RANK)]
    pows = [eye]
    for _ in range(29):
        pows.append(_mat_mul_int(w, pows[-1]))
    return tuple(tuple(tuple(r) for r in M) for M in pows)


def tick_powers() -> tuple[tuple[tuple[int, ...], ...], ...]:
    """Exact powers w^0 .. w^29 (w^30 = I) of the tick matrix on R^8 (order from config)."""
    return _tick_powers_for(_order())


def _tick_projector(coef_fn: Callable[[int], int], order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    pows = _tick_powers_for(order)
    out = [[Fraction(0) for _ in range(RANK)] for _ in range(RANK)]
    for t in range(DAY):
        w = Fraction(coef_fn(t), DAY)
        if w == 0:
            continue
        mt = pows[t]
        for i in range(RANK):
            for j in range(RANK):
                out[i][j] += w * mt[i][j]
    return tuple(tuple(r) for r in out)


def _coef_one(_t: int) -> int:
    return 1


def _coef_alt(t: int) -> int:
    return 1 if t % 2 == 0 else -1


def _coef_tri(t: int) -> int:
    return 2 if t % 3 == 0 else -1


def _coef_five(t: int) -> int:
    return 4 if t % 5 == 0 else -1


@lru_cache(maxsize=8)
def _P1_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    return _tick_projector(_coef_one, order)


def P1() -> tuple[tuple[Fraction, ...], ...]:
    """Orthogonal projector onto the 1D day-vector line b = span_R(day_vector)."""
    return _P1_for(_order())


@lru_cache(maxsize=8)
def _P2_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    return _tick_projector(_coef_alt, order)


def P2() -> tuple[tuple[Fraction, ...], ...]:
    """Orthogonal projector onto the 1D alternating line u2 (w u2 = -u2)."""
    return _P2_for(_order())


@lru_cache(maxsize=8)
def _P3_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    return _tick_projector(_coef_tri, order)


def P3() -> tuple[tuple[Fraction, ...], ...]:
    """Orthogonal projector onto the 2D three-fold clock plane V_3."""
    return _P3_for(_order())


@lru_cache(maxsize=8)
def _P5_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    return _tick_projector(_coef_five, order)


def P5() -> tuple[tuple[Fraction, ...], ...]:
    """Orthogonal projector onto the 4D five-fold subspace V_5."""
    return _P5_for(_order())


@lru_cache(maxsize=8)
def _PV4_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    p1, p2, p3 = _P1_for(order), _P2_for(order), _P3_for(order)
    return tuple(
        tuple(p1[i][j] + p2[i][j] + p3[i][j] for j in range(RANK))
        for i in range(RANK)
    )


def PV4() -> tuple[tuple[Fraction, ...], ...]:
    """Orthogonal projector P1 + P2 + P3 onto V_4 = V_5^perp."""
    return _PV4_for(_order())


@lru_cache(maxsize=8)
def _K_operator_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    pows = _tick_powers_for(order)
    w = pows[1]
    winv = pows[29]
    comb = [
        [Fraction(2 * (w[i][j] + winv[i][j]) + (1 if i == j else 0)) for j in range(RANK)]
        for i in range(RANK)
    ]
    return _to_frac_mat(_mat_mul(comb, _P5_for(order)))


def K_operator() -> tuple[tuple[Fraction, ...], ...]:
    """Exact rational operator K = (2(w + w^-1) + I) P5 with K^2 = 5 P5."""
    return _K_operator_for(_order())


def check_K_squared() -> bool:
    """Verify K^2 == 5 * P5 in exact Fraction arithmetic."""
    K = K_operator()
    K2 = _mat_mul(K, K)
    p5 = P5()
    return all(K2[i][j] == 5 * p5[i][j] for i in range(RANK) for j in range(RANK))


def P5_plus() -> np.ndarray:
    """Projector (P5 + K / sqrt(5)) / 2 onto the 72-degree screen plane V_(5,1) [ONE-004]."""
    assert check_K_squared()
    p5 = np.array([[float(x) for x in r] for r in P5()], dtype=np.float64)
    k5 = np.array([[float(x) for x in r] for r in K_operator()], dtype=np.float64)
    return 0.5 * (p5 + k5 / (2 * alphabet.phi() - 1))


def P5_minus() -> np.ndarray:
    """Projector (P5 - K / sqrt(5)) / 2 onto the 144-degree window plane V_(5,2) [ONE-004]."""
    assert check_K_squared()
    p5 = np.array([[float(x) for x in r] for r in P5()], dtype=np.float64)
    k5 = np.array([[float(x) for x in r] for r in K_operator()], dtype=np.float64)
    return 0.5 * (p5 - k5 / (2 * alphabet.phi() - 1))


def P5_planes() -> tuple[np.ndarray, np.ndarray]:
    """Pair (P5_plus, P5_minus) splitting V_5 into the 72-degree and 144-degree eigenplanes."""
    return P5_plus(), P5_minus()


# ---- 2. Symmetric sums Sigma and Lambda ---------------------------------------------------------

@lru_cache(maxsize=8)
def _sigma_matrix_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    pows = _tick_powers_for(order)
    I, w, winv = pows[0], pows[1], pows[29]
    return tuple(
        tuple(int(I[i][j] + w[i][j] + winv[i][j]) for j in range(RANK))
        for i in range(RANK)
    )


def sigma_matrix() -> tuple[tuple[int, ...], ...]:
    """Integer one-tick symmetric sum Sigma = I + w + w^-1 on E8 [ONE-004, ONE-012]."""
    return _sigma_matrix_for(_order())


@lru_cache(maxsize=8)
def _lambda_matrix_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    pows = _tick_powers_for(order)
    I, W2, Winv2 = pows[0], pows[2], pows[28]
    return tuple(
        tuple(int(W2[i][j] + Winv2[i][j] - I[i][j]) for j in range(RANK))
        for i in range(RANK)
    )


def lambda_matrix() -> tuple[tuple[int, ...], ...]:
    """Integer two-tick symmetric sum Lambda = w^2 + w^-2 - I = Sigma^2 - 2 Sigma - 2 I, det 4 [ONE-005, ONE-012]."""
    return _lambda_matrix_for(_order())


def sigma_action(v: Sequence[int]) -> tuple[int, ...]:
    """Apply Sigma = I + w + w^-1 to an 8D root-lattice vector."""
    S = sigma_matrix()
    return tuple(sum(S[i][j] * int(v[j]) for j in range(RANK)) for i in range(RANK))


def lambda_action(v: Sequence[int]) -> tuple[int, ...]:
    """Apply Lambda = w^2 + w^-2 - I to an 8D root-lattice vector."""
    L = lambda_matrix()
    return tuple(sum(L[i][j] * int(v[j]) for j in range(RANK)) for i in range(RANK))


def eigenvalues_on_parts() -> dict[str, dict[str, Any]]:
    """Eigenvalues of Sigma and Lambda on the five orthogonal eigenspaces of w [ONE-012].

    Verifies Sigma * P_i = lambda_i * P_i and Lambda * P_i = mu_i * P_i exactly (with K = sqrt(5)(P5+ - P5-)).
    """
    S = _to_frac_mat(sigma_matrix())
    L = _to_frac_mat(lambda_matrix())
    p1, p2, p3, p5 = P1(), P2(), P3(), P5()
    K = K_operator()
    assert _mat_mul(S, p1) == [[3 * p1[i][j] for j in range(RANK)] for i in range(RANK)]
    assert _mat_mul(L, p1) == [[p1[i][j] for j in range(RANK)] for i in range(RANK)]
    assert _mat_mul(S, p2) == [[-p2[i][j] for j in range(RANK)] for i in range(RANK)]
    assert _mat_mul(L, p2) == [[p2[i][j] for j in range(RANK)] for i in range(RANK)]
    assert _mat_mul(S, p3) == [[Fraction(0) for _ in range(RANK)] for _ in range(RANK)]
    assert _mat_mul(L, p3) == [[-2 * p3[i][j] for j in range(RANK)] for i in range(RANK)]
    # Exact algebraic check on V_5: Sigma P_5 = (P_5 + K)/2 and Lambda P_5 = (-3 P_5 - K)/2
    # Since K = sqrt(5) on V_(5,1) and -sqrt(5) on V_(5,2), this gives phi, -1/phi and -phi^2, -1/phi^2.
    SP5 = _mat_mul(S, p5)
    LP5 = _mat_mul(L, p5)
    assert all(2 * SP5[i][j] == p5[i][j] + K[i][j] for i in range(RANK) for j in range(RANK))
    assert all(2 * LP5[i][j] == -3 * p5[i][j] - K[i][j] for i in range(RANK) for j in range(RANK))
    return {
        "b": {"dim": 1, "sigma": Fraction(3), "lambda": Fraction(1)},
        "u2": {"dim": 1, "sigma": Fraction(-1), "lambda": Fraction(1)},
        "V3": {"dim": 2, "sigma": Fraction(0), "lambda": Fraction(-2)},
        "V(5,1)": {"dim": 2, "sigma": PHI, "lambda": -(PHI * PHI)},
        "V(5,2)": {"dim": 2, "sigma": -1.0 / PHI, "lambda": -1.0 / (PHI * PHI)},
    }


# ---- 3. Cells, nine-cells S_a and S_b, and the five chi ----------------------------------------

def is_cell(points: Sequence[Sequence[int]]) -> bool:
    """Return True iff every pair of distinct points has E8 squared distance 2 and all points are distinct [ONE-001]."""
    pts = [tuple(int(x) for x in p) for p in points]
    n = len(pts)
    if len(set(pts)) != n:
        return False
    for i in range(n):
        pi = pts[i]
        for j in range(i + 1, n):
            pj = pts[j]
            diff = tuple(pi[k] - pj[k] for k in range(RANK))
            if inner(diff, diff) != 2:
                return False
    return True


@lru_cache(maxsize=8)
def _five_chi_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    b = tuple(int(x) for x in day_vector(order))
    w = np.array(tick_matrix(order), dtype=np.int64)
    cands = [r for r in ROOTS if inner(r, b) == -6]
    for comb in itertools.combinations(cands, 5):
        if tuple(sum(comb[a][k] for a in range(5)) for k in range(RANK)) != tuple(-x for x in b):
            continue
        if all(inner(comb[i], comb[j]) == 1 for i in range(5) for j in range(i + 1, 5)):
            ordered = [comb[0]]
            for _ in range(4):
                ordered.append(tuple(int(x) for x in (w @ np.array(ordered[-1], dtype=np.int64))))
            assert set(ordered) == set(comb)
            assert tuple(int(x) for x in (w @ np.array(ordered[-1], dtype=np.int64))) == ordered[0]
            return tuple(ordered)
    raise RuntimeError("Could not locate five_chi in ROOTS")


def five_chi() -> tuple[tuple[int, ...], ...]:
    """The tick's ordered five chi roots (sum = -b, mutual inner products +1, w chi_k = chi_{(k+1)%5}) [CRY-1676, ONE-001]."""
    return _five_chi_for(_order())


@lru_cache(maxsize=8)
def _nine_cells_for(order: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    chi = _five_chi_for(order)
    chi_set = set(chi)
    w_mat = np.array(tick_matrix(order), dtype=np.int64)
    join = [r for r in ROOTS if r not in chi_set and all(inner(r, h) == 1 for h in chi)]
    assert len(join) == 6
    three_a_set = [r for r in join if inner(r, U2) == -1]
    three_b_set = [r for r in join if inner(r, U2) == 1]
    assert len(three_a_set) == 3 and len(three_b_set) == 3
    a0 = min(three_a_set)
    def _step_fn(v: Sequence[int]) -> tuple[int, ...]:
        return tuple(int(x) for x in (w_mat @ np.array(v, dtype=np.int64)))
    b0 = _step_fn(a0)
    a1 = _step_fn(b0)
    b1 = _step_fn(a1)
    a2 = _step_fn(b1)
    b2 = _step_fn(a2)
    assert _step_fn(b2) == a0
    origin = (0,) * RANK
    S_a = (origin,) + chi + (a0, a1, a2)
    S_b = (origin,) + chi + (b0, b1, b2)
    assert is_cell(S_a) and is_cell(S_b)
    return S_a, S_b


def nine_cells() -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    """Return (S_a, S_b): the two nine-cells containing origin and the five chi, swapped by w [ONE-001].

    Each nine-cell is ordered [p0, h1..h5, a1..a3] where p0 = 0, h1..h5 = five_chi(), and a_k / b_k follow
    the 6-cycle w(a_0) = b_0, w(b_0) = a_1, w(a_1) = b_1, w(b_1) = a_2, w(a_2) = b_2, w(b_2) = a_0.
    """
    return _nine_cells_for(_order())


def nine_cell_edges(cell: Sequence[Sequence[int]]) -> list[tuple[int, ...]]:
    """The 72 directed root edges p_j - p_i (i != j) of a nine-cell [ONE-001]."""
    pts = [tuple(int(x) for x in p) for p in cell]
    return [tuple(pts[j][k] - pts[i][k] for k in range(RANK)) for i in range(len(pts)) for j in range(len(pts)) if i != j]


def nine_cell_triangles(cell: Sequence[Sequence[int]]) -> list[tuple[int, ...]]:
    """The 168 signed barycentric triangle vectors +- (p_i + p_j + p_k - (sum p)/3) of a nine-cell [ONE-001]."""
    pts = [tuple(int(x) for x in p) for p in cell]
    s3 = tuple(sum(pts[m][k] for m in range(len(pts))) // 3 for k in range(RANK))
    out: list[tuple[int, ...]] = []
    for i, j, m in itertools.combinations(range(len(pts)), 3):
        v = tuple(pts[i][k] + pts[j][k] + pts[m][k] - s3[k] for k in range(RANK))
        out.append(v)
        out.append(tuple(-x for x in v))
    return out


@lru_cache(maxsize=8)
def _movers_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    p5 = _P5_for(order)
    return tuple(r for r in ROOTS if _mat_vec(p5, tuple(Fraction(x) for x in r)) == tuple(Fraction(x) for x in r))


def movers() -> tuple[tuple[int, ...], ...]:
    """The 20 E8 roots lying purely in V_5 (P5 r == r)."""
    return _movers_for(_order())


@lru_cache(maxsize=8)
def _still_roots_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    p5 = _P5_for(order)
    zero = (Fraction(0),) * RANK
    return tuple(r for r in ROOTS if _mat_vec(p5, tuple(Fraction(x) for x in r)) == zero)


def still_roots() -> tuple[tuple[int, ...], ...]:
    """The 20 E8 roots lying purely in V_4 = V_5^perp (P5 r == 0)."""
    return _still_roots_for(_order())


# ---- 4. Maps Pi5 and round = Pi5 o Lambda to E12's four null links -----------------------------

@lru_cache(maxsize=8)
def _v4_setup_for(order: tuple[int, ...]) -> tuple[tuple[tuple[Fraction, ...], ...], tuple[tuple[Fraction, ...], ...]]:
    """Return (BV4_8x4, Phi5_4x4) matching CRY-1836 and run 2246 for `order`."""
    p3 = _P3_for(order)
    a2_roots = [r for r in ROOTS if _mat_vec(p3, tuple(Fraction(x) for x in r)) == tuple(Fraction(x) for x in r)]
    w = tick_matrix(order)
    r1 = a2_roots[0]
    wr1 = tuple(int(x) for x in (w @ np.array(r1, dtype=np.int64)))
    other_r2 = next(r for r in a2_roots if inner(r, r1) == -1 and r != wr1)
    b = tuple(int(x) for x in day_vector(order))
    C8 = [[Fraction(int(CARTAN[i, j])) for j in range(RANK)] for i in range(RANK)]
    w_frac = [[Fraction(int(w[i, j])) for j in range(RANK)] for i in range(RANK)]

    for r2w in (wr1, other_r2):
        cols = [b, U2, r1, r2w]
        BV4 = [[Fraction(cols[j][i]) for j in range(4)] for i in range(RANK)]
        GV4 = _mat_mul(_mat_mul(_mat_T(BV4), C8), BV4)
        GV4_inv = exact_inverse(GV4)
        wbv4 = _mat_mul(w_frac, BV4)
        wv4 = _mat_mul(GV4_inv, _mat_mul(_mat_T(BV4), _mat_mul(C8, wbv4)))
        w0 = [Fraction(0), Fraction(0), Fraction(-2, 3), Fraction(-1, 3)]
        w1 = _mat_vec(wv4, w0)
        w2 = _mat_vec(wv4, w1)
        cfive = [
            [Fraction(1, 15) + x[0], x[1], x[2], x[3]] for x in (w0, w1, w2)
        ] + [
            [Fraction(-1, 10), Fraction(1, 2), Fraction(0), Fraction(0)],
            [Fraction(-1, 10), Fraction(-1, 2), Fraction(0), Fraction(0)],
        ]
        Phi5 = [
            [cfive[0][i], cfive[1][i], cfive[2][i], -cfive[3][i]]
            for i in range(4)
        ]
        V4_from_E8 = _mat_mul(GV4_inv, _mat_mul(_mat_T(BV4), C8))
        Pi5 = _mat_mul(exact_inverse(Phi5), V4_from_E8)
        if all(x.denominator == 1 for row in Pi5 for x in row):
            return freeze((BV4, Phi5))
    raise RuntimeError(f"Could not construct integer Pi5 intertwiner for reflection_order={order}")


@lru_cache(maxsize=8)
def _phi5_matrix_for(order: tuple[int, ...]) -> tuple[tuple[Fraction, ...], ...]:
    _, Phi5 = _v4_setup_for(order)
    return _to_frac_mat(Phi5)


def phi5_matrix() -> tuple[tuple[Fraction, ...], ...]:
    """The 4x4 rational intertwiner Phi_5 from link coordinates M to BV4 coordinates [CRY-1836]."""
    return _phi5_matrix_for(_order())


@lru_cache(maxsize=8)
def _pi5_matrix_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    BV4, Phi5 = _v4_setup_for(order)
    C8 = [[Fraction(int(CARTAN[i, j])) for j in range(RANK)] for i in range(RANK)]
    GV4 = _mat_mul(_mat_mul(_mat_T(BV4), C8), BV4)
    V4_from_E8 = _mat_mul(exact_inverse(GV4), _mat_mul(_mat_T(BV4), C8))
    Pi5 = _mat_mul(exact_inverse(Phi5), V4_from_E8)
    return _to_int_mat(Pi5)


def pi5_matrix() -> tuple[tuple[int, ...], ...]:
    """The exact 4x8 integer matrix Pi_5 = Phi_5^-1 o P_V4 sending E8 to E12 null links M [CRY-1836, ONE-005]."""
    return _pi5_matrix_for(_order())


@lru_cache(maxsize=8)
def _round_matrix_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    M = _mat_mul_int(_pi5_matrix_for(order), _lambda_matrix_for(order))
    return tuple(tuple(r) for r in M)


def round_matrix() -> tuple[tuple[int, ...], ...]:
    """The exact 4x8 integer matrix round = Pi_5 o Lambda = A_round o Pi_5 [ONE-005]."""
    return _round_matrix_for(_order())


def pi5(v: Sequence[Any]) -> tuple[Any, ...]:
    """Project an 8D vector onto E12's four null link coordinates M = span_Z(n_1..n_4) via Pi_5 [CRY-1836]."""
    P = pi5_matrix()
    if all(isinstance(x, (int, np.integer)) for x in v):
        iv = [int(x) for x in v]
        return tuple(sum(P[i][j] * iv[j] for j in range(RANK)) for i in range(4))
    fv = [Fraction(x) for x in v]
    return tuple(sum((P[i][j] * fv[j] for j in range(RANK)), Fraction(0)) for i in range(4))


def round_map(v: Sequence[Any]) -> tuple[Any, ...]:
    """Project an 8D vector onto E12's four null link coordinates via round = Pi_5 o Lambda [ONE-005]."""
    R = round_matrix()
    if all(isinstance(x, (int, np.integer)) for x in v):
        iv = [int(x) for x in v]
        return tuple(sum(R[i][j] * iv[j] for j in range(RANK)) for i in range(4))
    fv = [Fraction(x) for x in v]
    return tuple(sum((R[i][j] * fv[j] for j in range(RANK)), Fraction(0)) for i in range(4))


def minkowski_norm(m: Sequence[Any]) -> int | Fraction:
    """Exact Minkowski squared norm m^T (I_4 - J_4) m = sum m_i^2 - (sum m_i)^2 on E12 links."""
    if all(isinstance(x, (int, np.integer)) for x in m):
        im = [int(x) for x in m]
        s_i = sum(im)
        return sum(x * x for x in im) - s_i * s_i
    fm = [Fraction(x) for x in m]
    s_f = sum(fm, Fraction(0))
    return sum((x * x for x in fm), Fraction(0)) - s_f * s_f


def causal_kind(m: Sequence[Any]) -> str:
    """Classify a link vector m into 'zero', 'null', 'time-like' (<0), or 'space-like' (>0)."""
    if all(x == 0 for x in m):
        return "zero"
    n = minkowski_norm(m)
    return "time-like" if n < 0 else "null" if n == 0 else "space-like"


def own_time(m: Sequence[Any]) -> int | Fraction:
    """Own time coordinate T = m_0 + m_1 + m_2 + m_3 along tau = (1, 1, 1, 1)."""
    if all(isinstance(x, (int, np.integer)) for x in m):
        return sum(int(x) for x in m)
    return sum((Fraction(x) for x in m), Fraction(0))


def space_tau(m: Sequence[Any]) -> tuple[Fraction, Fraction, Fraction]:
    """Orthonormal 3D spatial vector (1/2) S_2^T m in the rest frame of tau = (1, 1, 1, 1) [ONE-005]."""
    m0, m1, m2, m3 = (Fraction(x) for x in m)
    return (
        Fraction(m0 + m1 - m2 - m3, 2),
        Fraction(m0 - m1 + m2 - m3, 2),
        Fraction(m0 - m1 - m2 + m3, 2),
    )


def covariance_matrix(map_4x8: Sequence[Sequence[Any]]) -> tuple[tuple[Fraction, ...], ...]:
    """Exact 3x3 Frame (T) covariance S_tau M C_8^-1 M^T S_tau^T [ONE-005]."""
    S_tau_T = [[Fraction(S2_TAU[i][j], 2) for i in range(4)] for j in range(3)]  # 3 x 4
    SM = _mat_mul(S_tau_T, map_4x8)  # 3 x 8
    C8_inv = exact_inverse(CARTAN.tolist())
    cov = _mat_mul(_mat_mul(SM, C8_inv), _mat_T(SM))
    return _to_frac_mat(cov)


def round_coset(v: Sequence[int]) -> tuple[int, int]:
    """Coset representative in E8 / Lambda E8 = M / A_round M = Z/2 x Z/2 [ONE-012]."""
    m = pi5(v)
    return (int(m[0] - m[2]) % 2, int(m[1] - m[2]) % 2)


@tick_cache()
def tetrahedron_corners() -> tuple[tuple[int, ...], ...]:
    """Four corners (h1, a1, a2, a3) of the nine-cell's A3 tetrahedron in all 4 cosets of E8 / Lambda E8 [ONE-012]."""
    S_a, _ = nine_cells()
    # S_a = (p0, h1..h5, a1..a3)
    return (S_a[1], S_a[6], S_a[7], S_a[8])


# ---- 5. Quasicrystal cut-and-project, A4 inflation, and Pisano periods -------------------------

def _find_a4_simple(roots_sub: Sequence[tuple[int, ...]]) -> tuple[tuple[int, ...], ...]:
    """Find four roots inside an A4 root subset forming a linear A4 Dynkin chain."""
    for a in roots_sub:
        for b_r in [x for x in roots_sub if inner(a, x) == -1]:
            for c_r in [x for x in roots_sub if inner(a, x) == 0 and inner(b_r, x) == -1]:
                for d_r in [x for x in roots_sub if inner(a, x) == 0 and inner(b_r, x) == 0 and inner(c_r, x) == -1]:
                    return (a, b_r, c_r, d_r)
    raise RuntimeError("No A4 simple basis found in root subset")


@lru_cache(maxsize=8)
def _a4_basis_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    return _find_a4_simple(_movers_for(order))


def a4_basis() -> tuple[tuple[int, ...], ...]:
    """Four simple roots spanning A4 = E8 cap V_5 (movers, det 5) [ONE-004]."""
    return _a4_basis_for(_order())


@lru_cache(maxsize=8)
def _a4_still_basis_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    return _find_a4_simple(_still_roots_for(order))


def a4_still_basis() -> tuple[tuple[int, ...], ...]:
    """Four simple roots spanning A4^still = E8 cap V_4 (still roots, det 5) [ONE-004]."""
    return _a4_still_basis_for(_order())


@lru_cache(maxsize=8)
def _e8_glue_generator_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]:
    st = _a4_still_basis_for(order)
    mv = _a4_basis_for(order)
    cols = st + mv
    B8 = [[Fraction(cols[j][i]) for j in range(RANK)] for i in range(RANK)]
    B8_inv = exact_inverse(B8)
    for r in ROOTS:
        c = _mat_vec(B8_inv, tuple(Fraction(x) for x in r))
        if any(x.denominator == 5 for x in c):
            c_st = c[:4]
            c_a4 = c[4:]
            v_st = tuple(sum((c_st[j] * st[j][i] for j in range(4)), Fraction(0)) for i in range(RANK))
            n2 = sum((v_st[i] * int(CARTAN[i, j]) * v_st[j] for i in range(RANK) for j in range(RANK)), Fraction(0))
            if n2 == Fraction(4, 5):
                return r, c_st, c_a4
    raise RuntimeError("No glue generator found")


def e8_glue_generator() -> tuple[tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]:
    """Return (root, coords_still, coords_a4) generating E8 / (A4^still + A4) = Z/5Z [ONE-004]."""
    return _e8_glue_generator_for(_order())


@lru_cache(maxsize=8)
def _sigma_on_a4_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    B_a4 = [[Fraction(_a4_basis_for(order)[j][i]) for j in range(4)] for i in range(RANK)]
    C8 = [[Fraction(int(CARTAN[i, j])) for j in range(RANK)] for i in range(RANK)]
    G_a4 = _mat_mul(_mat_mul(_mat_T(B_a4), C8), B_a4)
    S_frac = _to_frac_mat(_sigma_matrix_for(order))
    SB = _mat_mul(S_frac, B_a4)
    M = _mat_mul(exact_inverse(G_a4), _mat_mul(_mat_T(B_a4), _mat_mul(C8, SB)))
    return _to_int_mat(M)


def sigma_on_a4() -> tuple[tuple[int, ...], ...]:
    """Exact 4x4 unimodular integer matrix of Sigma = I + w + w^-1 in the A4 basis [ONE-004]."""
    return _sigma_on_a4_for(_order())


@lru_cache(maxsize=8)
def _screen_basis_data_for(order: tuple[int, ...]) -> Mapping[str, Any]:
    """Orthonormal bases and exact-projection matrices for V_(5,1), V_(5,2), and V_4."""
    C8 = CARTAN.astype(np.float64)
    w = tick_matrix(order).astype(np.float64)
    p5_np = np.array([[float(x) for x in r] for r in _P5_for(order)], dtype=np.float64)
    k5_np = np.array([[float(x) for x in r] for r in _K_operator_for(order)], dtype=np.float64)
    P51 = 0.5 * (p5_np + k5_np / (2 * alphabet.phi() - 1))
    P52 = 0.5 * (p5_np - k5_np / (2 * alphabet.phi() - 1))
    B_a4 = np.array(_a4_basis_for(order), dtype=np.float64).T   # 8 x 4
    B_st = np.array(_a4_still_basis_for(order), dtype=np.float64).T  # 8 x 4

    def norm_e8(v: NDArray[np.float64]) -> NDArray[np.float64]:
        return v / math.sqrt(float(v @ C8 @ v))

    m0 = B_a4[:, 0]
    e1 = norm_e8(P51 @ m0)
    we1 = w @ e1
    e2 = norm_e8(we1 - float(we1 @ C8 @ e1) * e1)

    f1 = norm_e8(P52 @ m0)
    wf1 = w @ f1
    f2 = norm_e8(wf1 - float(wf1 @ C8 @ f1) * f1)

    G_st = B_st.T @ C8 @ B_st
    U_st = np.linalg.cholesky(G_st).T
    P51_8 = np.array([e1 @ C8, e2 @ C8], dtype=np.float64)
    P52_8 = np.array([f1 @ C8, f2 @ C8], dtype=np.float64)
    G_st_inv = np.linalg.inv(G_st)
    PV4_8 = U_st @ G_st_inv @ B_st.T @ C8

    M51_a4 = P51_8 @ B_a4
    M52_a4 = P52_8 @ B_a4
    return freeze({
        "e1": e1, "e2": e2, "f1": f1, "f2": f2,
        "P51_8": P51_8, "P52_8": P52_8, "PV4_8": PV4_8,
        "M51_a4": M51_a4, "M52_a4": M52_a4, "MV4_st": U_st,
        "G_a4": B_a4.T @ C8 @ B_a4, "G_st": G_st,
        "B_a4": B_a4, "B_st": B_st,
    })


def _screen_basis_data() -> Mapping[str, Any]:
    return _screen_basis_data_for(_order())


def project_screen(v: Sequence[float] | NDArray[Any]) -> tuple[float, float]:
    """Project an 8D vector onto the 72-degree screen plane V_(5,1) in orthonormal E8 coordinates [ONE-004]."""
    arr = np.asarray(v, dtype=np.float64)
    p = _screen_basis_data()["P51_8"] @ arr
    return float(p[0]), float(p[1])


def project_window(v: Sequence[float] | NDArray[Any]) -> tuple[tuple[float, float], tuple[float, float, float, float]]:
    """Project an 8D vector onto the complementary 6-space: (V_(5,2), V_4) orthonormal coordinates [ONE-004]."""
    arr = np.asarray(v, dtype=np.float64)
    d = _screen_basis_data()
    p52 = d["P52_8"] @ arr
    pv4 = d["PV4_8"] @ arr
    return (float(p52[0]), float(p52[1])), (float(pv4[0]), float(pv4[1]), float(pv4[2]), float(pv4[3]))


def _cholesky_upper(G: NDArray[np.float64]) -> NDArray[np.float64]:
    return np.linalg.cholesky(G).T


def _enumerate_shifted_a4(U: NDArray[np.float64], shift: NDArray[np.float64], r_max: float) -> NDArray[np.int64]:
    """Exhaustively enumerate all integer 4-tuples n with ||U (n + shift)|| <= r_max."""
    r2 = r_max * r_max + 1e-12
    pts: list[tuple[int, int, int, int]] = []
    u33 = U[3, 3]
    for n3 in range(math.ceil(-r_max / u33 - shift[3] - 1e-12), math.floor(r_max / u33 - shift[3] + 1e-12) + 1):
        c3 = n3 + shift[3]
        z3 = u33 * c3
        rem3 = r2 - z3 * z3
        if rem3 < -1e-12:
            continue
        rem3 = max(rem3, 0.0)
        s3 = math.sqrt(rem3)
        off2, u22 = U[2, 3] * c3, U[2, 2]
        for n2 in range(math.ceil((-s3 - off2) / u22 - shift[2] - 1e-12), math.floor((s3 - off2) / u22 - shift[2] + 1e-12) + 1):
            c2 = n2 + shift[2]
            z2 = off2 + u22 * c2
            rem2 = rem3 - z2 * z2
            if rem2 < -1e-12:
                continue
            rem2 = max(rem2, 0.0)
            s2 = math.sqrt(rem2)
            off1, u11 = U[1, 2] * c2 + U[1, 3] * c3, U[1, 1]
            for n1 in range(math.ceil((-s2 - off1) / u11 - shift[1] - 1e-12), math.floor((s2 - off1) / u11 - shift[1] + 1e-12) + 1):
                c1 = n1 + shift[1]
                z1 = off1 + u11 * c1
                rem1 = rem2 - z1 * z1
                if rem1 < -1e-12:
                    continue
                rem1 = max(rem1, 0.0)
                s1 = math.sqrt(rem1)
                off0, u00 = U[0, 1] * c1 + U[0, 2] * c2 + U[0, 3] * c3, U[0, 0]
                n0_min = math.ceil((-s1 - off0) / u00 - shift[0] - 1e-12)
                n0_max = math.floor((s1 - off0) / u00 - shift[0] + 1e-12)
                for n0 in range(n0_min, n0_max + 1):
                    pts.append((n0, n1, n2, n3))
    return np.array(pts, dtype=np.int64) if pts else np.zeros((0, 4), dtype=np.int64)


def _vstack_f64(chunks: list[NDArray[np.float64]], cols: int) -> NDArray[np.float64]:
    if not chunks:
        return np.zeros((0, cols), dtype=np.float64)
    total = sum(int(c.shape[0]) for c in chunks)
    out = np.zeros((total, cols), dtype=np.float64)
    pos = 0
    for c in chunks:
        n = int(c.shape[0])
        out[pos : pos + n, :] = c
        pos += n
    return out


def _vstack_i64(chunks: list[NDArray[np.int64]], cols: int) -> NDArray[np.int64]:
    if not chunks:
        return np.zeros((0, cols), dtype=np.int64)
    total = sum(int(c.shape[0]) for c in chunks)
    out = np.zeros((total, cols), dtype=np.int64)
    pos = 0
    for c in chunks:
        n = int(c.shape[0])
        out[pos : pos + n, :] = c
        pos += n
    return out


def cut_and_project(
    window: float | None = None,
    radius: float | None = None,
    only_a4: bool = False,
    shift_v52: Sequence[float] | None = None,
    shift_v4: Sequence[float] | None = None,
) -> dict[str, Any]:
    """Cut-and-project E8 onto the 72-degree screen V_(5,1) with spherical window |x_perp| <= window [ONE-004].

    Parameters:
        window: radius R_perp in the 6D perpendicular space V_4 + V_(5,2) (defaults to config.get('cut_and_project_window')).
        radius: maximum Euclidean radius in V_(5,1) (defaults to config.get('cut_and_project_radius')).
        only_a4: if True, keep only the k=0 sublattice A4 = E8 cap V_5 (ignoring V_4 layers except origin).
        shift_v52: optional 2-vector shift of the window center in V_(5,2).
        shift_v4: optional 4-vector shift of the window center in V_4.

    Returns dict with keys 'xy' (N x 2), 'perp52' (N x 2), 'e8_coords' (N x 8 int), 'coset' (N int in 0..4).
    """
    if window is None:
        window = float(config.get("cut_and_project_window"))
    if radius is None:
        radius = float(config.get("cut_and_project_radius"))
    d = _screen_basis_data()
    U_a4 = _cholesky_upper(d["G_a4"])
    U_st = _cholesky_upper(d["G_st"])
    M51_a4: NDArray[np.float64] = d["M51_a4"]
    M52_a4: NDArray[np.float64] = d["M52_a4"]
    MV4_st: NDArray[np.float64] = d["MV4_st"]
    B_a4_i = np.array(a4_basis(), dtype=np.int64)        # 4 x 8
    B_st_i = np.array(a4_still_basis(), dtype=np.int64)  # 4 x 8
    glue_root, c_st_f, c_a4_f = e8_glue_generator()
    glue_i = np.array(glue_root, dtype=np.int64)
    g_st_np = np.array([float(x) for x in c_st_f], dtype=np.float64)
    g_a4_np = np.array([float(x) for x in c_a4_f], dtype=np.float64)

    sv52 = np.zeros(2, dtype=np.float64) if shift_v52 is None else np.asarray(shift_v52, dtype=np.float64)
    sv4 = np.zeros(4, dtype=np.float64) if shift_v4 is None else np.asarray(shift_v4, dtype=np.float64)
    r_perp_sq = float(window) ** 2 + 1e-12
    r_scr_sq = float(radius) ** 2 + 1e-12
    r_v4_bound = float(window) + math.sqrt(float((sv4 * sv4).sum())) + 0.05

    k_list = [0] if only_a4 else [0, 1, 2, 3, 4]
    all_xy: list[NDArray[np.float64]] = []
    all_p52: list[NDArray[np.float64]] = []
    all_e8: list[NDArray[np.int64]] = []
    all_cos: list[int] = []
    for k in k_list:
        if only_a4:
            y_ints_k = np.zeros((1, 4), dtype=np.int64)
            d_v4_sq_k = np.array([float((sv4 * sv4).sum())], dtype=np.float64)
        else:
            y_ints = _enumerate_shifted_a4(U_st, k * g_st_np, r_v4_bound)
            if len(y_ints) == 0:
                continue
            y_c = y_ints.astype(np.float64) + k * g_st_np[None, :]
            y_v4 = y_c @ MV4_st.T
            diff_v4 = y_v4 - sv4[None, :]
            d_v4_sq: NDArray[np.float64] = (diff_v4 * diff_v4).sum(axis=1)
            keep_y: NDArray[np.bool_] = d_v4_sq <= r_perp_sq
            y_ints_k = y_ints[keep_y]
            d_v4_sq_k = d_v4_sq[keep_y]
            if len(y_ints_k) == 0:
                continue

        max_r52 = max(math.sqrt(max(r_perp_sq - float(dsq), 0.0)) for dsq in d_v4_sq_k)
        r_52_bound = max_r52 + math.sqrt(float((sv52 * sv52).sum())) + 0.05
        r_a4_bound = math.sqrt(r_scr_sq + r_52_bound * r_52_bound)
        z_ints = _enumerate_shifted_a4(U_a4, k * g_a4_np, r_a4_bound)
        if len(z_ints) == 0:
            continue
        z_c = z_ints.astype(np.float64) + k * g_a4_np[None, :]
        z_51: NDArray[np.float64] = z_c @ M51_a4.T
        z_52: NDArray[np.float64] = z_c @ M52_a4.T
        diff_52 = z_52 - sv52[None, :]
        d_52_sq: NDArray[np.float64] = (diff_52 * diff_52).sum(axis=1)
        keep_z: NDArray[np.bool_] = ((z_51 * z_51).sum(axis=1) <= r_scr_sq) & (
            d_52_sq <= r_52_bound * r_52_bound + 1e-9
        )
        z_ints_f = z_ints[keep_z]
        z_51_f = z_51[keep_z]
        z_52_f = z_52[keep_z]
        d_52_sq_f: NDArray[np.float64] = d_52_sq[keep_z]

        for yi, d4sq in zip(y_ints_k, d_v4_sq_k):
            rem_sq = r_perp_sq - float(d4sq)
            mask: NDArray[np.bool_] = d_52_sq_f <= rem_sq
            cnt = int(mask.sum())
            if cnt > 0:
                base_e8 = yi @ B_st_i + k * glue_i
                e8_pts = base_e8[None, :] + z_ints_f[mask] @ B_a4_i
                all_xy.append(z_51_f[mask])
                all_p52.append(z_52_f[mask])
                all_e8.append(e8_pts)
                all_cos.extend([k] * cnt)

    return {
        "xy": _vstack_f64(all_xy, 2),
        "perp52": _vstack_f64(all_p52, 2),
        "e8_coords": _vstack_i64(all_e8, RANK),
        "coset": np.array(all_cos, dtype=np.int64),
    }


def pisano_period(n: int) -> int:
    """Exact period of Sigma_A4 modulo n on the torsion torus (1/n)A4 / A4 [ONE-004]."""
    if n <= 1:
        return 1
    S = np.array(sigma_on_a4(), dtype=np.int64) % n
    eye = np.eye(4, dtype=np.int64) % n
    cur = S.copy()
    k = 1
    while not bool((cur == eye).all()):
        cur = (cur @ S) % n
        k += 1
        if k > n ** 4 + 1:
            raise RuntimeError(f"Pisano period did not converge for n={n}")
    return k


# ---- 6. Two-way modem (split/lift), fibres, odd half D = w - w^-1, and heat reading ----------

@lru_cache(maxsize=8)
def _exact_glue_maps_for(order: tuple[int, ...]) -> Mapping[str, Any]:
    """Cached exact rational maps between V_4, V_5, M, and (A4^still, A4) coordinates."""
    BV4, Phi5 = _v4_setup_for(order)
    BV4_Phi5 = _to_frac_mat(_mat_mul(BV4, Phi5))  # 8 x 4: m in M -> V_4 in Q^8
    C8 = [[Fraction(int(CARTAN[i, j])) for j in range(RANK)] for i in range(RANK)]

    B_st_rows = _a4_still_basis_for(order)  # 4 x 8
    B_st = _mat_T([[Fraction(x) for x in r] for r in B_st_rows])  # 8 x 4
    G_st = _mat_mul(_mat_mul(_mat_T(B_st), C8), B_st)
    coords_st_from_e8 = _to_frac_mat(_mat_mul(exact_inverse(G_st), _mat_mul(_mat_T(B_st), C8)))  # 4 x 8

    B_a4_rows = _a4_basis_for(order)  # 4 x 8
    B_a4 = _mat_T([[Fraction(x) for x in r] for r in B_a4_rows])  # 8 x 4
    G_a4 = _mat_mul(_mat_mul(_mat_T(B_a4), C8), B_a4)
    coords_a4_from_e8 = _to_frac_mat(_mat_mul(exact_inverse(G_a4), _mat_mul(_mat_T(B_a4), C8)))  # 4 x 8

    _, c_st_f, c_a4_f = _e8_glue_generator_for(order)
    G_a4_int = tuple(tuple(int(x.numerator) for x in r) for r in G_a4)
    G_st_int = tuple(tuple(int(x.numerator) for x in r) for r in G_st)
    return freeze({
        "BV4_Phi5": BV4_Phi5,
        "B_st": _to_frac_mat(B_st),
        "B_a4": _to_frac_mat(B_a4),
        "coords_st_from_e8": coords_st_from_e8,
        "coords_a4_from_e8": coords_a4_from_e8,
        "c_st": tuple(Fraction(x) for x in c_st_f),
        "c_a4": tuple(Fraction(x) for x in c_a4_f),
        "G_a4_int": G_a4_int,
        "G_st_int": G_st_int,
    })


def _exact_glue_maps() -> Mapping[str, Any]:
    return _exact_glue_maps_for(_order())


def _norm2_exact(v: Sequence[Any]) -> Fraction:
    """Exact E8 squared norm v^T C_8 v over Fraction."""
    fv = [Fraction(x) for x in v]
    tot = Fraction(0)
    for i in range(RANK):
        vi = fv[i]
        if vi == 0:
            continue
        row = CARTAN[i]
        tot += vi * sum((int(row[j]) * fv[j] for j in range(RANK)), Fraction(0))
    return tot


norm2_exact = _norm2_exact


def v4_from_m(m: Sequence[int]) -> tuple[Fraction, ...]:
    """Exact inverse of pi5 on V_4: BV4 @ Phi5 @ m in Q^8 [CRY-1836, ONE-015]."""
    if len(m) != 4:
        raise ValueError(f"Expected 4-vector m, got length {len(m)}")
    fm = [Fraction(int(x)) for x in m]
    M: tuple[tuple[Fraction, ...], ...] = _exact_glue_maps()["BV4_Phi5"]
    return tuple(sum((M[i][j] * fm[j] for j in range(4)), Fraction(0)) for i in range(RANK))


def glue_class_m(m: Sequence[int]) -> int:
    """Unique glue class k in 0..4 fixed by spacetime point m in M = span_Z(n_1..n_4) [ONE-004, ONE-015]."""
    v4 = v4_from_m(m)
    gm = _exact_glue_maps()
    coords = _mat_vec(gm["coords_st_from_e8"], v4)
    c_st: tuple[Fraction, ...] = gm["c_st"]
    for k in range(5):
        if all((coords[j] - k * c_st[j]).denominator == 1 for j in range(4)):
            return k
    raise ValueError(f"Spacetime point m={tuple(m)} does not lift to P_V4(E8)")


def glue_class_s(s: Sequence[Any]) -> int:
    """Unique glue class k in 0..4 of a screen point s in A4* = P_5(E8) subset V_5 [ONE-004, ONE-015]."""
    if len(s) != RANK:
        raise ValueError(f"Expected 8-vector s in V_5, got length {len(s)}")
    fs = tuple(Fraction(x) for x in s)
    gm = _exact_glue_maps()
    coords = _mat_vec(gm["coords_a4_from_e8"], fs)
    rebuilt = _mat_vec(gm["B_a4"], coords)
    if rebuilt != fs:
        raise ValueError("Screen point s does not lie in V_5")
    c_a4: tuple[Fraction, ...] = gm["c_a4"]
    for k in range(5):
        if all((coords[j] - k * c_a4[j]).denominator == 1 for j in range(4)):
            return k
    raise ValueError("Screen point s does not lie in A4* = P_5(E8)")


def split(x: Sequence[int]) -> tuple[tuple[int, int, int, int], tuple[Fraction, ...], tuple[int, int]]:
    """Exact forward half of the two-way modem: E8 lattice point x -> (m, s, c) [ONE-015].

    Returns:
        m = pi5(x) in Z^4 (spacetime link coordinates, visible to observer)
        s = P5(x) in Q^8 (screen phase in A4* subset V_5, invisible to observer)
        c = round_coset(x) in {(0,0),(1,0),(0,1),(1,1)} (E8 / Lambda E8 lens class, fixed by m).
    """
    if len(x) != RANK:
        raise ValueError(f"Expected 8-vector x, got length {len(x)}")
    ix = tuple(int(v) for v in x)
    m_raw = pi5(ix)
    m: tuple[int, int, int, int] = (int(m_raw[0]), int(m_raw[1]), int(m_raw[2]), int(m_raw[3]))
    s = _mat_vec(P5(), [Fraction(v) for v in ix])
    c = round_coset(ix)
    return m, s, c


def lift(
    m: Sequence[int],
    s: Sequence[Any],
    c: Sequence[int] | None = None,
) -> tuple[int, ...]:
    """Exact inverse half of the two-way modem: (m, s, c) -> x in E8 [ONE-015].

    Verifies that the lens coset c agrees with m mod A_round M and that m and s share the same
    Z/5 glue class, returning the unique integer E8 lattice point x = v4_from_m(m) + s.
    """
    if len(m) != 4:
        raise ValueError(f"Expected 4-vector m, got length {len(m)}")
    im = tuple(int(v) for v in m)
    expected_c = ((im[0] - im[2]) % 2, (im[1] - im[2]) % 2)
    if c is not None and (int(c[0]) % 2, int(c[1]) % 2) != expected_c:
        raise ValueError(f"Lens coset {tuple(c)} does not match spacetime point m={im} (expected {expected_c})")
    km = glue_class_m(im)
    ks = glue_class_s(s)
    if km != ks:
        raise ValueError(f"Glue class mismatch: m has k={km}, s has k={ks}")
    v4 = v4_from_m(im)
    fs = tuple(Fraction(v) for v in s)
    x_frac = tuple(v4[i] + fs[i] for i in range(RANK))
    if any(v.denominator != 1 for v in x_frac):
        raise ValueError("Lifted vector is not in integer E8 root lattice")
    return tuple(int(v.numerator) for v in x_frac)


def split_lift_basis_check() -> bool:
    """Verify split/lift bijection and Z/5 glue equality on all RANK standard basis vectors I_8 (proving it on all Z^8)."""
    for i in range(RANK):
        e = tuple(1 if j == i else 0 for j in range(RANK))
        m, s, c = split(e)
        if glue_class_m(m) != glue_class_s(s):
            return False
        if lift(m, s, c) != e:
            return False
    return True


def e8_shell_count(k: int) -> int:
    """Number of E8 lattice vectors with inner(x, x) == 2k, from the theta series E_4(q) = 1 + 240 sum sigma_3(k) q^(2k)."""
    if k < 0:
        raise ValueError(f"k must be non-negative, got {k}")
    if k == 0:
        return 1
    return ROOT_COUNT * sum(d ** 3 for d in range(1, k + 1) if k % d == 0)  # number: E_4 Eisenstein series exponent 3


def _a4_coset_ball_vectors(k: int, radius_sq: Fraction | int | float) -> list[tuple[Fraction, ...]]:
    """All exact Q^8 vectors s in (A4 + k g_A4) with s^T C_8 s <= radius_sq."""
    k_mod = int(k) % 5
    is_float = isinstance(radius_sq, float)
    r2_val = float(radius_sq)
    if r2_val < -1e-12:
        return []
    r2_exact = None if is_float else Fraction(radius_sq)
    if r2_exact is not None and r2_exact < 0:
        return []

    d = _screen_basis_data()
    gm = _exact_glue_maps()
    U_a4 = _cholesky_upper(d["G_a4"])
    G_a4_int = gm["G_a4_int"]
    B_a4 = gm["B_a4"]
    c_a4 = gm["c_a4"]
    g_a4_np = np.array([float(x) for x in c_a4], dtype=np.float64)
    r_bound = math.sqrt(max(r2_val, 0.0)) + 0.05
    z_ints = _enumerate_shifted_a4(U_a4, k_mod * g_a4_np, r_bound)

    out: list[tuple[Fraction, ...]] = []
    for row in z_ints:
        z_frac = [Fraction(int(row[j])) + k_mod * c_a4[j] for j in range(4)]
        n2 = Fraction(0)
        for i in range(4):
            zi = z_frac[i]
            if zi != 0:
                n2 += zi * sum((G_a4_int[i][j] * z_frac[j] for j in range(4)), Fraction(0))
        if (float(n2) <= r2_val + 1e-12) if r2_exact is None else (n2 <= r2_exact):
            s_vec = tuple(
                sum((B_a4[i][j] * z_frac[j] for j in range(4)), Fraction(0))
                for i in range(RANK)
            )
            out.append(s_vec)
    return out


a4_coset_ball_vectors = _a4_coset_ball_vectors


def a4_coset_ball_count(k: int, radius_sq: Fraction | int | float) -> int:
    """Count exact points s in (A4 + k g_A4) with |s|^2 <= radius_sq [ONE-015]."""
    return len(_a4_coset_ball_vectors(k, radius_sq))


def e8_ball(radius_sq: int) -> list[tuple[int, ...]]:
    """All integer E8 lattice points x with inner(x, x) <= radius_sq via A4^still + A4 + Z/5 glue [ONE-015]."""
    r2_int = int(radius_sq)
    if r2_int < 0:
        return []
    d = _screen_basis_data()
    gm = _exact_glue_maps()
    U_st = _cholesky_upper(d["G_st"])
    U_a4 = _cholesky_upper(d["G_a4"])
    B_st_i = np.array(a4_still_basis(), dtype=np.int64)
    B_a4_i = np.array(a4_basis(), dtype=np.int64)
    glue_r, _, _ = e8_glue_generator()
    glue_i = np.array(glue_r, dtype=np.int64)
    g_st_np = np.array([float(x) for x in gm["c_st"]], dtype=np.float64)
    g_a4_np = np.array([float(x) for x in gm["c_a4"]], dtype=np.float64)

    r_bound = math.sqrt(float(r2_int)) + 0.05
    pts: list[tuple[int, ...]] = []
    for k in range(5):
        ys = _enumerate_shifted_a4(U_st, k * g_st_np, r_bound)
        for y in ys:
            yc = y.astype(np.float64) + k * g_st_np
            n2_st = float(yc @ d["G_st"] @ yc)
            rem = float(r2_int) - n2_st
            if rem < -1e-9:
                continue
            zs = _enumerate_shifted_a4(U_a4, k * g_a4_np, math.sqrt(max(rem, 0.0)) + 0.05)
            if len(zs) == 0:
                continue
            base = y @ B_st_i + k * glue_i
            cand = base[None, :] + zs @ B_a4_i
            n2s = np.einsum("ij,jk,ik->i", cand, CARTAN, cand)
            for row, n2 in zip(cand, n2s):
                if int(n2) <= r2_int:
                    pts.append(tuple(int(t) for t in row))
    return pts


def fibre_counts(radius_sq: int) -> dict[tuple[int, int, int, int], int]:
    """Count how many E8 ball points (|x|^2 <= radius_sq) share each spacetime image m = pi5(x) [ONE-015]."""
    counts: dict[tuple[int, int, int, int], int] = {}
    for x in e8_ball(radius_sq):
        m = pi5(x)
        counts[m] = counts.get(m, 0) + 1
    return counts


def fibre_of(m: Sequence[int], radius_sq: int) -> list[tuple[int, ...]]:
    """All E8 points x with inner(x, x) <= radius_sq and pi5(x) == tuple(m) [ONE-015]."""
    im = tuple(int(v) for v in m)
    v4 = v4_from_m(im)
    rem = Fraction(int(radius_sq)) - _norm2_exact(v4)
    if rem < 0:
        return []
    k = glue_class_m(im)
    c = ((im[0] - im[2]) % 2, (im[1] - im[2]) % 2)
    return [lift(im, s, c) for s in _a4_coset_ball_vectors(k, rem)]


@lru_cache(maxsize=8)
def _odd_tick_matrix_for(order: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    pows = _tick_powers_for(order)
    w, winv = pows[1], pows[29]
    return tuple(tuple(int(w[i][j] - winv[i][j]) for j in range(RANK)) for i in range(RANK))


def odd_tick_matrix() -> tuple[tuple[int, ...], ...]:
    """Integer antisymmetric half D = w - w^-1 (2i sin theta on each eigenspace) [ONE-015]."""
    return _odd_tick_matrix_for(_order())


def odd_eigenvalues_on_parts() -> dict[str, dict[str, Any]]:
    """Exact verification and eigenvalues of D = w - w^-1 on the five w-eigenspaces [ONE-015]."""
    I = alphabet.i()  # the chronon's i
    D = _to_frac_mat(odd_tick_matrix())
    C8 = [[Fraction(int(CARTAN[i, j])) for j in range(RANK)] for i in range(RANK)]
    assert _mat_mul(_mat_T(D), C8) == [[-x for x in r] for r in _mat_mul(C8, D)]
    p1, p2, p3, p5 = P1(), P2(), P3(), P5()
    K = K_operator()
    zero = [[Fraction(0) for _ in range(RANK)] for _ in range(RANK)]
    assert _mat_mul(D, p1) == zero
    assert _mat_mul(D, p2) == zero
    D2 = _mat_mul(D, D)
    assert _mat_mul(D2, p3) == [[-3 * x for x in r] for r in p3]
    two_D2_p5 = [[2 * x for x in r] for r in _mat_mul(D2, p5)]
    rhs_p5 = [[-5 * p5[i][j] - K[i][j] for j in range(RANK)] for i in range(RANK)]
    assert two_D2_p5 == rhs_p5
    s5 = 2 * alphabet.phi() - 1                     # sqrt5 = 2 phi - 1
    return {
        "b": {"dim": 1, "eigenvalues": (0.0j,)},
        "u2": {"dim": 1, "eigenvalues": (0.0j,)},
        "V3": {"dim": 2, "eigenvalues": (I * math.sqrt(3.0), -I * math.sqrt(3.0))},
        "V(5,1)": {"dim": 2, "eigenvalues": (I * math.sqrt((5.0 + s5) / 2.0), -I * math.sqrt((5.0 + s5) / 2.0))},
        "V(5,2)": {"dim": 2, "eigenvalues": (I * math.sqrt((5.0 - s5) / 2.0), -I * math.sqrt((5.0 - s5) / 2.0))},
    }


def phase_window_bits(m: Sequence[int], radius_sq: Fraction | int | float | None = None) -> dict[str, Any]:
    """Fibre size and log2 bit count over one tick/phase window at spacetime point m [BOT-269, CRY-1376, ONE-015].

    Counts bits only (run 2769: the machine is a bit machine, the bit the base unit): the heat of those bits, eps per
    bit with eps the observer's energy per bit, is observer.matter.thermo.information.heat.
    """
    r2_val: Fraction | int | float = int(config.get("phase_window_radius_sq")) if radius_sq is None else radius_sq
    im = tuple(int(v) for v in m)
    k = glue_class_m(im)
    n = a4_coset_ball_count(k, r2_val)
    bits = math.log2(n) if n > 0 else None
    return {
        "m": im,
        "glue_class": k,
        "radius_sq": str(r2_val),
        "fibre_size": n,
        "bits": bits,
        "reading": "bits counted on the modem; their heat (eps a bit, eps the observer's energy per bit) is the "
                   "observer's reading (BOT-269, CRY-1376).",
    }


@lru_cache(maxsize=2)
def d4_bound_state() -> Mapping[str, Any]:
    """Unique C_ref44 bound eigenstate on the 25-holon D4 1-ball (nodes 2,3,4,5 of Bourbaki E8) [ONE-013, run 2254].

    Returns the 24 D4 roots, the 240 directed edges of the 25-holon ball, the 192 shell edges,
    and the normalized +1 eigenstate psi_25 (zero on all 48 radial edges, +-1/sqrt(192) on the 192 shell edges).
    """
    R = np.array(ROOTS, dtype=np.int64)
    PR = R @ CARTAN @ R.T
    rmap = {tuple(int(x) for x in R[i]): i for i in range(ROOT_COUNT)}
    flip = np.array([rmap[tuple(int(-x) for x in R[i])] for i in range(ROOT_COUNT)], dtype=np.int64)
    T_op = (PR == 1).astype(np.float64) / 56.0
    ev_T, V_T = np.linalg.eigh(T_op)
    signs_T = np.array([1.0 if float(v) > 0.0 else -1.0 for v in ev_T], dtype=np.float64)
    C_ref44 = (V_T * signs_T) @ V_T.T

    # Central D4 subsystem on hub node 4 and leaves 2, 3, 5 (indices 1, 2, 3, 4)
    d4_roots = tuple(tuple(int(x) for x in r) for r in ROOTS if r[0] == 0 and r[5] == 0 and r[6] == 0 and r[7] == 0)
    assert len(d4_roots) == 24
    verts_25 = (tuple([0] * RANK),) + d4_roots
    vset_25 = {v: i for i, v in enumerate(verts_25)}

    edges_25: list[tuple[int, int]] = []
    for ui, u in enumerate(verts_25):
        ua = np.array(u, dtype=np.int64)
        for ri in range(ROOT_COUNT):
            w = tuple(int(x) for x in (ua + R[ri]))
            if w in vset_25:
                edges_25.append((ui, ri))
    emap_25 = {e: idx for idx, e in enumerate(edges_25)}
    n_edges = len(edges_25)
    U_25 = np.zeros((n_edges, n_edges), dtype=np.float64)
    by_v25: list[list[tuple[int, int]]] = [[] for _ in range(25)]
    for ci, (ui, ri) in enumerate(edges_25):
        by_v25[ui].append((ci, ri))
    for ui, u in enumerate(verts_25):
        ua = np.array(u, dtype=np.int64)
        cis = [c for c, _ in by_v25[ui]]
        irs = [r for _, r in by_v25[ui]]
        for uj, w in enumerate(verts_25):
            if uj == ui:
                continue
            beta = rmap.get(tuple(int(t) for t in (np.array(w) - ua)))
            if beta is not None:
                U_25[emap_25[(uj, int(flip[beta]))], cis] = C_ref44[beta, irs]

    H_null = np.eye(n_edges, dtype=np.float64) - 0.5 * (U_25 + U_25.T)
    evals, evecs = np.linalg.eigh(H_null)
    assert float(evals[0]) < 1e-12 and float(evals[1]) > 1e-3
    psi_25 = evecs[:, 0].copy()
    psi_25 = psi_25 / math.sqrt(float((psi_25 * psi_25).sum()))
    diff_u = U_25 @ psi_25 - psi_25
    residual = math.sqrt(float((diff_u * diff_u).sum()))
    assert residual < 1e-12

    directed_edges: list[tuple[int, int]] = []
    radial_indices: list[int] = []
    shell_indices: list[int] = []
    for idx, (ui, ri) in enumerate(edges_25):
        dst_vec = tuple(int(x) for x in (np.array(verts_25[ui]) + R[ri]))
        uj = vset_25[dst_vec]
        directed_edges.append((ui, uj))
        if ui == 0 or uj == 0:
            radial_indices.append(idx)
        else:
            shell_indices.append(idx)

    return freeze({
        "d4_roots": d4_roots,
        "verts_25": verts_25,
        "directed_edges": tuple(directed_edges),
        "radial_indices": tuple(radial_indices),
        "shell_indices": tuple(shell_indices),
        "psi": psi_25,
        "U_25": U_25,
        "residual": residual,
    })




# -- How what arrives is read (run 2332, run 2405, run 2406) --------------------------------------------------------

def _link_form(m: Sequence[int | Fraction]) -> tuple[str, Fraction]:
    """Exact E12 four-link causal form: <m, m> = -2 sum_(i<j) m_i m_j for m = sum m_i n_i.
    Matches spacetime.link_reading(m) for nonzero m, and avoids building E12 vectors per tick."""
    if not any(m):
        return "nothing", Fraction(0)
    q = -2 * sum((Fraction(m[i]) * Fraction(m[j]) for i in range(4) for j in range(i + 1, 4)), Fraction(0))
    return ("light" if q == 0 else "body" if q < 0 else "space"), q


def _dot_theta(v: Sequence[int | Fraction]) -> int | Fraction:
    from physics.math.e8 import THETA
    val = sum((Fraction(THETA[i]) * int(CARTAN[i, j]) * Fraction(v[j]) for i in range(RANK) for j in range(RANK)), Fraction(0))
    return int(val.numerator) if val.denominator == 1 else val


def window(v: Sequence[Any], t: int, order: Sequence[int] | None = None) -> tuple[int | Fraction, ...]:
    """The tick-level sliding window on E12's four links at tick t (run 1941, CRY-1564; run 2406):

        window(v, t) = (g_t(C4^0 v), g_t(C4^1 v), g_t(C4^2 v), g_t(C4^3 v)),

    where g_t(x) = <w^t x, theta> (t mod 30) and C4 = s_0 s_8 s_7 is the turn of four. Run 1941 ran this on the 240
    roots (V_t = sum_i g_t(C4^i alpha) n_i), restarting w^t from t = 0..29 in parallel across the four frames rather
    than chaining 120 ticks sequentially; this function reproduces run 1941 on every root and extends it linearly to
    arbitrary E8 vectors (sums of roots such as hydrogen, deuteron, helium-4)."""
    from physics.machine import tick
    from physics.modem import day_sums
    from physics.modem import readout
    from physics.math.e8 import turns
    ord_t = tuple(tick.order_in_use() if order is None else order)
    t_mod = t % tick.DAY
    w_t = readout._powers(ord_t)[t_mod]
    c4 = turns.turn_of_four()
    if all(isinstance(a, int) or (isinstance(a, Fraction) and a.denominator == 1) for a in v):
        xi = np.array([int(a) for a in v], dtype=np.int64)
        out_i: list[int] = []
        for _ in range(4):
            out_i.append(int(readout._THETA_ROW @ (w_t @ xi)))
            xi = c4 @ xi
        return tuple(out_i)
    x = [Fraction(a) for a in v]
    out: list[int | Fraction] = []
    for _ in range(4):
        wx = [sum((int(w_t[i, j]) * x[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
        out.append(_dot_theta(wx))
        x = [sum((int(c4[i, j]) * x[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
    return tuple(out)


def window_day(v: Sequence[Any], order: Sequence[int] | None = None) -> tuple[tuple[int | Fraction, ...], ...]:
    """All 30 tick-level link tuples (window(v, t) for t in 0..29) for an E8 vector v (run 1941, run 2406)."""
    from physics.machine import tick
    ord_t = tuple(tick.order_in_use() if order is None else order)
    if all(isinstance(a, int) or (isinstance(a, Fraction) and a.denominator == 1) for a in v):
        gens = turns.generations(tuple(int(a) for a in v))
        b4 = [readout.bits(g, ord_t) for g in gens]
        return tuple(tuple(b4[i][t] for i in range(4)) for t in range(tick.DAY))
    pows = readout._powers(ord_t)
    c4 = turns.turn_of_four()
    x = [Fraction(a) for a in v]
    per_frame: list[list[int | Fraction]] = []
    for _ in range(4):
        bits_i: list[int | Fraction] = []
        for t in range(tick.DAY):
            wt = pows[t]
            wx = [sum((int(wt[i, j]) * x[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
            bits_i.append(_dot_theta(wx))
        per_frame.append(bits_i)
        x = [sum((int(c4[i, j]) * x[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
    return tuple(tuple(per_frame[i][t] for i in range(4)) for t in range(tick.DAY))


def arrives_as(v: Sequence[Any], frames: int | str = 4) -> dict[str, Any]:
    """What a vector of E8 arrives as on E12's four links, over a body's four frames at day level by default
    (frames=4: the day sums of its four images under the turn of four, one frame per link, as in over_four_frames; a
    window sliding along the turn reads the same, the links' form being symmetric under a cyclic turn of the links),
    in one frame (frames=1: the projection pi5, which is the charge image), or at tick level (frames='ticks': the 30
    tick-level vectors window(v, t) of run 1941).

    Day-level frames=4 stays the default because tick-level plurality/majority disagrees with frames=4 on some day-level
    bodies (run 2406: 16 of 182 day-level body roots tie at body=12, light=12, including 12 moving deuterons; 12 at-rest
    deuterons have body=6, nothing=24; the forward-18 hydrogen sum has space=19, body=11; 72 of 300 4-slot helium-4
    pairs have space > body or body == light).

    Read two ways at day/one-frame level (spacetime.link_reading is the links' form):

        form:   'nothing' (zero), 'light' (null), 'body' (time-like), 'space' (space-like)
        count:  'nothing', 'light' (one link used), 'body' (two or more), blind to the sign of a link

    At frames='ticks', returns 'window' (30 four-link tuples), 'ticks' (counts of body/light/space/nothing),
    'day_form', 'form' (strict plurality among nonzero kinds, 'nothing' if all 30 are zero, or 'mixed' on a tie),
    'majority' (strict > 15 ticks, or None), and 'links' (the four day sums)."""
    from physics.observer import spacetime
    if frames == "ticks":
        win = window_day(v)
        ticks: dict[str, int] = {"body": 0, "light": 0, "space": 0, "nothing": 0}
        for m in win:
            ticks[_link_form(m)[0]] += 1
        links = tuple(sum((m[i] for m in win[1:]), win[0][i]) for i in range(4))
        day_form = _link_form(links)[0]
        if ticks["nothing"] == len(win):
            form = "nothing"
        else:
            nz = [(ticks[k], k) for k in ("body", "light", "space")]
            top = max(c for c, _ in nz)
            winners = [k for c, k in nz if c == top]
            form = winners[0] if len(winners) == 1 else "mixed"
        majority = next((k for k, c in ticks.items() if c > len(win) // 2), None)
        return {
            "links": links,
            "window": win,
            "ticks": ticks,
            "day_form": day_form,
            "form": form,
            "majority": majority,
            "mixed": any(any(x > 0 for x in m) and any(x < 0 for x in m) for m in win),
        }
    if frames == 4:
        from physics.machine import tick
        m = day_sums.generation_day_sums(tuple(v))
    elif frames == 1:
        m = pi5(v)
    else:
        raise ValueError("frames is 4 (a body's four frames), 1 (one frame), or 'ticks' (tick-level window)")
    used = sum(1 for x in m if x != 0)
    form = "nothing" if used == 0 else spacetime.link_reading(m)[0]
    count = "nothing" if used == 0 else "light" if used == 1 else "body"
    return {"links": m, "form": form, "count": count,
            "mixed": any(x > 0 for x in m) and any(x < 0 for x in m)}


def over_four_frames(v: Sequence[Any]) -> dict[str, Any]:
    """What a vector of E8 is over a body's four frames: the turn of four C4 carries it through its four images, their
    day sums f(C4^i v), i = 0..3, are laid on E12's four links (the frame on the links, CRY-1602), and the links' form
    reads the result: 'nothing', 'light', 'body' or 'space' (spacetime.link_reading). Linear in v, so a sum of roots is
    read as one thing. Unlike the one-frame screen (arrives_as), this sees more than charges: a hydrogen atom that is
    one root (a proton and an electron on slots sharing one index) is a body in 36 of its 60 placements (run 2405)."""
    from physics.observer import spacetime
    from physics.machine import tick
    f = day_sums.generation_day_sums(tuple(v))
    form = "nothing" if not any(f) else spacetime.link_reading(list(f))[0]
    return {"links": f, "form": form, "at_rest": len(set(f)) == 1 and f[0] != 0}

def two_views() -> dict[str, Any]:
    """E12's two views of E8 as linear maps onto the four links: the light view (one frame, pi5, the charge image) and
    the body view (four frames, the day sums of the turn of four). Each sees four directions of E8; together they see
    seven; the one direction both see is hypercharge; the one neither sees is <., s> for the unique pair +-s among the
    20 neutral ring roots fixed by C4, s = (0,1,1,1,1,0,0,0), equal to ring[2] - ring[1] in Reading A and
    (B - L)(k0=1) - (B - L)(k0=2) (runs 2405, 2406). Returns the ranks and the shared and unseen functionals on the 240
    roots, in the order of e8.ROOTS."""
    import sympy as sp
    from physics.math import e8
    from physics.machine import tick
    roots = [tuple(r) for r in e8.ROOTS]
    p1 = sp.Matrix([[sp.Rational(x) for x in pi5(r)] for r in roots])
    p4 = sp.Matrix([list(day_sums.generation_day_sums(r)) for r in roots])
    n = p1.row_join(-p4).nullspace()
    shared = p1 * n[0][:4, :] if len(n) == 1 else None
    f = sp.Matrix([list(r) for r in roots]) * sp.Matrix(e8.CARTAN)
    c = ((p1.row_join(p4)).T * f).nullspace()
    unseen = f * c[0] if len(c) == 1 else None
    return {"rank_light": p1.rank(), "rank_body": p4.rank(), "rank_both": p1.row_join(p4).rank(),
            "shared": shared, "unseen": unseen}


def unseen_direction() -> dict[str, Any]:
    """Exact identification of two_views()['unseen'] (run 2406): the unique pair +-s among the 20 neutral ring roots
    fixed by C4, giving ring[2] - ring[1] in Reading A (CSB5) and B-L(1) - B-L(2)."""
    from physics.math import e8
    from physics.modem import kind as particles
    c4 = turns.turn_of_four()
    fixed = [
        tuple(r) for r in ROOTS
        if not any(particles.particle(r).force) and e8.act(c4, r) == tuple(r)
    ]
    s = max(fixed)
    p_s = particles.particle(s)
    ring_weights = tuple(p_s.ring)
    vals = tuple(inner(r, s) for r in ROOTS)
    pair = tuple(
        i for i in range(1, len(ring_weights))
        if ring_weights[i] != 0
    )
    if (
        len(pair) == 2
        and all(
            particles.b_minus_l(particles.particle(r), pair[1])
            - particles.b_minus_l(particles.particle(r), pair[0])
            == inner(r, s)
            for r in ROOTS
        )
    ):
        bl_pair = (pair[1], pair[0])
    else:
        bl_pair = pair
    return {
        "root": s,
        "ring_weights": ring_weights,
        "b_minus_l_pair": bl_pair,
        "values": vals,
    }


def two_views_at_tick(t: int, order: Sequence[int] | None = None) -> dict[str, Any]:
    """Rank comparison between the light view (pi5) and the tick-t body window v -> window(v, t) on E8 (run 2406)."""
    import sympy as sp
    from physics.modem import kind as PA
    from physics.machine import tick
    ord_t = tuple(tick.order_in_use() if order is None else order)
    roots = [tuple(r) for r in ROOTS]
    p1 = sp.Matrix([[sp.Rational(x) for x in pi5(r)] for r in roots])
    p4_t = sp.Matrix([[sp.Rational(x) for x in window(r, t, ord_t)] for r in roots])
    rk1 = p1.rank()
    rkt = p4_t.rank()
    rkb = p1.row_join(p4_t).rank()
    inter = p1.row_join(-p4_t).nullspace()
    y_col = sp.Matrix([sp.Rational(PA.particle(r).Y) for r in roots])
    shares_y = False
    if inter:
        inter_vecs = sp.Matrix.hstack(*[p1 * v[:4, :] for v in inter])
        shares_y = (inter_vecs.row_join(y_col).rank() == inter_vecs.rank())
    return {
        "tick": t % tick.DAY,
        "rank_light": rk1,
        "rank_body_tick": rkt,
        "rank_both": rkb,
        "inter_dim": len(inter),
        "shares_Y": shares_y,
        "unseen_dim": RANK - rkb,
    }

def charge_image(Y: Fraction, T3: Fraction, colour: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
    """The screen's image from the charges alone: Y (-1, -1, -1, 0) + T3 (1, 1, 1, -2) + colour on the first three
    links: links 0, 1, 2 take the colour components 1, 2, 0 (as physics.math.kind holds them) less their mean."""
    c = [Fraction(x) for x in colour]
    mean = sum(c, Fraction(0)) / 3
    col = (c[1] - mean, c[2] - mean, c[0] - mean, Fraction(0))
    base = (-Y + T3, -Y + T3, -Y + T3, -2 * T3)
    return tuple(b + k for b, k in zip(base, col))
