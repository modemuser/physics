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

Run 2744 adds the ring: its 20 roots (an A4), a vacuum of several roots {v_i: |c_i|^2} and its masses, the tick's
orbits as vacua, and what a day's squared bits hold from each clock.

This module names nothing: which root condenses is the caller's (the dictionary names the roots). What it does not
read: why one root condenses and not another, the condensate's size, the running of the one coupling.
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics.math.counts import RANK, ROOT_COUNT
from physics.math.e8 import bracket
from physics.machine import tick
from physics.cache import tick_cache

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


@tick_cache()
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


@tick_cache()
def gauge_roots() -> tuple[e8.Root, ...]:
    """the roots lying in the period-2 and period-3 spaces"""
    return tuple(roots_in(carrier_space(2) + carrier_space(3)))


@tick_cache()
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


# ---------------------------------------------------------------- the ring: its roots, a vacuum of several roots (run 2744)
#
# A vacuum of several roots, Phi = sum_i c_i E_(v_i), is given as {v_i: |c_i|^2}. On the Cartan its mass matrix is
#     M_hk = sum_i |c_i|^2 <h, v_i><k, v_i>,
# a sum of positive rank-one pieces: a direction is massless only if no v_i sees it. Between the plane of periods 1
# and 2 and the ring (period 5) the block is p (sum_i |c_i|^2 r_i)^T when every v_i has one plane part p and ring
# part r_i: it vanishes when the weighted ring parts sum to zero, as they do on an orbit of w^6 (the identity on
# periods 1, 2, 3, period 5 on the ring, where 1 + w + w^2 + w^3 + w^4 = 0).

Vacuum = dict


def ring_part(r: Sequence) -> Vec:
    """P_5 r: the part on the tick's ring, ker Phi_5(w)"""
    return _project(r, carrier_space(5))


@tick_cache()
def ring_roots() -> tuple[e8.Root, ...]:
    """the roots lying wholly in the ring (period 5)"""
    return tuple(roots_in(carrier_space(5)))


def orbit(v: Sequence[int], power: int) -> list[e8.Root]:
    """the orbit of a root under w^power, in the order w^power carries it"""
    wp = np.linalg.matrix_power(tick.tick_matrix().astype(np.int64), power)
    out = [e8.Root(tuple(int(x) for x in v))]
    while True:
        nxt = e8.act(wp, out[-1])
        if nxt == out[0]:
            return out
        out.append(nxt)


def orbit_condensate(v: Sequence[int], power: int) -> Vacuum:
    """the vacuum w^power keeps (up to phases): the orbit of v with equal weights, sum |c_i|^2 = 1"""
    o = orbit(v, power)
    return {r: Fraction(1, len(o)) for r in o}


@tick_cache()
def ring_orbits() -> tuple[tuple[e8.Root, ...], ...]:
    """the four orbits of the tick on the ring's twenty roots, five roots each, each spanning the ring and all giving
    the same masses (ring_unit_masses). None is picked here: a function that needs one takes it as an argument (18 Dec;
    until then ring_condensate() took the first in e8.ROOTS order). Two step by one place of the ring of five (the
    pentagon's sides, one orbit the negatives of the other), two by two places (its diagonals): ring_turn"""
    return tuple(tuple(o) for o in orbits(ring_roots(), 1))


def ring_turn(x: Sequence) -> Fraction:
    """<P_5 x, (w + w^-1) P_5 x>/|P_5 x|^2, twice the cosine between x's ring part and its image under the tick: which
    way x lies on the ring of five places the tick carries round, read without a name. A ring root joining
    neighbouring places has -1, one joining places two apart 0; a root on a pair of places (a neutral Higgs root) has
    1/3 when the two are neighbours (a side of the pentagon) and -4/3 when not (a diagonal). (w is an isometry, so
    <p, w^-1 p> = <p, w p>.)"""
    p = ring_part(x)
    w = tick.tick_matrix()
    wp = tuple(sum((int(w[i][j]) * p[j] for j in range(len(p))), Fraction(0)) for i in range(len(p)))
    return 2 * form(p, wp) / form(p, p)


def ring_sum(vacuum: Vacuum) -> Vec:
    """sum_i |c_i|^2 P_5 v_i"""
    parts = [(c, ring_part(v)) for v, c in vacuum.items()]
    return tuple(sum((c * p[j] for c, p in parts), Fraction(0)) for j in range(RANK))


def mixing(vacuum: Vacuum, rows: Sequence[Vec], cols: Sequence[Vec]) -> list[list[Fraction]]:
    """the Cartan mass matrix's block sum_i |c_i|^2 <h, v_i><k, v_i>, h in rows, k in cols (exact)"""
    return [[sum((c * form(h, v) * form(k, v) for v, c in vacuum.items()), Fraction(0)) for k in cols] for h in rows]


def unseen_by(vacuum: Vacuum, space: Sequence[Vec]) -> list[Vec]:
    """a basis of the directions h in span(space) with <h, v> = 0 for every root v of the vacuum"""
    rows = [[form(s, v) for s in space] for v in vacuum]
    return [tuple(sum((c[k] * Fraction(space[k][j]) for k in range(len(space))), Fraction(0)) for j in range(RANK))
            for c in _nullspace(rows, len(space))]


def _rational_or_float(x: float) -> Fraction | float:
    """a Fraction where x is one (denominator up to 1000, to 1e-10), else x to nine places"""
    f = Fraction(float(x)).limit_denominator(1000)
    return f if abs(float(f) - x) < 1e-10 else round(float(x), 9)


def neutral_masses(vacuum: Vacuum, cartan: Sequence[Vec], plane: Sequence[Vec]) -> list[tuple[Fraction | float, float]]:
    """the Cartan's masses squared (one coupling, |Phi| = 1), each with its direction's share in the plane (0 below 1e-9):
    eigenvalues of sum_i |c_i|^2 v_i v_i^T on an orthonormal basis of span(cartan); a Fraction where rational"""
    Q = _orthonormal(cartan)
    C8 = _C.astype(np.float64)
    vs = [(float(c), np.array([float(x) for x in v]) @ C8 @ Q) for v, c in vacuum.items()]
    M = sum((c * np.outer(x, x) for c, x in vs), np.zeros((Q.shape[1], Q.shape[1])))
    P = _orthonormal(plane)
    vals, vecs = np.linalg.eigh(M)
    out = []
    for k in range(len(vals)):
        h = Q @ vecs[:, k]                                   # the eigen-direction in simple-root coordinates
        share = float(np.sum((P.T @ C8 @ h) ** 2))
        out.append((_rational_or_float(0.0 if abs(vals[k]) < 1e-12 else vals[k]), share if share > 1e-9 else 0.0))
    return out


def mass_matrix_of(vacuum: Vacuum, roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> NDArray[np.float64]:
    """M_AB = Re <[T_A, Phi], [T_B, Phi]>, Phi = sum_i c_i E_(v_i), c_i = sqrt(|c_i|^2) > 0"""
    ad = bracket.ad_matrices()
    A = sum((np.sqrt(float(c)) * ad[e8.INDEX[e8.Root(tuple(int(t) for t in v))]].astype(np.float64)
             for v, c in vacuum.items()), np.zeros((bracket.DIM, bracket.DIM)))
    T = generators(roots, cartan)
    moved = -(A @ T)
    n = T.shape[1]
    return np.array([[_hermitian(moved[:, a], moved[:, b]).real for b in range(n)] for a in range(n)])


def mass_spectrum_of(vacuum: Vacuum, roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> dict:
    """the eigenvalues of mass_matrix_of with multiplicities (Fractions where rational, floats otherwise)"""
    out: dict = {}
    for x in np.linalg.eigvalsh(mass_matrix_of(vacuum, roots, cartan)):
        f = _rational_or_float(0.0 if abs(x) < 1e-12 else float(x))
        out[f] = out.get(f, 0) + 1
    return out


def charged_mass(vacuum: Vacuum, roots: Sequence[Sequence[int]]) -> Fraction:
    """the mass squared of the generators of the roots lying in the period-2 space (one value, checked)"""
    two = [r for r in roots if piece_norm(r, 2) == 2]
    spec = {m for m in mass_spectrum_of(vacuum, two, ())}
    assert len(spec) == 1, spec
    return spec.pop()


def ring_masses(roots: Sequence[Sequence[int]]) -> list[float]:
    """the masses squared of the ring's four Cartan directions under a vacuum of the given roots, equal weights"""
    vac = {e8.Root(tuple(int(t) for t in r)): Fraction(1, len(roots)) for r in roots}
    return sorted(float(m) for m, _ in neutral_masses(vac, carrier_space(5), carrier_space(1)))


def clock_energy(a: Sequence[int]) -> dict[int, Fraction]:
    """a day's sum of squared bits from each clock: {d: sum_(t < 30) <w^(t+1) P_d a, theta>^2}"""
    w = tick.tick_matrix().astype(np.int64)
    row = [int(x) for x in np.array(e8.THETA, dtype=np.int64) @ _C]
    out = {}
    for d in (1, 2, 3, 5):
        x = list(_project(a, carrier_space(d)))
        tot = Fraction(0)
        for _ in range(tick.DAY):
            x = [sum((int(w[i][j]) * x[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
            tot += sum((row[i] * x[i] for i in range(RANK)), Fraction(0)) ** 2
        out[d] = tot
    return out


def galois_orbit(d: int) -> tuple[int, ...]:
    """the k with w's eigenvalues on ker Phi_d(w) equal to zeta_d^k: Phi_d(w) vanishes there and Phi_d is irreducible
    over Q, so w's characteristic polynomial on it is Phi_d when its dimension is Phi_d's degree; its roots are the
    zeta_d^k with k prime to d, one orbit of Gal(Q(zeta_d)/Q) (exact, no angle read)"""
    units = tuple(k for k in range(1, d) if gcd(k, d) == 1)
    if len(carrier_space(d)) != len(units):
        raise ValueError(f"ker Phi_{d}(w) has dimension {len(carrier_space(d))}, Phi_{d} degree {len(units)}")
    return units


# ---------------------------------------------------------------- the ring's scale, orbits, a doublet, the broken count (run 2752)
#
# With the weak vacuum at |Phi_w|^2 = v^2 = 1 and the ring's orbit at total weight u^2, the ring's Cartan masses are
# u^2 times those of the orbit at unit weight (the mass matrix is linear in the weights). A doublet is read from the
# bracket: [E_a, Phi] for the two roots of period 2. The broken count is the rank of T -> [T, Phi] on the compact
# generators; the massive count the number of positive eigenvalues of M = A^dagger A (they agree: Goldstone's count).

def with_ring(vacuum: Vacuum, u2, ring: Sequence[Sequence[int]]) -> Vacuum:
    """the vacuum with the given orbit of the ring (one of ring_orbits()) added at total weight u2, equal weights"""
    out = dict(vacuum)
    for s in ring:
        r = e8.Root(tuple(int(t) for t in s))
        out[r] = out.get(r, Fraction(0)) + Fraction(u2) / len(ring)
    return out


def ring_unit_masses() -> tuple[float, ...]:
    """the masses squared of the ring's four Cartan directions with one orbit of the ring at total weight 1:
    (3 - phi)/5 and (2 + phi)/5 twice each, the same for each of the four orbits (checked here: no orbit is picked)"""
    (ms,) = {tuple(ring_masses(o)) for o in ring_orbits()}
    return ms


def lightest_ring_mass(u2) -> float:
    """the lightest of the ring's four Cartan masses squared with an orbit of the ring alone at total weight u2 (the
    same for each of the four orbits)"""
    return float(u2) * min(ring_unit_masses())


def orbits(roots: Sequence[Sequence[int]], power: int) -> list[list[e8.Root]]:
    """the given roots split into orbits of w^power (each in the order w^power carries it); the set must be closed"""
    left = [e8.Root(tuple(int(t) for t in r)) for r in roots]
    seen: set = set()
    out = []
    for r in left:
        if r not in seen:
            o = orbit(r, power)
            if not set(o) <= set(left):
                raise ValueError("the roots are not closed under w^%d" % power)
            seen.update(o)
            out.append(o)
    return out


def plane_part(r: Sequence) -> Vec:
    """the part on the plane of periods 1 and 2, ker (w^2 - 1)"""
    return _project(r, carrier_space(1) + carrier_space(2))


def rank_of(vectors: Sequence[Sequence]) -> int:
    """the rank of a list of Cartan vectors (exact)"""
    vs = [[Fraction(x) for x in v] for v in vectors]
    return RANK - len(_nullspace(vs, RANK)) if vs else 0


def fixes(power: int, roots: Sequence[Sequence[int]]) -> bool:
    """w^power sends every given root to itself"""
    wp = np.linalg.matrix_power(tick.tick_matrix().astype(np.int64), power)
    return all(e8.act(wp, e8.Root(tuple(int(t) for t in r))) == e8.Root(tuple(int(t) for t in r)) for r in roots)


def raised(vacuum: dict, a: Sequence[int]) -> dict:
    """[E_a, Phi] for Phi = sum_v c_v E_v (c_v the given coefficients, not squared): {root: coefficient}, zeros dropped;
    a Cartan part (from v = -a) is an error"""
    out: dict = {}
    for v, c in vacuum.items():
        if tuple(-int(x) for x in v) == tuple(int(x) for x in a):
            raise ValueError("the vacuum holds -a: [E_a, E_-a] is in the Cartan")
        b = bracket.bracket_of_roots(tuple(int(x) for x in a), tuple(int(x) for x in v))
        if b is not None:
            out[b[1]] = out.get(b[1], 0) + b[0] * c
    return {r: c for r, c in out.items() if c}


def _moved(vacuum: Vacuum, roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> NDArray[np.complex128]:
    ad = bracket.ad_matrices()
    A = sum((np.sqrt(float(c)) * ad[e8.INDEX[e8.Root(tuple(int(t) for t in v))]].astype(np.float64)
             for v, c in vacuum.items()), np.zeros((bracket.DIM, bracket.DIM)))
    return -(A @ generators(roots, cartan))


def broken_count(vacuum: Vacuum, roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> int:
    """the number of independent compact generators the vacuum moves: the real rank of T -> [T, Phi]"""
    m = _moved(vacuum, roots, cartan)
    return int(np.linalg.matrix_rank(np.vstack([m.real, m.imag]), tol=1e-9))


def massive_count(vacuum: Vacuum, roots: Sequence[Sequence[int]], cartan: Sequence[Vec]) -> int:
    """the number of positive eigenvalues of the vector mass matrix"""
    return int(sum(1 for x in np.linalg.eigvalsh(mass_matrix_of(vacuum, roots, cartan)) if x > 1e-9))


def ring_mixing(v: Sequence[int], ring: Sequence[Sequence[int]]) -> Fraction:
    """q = b^T R^-1 b, exact: R_ij = sum_s <h_i, s><h_j, s>/n over the given orbit of the ring (n roots, unit weight),
    b_i = <h_i, v>, h_i a basis of the ring. With v at weight 1 and the orbit at total weight u^2 the Z's mass falls by
    the Schur complement (Sherman and Morrison) to |p|^2/(1 + q/u^2): rho = 1 + q/u^2 + O(u^-4).

    For a neutral Higgs root (a pair of ring places at distance d round the five) and an orbit whose roots step by k
    places, on the two planes the tick turns by 2 pi/5 and 4 pi/5:

        q(d, k) = sum_(j=1..4) (1 + cos(2 pi j d/5))/(1 - cos(2 pi j k/5)) = 4 if d = +-k (mod 5), else 2,

    so q = 4 when the root and the orbit are alike (both sides of the pentagon, or both diagonals: ring_turn 1/3 with
    -1, or -4/3 with 0) and 2 when they lie across; 4 + 2 = 5 |P_5 v|^2. Three of the six neutral Higgs roots are
    sides and three diagonals, two of the four orbits step by one and two by two: nothing selects one, so the orbit
    is an argument and a number that uses q is stated for both (tests/modem/translation/test_ring_heavy.py)"""
    hs = carrier_space(5)
    n = len(ring)
    R = [[sum((form(a, s) * form(b, s) for s in ring), Fraction(0)) / n for b in hs] for a in hs]
    bv = [form(h, v) for h in hs]
    k = len(hs)
    M = [R[i] + [bv[i]] for i in range(k)]
    for c in range(k):                                   # solve R x = b (R positive definite on the ring)
        p = next(i for i in range(c, k) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [y / M[c][c] for y in M[c]]
        for i in range(k):
            if i != c and M[i][c] != 0:
                M[i] = [y - M[i][c] * z for y, z in zip(M[i], M[c])]
    return sum((bv[i] * M[i][k] for i in range(k)), Fraction(0))
