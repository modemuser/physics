"""The bulk and its boundary (run 2730, CRY-NEW-526): the storeys' hyperbolic Weyl groups against the regular
tessellations of Boyle, Dickens and Flicker (Phys. Rev. X 10, 011009 (2020), "BDF") and their boundary quasicrystals.

- BDF's letter inflation (their eq. 6) counted: the matrix of eq. 7, det 1, trace 2 gamma.
- The Coxeter group [p, q] (or [p, q, r]) of a regular tessellation, built exactly: 2 cos(pi/m) is the largest
  eigenvalue of the path with m - 1 nodes (the diagram A_(m-1)), an algebraic integer kept by its minimal polynomial,
  so the group's matrices have entries in Z[2 cos(pi/m), ...] and no turn is read. Tiles (cells) are the cosets of the
  group of all nodes but the last, vertices the cosets of the group of all nodes but the first; in the contragredient
  representation a coset is the column of its node's dual vector. Vertex completion (BDF sec. IV) is counted on it.
- The storeys' chambers (Vinberg's criterion; Kac): which vertex of E_n's simplex is finite, ideal or beyond.
- The growth of a triangle group (Steinberg's formula) against the storey's Coxeter polynomial.
- E8's golden multiplication (math.e8.icosian.phi_matrix) on a Z[phi]-line: the inflation it carries.
Pure mathematics of the diagrams and of E8; no physics read in.
"""
from __future__ import annotations

import itertools
from collections import Counter
from functools import lru_cache
from typing import Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math.e8 import series

IntArray = NDArray[np.int64]
X = sp.Symbol("x")
T = sp.Symbol("t")


# ---------------------------------------------------------------------------------------------- numbers and Pisot

def charpoly(M: Sequence[Sequence[int]]) -> sp.Poly:
    """The characteristic polynomial of an integer matrix, exact."""
    return sp.Matrix(M).charpoly(X)


def largest_eigenvalue(M: Sequence[Sequence[int]]) -> float:
    return float(max(abs(z) for z in np.linalg.eigvals(np.array(M, dtype=np.float64))))


def _factor_of_largest_root(f: sp.Poly) -> sp.Poly:
    """the irreducible factor of f over Q that holds its root of largest modulus"""
    gen = f.gens[0]
    _, factors = sp.factor_list(f.as_expr(), gen)
    best, rad = None, -1.0
    for g, _m in factors:
        g = sp.Poly(g, gen)
        if g.degree() < 1:
            continue
        r = max(abs(complex(z)) for z in g.nroots(n=30))     # number: 30 digits for sympy's nroots
        if r > rad:
            best, rad = g, r
    assert best is not None
    return best


def is_pisot(f: sp.Poly) -> bool:
    """The largest root of f is a Pisot-Vijayaraghavan number: a real algebraic integer > 1 (its minimal polynomial
    monic over Z) whose other conjugates lie strictly inside the unit circle. A Salem number (conjugates on the
    circle) is not one."""
    g = _factor_of_largest_root(f)
    c = g.all_coeffs()
    if c[0] < 0:
        c = [-a for a in c]
    if c[0] != 1 or not all(sp.Integer(a) == a for a in c):
        return False
    roots = sorted((complex(z) for z in g.nroots(n=30)), key=abs)      # number: 30 digits for sympy's nroots
    top = roots[-1]
    return abs(top.imag) < 1e-20 and top.real > 1 and all(abs(z) < 1 - 1e-12 for z in roots[:-1])


# ---------------------------------------------------------------------------------------------- BDF's letters

def letter_inflation(p: int, q: int) -> dict[str, list[tuple[str, int]]]:
    """BDF eq. 6: A -> A^-1 B^(2-p), B -> B^(p-3) A (B^(p-2) A)^(q-3), as words of (letter, exponent)."""
    return {"A": [("A", -1), ("B", 2 - p)],
            "B": [("B", p - 3), ("A", 1)] + [("B", p - 2), ("A", 1)] * (q - 3)}


def letter_inflation_matrix(p: int, q: int) -> list[list[int]]:
    """The inflation counted (abelianized): column j holds the exponent sums of A and B in the image of letter j."""
    rule = letter_inflation(p, q)
    return [[sum(e for x, e in rule[col] if x == row) for col in "AB"] for row in "AB"]


# ---------------------------------------------------------------------------------------------- the exact ring

def _path(m: int) -> NDArray[np.int64]:
    """the adjacency matrix of the path with m - 1 nodes, the diagram A_(m-1)"""
    A = np.zeros((m - 1, m - 1), dtype=np.int64)
    for i in range(m - 2):
        A[i, i + 1] = A[i + 1, i] = 1
    return A


@lru_cache(maxsize=None)
def two_cos_minpoly(m: int) -> tuple[int, ...]:
    """2 cos(pi/m) as an algebraic integer: the factor of the characteristic polynomial of the path with m - 1 nodes
    that holds its largest eigenvalue; monic, integer coefficients, highest first."""
    g = _factor_of_largest_root(sp.Matrix(_path(m).tolist()).charpoly(X))
    c = [int(a) for a in g.all_coeffs()]
    return tuple(-a for a in c) if c[0] < 0 else tuple(c)


def two_cos(m: int) -> float:
    """its value, the largest eigenvalue of the path with m - 1 nodes"""
    return float(max(np.linalg.eigvalsh(_path(m).astype(np.float64))))


class Ring:
    """Z[c_m1, c_m2, ...] = Z[y_1, ...]/(f_1(y_1), ...), c_m = 2 cos(pi/m) for the labels whose c_m is irrational.
    An element is an integer vector over the monomials y^a (a_k < deg f_k); multiplication by the structure tensor.
    Exact when the labels' fields are disjoint (each label its own field), as for {7,3}, {5,4}, {4,5}, {3,5,3}."""

    def __init__(self, labels: Sequence[int]):
        self.gens = sorted({m for m in labels if len(two_cos_minpoly(m)) > 2})
        self.polys = [two_cos_minpoly(m) for m in self.gens]
        self.degs = [len(f) - 1 for f in self.polys]
        self.basis = list(itertools.product(*[range(d) for d in self.degs]))
        self.D = len(self.basis)
        self.index = {a: i for i, a in enumerate(self.basis)}
        Tm = np.zeros((self.D, self.D, self.D), dtype=np.int64)
        for i, a in enumerate(self.basis):
            for j, b in enumerate(self.basis):
                Tm[i, j] = self._reduce(tuple(x + y for x, y in zip(a, b)))
        self.T = Tm

    def _reduce(self, a0: tuple[int, ...]) -> IntArray:
        out = np.zeros(self.D, dtype=np.int64)
        stack = [(a0, 1)]
        while stack:
            a, c = stack.pop()
            k = next((k for k, d in enumerate(self.degs) if a[k] >= d), None)
            if k is None:
                out[self.index[a]] += c
                continue
            f, d = self.polys[k], self.degs[k]          # y^d = -(f_1 y^(d-1) + ... + f_d)
            for j in range(1, d + 1):
                if f[j]:
                    b = list(a)
                    b[k] = a[k] - j
                    stack.append((tuple(b), -c * f[j]))
        return out

    def const(self, n: int) -> IntArray:
        v = np.zeros(self.D, dtype=np.int64)
        v[0] = n
        return v

    def two_cos(self, m: int) -> IntArray:
        """c_m in the ring: a whole number when its minimal polynomial is linear (0 for m = 2, 1 for m = 3), else the
        generator y_k"""
        f = two_cos_minpoly(m)
        if len(f) == 2:
            return self.const(-f[1])
        a = [0] * len(self.gens)
        a[self.gens.index(m)] = 1
        v = np.zeros(self.D, dtype=np.int64)
        v[self.index[tuple(a)]] = 1
        return v

    def matmul(self, A: IntArray, B: IntArray) -> IntArray:
        """(..., r, r, D) x (..., r, r, D), broadcast: exact products of matrices over the ring."""
        out = None
        for a in range(self.D):
            for b in range(self.D):
                if self.T[a, b].any():
                    P = np.matmul(A[..., a], B[..., b])[..., None] * self.T[a, b]
                    out = P if out is None else out + P
        assert out is not None
        return out


def coxeter_generators(labels: Sequence[int]) -> tuple[Ring, list[IntArray]]:
    """The linear Coxeter diagram s_0 -labels[0]- s_1 -labels[1]- ... ; the contragredient matrices rho(s_i)^T over
    the ring, rho(s_i) e_j = e_j - 2 B(e_i, e_j) e_i with 2 B(e_i, e_i) = 2, 2 B(e_i, e_(i+-1)) = -c_m."""
    R = Ring(labels)
    r = len(labels) + 1
    twoB = [[R.const(0) for _ in range(r)] for _ in range(r)]
    for i in range(r):
        twoB[i][i] = R.const(2)
    for i, m in enumerate(labels):
        twoB[i][i + 1] = twoB[i + 1][i] = -R.two_cos(m)
    gens = []
    for i in range(r):
        rho = np.zeros((r, r, R.D), dtype=np.int64)
        for k in range(r):
            rho[k, k] += R.const(1)
        for j in range(r):
            rho[i, j] -= twoB[i][j]                     # row i: the e_i component of each image
        gens.append(np.ascontiguousarray(rho.transpose(1, 0, 2)))
    return R, gens


def _identity(R: Ring, r: int) -> IntArray:
    one = np.zeros((r, r, R.D), dtype=np.int64)
    for k in range(r):
        one[k, k, 0] = 1
    return one


def _closure(R: Ring, gens: list[IntArray], cap: int = 100000) -> list[IntArray]:
    one = _identity(R, gens[0].shape[0])
    seen = {one.tobytes(): one}
    frontier = [one]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = R.matmul(g, s)
                key = h.tobytes()
                if key not in seen:
                    seen[key] = h
                    nxt.append(h)
        frontier = nxt
        assert len(seen) <= cap, "the group is not finite"
    return list(seen.values())


def finite_group_order(labels: Sequence[int]) -> int:
    """the order of the finite Coxeter group of a linear diagram, by closure ([3,5] = H3: 120)"""
    R, gens = coxeter_generators(labels)
    return len(_closure(R, gens))


def _coset_reps(R: Ring, gens: list[IntArray], sub: Sequence[int], col: int) -> IntArray:
    """representatives of <s_i : i in sub> modulo the stabilizer of the dual vector of node col"""
    out: dict[bytes, IntArray] = {}
    for g in _closure(R, [gens[i] for i in sub]):
        out.setdefault(np.ascontiguousarray(g[:, col]).tobytes(), g)
    return np.stack(list(out.values()))


def _keys(M: IntArray, col: int) -> list[bytes]:
    K = np.ascontiguousarray(M[:, :, col, :]).reshape(M.shape[0], -1)
    return [row.tobytes() for row in K]


def honeycomb_rings(labels: Sequence[int], layers: int, chunk: int = 4096) -> list[Counter]:
    """Vertex completion (BDF sec. IV) on the regular tessellation of the linear Coxeter diagram labels: from one
    tile S_0, S_(k+1) = S_k with every tile that shares a vertex with S_k. Returns, for each new ring S_(k+1) - S_k,
    the Counter of its tiles' types: a tile's type is the number of its vertices on S_k (BDF's type-n unit cell)."""
    R, gens = coxeter_generators(labels)
    r = len(labels) + 1
    last = r - 1
    Hreps = _coset_reps(R, gens, range(r - 1), 0)           # a tile's vertices
    Kreps = _coset_reps(R, gens, range(1, r), last)         # a vertex's tiles
    frontier = _identity(R, r)[None]
    tiles = set(_keys(frontier, last))
    patch_vertices: set[bytes] = set()
    rings: list[Counter] = []
    for _ in range(layers):
        new_vertices = []
        for a in range(0, frontier.shape[0], chunk):
            V = R.matmul(frontier[a:a + chunk, None], Hreps[None]).reshape(-1, r, r, R.D)
            for key, v in zip(_keys(V, 0), V):
                if key not in patch_vertices:
                    patch_vertices.add(key)
                    new_vertices.append(v)
        new_tiles: dict[bytes, IntArray] = {}
        for a in range(0, len(new_vertices), chunk):
            C = R.matmul(np.stack(new_vertices[a:a + chunk])[:, None], Kreps[None]).reshape(-1, r, r, R.D)
            for key, c in zip(_keys(C, last), C):
                if key not in tiles and key not in new_tiles:
                    new_tiles[key] = c
        tiles.update(new_tiles)
        frontier = np.stack(list(new_tiles.values()))
        types: Counter = Counter()
        h = Hreps.shape[0]
        for a in range(0, frontier.shape[0], chunk):
            V = R.matmul(frontier[a:a + chunk, None], Hreps[None])
            keys = _keys(V.reshape(-1, r, r, R.D), 0)
            for t in range(V.shape[0]):
                types[sum(keys[t * h + j] in patch_vertices for j in range(h))] += 1
        rings.append(types)
    return rings


def vertex_completion_rings(p: int, q: int, layers: int) -> list[Counter]:
    """the rings of the {p, q} tessellation from one p-gon"""
    return honeycomb_rings((p, q), layers)


# ---------------------------------------------------------------------------------------------- Gram signatures

def _gram(labels: Sequence[int], conj: bool = False) -> NDArray[np.float64]:
    """the Gram matrix of a linear diagram, -c_m/2 off the diagonal; conj takes, for every irrational c_m, the
    smallest real root of its minimal polynomial instead (for c_5 = phi: 1 - phi, its Galois conjugate)."""
    r = len(labels) + 1
    G = np.eye(r)
    for i, m in enumerate(labels):
        c = two_cos(m)
        if conj and len(two_cos_minpoly(m)) > 2:
            c = min(float(complex(z).real) for z in sp.Poly(list(two_cos_minpoly(m)), X).nroots())
        G[i, i + 1] = G[i + 1, i] = -c / 2
    return G


def _inertia(G: NDArray[np.float64], tol: float = 1e-9) -> tuple[int, int, int]:
    ev = np.linalg.eigvalsh(G)
    return int((ev > tol).sum()), int((ev < -tol).sum()), int((abs(ev) <= tol).sum())


def gram_signature(labels: Sequence[int]) -> tuple[int, int, int]:
    """(positive, negative, zero) of the Gram matrix of a linear Coxeter diagram"""
    return _inertia(_gram(labels))


def vertex_groups_finite(labels: Sequence[int]) -> bool:
    """every vertex of the chamber (all walls but one) has a finite group: each principal minor of size r - 1 is
    positive definite (the chamber is compact)"""
    G = _gram(labels)
    return all(_inertia(np.delete(np.delete(G, i, 0), i, 1))[1:] == (0, 0) for i in range(G.shape[0]))


def restricted_signature(labels: Sequence[int]) -> tuple[int, int, int]:
    """the signature of the form restricted from Q(c_m) to Q, for one irrational quadratic label (as [3,5,3] over
    Q(sqrt5)): the sum of the signatures of the form and of its Galois conjugate"""
    irr = {m for m in labels if len(two_cos_minpoly(m)) > 2}
    assert len(irr) == 1 and len(two_cos_minpoly(next(iter(irr)))) == 3
    a, b = _inertia(_gram(labels)), _inertia(_gram(labels, conj=True))
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


# ---------------------------------------------------------------------------------------------- the storeys' chambers

def _storey_gram(n: int) -> NDArray[np.float64]:
    return np.array(series._cartan_exact(n), dtype=np.float64) / 2


def chamber_vertices(n: int) -> dict[str, int]:
    """E_n's chamber is a simplex; the vertex opposite wall i is where all other walls meet. Its kind is read from the
    diagram without node i: positive definite, finite (inside the space); positive semidefinite and singular, ideal
    (on the boundary); indefinite, beyond the boundary (Vinberg)."""
    G = _storey_gram(n)
    out = {"finite": 0, "ideal": 0, "beyond": 0}
    for i in range(n):
        _p, neg, zero = _inertia(np.delete(np.delete(G, i, 0), i, 1))
        out["beyond" if neg else ("ideal" if zero else "finite")] += 1
    return out


def chamber_has_finite_volume(n: int) -> bool:
    """the storey's Weyl group acts on a hyperbolic space (E_n's form Lorentzian) with a chamber of finite volume:
    no vertex beyond the boundary"""
    return series.kind_of_form(n) == "Lorentzian" and chamber_vertices(n)["beyond"] == 0


def storey_is_regular_tessellation_group(n: int) -> bool:
    """E_n's diagram is the path [p, q, ...] of a regular tessellation of hyperbolic space: a path with a label >= 4.
    The Coxeter label of two joined nodes is read from the Cartan matrix, m = 3 for an entry -1 (simply laced)."""
    edges = series.diagram(n)
    deg = Counter(v for e in edges for v in e)
    C = series._cartan_exact(n)
    labels = {3 for i, j in itertools.combinations(range(n), 2) if C[i][j] == -1}
    return all(d <= 2 for d in deg.values()) and any(m >= 4 for m in labels)


# ---------------------------------------------------------------------------------------------- triangle groups

def _bracket(k: int) -> sp.Expr:
    return sum(T ** i for i in range(k))


def steinberg_sum(p: int, q: int, r: int | None, xm: sp.Symbol | None = None) -> sp.Expr:
    """Steinberg's formula for Delta(p, q, r) on its three reflections a, b, c (m(a,b) = p, m(b,c) = q,
    m(a,c) = r; r None for oo): 1/W(1/t) = sum over finite parabolics T of (-1)^|T| / W_T(t), with W_(I2(m))(t) =
    [2][m], [m] = 1 + t + ... + t^(m-1). With xm given, [r] is written (1 - xm)/(1 - t), xm standing for t^r."""
    def dihedral(m: int | None, sym: sp.Symbol | None = None) -> sp.Expr:
        if m is None:
            return sp.Integer(0)
        brm = (1 - sym) / (1 - T) if sym is not None else _bracket(m)
        return 1 / (_bracket(2) * brm)
    return 1 - 3 / _bracket(2) + dihedral(p) + dihedral(q) + dihedral(r, xm)


def triangle_growth_numerator(p: int, q: int, r: int | None, xm: sp.Symbol | None = None) -> sp.Poly:
    """the numerator of Steinberg's sum in lowest terms; its largest root is the group's growth rate"""
    num, _den = sp.fraction(sp.factor(sp.together(steinberg_sum(p, q, r, xm))))
    return sp.Poly(sp.expand(num), T, *([xm] if xm is not None else []))


def triangle_growth_rate(p: int, q: int, r: int | None) -> float:
    f = triangle_growth_numerator(p, q, r)
    return max(abs(complex(z)) for z in f.nroots(n=30))       # number: 30 digits for sympy's nroots


def triangle_growth_denominator_matches_storey(m: int) -> bool:
    """Steinberg's sum for Delta(2, 3, m) is (t - 1) P_(m+3)(t) / ((t^m - 1)(t + 1)^2 (t^2 + t + 1)), P the Coxeter
    polynomial of E_(m+3): its zeros, the poles of the growth series at 1/t, are the storey's Coxeter eigenvalues"""
    P = series.coxeter_polynomial(m + 3).as_expr().subs(X, T)
    lhs = steinberg_sum(2, 3, m) * (T ** m - 1) * (T + 1) ** 2 * (T ** 2 + T + 1)
    return sp.cancel(lhs - (T - 1) * P) == 0


def triangle_identity_for_every_m() -> bool:
    """Steinberg's numerator for Delta(2, 3, m) with xm = t^m kept as a symbol is xm t (t^3 - t - 1) + t^3 + t^2 - 1
    (up to sign), and that is (t - 1) P_n(t) with xm = t^(n-3) for every storey n = m + 3 from E3 to E20."""
    xm = sp.Symbol("xm")
    closed = xm * T * (T ** 3 - T - 1) + T ** 3 + T ** 2 - 1
    f = triangle_growth_numerator(2, 3, 0, xm=xm).as_expr()
    if sp.expand(f - closed) != 0 and sp.expand(f + closed) != 0:
        return False
    for n in range(3, 21):                              # number: the storeys checked, E3 to E20
        P = series.coxeter_polynomial(n).as_expr().subs(X, T)
        if sp.expand((T - 1) * P - closed.subs(xm, T ** (n - 3))) != 0:
            return False
    return True


# ---------------------------------------------------------------------------------------------- E8's golden line

def golden_line_inflation(k: int, order: Sequence[int], root: int = 0) -> list[list[int]]:
    """E8's multiplication by phi (math.e8.icosian.phi_matrix of the Coxeter element word(order), Phi^2 = Phi + 1,
    inverse Phi - 1) to the power k, on the Z[phi]-line of the simple root e = a_root, in the basis (Phi e, e): an
    integer 2 x 2 matrix. The order of the basis is the order of the lengths, phi : 1 (Phi stretches by phi on the
    screen's half); the matrix is the same for every root, since Phi acts as phi on every Z[phi]-line."""
    from physics.math.e8 import icosian
    Phi = np.array(icosian.phi_matrix(tuple(order)), dtype=object)
    n = Phi.shape[0]
    one = np.array([[int(i == j) for j in range(n)] for i in range(n)], dtype=object)
    step = Phi if k >= 0 else Phi - one
    Pk = one
    for _ in range(abs(k)):
        Pk = Pk.dot(step)
    e = np.array([int(i == root) for i in range(n)], dtype=object)
    basis = [Phi.dot(e), e]
    i, j = next((i, j) for i, j in itertools.combinations(range(n), 2)
                if basis[0][i] * basis[1][j] - basis[0][j] * basis[1][i] != 0)
    det = basis[0][i] * basis[1][j] - basis[0][j] * basis[1][i]
    cols = []
    for v in basis:
        w = Pk.dot(v)                                    # w = a Phi e + b e, read on two coordinates
        a_num = w[i] * basis[1][j] - w[j] * basis[1][i]
        b_num = basis[0][i] * w[j] - basis[0][j] * w[i]
        assert a_num % det == 0 and b_num % det == 0
        a, b = int(a_num // det), int(b_num // det)
        assert all(w[t] == a * basis[0][t] + b * basis[1][t] for t in range(n))
        cols.append((a, b))
    return [[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]]
