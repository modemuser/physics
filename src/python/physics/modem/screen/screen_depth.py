"""One screen, seen by depth (run 2747, CRY-NEW-542): the two planes of the clock of five as each other's Galois
conjugates, each depth's share, the whole of E8 on all of the tick's clocks, and the layered screen's diffraction.

The layered screen (run 2729, modem.screen.layers): E8's shadow on the clock of five's 4-space V_5 is A4*, five classes
(the depth k = sum n_j mod 5); a point is shown when its part on the window plane V_(5,2) lies in the pentagon W_k.

1. The star map. P_(5,1) = (P_5 + K/sqrt5)/2 and P_(5,2) = (P_5 - K/sqrt5)/2 with K rational, so sqrt5 -> -sqrt5
   (phi -> 1 - phi) swaps the screen plane and the window plane: every Gram number of one is the conjugate of the
   other's. In the lattice this is the Galois element sigma_2 of Z[zeta_5]: the five chronon shadows permuted
   f_j -> f_(2j), a 4-cycle of S_5 = W(A4), three reflections in E8's mover roots, the identity on V_4: an element of
   E8's Weyl group that carries one plane onto the other and keeps every depth. The model set read with the roles
   swapped (the window plane as the screen, the screen's shadow of the same Delone cells as the windows) is the layered
   screen moved by it.
2. Each depth: density area(W_k) / covol(A4) (covol(A4) = sqrt(det A4) = sqrt5).
3. The whole of E8 on the tick's clocks, 8 = 4 + 2 + 1 + 1 (ker Phi_5, ker Phi_3, ker(w - 1), ker(w + 1)): each
   clock's lattice E8 cap V_d (an integer kernel), its shadow P_d(E8), and the glue E8 / (sum of the four).
4. Diffraction: for m in A4*, the Bragg amplitude at q = pi_s(m) is
       a(q) = (1/sqrt5) sum_(k=1..4) e^(2 pi i k_m k/5) int_(W_k) e^(2 pi i <pi_h(m), z>) dz
   (Baake and Grimm vol. 1, ch. 9, with the depth as the Z/5 part of the internal space; <m, y> = -k_m k/5 mod 1 for
   y of depth k), and the intensity |a|^2; the direct sum over a patch (a Gaussian taper) as the check.

It names nothing: no particle, no physical length. Reads modem.screen.layers, modem.screen, e8, the alphabet.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics.cache import freeze
from physics.math.counts import RANK
from physics.math.e8 import CARTAN
from physics.modem.screen import layers
from physics.modem import screen

FIVE = 5
CLOCKS = (5, 3, 1, 2)                 # the tick's clocks on E8: Phi_5, Phi_3, x - 1, x + 1 (4 + 2 + 1 + 1)
Golden = layers.Golden
N5 = tuple[int, ...]
Point = tuple[Golden, Golden]
IntArray = NDArray[np.int64]


def sqrt5() -> float:
    return 2 * alphabet.phi() - 1


# ----------------------------------------------------------------------------------------------- 1. the star map
def _pair_gram(norm: Any) -> tuple[Golden, ...]:
    """<v_0, v_j> from the package's exact norms: (|v_0 + v_j|^2 - |v_0|^2 - |v_j|^2)/2"""
    e = [tuple(int(i == j) for i in range(FIVE)) for j in range(FIVE)]
    out: list[Golden] = []
    for j in range(FIVE):
        s = tuple(a + b for a, b in zip(e[0], e[j]))
        out.append((norm(s) - norm(e[0]) - norm(e[j])) / 2 if j else norm(e[0]))
    return tuple(out)


@lru_cache(maxsize=1)
def screen_gram() -> tuple[Golden, ...]:
    """<s_0, s_j>, s_j = P_(5,1) f_j, exact in Q(phi)"""
    return freeze(_pair_gram(layers.screen_norm))


@lru_cache(maxsize=1)
def hidden_gram() -> tuple[Golden, ...]:
    """<u_0, u_j>, u_j = P_(5,2) f_j, exact in Q(phi)"""
    return freeze(_pair_gram(layers.hidden_norm))


def _in_basis(g: Sequence[Golden]) -> tuple[Point, ...]:
    """the five vectors in the basis of the first two, from the circulant Gram g_j = <v_0, v_j>"""
    def G(i: int, j: int) -> Golden:
        return g[(j - i) % FIVE]
    det = G(0, 0) * G(1, 1) - G(0, 1) * G(1, 0)
    return tuple(((G(0, j) * G(1, 1) - G(1, j) * G(0, 1)) / det, (G(0, 0) * G(1, j) - G(1, 0) * G(0, j)) / det)
                 for j in range(FIVE))


@lru_cache(maxsize=1)
def _s() -> tuple[Point, ...]:
    return freeze(_in_basis(screen_gram()))


def screen_n(n: Sequence[int]) -> Point:
    """the screen part sum n_j s_j in the basis (s_0, s_1), exact"""
    s = _s()
    return (sum((s[j][0] * n[j] for j in range(FIVE)), Golden(0)), sum((s[j][1] * n[j] for j in range(FIVE)), Golden(0)))


def conjugate(p: Point) -> Point:
    return (p[0].conjugate(), p[1].conjugate())


def swap_n(n: Sequence[int]) -> N5:
    """sigma_2: f_j -> f_(2j) on the coordinates n (the coefficient of f_j moves to f_(2j))"""
    out = [0] * FIVE
    for j in range(FIVE):
        out[2 * j % FIVE] = int(n[j])
    return layers.normal(out)


@lru_cache(maxsize=1)
def swap_matrix() -> IntArray:
    """sigma_2 on E8 (root coordinates): f_j -> f_(2j) on V_5, the identity on V_4"""
    f, PV4, P5 = layers.shadows(), screen.PV4(), screen.P5()
    cols = []
    for i in range(RANK):
        e = [int(i == j) for j in range(RANK)]
        n = layers.five_coords(e)
        v5 = [sum((Fraction(n[j]) * f[2 * j % FIVE][r] for j in range(FIVE)), Fraction(0)) for r in range(RANK)]
        v4 = [Fraction(PV4[r][i]) for r in range(RANK)]
        assert all(Fraction(P5[r][i]) + v4[r] == e[r] for r in range(RANK))
        col = [a + b for a, b in zip(v5, v4)]
        assert all(c.denominator == 1 for c in col), "sigma_2 is not whole on E8"
        cols.append([int(c) for c in col])
    return freeze(np.array(cols, dtype=np.int64).T)


@lru_cache(maxsize=1)
def swap_reflections() -> tuple[tuple[int, ...], ...]:
    """three mover roots whose reflections compose to sigma_2: the 4-cycle (1 2 4 3) of the f_j is (1 3)(1 4)(1 2),
    and the transposition (a b) is the reflection in the mover root f_a - f_b"""
    movers = {layers.five_coords(r): tuple(int(v) for v in r) for r in screen.movers()}

    def mover(a: int, b: int) -> tuple[int, ...]:
        return movers[layers.normal([int(j == a) - int(j == b) for j in range(FIVE)])]
    return freeze((mover(1, 3), mover(1, 4), mover(1, 2)))


def screen_window(k: int) -> tuple[Point, ...]:
    """the window of depth k read in the screen plane: the screen shadow of the Delone cell of A4 + k (basis s_0, s_1)"""
    return tuple(layers.hull(screen_n(n) for n in layers.least_vectors(k % FIVE)))


def is_shown_swapped(n: Sequence[int]) -> bool:
    """the roles swapped: n is kept when its SCREEN part lies in the screen-plane window of its depth (closed)"""
    W = screen_window(layers.depth_n(n))
    return layers.in_polygon(screen_n(n), W)


@lru_cache(maxsize=1)
def _float_rows() -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """orthonormal (x, y) of the five s_j and of the five u_j"""
    S = np.array([layers.screen_xy(tuple(int(i == j) for i in range(FIVE))) for j in range(FIVE)])
    U = np.array([layers.hidden_xy(layers.hidden_n(tuple(int(i == j) for i in range(FIVE)))) for j in range(FIVE)])
    return freeze((S, U))


def screen_vec(n: Sequence[int]) -> NDArray[np.float64]:
    return np.asarray(n, dtype=np.float64) @ _float_rows()[0]


def hidden_vec(n: Sequence[int]) -> NDArray[np.float64]:
    return np.asarray(n, dtype=np.float64) @ _float_rows()[1]


def box(screen_r: float, hidden_r: float) -> list[N5]:
    """every point of A4* (normal form n_4 = 0) with |pi_s| <= screen_r and |pi_h| <= hidden_r (Fincke and Pohst on
    the form |pi_s|^2/screen_r^2 + |pi_h|^2/hidden_r^2 <= 2, then both bounds checked)"""
    S, U = _float_rows()
    gram = (S[:4] @ S[:4].T) / screen_r ** 2 + (U[:4] @ U[:4].T) / hidden_r ** 2
    Uc = np.linalg.cholesky(gram).T
    out: list[N5] = []
    c = [0] * 4

    def rec(i: int, rest: float) -> None:
        if i < 0:
            n = tuple(c) + (0,)
            s, u = screen_vec(n), hidden_vec(n)
            if s @ s <= screen_r ** 2 + 1e-9 and u @ u <= hidden_r ** 2 + 1e-9:
                out.append(n)
            return
        centre = -sum(Uc[i, j] * c[j] for j in range(i + 1, 4)) / Uc[i, i]
        r = math.sqrt(max(rest, 0.0)) / Uc[i, i]
        for v in range(math.ceil(centre - r - 1e-9), math.floor(centre + r + 1e-9) + 1):
            c[i] = v
            t = Uc[i, i] * (v - centre)
            rec(i - 1, rest - t * t)
        c[i] = 0
    rec(3, 2.0 + 1e-9)
    return out


def shown_swapped(radius: float) -> list[N5]:
    """the swapped model set within radius (on the window plane, now the screen), closed windows"""
    rho = max(math.sqrt(float(layers.screen_norm(n))) for k in range(1, FIVE) for n in layers.least_vectors(k))
    return [n for n in box(rho * (1 + 1e-6), radius) if is_shown_swapped(n)]


# ----------------------------------------------------------------------------------------------- 2. each depth
def depth_share(k: int) -> Golden:
    """the share of depth k among the shown points: area(W_k) / sum of the areas, exact"""
    total = sum((layers.area(list(layers.window(j))) for j in range(1, FIVE)), Golden(0))
    return layers.area(list(layers.window(k))) / total if k % FIVE else Golden(0)


def density(k: int | None = None) -> float:
    """points per unit area of the screen (E8 units): area(W_k)/covol(A4), covol(A4) = sqrt(det A4) = sqrt5; all
    depths when k is None"""
    ks = range(1, FIVE) if k is None else [k % FIVE]
    return sum(layers.area_float(layers.window(j)) for j in ks if j) / sqrt5()


def roots_by_depth() -> dict[int, list[tuple[int, ...]]]:
    out: dict[int, list[tuple[int, ...]]] = {k: [] for k in range(FIVE)}
    for r in e8.ROOTS:
        out[layers.depth(r)].append(tuple(int(v) for v in r))
    return out


# ----------------------------------------------------------------------------------------------- 3. the whole of E8
def _cyclotomic(d: int) -> list[int]:
    return {1: [1, -1], 2: [1, 1], 3: [1, 1, 1], 5: [1, 1, 1, 1, 1]}[d]


def clock_operator(d: int) -> IntArray:
    """Phi_d(w) on E8, whole"""
    w = layers.tick().astype(np.int64)
    c = _cyclotomic(d)                       # coefficients from the highest power
    out = np.zeros((RANK, RANK), dtype=np.int64)
    for p, a in enumerate(reversed(c)):
        out += a * np.linalg.matrix_power(w, p)
    return out


def integer_kernel(A: IntArray) -> IntArray:
    """a Z-basis (columns) of {x in Z^n : A x = 0}, by unimodular column operations"""
    A = [[int(v) for v in row] for row in np.asarray(A)]
    m, n = len(A), len(A[0])
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0

    def swap(a: int, b: int) -> None:
        for M in (A, U):
            for row in M:
                row[a], row[b] = row[b], row[a]

    def addmul(dst: int, src: int, q: int) -> None:      # column dst -= q column src
        for M in (A, U):
            for row in M:
                row[dst] -= q * row[src]
    for r in range(m):
        if col >= n:
            break
        while True:
            nz = [j for j in range(col, n) if A[r][j]]
            if not nz:
                break
            p = min(nz, key=lambda j: abs(A[r][j]))
            swap(col, p)
            for j in range(col + 1, n):
                if A[r][j]:
                    addmul(j, col, A[r][j] // A[r][col])
            if all(A[r][j] == 0 for j in range(col + 1, n)):
                break
        if any(A[r][j] for j in range(col, n)):
            col += 1
    return np.array([[U[i][j] for j in range(col, n)] for i in range(n)], dtype=np.int64)


@lru_cache(maxsize=None)
def clock_lattice(d: int) -> IntArray:
    """E8 cap V_d (columns, root coordinates), V_d = ker Phi_d(w)"""
    return freeze(integer_kernel(clock_operator(d)))


def gram(B: NDArray[Any]) -> NDArray[Any]:
    return np.asarray(B).T @ CARTAN @ np.asarray(B)


def det_exact(M: NDArray[Any]) -> Fraction:
    return screen.matrix_det([[Fraction(v) for v in row] for row in np.asarray(M).tolist()])


def _projector(d: int) -> tuple[tuple[Fraction, ...], ...]:
    return {1: screen.P1, 2: screen.P2, 3: screen.P3, 5: screen.P5}[d]()


@lru_cache(maxsize=None)
def shadow_basis(d: int) -> tuple[tuple[Fraction, ...], ...]:
    """a Z-basis of P_d(E8), in the coordinates of clock_lattice(d)'s columns (rational)"""
    B = clock_lattice(d)
    k = B.shape[1]
    G = [[Fraction(int(v)) for v in row] for row in gram(B).tolist()]
    Ginv = e8.exact_inverse(G)
    P = _projector(d)
    coords = []
    for i in range(RANK):
        v = [Fraction(P[r][i]) for r in range(RANK)]                    # P_d e_i
        Bt_C_v = [sum((Fraction(int(B[r, a])) * int(CARTAN[r, s]) * v[s] for r in range(RANK) for s in range(RANK)
                       if B[r, a] and CARTAN[r, s] and v[s]), Fraction(0)) for a in range(k)]
        coords.append([sum((Ginv[a][b] * Bt_C_v[b] for b in range(k)), Fraction(0)) for a in range(k)])
    D = math.lcm(*[c.denominator for row in coords for c in row])
    M = np.array([[int(c * D) for c in row] for row in coords], dtype=np.int64)      # rows: the 8 images, scaled
    basis = _row_basis(M)
    return freeze(tuple(tuple(Fraction(int(v), D) for v in row) for row in basis))


def _row_basis(M: IntArray) -> list[list[int]]:
    """a Z-basis of the row span of an integer matrix (row reduction)"""
    rows = [[int(v) for v in r] for r in np.asarray(M)]
    n = len(rows[0])
    out: list[list[int]] = []
    for c in range(n):
        while True:
            nz = [r for r in rows if r[c]]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda r: abs(r[c]))
            for r in nz:
                if r is not p:
                    q = r[c] // p[c]
                    for j in range(n):
                        r[j] -= q * p[j]
        nz = [r for r in rows if r[c]]
        if nz:
            out.append(nz[0])
            rows = [r for r in rows if r is not nz[0]]
    return out


def shadow_gram(d: int) -> list[list[Fraction]]:
    B = clock_lattice(d)
    G = [[Fraction(int(v)) for v in row] for row in gram(B).tolist()]
    S = shadow_basis(d)
    k = len(G)
    return [[sum((S[a][i] * G[i][j] * S[b][j] for i in range(k) for j in range(k)), Fraction(0)) for b in range(len(S))]
            for a in range(len(S))]


def reduced_2d(G: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Lagrange-Gauss reduction of a 2 x 2 Gram"""
    a, b, c = Fraction(G[0][0]), Fraction(G[0][1]), Fraction(G[1][1])
    while True:
        if c < a:
            a, c = c, a
        q = round(b / a)
        if q == 0:
            break
        b, c = b - q * a, c - 2 * q * b + q * q * a
    return [[a, abs(b)], [abs(b), c]]


@lru_cache(maxsize=1)
def clock_glue() -> tuple[int, tuple[int, ...]]:
    """[E8 : L_5 + L_3 + L_1 + L_2] and the invariants of the glue group"""
    M = np.concatenate([clock_lattice(d) for d in CLOCKS], axis=1)
    idx = abs(det_exact(M))
    assert idx.denominator == 1
    inv = screen.smith_normal_form([[int(v) for v in row] for row in M.tolist()])
    return freeze((int(idx), tuple(int(v) for v in inv)))


def v4_part(x: Sequence[int]) -> tuple[Fraction, ...]:
    PV4 = screen.PV4()
    return tuple(sum((Fraction(PV4[r][i]) * int(x[i]) for i in range(RANK) if x[i]), Fraction(0)) for r in range(RANK))


def v5_part(x: Sequence[int]) -> tuple[Fraction, ...]:
    return layers.p5(x)


def shown_in_e8(x: Sequence[int], toward: tuple[int, int] | None = (0, 1)) -> bool:
    """the whole screen: x in E8 is shown when its window-plane part lies in the window of its depth"""
    return layers.is_shown(layers.five_coords(x), toward)


# ----------------------------------------------------------------------------------------------- 4. diffraction
@lru_cache(maxsize=None)
def window_xy(k: int) -> tuple[tuple[float, float], ...]:
    """W_k in the window plane's orthonormal (x, y), counter-clockwise"""
    P = [layers.hidden_xy(p) for p in layers.window(k % FIVE)]
    signed = 0.5 * sum(P[i - 1][0] * P[i][1] - P[i][0] * P[i - 1][1] for i in range(len(P)))
    return freeze(tuple(P if signed >= 0 else P[::-1]))


def polygon_ft(poly: Sequence[tuple[float, float]], h: Sequence[float]) -> complex:
    """int_poly e^(2 pi i <h, z>) dz for a counter-clockwise polygon (divergence theorem, edge by edge)"""
    hx, hy = float(h[0]), float(h[1])
    h2 = hx * hx + hy * hy
    if h2 < 1e-24:
        return complex(0.5 * abs(sum(poly[i - 1][0] * poly[i][1] - poly[i][0] * poly[i - 1][1] for i in range(len(poly)))))
    T, I = alphabet.turn(), alphabet.i()
    total = complex(0)
    for i in range(len(poly)):
        a, b = poly[i - 1], poly[i]
        dx, dy = b[0] - a[0], b[1] - a[1]
        kn = T * (hx * dy - hy * dx)                    # kappa . (outward normal * length), kappa = turn h
        beta = T * (hx * dx + hy * dy)
        ea = alphabet.spiral(hx * a[0] + hy * a[1])
        seg = ea if abs(beta) < 1e-12 else ea * (alphabet.spiral(beta / T) - 1) / (I * beta)
        total += kn / (I * T * T * h2) * seg
    return total


def amplitude(n: Sequence[int], gamma: Sequence[float] | None = None) -> complex:
    """the Bragg amplitude at q = pi_s(m), m = sum n_j f_j in A4* (windows moved by gamma: times e^(2 pi i <q*, gamma>))"""
    km = layers.depth_n(n)
    h = hidden_vec(n)
    a = sum((alphabet.spiral(Fraction(km * k, FIVE)) * polygon_ft(window_xy(k), h) for k in range(1, FIVE)),
            complex(0)) / sqrt5()
    return a if gamma is None else a * alphabet.spiral(float(h @ np.asarray(gamma, dtype=np.float64)))


def intensity(n: Sequence[int]) -> float:
    return abs(amplitude(n)) ** 2


def direct_amplitude(q: Sequence[float], pts_xy: NDArray[np.float64], width: float) -> complex:
    """sum_x g(x) e^(-2 pi i <q, x>) / int g, g a Gaussian of the given width about the patch's centre"""
    q = np.asarray(q, dtype=np.float64)
    g = np.exp(-(pts_xy * pts_xy).sum(1) / (2 * width * width))
    ph = alphabet.spiral(-(pts_xy @ q))
    return complex((g * ph).sum() / (alphabet.turn() * width * width))


def peaks(screen_r: float, hidden_r: float) -> list[tuple[float, N5]]:
    """(intensity, n) of the module points within the bounds, brightest first"""
    out = [(intensity(n), n) for n in box(screen_r, hidden_r)]
    return sorted(out, key=lambda t: -t[0])


def mirror_n(n: Sequence[int]) -> N5:
    """f_j -> f_(-j): sigma_2 twice, a mirror of each plane"""
    return swap_n(swap_n(n))


def turn_n(n: Sequence[int]) -> N5:
    """the tick: f_j -> f_(j+1)"""
    return layers.normal([int(n[(j - 1) % FIVE]) for j in range(FIVE)])


def generators_of_module() -> NDArray[np.float64]:
    """the five s_j on the screen: the Fourier module's generators"""
    return _float_rows()[0]


def _in_convex(p: NDArray[np.float64], poly: Sequence[tuple[float, float]]) -> bool:
    P = np.asarray(poly, dtype=np.float64)
    e = np.roll(P, -1, axis=0) - P
    d = p[None, :] - P
    return bool(((e[:, 0] * d[:, 1] - e[:, 1] * d[:, 0]) > 0).all())


def shown_moved(radius: float, gamma: Sequence[float]) -> list[N5]:
    """a regular member of the layered screen's hull: the windows moved by a generic gamma in the window plane (no point
    on an edge, so no cartwheel of singular rays); same diffraction intensities, amplitudes times e^(2 pi i <q*, gamma>)"""
    g = np.asarray(gamma, dtype=np.float64)
    rho = max(np.linalg.norm(np.asarray(window_xy(k)), axis=1).max() for k in range(1, FIVE)) + float(np.linalg.norm(g))
    return [n for n in box(radius, rho) if layers.depth_n(n) and _in_convex(hidden_vec(n) - g, window_xy(layers.depth_n(n)))]


def clock_action(d: int) -> list[list[Fraction]]:
    """the tick on E8 cap V_d in the basis clock_lattice(d) (whole: the lattice is kept)"""
    B = clock_lattice(d)
    w = layers.tick().astype(np.int64)
    G = [[Fraction(int(v)) for v in row] for row in gram(B).tolist()]
    Gi = e8.exact_inverse(G)
    BtCwB = (B.T @ CARTAN @ w @ B).tolist()
    k = B.shape[1]
    return [[sum((Gi[a][c] * int(BtCwB[c][b]) for c in range(k)), Fraction(0)) for b in range(k)] for a in range(k)]


def invariant_forms(d: int) -> list[list[list[Fraction]]]:
    """a basis of the symmetric forms X on E8 cap V_d kept by the tick (M^T X M = X), exact"""
    import sympy as sp
    M = sp.Matrix(clock_action(d))
    k = M.shape[0]
    idx = [(i, j) for i in range(k) for j in range(i, k)]
    syms = sp.symbols(f"x0:{len(idx)}")
    X = sp.zeros(k, k)
    for s, (i, j) in zip(syms, idx):
        X[i, j] = X[j, i] = s
    eqs = list(M.T * X * M - X)
    A, _ = sp.linear_eq_to_matrix(eqs, syms)
    out = []
    for v in A.nullspace():
        Y = [[Fraction(0)] * k for _ in range(k)]
        for c, (i, j) in zip(v, idx):
            Y[i][j] = Y[j][i] = Fraction(int(sp.fraction(c)[0]), int(sp.fraction(c)[1]))
        out.append(Y)
    return out


def signature(X: Sequence[Sequence[Any]]) -> tuple[int, int]:
    ev = np.linalg.eigvalsh(np.array([[float(v) for v in row] for row in X]))
    return int((ev > 1e-9).sum()), int((ev < -1e-9).sum())
