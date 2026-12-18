"""The screen's layers (run 2729): the depth of a holon, the classes of A4*, and Penrose's vertices.

E8 holds A4 = E8 cap V_5 and A4' = E8 cap V_4 (the tick's five-fold part and its rest) with index 5, glued by Z/5
(modem.screen, CRY-NEW-4). So E8's shadow on V_5 is not A4 but its weight lattice A4*, which falls into five classes
k = 0..4, A4*/A4 = Z/5; the class of a holon's V_5 part is fixed by the class of its V_4 part, where it sits in
space-time. The class is the holon's DEPTH on the screen.

Coordinates. The day's five chronons chi_j (screen.five_chi, w chi_j = chi_(j+1)) cast on V_5 the five weights
f_j = P_5 chi_j of SU(5)'s 5: <f_i, f_j> = delta_ij - 1/5, sum f_j = 0. Every P_5 x of a holon is sum_j n_j f_j with
whole n_j, unique up to adding (1, 1, 1, 1, 1); the normal form takes n_4 = 0, n_j = <x, f_j> - <x, f_4>. The depth
is k = sum_j n_j mod 5 (one chronon's shadow has depth 1). The screen part of x is sum_j n_j s_j, s_j = P_(5,1) f_j;
its hidden part sum_j n_j u_j, u_j = P_(5,2) f_j. All of it is exact in Q(phi): the Gram matrices of the s_j and of
the u_j come from the package's K = (2(w + w^-1) + I) P_5 with K^2 = 5 P_5 (P_(5,1) = (P_5 + K/sqrt5)/2,
sqrt5 = 2 phi - 1); a hidden point is written in the basis (u_0, u_1).

The windows, no radius put in: the window of depth k is the hidden shadow of the Delone cell of the coset A4 + k
around the origin, the hull of the coset's least vectors (5, 10, 10, 5 of them for k = 1..4): four pentagons
P, -phi P, phi P, -P; for k = 0 the origin is a lattice point and the window is that point. Their hull is the one
decagon of modem.screen.quasicrystal (the shadow of A4's Voronoi cell, blind to depth). These are de Bruijn's windows: the slices
of the 5-cube's shadow at the heights 1..4.

The windows sit on the lattice's own centre, where lattice points fall on their edges (de Bruijn's singular
gamma = 0). The shown set is taken closed (toward=None), or as the limit toward the hidden shadow of one chronon
(toward=(j, sign): the window moved by t sign u_j, t -> 0+); the ten limits are one set up to the tick's turns
(tests/machine/test_screen_layers.py), so no direction is put in.

Nothing here is put in: the chronons, P_5, K, Sigma and the tick are the package's; the classes, windows, regions and
frequencies follow from them.
"""
from __future__ import annotations

from collections.abc import Mapping
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Any, Iterable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math.e8 import CARTAN
from physics.math.counts import RANK
from physics.modem import screen
from physics.cache import freeze

FIVE = 5
Vec = tuple[Fraction, ...]
N5 = tuple[int, ...]


# ----------------------------------------------------------------------------------------------- the field Q(phi)
@dataclass(frozen=True)
class Golden:
    """a + b phi, a and b fractions, phi^2 = phi + 1: exact numbers of the screen."""
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    def __init__(self, a: Any = 0, b: Any = 0) -> None:
        object.__setattr__(self, "a", Fraction(a))
        object.__setattr__(self, "b", Fraction(b))

    @staticmethod
    def of(x: Any) -> "Golden":
        return x if isinstance(x, Golden) else Golden(x)

    def __add__(self, o: Any) -> "Golden":
        o = Golden.of(o)
        return Golden(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self) -> "Golden":
        return Golden(-self.a, -self.b)

    def __sub__(self, o: Any) -> "Golden":
        return self + (-Golden.of(o))

    def __rsub__(self, o: Any) -> "Golden":
        return Golden.of(o) - self

    def __mul__(self, o: Any) -> "Golden":
        o = Golden.of(o)
        return Golden(self.a * o.a + self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    __rmul__ = __mul__

    def conjugate(self) -> "Golden":
        """phi -> 1 - phi (the Galois turn, phi -> -1/phi)"""
        return Golden(self.a + self.b, -self.b)

    def norm(self) -> Fraction:
        return self.a * self.a + self.a * self.b - self.b * self.b

    def __truediv__(self, o: Any) -> "Golden":
        o = Golden.of(o)
        c, nrm = o.conjugate(), o.norm()
        p = self * c
        return Golden(p.a / nrm, p.b / nrm)

    def __pow__(self, k: int) -> "Golden":
        out = Golden(1)
        base = self if k >= 0 else Golden(1) / self
        for _ in range(abs(k)):
            out = out * base
        return out

    def sign(self) -> int:
        """the sign of a + b phi = (a + b/2) + (b/2) sqrt5, exactly"""
        r, q = self.a + self.b / 2, self.b / 2
        if r >= 0 and q >= 0:
            return 0 if r == 0 and q == 0 else 1
        if r <= 0 and q <= 0:
            return -1
        d = r * r - 5 * q * q
        if d == 0:
            return 0
        return (1 if r > 0 else -1) if d > 0 else (1 if q > 0 else -1)

    def __lt__(self, o: Any) -> bool:
        return (self - Golden.of(o)).sign() < 0

    def __le__(self, o: Any) -> bool:
        return (self - Golden.of(o)).sign() <= 0

    def __float__(self) -> float:
        return float(self.a) + float(self.b) * alphabet.phi()

    def __repr__(self) -> str:
        return f"({self.a} + {self.b} phi)"


Point = tuple[Golden, Golden]
ONE_OVER_ROOT5 = Golden(Fraction(-1, FIVE), Fraction(2, FIVE))          # 1/sqrt5 = (2 phi - 1)/5


# ----------------------------------------------------------------------------------------------- E8's shadow on V_5
def ip(u: Sequence[Any], v: Sequence[Any]) -> Fraction:
    """E8's form u^T C v, exact"""
    if all(isinstance(t, (int, np.integer)) for t in u) and all(isinstance(t, (int, np.integer)) for t in v):
        return Fraction(int(np.asarray(u, dtype=np.int64) @ CARTAN @ np.asarray(v, dtype=np.int64)))
    return sum((Fraction(u[i]) * int(CARTAN[i, j]) * Fraction(v[j]) for i in range(RANK) for j in range(RANK)
                if u[i] and v[j]), Fraction(0))


def p5(x: Sequence[Any]) -> Vec:
    P = _P5()
    return tuple(sum((P[i][j] * Fraction(x[j]) for j in range(RANK) if x[j]), Fraction(0)) for i in range(RANK))


@lru_cache(maxsize=1)
def _P5() -> tuple[tuple[Fraction, ...], ...]:
    return freeze(screen.P5())


@lru_cache(maxsize=1)
def shadows() -> tuple[Vec, ...]:
    """the five chronons' shadows f_j = P_5 chi_j on V_5"""
    return freeze(tuple(p5(c) for c in screen.five_chi()))


def five_coords(x: Sequence[Any]) -> N5:
    """the whole n_j with P_5 x = sum_j n_j f_j, normal form n_4 = 0: n_j = <x, f_j> - <x, f_4>"""
    f = shadows()
    a = [ip(x, fj) for fj in f]
    n = [v - a[FIVE - 1] for v in a]
    assert all(v.denominator == 1 for v in n), "not in E8's shadow A4*"
    return tuple(int(v) for v in n)


def depth_n(n: Sequence[int]) -> int:
    return sum(n) % FIVE


def depth(x: Sequence[Any]) -> int:
    """the class of P_5 x in A4*/A4: how many chronon shadows mod 5"""
    return depth_n(five_coords(x))


def chain_class(x: Sequence[Any], chain: Sequence[Sequence[int]]) -> int:
    """the quintality of x on an A4 chain alpha_1..alpha_4: sum_i i <x, alpha_i> mod 5 (Slansky's congruence class)"""
    total = sum(((i + 1) * ip(x, a) for i, a in enumerate(chain)), Fraction(0))
    assert total.denominator == 1
    return int(total) % FIVE


def normal(n: Sequence[int]) -> N5:
    """n up to the diagonal, with n_4 = 0"""
    return tuple(int(v) - int(n[FIVE - 1]) for v in n)


def lift(n: Sequence[int]) -> N5:
    """the representative of n with sum n in 0..4 (de Bruijn's height)"""
    c = (depth_n(n) - sum(n)) // FIVE
    return tuple(int(v) + c for v in n)


def norm_n(n: Sequence[int]) -> Fraction:
    """|sum n_j f_j|^2 = sum n_j^2 - (sum n_j)^2/5"""
    return sum(v * v for v in n) - Fraction(sum(n) ** 2, FIVE)


@lru_cache(maxsize=1)
def tick() -> NDArray[np.int64]:
    """the tick w of the screen's own order (w chi_j = chi_(j+1))"""
    return freeze(np.array(screen.tick_powers()[1], dtype=np.int64))


def _matrix_on_n(M: Sequence[Sequence[int]] | NDArray[Any]) -> NDArray[np.int64]:
    """a map of E8 commuting with P_5, read on n (columns: the lifted images of the f_j)"""
    A = np.asarray(M, dtype=np.int64)
    cols: list[N5] = []
    for fj in shadows():
        img = tuple(sum((int(A[i, k]) * fj[k] for k in range(RANK)), Fraction(0)) for i in range(RANK))
        cols.append(lift(five_coords(img)))
    return np.array(cols, dtype=np.int64).T


@lru_cache(maxsize=1)
def tick_on_n() -> NDArray[np.int64]:
    return freeze(_matrix_on_n(tick()))


@lru_cache(maxsize=1)
def inflation() -> NDArray[np.int64]:
    """Sigma = I + w + w^-1 (screen.sigma_matrix), read on n"""
    return freeze(_matrix_on_n(screen.sigma_matrix()))


def inflate(n: Sequence[int]) -> N5:
    return normal(tuple(int(v) for v in inflation() @ np.array(n)))


# ----------------------------------------------------------------------------------------------- the two planes
@lru_cache(maxsize=1)
def _grams() -> tuple[tuple[Golden, ...], tuple[Golden, ...]]:
    """<s_0, s_j> and <u_0, u_j>, exact: P_(5,1) = (P_5 + K/sqrt5)/2, P_(5,2) = (P_5 - K/sqrt5)/2"""
    f = shadows()
    K = screen.K_operator()
    Kf = [tuple(sum((K[i][k] * fj[k] for k in range(RANK)), Fraction(0)) for i in range(RANK)) for fj in f]
    gs: list[Golden] = []
    gu: list[Golden] = []
    for j in range(FIVE):
        a, b = ip(f[0], f[j]), ip(f[0], Kf[j])
        gs.append((Golden(a) + ONE_OVER_ROOT5 * b) / 2)
        gu.append((Golden(a) - ONE_OVER_ROOT5 * b) / 2)
    return freeze((tuple(gs), tuple(gu)))


def _in_basis(g: Sequence[Golden]) -> tuple[Point, ...]:
    """the five vectors in the basis of the first two, from their Gram g_j = <v_0, v_j> (the Gram is circulant)"""
    def G(i: int, j: int) -> Golden:
        return g[(j - i) % FIVE]
    det = G(0, 0) * G(1, 1) - G(0, 1) * G(1, 0)
    out: list[Point] = []
    for j in range(FIVE):
        r0, r1 = G(0, j), G(1, j)
        out.append(((r0 * G(1, 1) - r1 * G(0, 1)) / det, (G(0, 0) * r1 - G(1, 0) * r0) / det))
    return tuple(out)


@lru_cache(maxsize=1)
def _u() -> tuple[Point, ...]:
    return freeze(_in_basis(_grams()[1]))


def _norm_in(n: Sequence[int], g: Sequence[Golden]) -> Golden:
    return sum((g[(j - i) % FIVE] * (n[i] * n[j]) for i in range(FIVE) for j in range(FIVE) if n[i] and n[j]), Golden(0))


def screen_norm(n: Sequence[int]) -> Golden:
    """|sum n_j s_j|^2, exact"""
    return _norm_in(n, _grams()[0])


def hidden_norm(n: Sequence[int]) -> Golden:
    return _norm_in(n, _grams()[1])


def hidden_n(n: Sequence[int]) -> Point:
    """the hidden part sum n_j u_j in the basis (u_0, u_1)"""
    u = _u()
    return (sum((u[j][0] * n[j] for j in range(FIVE)), Golden(0)), sum((u[j][1] * n[j] for j in range(FIVE)), Golden(0)))


@lru_cache(maxsize=1)
def _float_planes() -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    chi = screen.five_chi()
    return freeze(((np.array([screen.project_screen(c) for c in chi]), np.array([screen.project_window(c)[0] for c in chi]))))


def screen_xy(n: Sequence[int]) -> tuple[float, float]:
    S = _float_planes()[0]
    v = np.asarray(n, dtype=np.float64) @ S
    return float(v[0]), float(v[1])


def hidden_xy(p: Point) -> tuple[float, float]:
    """a hidden point in the orthonormal coordinates of screen.project_window"""
    P = _float_planes()[1]
    v = float(p[0]) * P[0] + float(p[1]) * P[1]
    return float(v[0]), float(v[1])


# ----------------------------------------------------------------------------------------------- polygons in Q(phi)
def key(p: Point) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (p[0].a, p[0].b, p[1].a, p[1].b)


def _cross(o: Point, a: Point, b: Point) -> Golden:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def _cross_dir(a: Point, b: Point, d: Point) -> Golden:
    return (b[0] - a[0]) * d[1] - (b[1] - a[1]) * d[0]


def hull(pts: Iterable[Point]) -> list[Point]:
    """the convex hull, counter-clockwise in the basis (u_0, u_1), exact"""
    p = sorted({key(q): q for q in pts}.values(), key=lambda q: (float(q[0]), float(q[1])))
    if len(p) < 3:
        return p

    def half(seq: list[Point]) -> list[Point]:
        out: list[Point] = []
        for q in seq:
            while len(out) >= 2 and _cross(out[-2], out[-1], q).sign() <= 0:
                out.pop()
            out.append(q)
        return out
    lo, up = half(p), half(p[::-1])
    return lo[:-1] + up[:-1]


def in_polygon(p: Point, poly: Sequence[Point]) -> bool:
    """p in the closed convex polygon (counter-clockwise)"""
    if len(poly) == 1:
        return key(p) == key(poly[0])
    return all(_cross(poly[i - 1], poly[i], p).sign() >= 0 for i in range(len(poly)))


def in_polygon_toward(p: Point, poly: Sequence[Point], d: Point) -> bool:
    """p in the polygon moved by t d, t -> 0+ (p - t d inside): on an edge, kept when d points across it inward"""
    if len(poly) == 1:
        return False
    for i in range(len(poly)):
        c = _cross(poly[i - 1], poly[i], p).sign()
        if c < 0:
            return False
        if c == 0:
            s = _cross_dir(poly[i - 1], poly[i], d).sign()
            assert s != 0, "the direction runs along an edge"
            if s > 0:
                return False
    return True


def area(poly: Sequence[Point]) -> Golden:
    """the area in units of the parallelogram (u_0, u_1)"""
    return sum((poly[i - 1][0] * poly[i][1] - poly[i][0] * poly[i - 1][1] for i in range(len(poly))), Golden(0)) / 2


def area_float(poly: Sequence[Point]) -> float:
    xy = [hidden_xy(p) for p in poly]
    return 0.5 * abs(sum(xy[i - 1][0] * xy[i][1] - xy[i][0] * xy[i - 1][1] for i in range(len(xy))))


def _translate(poly: Sequence[Point], v: Point) -> list[Point]:
    return [(x + v[0], y + v[1]) for x, y in poly]


# ----------------------------------------------------------------------------------------------- the windows
@lru_cache(maxsize=None)
def least_vectors(k: int) -> tuple[N5, ...]:
    """the least vectors of the coset A4 + k of A4*, in n (lifted)"""
    k %= FIVE
    if k == 0:
        return freeze((((0,) * FIVE,)))
    found: dict[N5, Fraction] = {}
    for c in itertools.product(range(-2, 3), repeat=FIVE - 1):
        n = tuple(c) + (0,)
        if depth_n(n) == k:
            found[lift(n)] = norm_n(n)
    least = min(found.values())
    return freeze(tuple(sorted(n for n, v in found.items() if v == least)))


@lru_cache(maxsize=None)
def window(k: int) -> tuple[Point, ...]:
    """the window of depth k: the hidden shadow of the Delone cell of A4 + k around the origin"""
    return freeze(tuple(hull(hidden_n(n) for n in least_vectors(k % FIVE))))


def _direction(toward: tuple[int, int]) -> Point:
    j, s = toward
    u = _u()[j % FIVE]
    return (u[0] * s, u[1] * s)


def is_shown(n: Sequence[int], toward: tuple[int, int] | None = None) -> bool:
    """the hidden part of n in the window of its depth (closed, or the limit toward a chronon's shadow)"""
    W, p = window(depth_n(n)), hidden_n(n)
    return in_polygon(p, W) if toward is None else in_polygon_toward(p, W, _direction(toward))


def on_edge(n: Sequence[int]) -> bool:
    W, p = window(depth_n(n)), hidden_n(n)
    return len(W) > 1 and in_polygon(p, W) and any(_cross(W[i - 1], W[i], p).sign() == 0 for i in range(len(W)))


def _enumerate(gram: NDArray[np.float64], bound: float) -> list[tuple[int, ...]]:
    """every whole c with c^T gram c <= bound (Fincke and Pohst)"""
    U = np.linalg.cholesky(gram).T
    m = len(U)
    out: list[tuple[int, ...]] = []
    c = [0] * m

    def rec(i: int, rest: float) -> None:
        if i < 0:
            out.append(tuple(c))
            return
        centre = -sum(U[i, j] * c[j] for j in range(i + 1, m)) / U[i, i]
        r = math.sqrt(max(rest, 0.0)) / U[i, i]
        for v in range(math.ceil(centre - r - 1e-9), math.floor(centre + r + 1e-9) + 1):
            c[i] = v
            t = U[i, i] * (v - centre)
            rec(i - 1, rest - t * t)
        c[i] = 0
    rec(m - 1, bound + 1e-9)
    return out


def candidates(radius: float) -> list[N5]:
    """every point of A4* (normal form) with its screen part within radius and its hidden part within the windows'
    circle"""
    S, P = _float_planes()
    out: list[N5] = []
    rho = max(math.sqrt(float(hidden_norm(n))) for k in range(1, FIVE) for n in least_vectors(k)) * (1 + 1e-6)
    gram = (S[:4] @ S[:4].T) / radius ** 2 + (P[:4] @ P[:4].T) / rho ** 2
    for c in _enumerate(gram, 2.0):
        n = tuple(c) + (0,)
        xy = np.asarray(n, dtype=np.float64) @ S
        if xy @ xy <= radius * radius + 1e-9 and float(hidden_norm(n)) <= rho * rho:
            out.append(n)
    return out


def shown(radius: float, toward: tuple[int, int] | None = (0, 1)) -> list[N5]:
    """the shown points of A4* on the screen within radius, depths 1..4 through their pentagons (and the origin, at
    depth 0, when the windows are closed)"""
    return [n for n in candidates(radius) if is_shown(n, toward)]


# ----------------------------------------------------------------------------------------------- patterns
def _star_of(nbrs: Iterable[tuple[int, int]]) -> tuple[int, ...]:
    """edges +f_j at 2j tenths of a turn, -f_j at 2j + 5 (s_j is s_0 turned by j fifths), up to the ten turns"""
    t = sorted((2 * j + (0 if s > 0 else FIVE)) % (2 * FIVE) for j, s in nbrs)
    return min(tuple(sorted((v + q) % (2 * FIVE) for v in t)) for q in range(2 * FIVE))


Config = tuple[tuple[int, ...], bool]


def configuration(n: Sequence[int], pts: set[N5] | frozenset[N5]) -> Config:
    """(the edge star, deep): the neighbours n +- f_j in the set, and whether the depth is 2 or 3 (a deep hole's
    coset) rather than 1 or 4 (a shallow one's)"""
    nb = [(j, s) for j in range(FIVE) for s in (1, -1)
          if normal(tuple(v + s * int(i == j) for i, v in enumerate(n))) in pts]
    return _star_of(nb), depth_n(n) in (2, 3)


def _split(poly: list[Point], a: Point, b: Point) -> list[list[Point]]:
    c = [_cross(a, b, p) for p in poly]
    sg = [x.sign() for x in c]
    if all(s >= 0 for s in sg) or all(s <= 0 for s in sg):
        return [poly]
    left: list[Point] = []
    right: list[Point] = []
    for i in range(len(poly)):
        p, q, cp, cq = poly[i - 1], poly[i], c[i - 1], c[i]
        sp, sq = sg[i - 1], sg[i]
        if sp * sq < 0:
            t = cp / (cp - cq)
            m = (p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t)
            left.append(m)
            right.append(m)
        if sq >= 0:
            left.append(q)
        if sq <= 0:
            right.append(q)
    return [x for x in (left, right) if len(x) >= 3]


def _neighbour_windows(k: int) -> list[tuple[int, int, list[Point]]]:
    """for depth k: the windows a point's hidden part must lie in for n + s f_j to be shown, W_(k+s) - s u_j (depth 0
    never shown in the limit)"""
    u = _u()
    out: list[tuple[int, int, list[Point]]] = []
    for j in range(FIVE):
        for s in (1, -1):
            kk = (k + s) % FIVE
            if kk:
                out.append((j, s, _translate(window(kk), (u[j][0] * (-s), u[j][1] * (-s)))))
    return out


@lru_cache(maxsize=None)
def regions(k: int) -> tuple[tuple[tuple[Point, ...], Config], ...]:
    """the window of depth k cut into cells by every edge of every neighbour window; each cell with its
    configuration (read at its centroid, which lies on no edge)"""
    cells = [list(window(k))]
    nws = _neighbour_windows(k)
    for _, _, W in nws:
        for i in range(len(W)):
            cells = [piece for cell in cells for piece in _split(cell, W[i - 1], W[i])]
    out: list[tuple[tuple[Point, ...], Config]] = []
    for cell in cells:
        cx = sum((p[0] for p in cell), Golden(0)) / len(cell)
        cy = sum((p[1] for p in cell), Golden(0)) / len(cell)
        nb = [(j, s) for j, s, W in nws if in_polygon((cx, cy), W)]
        out.append((tuple(cell), (_star_of(nb), k in (2, 3))))
    return freeze(tuple(out))


@lru_cache(maxsize=1)
def frequencies() -> Mapping[Config, Golden]:
    """each configuration's share of the windows' area, exact in Q(phi)"""
    total = sum((area(list(window(k))) for k in range(1, FIVE)), Golden(0))
    out: dict[Config, Golden] = {}
    for k in range(1, FIVE):
        for cell, conf in regions(k):
            out[conf] = out.get(conf, Golden(0)) + area(list(cell)) / total
    return freeze(out)


def configuration_of_region(n: Sequence[int], toward: tuple[int, int] = (0, 1)) -> Config:
    """the configuration carried by the cell that holds n's hidden part (in the limit toward the chronon's shadow)"""
    p, d = hidden_n(n), _direction(toward)
    found = [conf for cell, conf in regions(depth_n(n)) if in_polygon_toward(p, cell, d)]
    assert len(found) == 1, found
    return found[0]


def neighbourhoods(centres: Sequence[N5], pts: Sequence[N5], radius: float) -> list[frozenset[N5]]:
    """for each centre, the offsets (exact, in n) of the points within radius on the screen"""
    S = _float_planes()[0]
    A = np.array(pts, dtype=np.int64)
    XY = A.astype(np.float64) @ S
    out: list[frozenset[N5]] = []
    for c in centres:
        diff = XY - np.asarray(c, dtype=np.float64) @ S
        d: NDArray[np.float64] = np.sqrt((diff * diff).sum(axis=1))
        sel = A[(d <= radius + 1e-9) & (d > 1e-9)] - np.asarray(c, dtype=np.int64)
        out.append(frozenset(tuple(int(v) for v in row) for row in sel))
    return out


# ----------------------------------------------------------------------------------------------- edges and tiles
def _step(n: Sequence[int], *js: int) -> N5:
    """n moved by one chronon shadow f_j for each j given (normal form)"""
    m = [int(v) for v in n]
    for j in js:
        m[j] += 1
    return normal(m)


def edges(pts: Sequence[N5]) -> list[tuple[int, int, int]]:
    """the edges of a patch: (i, j, k) with pts[k] = pts[i] + f_j, one chronon's shadow apart (the depth steps
    k -> k + 1 along it)"""
    at = {normal(n): i for i, n in enumerate(pts)}
    return [(i, j, at[m]) for i, n in enumerate(pts) for j in range(FIVE) if (m := _step(n, j)) in at]


def rhombi(pts: Sequence[N5]) -> list[tuple[int, int, int, int]]:
    """the tiles of a patch: (n, n + f_i, n + f_i + f_j, n + f_j), i < j, all four in the patch, as indices"""
    at = {normal(n): i for i, n in enumerate(pts)}
    out: list[tuple[int, int, int, int]] = []
    for i0, n in enumerate(pts):
        for i, j in itertools.combinations(range(FIVE), 2):
            q = (_step(n, i), _step(n, i, j), _step(n, j))
            if all(m in at for m in q):
                out.append((i0, at[q[0]], at[q[1]], at[q[2]]))
    return out
