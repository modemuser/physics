"""The screen in E8's algebra (run 2756, CRY-NEW-551): the layered screen's depth as a grading of the 248, the screen's
points as the weights of E9's basic module, each with its multiplicity.

1. The depth as an automorphism. A holon's depth is the class of P_5 x in A4*/A4 = Z/5 (modem.screen.layers). Read on the
   algebra: theta = exp(2 pi i ad h) with h = -f_j = -P_5 chi_j (one chronon's shadow, any j, negated; 5h lies in
   E8 = the coweight lattice), so theta E_a = e^(2 pi i <a, h>) E_a, theta H_i = H_i. It is forced: an element of the
   Cartan torus that fixes the 40 roots of A4 + A4' (the tick's five-fold part and its rest) lies in
   (A4 + A4')* / E8 = Z/5, so there are four non-trivial ones, c h for c = 1..4, grading by c . depth (the relabelling
   k -> c k of (Z/5)*, the Galois group of Q(zeta_5)); the chronon's shadow is the one with c = 1. Its Kac coordinates
   come from moving h into the fundamental alcove by affine Weyl reflections (Kac, ch. 8.6).
2. E9's basic module L(Lambda_0) (affine E8, level one). Its weights are Lambda_0 + lambda - d delta; the
   multiplicities come from Freudenthal's formula on the affine algebra (Kac, (11.14.1)),
       ((Lambda + rho|Lambda + rho) - (mu + rho|mu + rho)) mult(mu)
           = 2 sum_(alpha > 0) mult(alpha) sum_(j >= 1) (mu + j alpha|alpha) mult(mu + j alpha),
   with the positive roots of the algebra: the real ones beta + m delta (m >= 1 and any of the 240 beta, or m = 0 and
   beta > 0), multiplicity one, and the imaginary ones m delta, multiplicity the Cartan's dimension (read off the
   bracket: the basis vectors of weight nought); h^v from the bracket's Killing form. At the dominant weights
   Lambda_0 - n delta this is a recursion in n; every weight is affine-Weyl conjugate to one of them
   (t_lambda: Lambda_0 -> Lambda_0 + lambda - |lambda|^2/2 delta), and Freudenthal run directly at the other points
   agrees point by point. The generating function prod (1 - q^k)^-8 is not used.
3. The shadow. The module's weights at grade D (lambda with mult(Lambda_0 + lambda - D delta) > 0) are cast on the
   screen plane by the cut-and-project of modem.screen.layers: lambda -> n = five_coords(lambda), depth = sum n mod 5, kept
   when the hidden part lies in the window of its depth. Each screen point n carries the sum of the multiplicities of
   the weights over it: the fibre over n is a coset of A4' = E8 cap V_4 (which coset: fixed by the depth, the glue),
   so weight_D(n) = sum_(v in A4' + v_k) mult(D - (|n|^2 + |v|^2)/2).

The modem's side: it reads the machine's tick only through modem.screen.layers and modem.screen and names nothing.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.cache import freeze
from physics.math.counts import RANK, ROOT_COUNT
from physics.math.e8 import CARTAN, THETA
from physics.math.e8 import bracket
from physics.modem.screen import layers, screen_depth
from physics.modem import screen

FIVE = 5
Vec = tuple[Fraction, ...]
N5 = tuple[int, ...]


def _ip(u: Sequence[Fraction | int], v: Sequence[Fraction | int]) -> Fraction:
    return layers.ip(u, v)


# ================================================================================ 1. the depth as a grading of e8
@lru_cache(maxsize=1)
def grading_coweight() -> Vec:
    """h = -f_4 = -P_5 chi_4 in root coordinates (any f_j gives the same grading: f_j - f_4 pairs wholly with E8)"""
    return freeze(tuple(-c for c in layers.shadows()[FIVE - 1]))


def five_h() -> tuple[int, ...]:
    """5h, a vector of E8 (the coweight lattice): theta = exp(2 pi i ad(5h)/5)"""
    v = [5 * c for c in grading_coweight()]
    assert all(c.denominator == 1 for c in v), "5h is not in E8"
    return tuple(int(c) for c in v)


@lru_cache(maxsize=1)
def ad_five_h() -> NDArray[np.int64]:
    """ad(5h) on the 248, built from the bracket's structure constants: sum_i (5h)_i ad H_i"""
    ad = bracket.ad_matrices()
    x = five_h()
    out = np.zeros((bracket.DIM, bracket.DIM), dtype=np.int64)
    for i in range(RANK):
        if x[i]:
            out += x[i] * ad[ROOT_COUNT + i].astype(np.int64)
    return freeze(out)


@lru_cache(maxsize=1)
def grades() -> tuple[int, ...]:
    """the grade of each basis vector of the 248 (E_a: 5<a, h> mod 5; H_i: 0), read off the diagonal of ad(5h)"""
    A = ad_five_h()
    off = A - np.diag(np.diag(A))
    assert not off.any(), "ad h is not diagonal on the Chevalley basis"
    return freeze(tuple(int(v) % FIVE for v in np.diag(A)))


def eigenspace_dimensions() -> dict[int, int]:
    """dim of the eigenspace of theta = exp(2 pi i ad h) with eigenvalue e^(2 pi i k/5), k = 0..4"""
    c = Counter(grades())
    return {k: c[k] for k in range(FIVE)}


def is_automorphism() -> bool:
    """theta [x, y] = [theta x, theta y] on every basis pair: grade(i) + grade(j) = grade(k) mod 5 wherever
    [b_i, b_j] has a component on b_k (exhaustive over the structure constants)"""
    F = bracket.structure_constants()
    i, j, k = np.nonzero(F)
    g = np.asarray(grades(), dtype=np.int64)
    return bool((((g[i] + g[j] - g[k]) % FIVE) == 0).all())


def grading_agrees_with_screen_depth() -> bool:
    """every root's grade is modem.screen.screen_depth's depth (no relabelling needed for h = -f_j)"""
    g = grades()
    by = screen_depth.roots_by_depth()
    return all(g[e8.INDEX[e8.Root(r)]] == k for k, rs in by.items() for r in rs)


@lru_cache(maxsize=1)
def fixed_roots() -> tuple[e8.Root, ...]:
    g = grades()
    return freeze(tuple(r for idx, r in enumerate(e8.ROOTS) if g[idx] == 0))


def fixed_components() -> list[int]:
    """the sizes of the connected components of the fixed roots (joined when not orthogonal)"""
    R = list(fixed_roots())
    seen: set[int] = set()
    sizes = []
    for s in range(len(R)):
        if s in seen:
            continue
        stack, comp = [s], 0
        seen.add(s)
        while stack:
            a = stack.pop()
            comp += 1
            for b in range(len(R)):
                if b not in seen and e8.inner(R[a], R[b]) != 0:
                    seen.add(b)
                    stack.append(b)
        sizes.append(comp)
    return sorted(sizes)


def fixed_roots_are_the_ticks_split() -> bool:
    """the 40 fixed roots are E8's roots in V_5 (A4) and in V_4 (A4'), 20 each"""
    P5, PV4 = screen.P5(), screen.PV4()

    def inside(P: Sequence[Sequence[Fraction]], r: Sequence[int]) -> bool:
        return all(sum((P[a][b] * r[b] for b in range(RANK)), Fraction(0)) == r[a] for a in range(RANK))
    R = fixed_roots()
    n5 = sum(inside(P5, r) for r in R)
    n4 = sum(inside(PV4, r) for r in R)
    return n5 == 20 and n4 == 20 and n5 + n4 == len(R) == 40  # number: the 40 roots split 20 and 20 (the claim the function checks)


def split_index() -> int:
    """[E8 : span(fixed roots)] = [(A4 + A4')* : E8] (the glue), from the determinant of a Z-basis of the span"""
    rows = screen_depth._row_basis(np.array(fixed_roots(), dtype=np.int64))
    return abs(int(round(np.linalg.det(np.array(rows, dtype=float)))))


def gradings_of_the_split() -> dict[int, tuple[int, ...]]:
    """the torus elements of order dividing 5 that fix the split's roots: c h, c = 0..4 (the split's index is 5, so
    these are all of them); each root's grade under c h, which is c . depth mod 5"""
    assert split_index() == FIVE
    h5 = np.asarray(five_h(), dtype=np.int64)
    R = e8.ROOT_ARRAY
    base = (R @ CARTAN @ h5)
    out = {}
    for c in range(FIVE):
        g = tuple(int(v) % FIVE for v in c * base)
        out[c] = g
    return out


def gradings_are_the_galois_relabellings() -> bool:
    d = [layers.depth(r) for r in e8.ROOTS]
    return all(g == tuple((c * k) % FIVE for k in d) for c, g in gradings_of_the_split().items())


def _alcove_step(h: list[Fraction]) -> bool:
    """one affine Weyl reflection toward the fundamental alcove; False when h is in it"""
    a = [sum((int(CARTAN[i, j]) * h[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]   # <alpha_i, h>
    for i in range(RANK):
        if a[i] < 0:
            h[i] -= a[i]
            return True
    th = sum((THETA[i] * a[i] for i in range(RANK)), Fraction(0))                                   # <theta, h>
    if th > 1:
        for i in range(RANK):
            h[i] -= (th - 1) * THETA[i]
        return True
    return False


def kac_coordinates() -> tuple[int, ...]:
    """(s_0; s_1..s_8): h moved into the fundamental alcove, s_i = 5 <alpha_i, h>, s_0 = 5 (1 - <theta, h>); then
    sum a_i s_i = 5 with the marks a = (1; THETA)"""
    h = list(grading_coweight())
    while _alcove_step(h):
        pass
    a = [sum((int(CARTAN[i, j]) * h[j] for j in range(RANK)), Fraction(0)) for i in range(RANK)]
    th = sum((THETA[i] * a[i] for i in range(RANK)), Fraction(0))
    s = [FIVE * (1 - th)] + [FIVE * x for x in a]
    assert all(v.denominator == 1 and v >= 0 for v in s)
    out = tuple(int(v) for v in s)
    assert out[0] + sum(THETA[i] * out[i + 1] for i in range(RANK)) == FIVE
    return out


# ================================================================================ 2. E9's basic module
@lru_cache(maxsize=1)
def dual_coxeter() -> int:
    return bracket.dual_coxeter_number()


def imaginary_multiplicity() -> int:
    """mult(m delta) = the dimension of the Cartan: the basis vectors of g of weight nought under every H_i"""
    F = bracket.structure_constants()
    return sum(1 for b in range(bracket.DIM) if all(int(F[ROOT_COUNT + i, b, b]) == 0 and not F[ROOT_COUNT + i, b].any()
                                                   for i in range(RANK)))


@lru_cache(maxsize=None)
def _real_roots() -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    """(the 240 beta, their heights, the Gram C beta) of e8"""
    R = e8.ROOT_ARRAY
    return freeze((R, R.sum(axis=1), R @ CARTAN))


def _freudenthal_rhs(lam: NDArray[np.int64], d: int, mult: "Mult") -> int:
    """2 sum_(alpha > 0) mult(alpha) sum_j (mu + j alpha|alpha) mult(mu + j alpha) at mu = Lambda_0 + lam - d delta"""
    R, ht, RC = _real_roots()
    lb = RC @ lam                                   # (lambda|beta) for the 240 beta
    nl = int(lam @ CARTAN @ lam)
    total = 0
    for m in range(0, d + 1):
        pos = np.ones(len(R), dtype=bool) if m else ht > 0
        if m:
            jmax = d // m                          # the delta-depth d - j m stays >= 0
        else:                                      # |lambda + j beta|^2 <= 2 d: 2 j^2 + 2 j lb + nl - 2 d <= 0
            disc = lb[pos].astype(float) ** 2 - 2 * (nl - 2 * d)
            ok = disc >= 0
            jmax = int(np.floor(((-lb[pos][ok] + np.sqrt(disc[ok])) / 2).max())) + 1 if ok.any() else 0
        for j in range(1, jmax + 1):
            dd = d - j * m                         # the delta-depth of mu + j alpha
            n2 = nl + 2 * j * lb + 2 * j * j       # |lambda + j beta|^2
            mu = mult.array(dd, n2)                # mult at each beta (0 outside the support)
            total += int(((lb + m + 2 * j) * mu * pos).sum())
    imag = imaginary_multiplicity_cached()
    for m in range(1, d + 1):
        for j in range(1, d // m + 1):
            total += imag * m * mult.at(d - j * m, nl)
    return 2 * total


@lru_cache(maxsize=1)
def imaginary_multiplicity_cached() -> int:
    return imaginary_multiplicity()


def _lhs(lam: NDArray[np.int64], d: int) -> int:
    """(Lambda + rho|Lambda + rho) - (mu + rho|mu + rho) at level one: 2 d (h^v + 1) - 2 ht(lambda) - |lambda|^2"""
    return 2 * d * (dual_coxeter() + 1) - 2 * int(lam.sum()) - int(lam @ CARTAN @ lam)


class Mult:
    """the multiplicities of L(Lambda_0) at the dominant weights Lambda_0 - n delta (from Freudenthal), and at any
    Lambda_0 + lambda - d delta through its affine Weyl conjugate Lambda_0 - (d - |lambda|^2/2) delta"""

    def __init__(self, table: Sequence[int]) -> None:
        self.table = list(table)

    def dominant(self, n: int) -> int:
        if n < 0:
            return 0
        if n >= len(self.table):
            raise IndexError(f"depth {n} not computed")
        return self.table[n]

    def at(self, d: int, norm2: int) -> int:
        """mult(Lambda_0 + lambda - d delta) for |lambda|^2 = norm2 (even)"""
        assert norm2 % 2 == 0
        return self.dominant(d - norm2 // 2)

    def array(self, d: int, norm2: NDArray[np.int64]) -> NDArray[np.int64]:
        n = d - norm2 // 2
        t = np.asarray(self.table + [0], dtype=np.int64)
        if (n >= len(self.table)).any():
            raise IndexError("depth not computed")
        return np.where(n >= 0, t[np.clip(n, 0, len(self.table) - 1)], 0)


@lru_cache(maxsize=None)
def dominant_multiplicities(nmax: int) -> tuple[int, ...]:
    """mult(Lambda_0 - n delta), n = 0..nmax, by Freudenthal's recursion (every mu + j alpha it needs is deeper up)"""
    table = [1]
    zero = np.zeros(RANK, dtype=np.int64)
    for n in range(1, nmax + 1):
        rhs = _freudenthal_rhs(zero, n, Mult(table + [0]))     # the new entry is never read at depth n
        lhs = _lhs(zero, n)
        assert rhs % lhs == 0, (n, rhs, lhs)
        table.append(rhs // lhs)
    return freeze(tuple(table))


def weight_multiplicity_below_top(n: int) -> int:
    """the multiplicity n steps below the top (at the weights Lambda_0 + lambda - (n + |lambda|^2/2) delta)"""
    return dominant_multiplicities(max(n, 0))[n]


def weight_multiplicity(lam: Sequence[int], d: int) -> int:
    """mult(Lambda_0 + lambda - d delta), lambda in root coordinates"""
    lam = np.asarray(lam, dtype=np.int64)
    n2 = int(lam @ CARTAN @ lam)
    k = d - n2 // 2
    return 0 if k < 0 else weight_multiplicity_below_top(k)


def freudenthal_at(lam: Sequence[int], d: int) -> int:
    """Freudenthal's formula solved directly at mu = Lambda_0 + lam - d delta (any lam, not only the dominant ones),
    with the multiplicities of the higher weights taken from the table"""
    lam = np.asarray(lam, dtype=np.int64)
    lhs = _lhs(lam, d)
    if lhs == 0:
        return 1 if (d == 0 and not lam.any()) else 0
    rhs = _freudenthal_rhs(lam, d, Mult(list(dominant_multiplicities(d + 1))))
    assert rhs % lhs == 0, (tuple(lam), d, rhs, lhs)
    return rhs // lhs


def point_by_point(dmax: int) -> dict[tuple[int, int], int]:
    """Freudenthal at every lambda with |lambda|^2 <= 2 dmax + 2 and every d <= dmax: returns the count of points
    checked by (d, |lambda|^2), raising at the first disagreement with the affine-Weyl value"""
    pts = bracket.lattice_vectors_up_to(2 * dmax + 2)
    out: Counter[tuple[int, int]] = Counter()
    for lam in pts:
        n2 = e8.inner(lam, lam)
        for d in range(0, dmax + 1):
            if d == 0 and n2 == 0:
                continue
            got, want = freudenthal_at(lam, d), weight_multiplicity(lam, d)
            if got != want:
                raise AssertionError(f"Freudenthal at lambda={tuple(lam)}, d={d}: {got} != {want}")
            out[(d, n2)] += 1
    return dict(out)


def grade_dimensions_from_weights(nmax: int) -> tuple[int, ...]:
    """dim of grade n = sum over the lattice points lambda with |lambda|^2 <= 2n of mult(Lambda_0 + lambda - n delta),
    counted on the lattice itself (not from the theta series)"""
    pts = bracket.lattice_vectors_up_to(2 * nmax)
    shells = Counter(e8.inner(p, p) // 2 for p in pts)
    return tuple(sum(shells[j] * weight_multiplicity_below_top(n - j) for j in range(n + 1)) for n in range(nmax + 1))


# ================================================================================ 3. the shadow on the screen
@lru_cache(maxsize=1)
def a4_prime() -> NDArray[np.int64]:
    """a Z-basis (columns, root coordinates) of A4' = E8 cap V_4 = ker P_5"""
    P = screen.P5()
    D = math.lcm(*[x.denominator for row in P for x in row])
    M = np.array([[int(x * D) for x in row] for row in P], dtype=np.int64)
    B = screen_depth.integer_kernel(M)
    assert B.shape[1] == 4
    return freeze(B)


def lift(n: Sequence[int]) -> tuple[int, ...]:
    """a holon x of E8 over the screen point n (normal form n_4 = 0): sum_(j<4) n_j chi_j"""
    chi = screen.five_chi()
    x = np.zeros(RANK, dtype=np.int64)
    for j in range(FIVE - 1):
        x += int(n[j]) * np.asarray(chi[j], dtype=np.int64)
    return tuple(int(v) for v in x)


def _v4_coords(x: Sequence[int]) -> tuple[Fraction, ...]:
    """the V_4 part of x in the basis of A4' (rational)"""
    B = a4_prime()
    G = [[Fraction(int(v)) for v in row] for row in (B.T @ CARTAN @ B).tolist()]
    Gi = e8.exact_inverse(G)
    v4 = screen_depth.v4_part(x)
    btv = [_ip([int(c) for c in B[:, a]], v4) for a in range(4)]
    return tuple(sum((Gi[a][b] * btv[b] for b in range(4)), Fraction(0)) for a in range(4))


@lru_cache(maxsize=None)
def fibre_coset(k: int) -> tuple[Fraction, ...]:
    """the coset of A4' over the screen points of depth k, as its shift mod A4' (A4' coordinates in [0, 1))"""
    n = [0] * FIVE
    n[0] = k % FIVE
    y = _v4_coords(lift(n))
    return freeze(tuple(c - math.floor(c) for c in y))


def fibre_is_fixed_by_depth(points: Sequence[N5]) -> bool:
    """over every given screen point the A4' coset of its holons is the one of its depth"""
    for n in points:
        y = _v4_coords(lift(n))
        if tuple(c - math.floor(c) for c in y) != fibre_coset(layers.depth_n(n)):
            return False
    return True


def glue_is_a_bijection() -> bool:
    """the five depths sit over five different cosets of A4' in A4'* (the glue Z/5 pairs them one to one)"""
    return len({fibre_coset(k) for k in range(FIVE)}) == FIVE


@lru_cache(maxsize=None)
def fibre_theta(k: int, bound: int) -> tuple[tuple[Fraction, int], ...]:
    """(|v|^2, how many) for v in the coset A4' + v_k with |v|^2 <= bound (Fincke and Pohst on the shifted form)"""
    B = a4_prime()
    G = (B.T @ CARTAN @ B).astype(float)
    Gq = [[Fraction(int(v)) for v in row] for row in (B.T @ CARTAN @ B).tolist()]
    y0 = fibre_coset(k)
    U = np.linalg.cholesky(G).T
    c0 = np.array([float(v) for v in y0])
    out: Counter[Fraction] = Counter()
    a = [0] * 4

    def rec(i: int, rest: float) -> None:
        if i < 0:
            y = [y0[t] + a[t] for t in range(4)]
            nn = sum((y[s] * Gq[s][t] * y[t] for s in range(4) for t in range(4)), Fraction(0))
            if nn <= bound:
                out[nn] += 1
            return
        centre = -c0[i] - sum(U[i, j] * (a[j] + c0[j]) for j in range(i + 1, 4)) / U[i, i]
        r = math.sqrt(max(rest, 0.0)) / U[i, i]
        for v in range(math.ceil(centre - r - 1e-9), math.floor(centre + r + 1e-9) + 1):
            a[i] = v
            t = U[i, i] * (v - centre)
            rec(i - 1, rest - t * t)
        a[i] = 0
    rec(3, float(bound) + 1e-9)
    return freeze(tuple(sorted(out.items())))


def least_fibre_norm(k: int) -> Fraction:
    return fibre_theta(k, 4)[0][0]


def screen_weight(n: Sequence[int], grade: int) -> int:
    """how many states of the basic module at the grade sit on the screen point n: the sum of the multiplicities of
    the weights Lambda_0 + lambda - grade delta with lambda over n"""
    k = layers.depth_n(n)
    nn = layers.norm_n(n)
    room = 2 * grade - nn
    if room < 0:
        return 0
    total = 0
    for v2, cnt in fibre_theta(k, 2 * grade):
        if v2 > room:
            break
        x2 = nn + v2
        assert x2.denominator == 1 and int(x2) % 2 == 0
        total += cnt * weight_multiplicity(np.zeros(RANK, dtype=np.int64), grade - int(x2) // 2)
    return total


def covering_grade(radius: float) -> int:
    """the least grade at which every point of A4* with its screen part in the disc and its hidden part within the
    windows' circle carries a weight of the module"""
    return max(math.ceil((layers.norm_n(n) + least_fibre_norm(layers.depth_n(n))) / 2) for n in layers.candidates(radius))


def module_shadow(radius: float, grade: int, toward: tuple[int, int] | None = (0, 1)) -> dict[N5, int]:
    """the module's weights at the grade, cut and projected: screen point n -> its weight, for n with screen part in the
    disc, hidden part in the window of its depth, and weight > 0"""
    out = {}
    for n in layers.candidates(radius):
        if not layers.is_shown(n, toward):
            continue
        w = screen_weight(n, grade)
        if w:
            out[tuple(n)] = w
    return out


def screen_from_module_equals_layered_screen(radius: float, toward: tuple[int, int] | None = (0, 1)) -> bool:
    D = covering_grade(radius)
    return set(module_shadow(radius, D, toward)) == set(map(tuple, layers.shown(radius, toward)))


def shown_by_grade(radius: float, toward: tuple[int, int] | None = (0, 1)) -> list[int]:
    """how many points of the layered screen in the disc the module's weights reach at each grade up to the cover"""
    D = covering_grade(radius)
    pts = [n for n in layers.candidates(radius) if layers.is_shown(n, toward)]
    need = [math.ceil((layers.norm_n(n) + least_fibre_norm(layers.depth_n(n))) / 2) for n in pts]
    return [sum(1 for v in need if v <= g) for g in range(D + 1)]


# ================================================================================ the glue in the module's language
def coset_theta_a4(k: int, nmax: int) -> list[int]:
    """the theta series of the coset A4 + k of A4* (the screen's five-fold part) up to |x|^2/2 = nmax, as counts by
    |x|^2 (index 2 * norm, in fifths: norms are in (1/5)Z)"""
    S, U = screen_depth._float_rows()
    out: Counter[Fraction] = Counter()
    for n in screen_depth.box(math.sqrt(2 * nmax) + 1e-6, math.sqrt(2 * nmax) + 1e-6):
        if layers.depth_n(n) == k % FIVE:
            nn = layers.norm_n(n)
            if nn <= 2 * nmax:
                out[nn] += 1
    return [out[Fraction(t, FIVE)] for t in range(10 * nmax + 1)]


def glued_theta(nmax: int) -> tuple[int, ...]:
    """sum_k theta_(A4 + k) theta_(A4' + v_k) up to |x|^2 = 2 nmax: E8's theta series as five glued products"""
    out = [0] * (nmax + 1)
    for k in range(FIVE):
        a = coset_theta_a4(k, nmax)
        b = Counter({v2: c for v2, c in fibre_theta(k, 2 * nmax)})
        for t, ca in enumerate(a):
            if not ca:
                continue
            for v2, cb in b.items():
                x2 = Fraction(t, FIVE) + v2
                if x2 <= 2 * nmax:
                    assert x2.denominator == 1 and int(x2) % 2 == 0
                    out[int(x2) // 2] += ca * cb
    return tuple(out)


def e8_theta(nmax: int) -> tuple[int, ...]:
    """E8's theta series counted on the lattice: vectors of norm 2n"""
    shells = Counter(e8.inner(p, p) // 2 for p in bracket.lattice_vectors_up_to(2 * nmax))
    return tuple(shells[n] for n in range(nmax + 1))


def star_map_changes_a_weight(radius: float, grade: int) -> bool:
    """some point of A4* with its screen part in the disc whose module weight differs from its image's under the star
    map sigma_2 (f_j -> f_(2j), which swaps the screen plane and the window plane)"""
    return any(screen_weight(n, grade) != screen_weight(screen_depth.swap_n(n), grade)
               for n in layers.candidates(radius))
