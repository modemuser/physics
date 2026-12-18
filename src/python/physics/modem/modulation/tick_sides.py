"""The two sides of the tick: E8's Coxeter element and E9's, bits and waves (run 2740, CRY-NEW-536).

The tick w = s_0 s_1 ... s_8 is E9's Coxeter element read on E8; E8's own Coxeter element in the tick's order is
c' = s_theta w (run 2597): they differ by s_theta, the finite part of E9's node s_0 = t(theta) s_theta (Humphreys 4.3).

    w  (x - 1)(x + 1) Phi_3 Phi_5   a still line and the clocks of 2, 3, 5 SIDE BY SIDE   the waves
    c' Phi_30                       the same three clocks MULTIPLIED, one turn of 30       the bits

A root a read once a tick through theta gives a word of thirty bits on each side,
    g_t = <w^t a, theta>,     h_t = <c'^t a, theta>,
and the two words live on complementary frequencies of the day: h on the eight units k mod 30 (E8's exponents, every
root lighting all eight), g on 0; 15; 10, 20; 6, 12, 18, 24 (the steady part and the carriers of 2, 3, 5). By the
Chinese remainder theorem (t <-> t mod 2, 3, 5) c''s frequencies are the SUMS of one frequency of each of w's clocks,
w's are their UNION. The modem's modulation (Ramanujan's filters on the word, `word_carrier`) is exactly w's
eigenspace projection read through theta (`carrier_reading`), and it reads nothing of a c' word: the passage from the
bits side to the waves side is no filter; it is s_theta at every tick, w^t = (s_theta c')^t. Mixing the waves (the
product of a root's three carriers, `mixed_as_bits`) lands on the bits side, as (1/30) the c' word of a lattice vector
of norm 60, never a root's.

The two screens are single Fourier bins of the two words: run 2737's 30-fold screen (c''s plane P_1) is bin k = 1 of
the c' word, run 2729's layered screen (w's five-fold plane) is bin k = 6 of the w word.

Nothing here is put in: the two elements, E9's lattice and the readings come from E8, E9's node and the modem.
"""
from __future__ import annotations

import cmath
import math
from collections import deque
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math.e8 import CARTAN, EDGES, I8, ROOTS, S, THETA, Root, word
from physics.machine.tick import order_in_use
from physics.modem import modulation
from physics.math.counts import DAY, RANK
from physics.cache import freeze, tick_cache

IntArray = NDArray[np.int64]
_THETA_ROW: IntArray = np.array(THETA, dtype=np.int64) @ CARTAN          # <x, theta> = _THETA_ROW . x
E9_EDGES: tuple[tuple[int, int], ...] = tuple(EDGES) + ((0, 8),)          # E9's tree: E8's and the affine node 0 on 8
TOL = 1e-9


# ---------------------------------------------------------------------------------------------- the two elements

def tick_w() -> IntArray:
    """w: the nine reflections in the tick's standard order (node 0 applied last), whatever config says"""
    return word(order_in_use())


def c_prime() -> IntArray:
    """c' = s_theta w: the eight reflections in the tick's order, E8's Coxeter element"""
    return word([k for k in order_in_use() if k != 0])


def s_theta() -> IntArray:
    """the reflection in the highest root: s_0's finite part"""
    return S[0]


def pairing_with_theta(x: Sequence[Fraction | int]) -> Fraction:
    return sum((Fraction(int(c)) * Fraction(v) for c, v in zip(_THETA_ROW, x)), Fraction(0))


def affine_s0(x: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
    """E9's node on the affine space (simple-root coordinates): s_0(x) = x - (<x, theta> - 1) theta = s_theta(x) +
    theta, the reflection in the wall <x, theta> = 1 (Humphreys 4.3: s_0 = t(theta-check) s_theta)"""
    p = pairing_with_theta(x)
    return tuple(Fraction(v) - (p - 1) * int(t) for v, t in zip(x, THETA))


# ---------------------------------------------------------------------------------------------- E9's own lattice

def _e9_cartan() -> IntArray:
    M = np.zeros((RANK + 1, RANK + 1), dtype=np.int64)
    M[1:, 1:] = CARTAN
    col = -(CARTAN @ np.array(THETA, dtype=np.int64))          # <alpha_0, alpha_i> = <-theta, alpha_i>
    M[0, 0] = 2
    M[0, 1:] = col
    M[1:, 0] = col
    return M


E9_CARTAN: IntArray = _e9_cartan()
DELTA9: tuple[int, ...] = (1, *THETA)                           # delta = alpha_0 + theta, the kernel of E9's form


def e9_reflection(k: int) -> IntArray:
    """s_k on E9's root lattice (coordinates on alpha_0 .. alpha_8): x -> x - <x, alpha_k> alpha_k"""
    e = np.zeros(RANK + 1, dtype=np.int64)
    e[k] = 1
    return np.eye(RANK + 1, dtype=np.int64) - np.outer(e, E9_CARTAN[k])


def e9_tick() -> IntArray:
    """E9's Coxeter element on its own lattice, the nine reflections in the standard order (first listed first)"""
    M = np.eye(RANK + 1, dtype=np.int64)
    for k in order_in_use():
        M = e9_reflection(k) @ M
    return M


def finite_part(M9: IntArray) -> IntArray:
    """the 8 x 8 matrix M9 induces on E9's lattice mod delta = E8 (alpha_0 -> -theta); M9 must keep delta"""
    assert (M9 @ np.array(DELTA9) == np.array(DELTA9)).all(), "the element does not keep delta"
    th = np.array(THETA, dtype=np.int64)
    out = np.zeros((RANK, RANK), dtype=np.int64)
    for j in range(RANK):
        y = M9[:, j + 1]
        out[:, j] = y[1:] - y[0] * th
    return out


# ---------------------------------------------------------------------------------------------- polynomials

_X = sp.symbols("x")


def cyclotomic_parts(M: IntArray) -> dict[int, int]:
    """{n: m}: the characteristic polynomial as a product of Phi_n^m"""
    poly, out = sp.Matrix(np.asarray(M).tolist()).charpoly(_X).as_expr(), {}
    for n in range(1, DAY + 1):
        phi = sp.cyclotomic_poly(n, _X)
        while sp.rem(poly, phi, _X) == 0:
            poly = sp.quo(poly, phi, _X)
            out[n] = out.get(n, 0) + 1
    assert sp.simplify(poly - 1) == 0, poly
    return out


def exponents(M: IntArray) -> tuple[int, ...]:
    """the m with zeta_30^m an eigenvalue, sorted, with multiplicity"""
    vals = np.linalg.eigvals(np.asarray(M, dtype=float))
    turn = alphabet.turn()
    return tuple(sorted(int(round(cmath.phase(z) / turn * DAY)) % DAY for z in vals))


def eigenspace_dimensions(M: IntArray) -> dict[int, int]:
    """{d: dim ker Phi_d(M)} for the d with Phi_d dividing the characteristic polynomial"""
    out = {}
    for d in cyclotomic_parts(M):
        P = sp.Poly(sp.cyclotomic_poly(d, _X), _X).all_coeffs()
        A = sp.zeros(RANK, RANK)
        Ms = sp.Matrix(np.asarray(M).tolist())
        for a in P:
            A = A * Ms + int(a) * sp.eye(RANK)
        out[d] = RANK - A.rank()
    return out


# ---------------------------------------------------------------------------------------------- the words

@lru_cache(maxsize=None)
def _rows(key: bytes) -> IntArray:
    g = np.frombuffer(key, dtype=np.int64).reshape(RANK, RANK)
    out, P = [], I8.copy()
    for _ in range(DAY):
        out.append(_THETA_ROW @ P)
        P = g @ P
    return freeze(np.array(out, dtype=np.int64))


def rows(g: IntArray) -> IntArray:
    """the 30 x 8 matrix of the readings theta^T G g^t, t = 0..29: a root's word is rows(g) a"""
    return _rows(np.ascontiguousarray(g, dtype=np.int64).tobytes())


def bits(g: IntArray, a: Sequence[int]) -> tuple[int, ...]:
    """a root's thirty bits under g: <g^t a, theta>, t = 0..29"""
    return tuple(int(v) for v in rows(g) @ np.asarray(a, dtype=np.int64))


def spectrum(word_: Sequence[float]) -> tuple[int, ...]:
    """the frequencies k (0..29) where the word's discrete Fourier transform over the day is nonzero"""
    F = np.fft.fft(np.asarray(word_, dtype=float))
    return tuple(k for k in range(DAY) if abs(F[k]) > TOL)


def fourier_bin(word_: Sequence[float], k: int) -> complex:
    """sum_t g_t zeta^(-k t), zeta = e^(2 pi i / 30)"""
    z = alphabet.spiral(Fraction(-k, DAY))
    return complex(sum(float(g) * z ** t for t, g in enumerate(word_)))


def word_period(word_: Sequence[int]) -> int:
    return next(p for p in range(1, DAY + 1) if DAY % p == 0 and all(word_[t] == word_[(t + p) % DAY]
                                                                    for t in range(DAY)))


def modem_period(a: Root) -> int:
    """the modem's period of a root: lcm of the carriers it lights (modulation.period; the tick as config gives it)"""
    return modulation.period(Root(a))


# ---------------------------------------------------------------------------------------------- the modulation

@lru_cache(maxsize=None)
def _ramanujan_circulant(d: int) -> IntArray:
    """C[t, u] = c_d(u - t): the carrier d of a word g is C g / 30"""
    return freeze(np.array([[modulation.ramanujan(d, (u - t) % DAY) for u in range(DAY)] for t in range(DAY)], dtype=np.int64))


def word_carrier(word_: Sequence[int | Fraction], d: int) -> tuple[Fraction, ...]:
    """the modem's carrier d of a thirty-tick word: (1/30) sum_s c_d(s) g_(t+s) (Ramanujan's sum c_d), exact"""
    fr = [Fraction(x) for x in word_]
    den = math.lcm(*(x.denominator for x in fr))
    num = _ramanujan_circulant(d) @ np.array([int(x * den) for x in fr], dtype=object)
    return tuple(Fraction(int(v), DAY * den) for v in num)


def modulate(word_: Sequence[int | Fraction]) -> tuple[Fraction, ...]:
    """the modem's steady part and carriers of 2, 3, 5 of a word, summed"""
    parts = [word_carrier(word_, d) for d in modulation.CARRIERS]
    return tuple(sum((p[t] for p in parts), Fraction(0)) for t in range(DAY))


def carrier_reading(a: Root, d: int) -> tuple[Fraction, ...]:
    """<w^t P_d a, theta>: the modem's piece of a on carrier d (modulation.piece, w's eigenspace d) read each tick"""
    v = modulation.piece(Root(a), d)
    den = math.lcm(*(x.denominator for x in v))
    num = rows(tick_w()) @ np.array([int(x * den) for x in v], dtype=np.int64)
    return tuple(Fraction(int(x), den) for x in num)


# ---------------------------------------------------------------------------------------------- demodulation

def window_rank(g: IntArray, t0: int) -> int:
    R = rows(g)
    return int(np.linalg.matrix_rank(np.array([R[(t0 + s) % DAY] for s in range(RANK)], dtype=float)))


@lru_cache(maxsize=None)
def _adjugate(key: bytes) -> tuple[IntArray, int]:
    A = sp.Matrix(np.frombuffer(key, dtype=np.int64).reshape(RANK, RANK).tolist())
    return freeze((np.array(A.adjugate().tolist(), dtype=np.int64), int(A.det())))


def _solve_exact(A: IntArray, b: Sequence[Fraction | int]) -> tuple[Fraction, ...] | None:
    """x with A x = b exactly (A whole, 8 x 8), or None when A is singular"""
    adj, det = _adjugate(np.ascontiguousarray(A, dtype=np.int64).tobytes())
    if det == 0:
        return None
    fr = [Fraction(x) for x in b]
    den = math.lcm(*(x.denominator for x in fr))
    num = adj @ np.array([int(x * den) for x in fr], dtype=np.int64)
    return tuple(Fraction(int(v), det * den) for v in num)


def demodulate(g: IntArray, word_: Sequence[int], t0: int) -> tuple[int, ...]:
    """the root from eight consecutive ticks of its word under g, starting at tick t0, exactly"""
    R = rows(g)
    idx = [(t0 + s) % DAY for s in range(RANK)]
    x = _solve_exact(R[idx], [word_[i] for i in idx])
    assert x is not None and all(v.denominator == 1 for v in x)
    return tuple(int(v) for v in x)


# ---------------------------------------------------------------------------------------------- mixing

def mixed(a: Root) -> tuple[Fraction, ...]:
    """p_2 p_3 p_5 tick by tick: the product of a root's three carriers under w"""
    g = bits(tick_w(), a)
    p2, p3, p5 = (word_carrier(g, d) for d in (2, 3, 5))
    return tuple(p2[t] * p3[t] * p5[t] for t in range(DAY))


def mixed_as_bits(a: Root) -> tuple[Fraction, ...] | None:
    """x (exact) with p_2 p_3 p_5 = h(x), h(x) the c' word of x; None when the product is not a c' word"""
    m = mixed(a)
    R = rows(c_prime())
    x = _solve_exact(R[:RANK], m[:RANK])
    if x is None:
        return None
    if any(sum((int(R[t, i]) * x[i] for i in range(RANK)), Fraction(0)) != m[t] for t in range(DAY)):
        return None
    return x


def norm(v: Sequence[Fraction | int]) -> Fraction:
    return sum((Fraction(v[i]) * int(CARTAN[i, j]) * Fraction(v[j]) for i in range(RANK) for j in range(RANK)),
               Fraction(0))


def multiple_of_a_root(v: Sequence[Fraction]) -> tuple[Fraction, Root] | None:
    """(lambda, b) with v = lambda b for a root b and a fraction lambda, or None"""
    for b in ROOTS:
        k = next(i for i in range(RANK) if b[i])
        lam = Fraction(v[k]) / b[k]
        if all(Fraction(v[i]) == lam * b[i] for i in range(RANK)):
            return lam, b
    return None


# ---------------------------------------------------------------------------------------------- the two screens

@lru_cache(maxsize=1)
def _euclid() -> NDArray[np.float64]:
    return freeze(np.linalg.cholesky(CARTAN.astype(float)).T)


@tick_cache()
def _layered_basis() -> NDArray[np.float64]:
    """an orthonormal Euclidean pair (2 x 8) spanning run 2729's plane, w's five-fold plane P_(5,1)"""
    from physics.modem.screen import tick_screen
    B = _euclid()
    L = B @ tick_screen._layered_projector() @ np.linalg.inv(B)
    U, s, _ = np.linalg.svd(L)
    assert abs(s[0] - 1) < 1e-9 and abs(s[1] - 1) < 1e-9 and s[2] < 1e-9
    return freeze(U[:, :2].T)


def screen_point(a: Sequence[int], which: str) -> complex:
    """a root's point on run 2737's tick screen (tick_screen.shadow, c''s P_1) or run 2729's layered screen"""
    if which == "tick screen":
        from physics.modem.screen import tick_screen
        return tick_screen.shadow(a)
    if which == "layered screen":
        e1, e2 = _layered_basis() @ (_euclid() @ np.asarray(a, dtype=float))
        return complex(e1 + e2 * alphabet.i())
    raise ValueError(which)


def bin_is_screen_point(g: IntArray, k: int, which: str) -> bool:
    """bin k of every root's word under g is lambda z or lambda conj(z), z the root's screen point, one lambda for
    all 240 roots (a similarity of the plane): the screen is the word demodulated at frequency k"""
    pairs = [(fourier_bin(bits(g, a), k), screen_point(a, which)) for a in ROOTS]
    if any((abs(z) < TOL) != (abs(b) < TOL) for b, z in pairs):
        return False
    lit = [(b, z) for b, z in pairs if abs(z) > TOL]
    for f in (lambda z: z, lambda z: z.conjugate()):
        lam = lit[0][0] / f(lit[0][1])
        if all(abs(b - lam * f(z)) < 1e-7 * max(1.0, abs(b)) for b, z in lit):
            return True
    return False


def principal_angles_s_theta_screen_to_layered() -> list[float]:
    """the two principal angles (radians) between s_theta P_1 (c''s screen plane moved by E9's node's finite part)
    and w's five-fold plane"""
    from physics.modem.screen import tick_screen
    B = _euclid()
    E = tick_screen._plane_basis_from(tick_screen.plane_functionals(c_prime(), tick_screen.cyclic_generator(c_prime()))[1])
    O = B @ S[0].astype(float) @ np.linalg.inv(B)
    moved = (O @ E.T)
    cos = np.linalg.svd(_layered_basis() @ moved, compute_uv=False)
    return [float(math.acos(min(1.0, max(-1.0, x)))) for x in cos]


def angles_text() -> str:
    deg = sorted(math.degrees(x) for x in principal_angles_s_theta_screen_to_layered())
    return ", ".join(f"{x:.4f} degrees" for x in deg)


# ---------------------------------------------------------------------------------------------- the reversal

def _colours(nodes: Sequence[int], edges: Sequence[tuple[int, int]]) -> dict[int, int]:
    colour = {nodes[0]: 0}
    while len(colour) < len(nodes):
        for a, b in edges:
            if a in colour and b not in colour:
                colour[b] = 1 - colour[a]
            elif b in colour and a not in colour:
                colour[a] = 1 - colour[b]
    return colour


def reversal(g: IntArray) -> IntArray:
    """an involution J of the Weyl group with J g J = g^-1, for g = c' (E8's tree) or w (E9's, s_0 read as s_theta):
    the source moves s_k g s_k carry g to the bipartite A1 A0 (A0, A1 the products of the reflections of each colour,
    commuting, so involutions) by u, u g u^-1 = A1 A0; then J = u^-1 A0 u (Steinberg 1959)"""
    if (g == c_prime()).all():
        order, edges = tuple(k for k in order_in_use() if k != 0), tuple(EDGES)
    elif (g == tick_w()).all():
        order, edges = order_in_use(), E9_EDGES
    else:
        raise ValueError("reversal knows c' and w")
    nodes = tuple(sorted(order))
    colour = _colours(nodes, edges)
    A0 = word([k for k in nodes if colour[k] == 0])
    A1 = word([k for k in nodes if colour[k] == 1])
    target = (A1 @ A0).tobytes()
    adj = {k: {b for a, b in edges if a == k} | {a for a, b in edges if b == k} for k in nodes}
    seen = {g.tobytes()}
    queue: deque = deque([(order, g, I8.copy())])
    while queue:
        o, cur, u = queue.popleft()
        if cur.tobytes() == target:
            uinv = np.array(sp.Matrix(u.tolist()).inv().tolist(), dtype=np.int64)
            return uinv @ A0 @ u
        pos = {n: i for i, n in enumerate(o)}
        for k in o:
            if all(pos[n] > pos[k] for n in adj[k]):                  # k may be applied first: a source
                o2 = tuple(n for n in o if n != k) + (k,)
                nxt = S[k] @ cur @ S[k]
                if nxt.tobytes() not in seen:
                    seen.add(nxt.tobytes())
                    queue.append((o2, nxt, S[k] @ u))
    raise AssertionError("the bipartite element was not reached")
