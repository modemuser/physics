"""How closely the icosian counts reach a point of SU(2), a phase among them (run 2714; on the modem's side since 18 Dec,
for it reads the tick's ring and the screen's half).

The ring is the tick's icosians (physics.math.e8.icosian with the tick's order, machine.tick.applied()): E8 as the
icosians over Z[phi], a root of the first orbit as 1. An icosian x of
totally positive norm m = N(x) in Z[phi] is read on the screen half (the Galois half where Phi acts as phi):

    x~ = sigma_1(x) / sqrt(sigma_1(m))   a point of SU(2) = S^3 (of PU(2) after x ~ -x),

with Hamilton coordinates in a frame (1, i, j, k) of the ring's own units. Counts reach a point only as closely as
their size allows: S(m), every icosian of norm m, is a finite set of points, and the question is how fast they fill
SU(2) as m grows. The theorems (Lubotzky, Phillips and Sarnak 1986/87; Parzanchevski and Sarnak 2018) say: for
m = pi^l, pi a prime of Z[phi] with q = N(pi), the Hecke operator of the q + 1 classes of norm pi has eigenvalue
q + 1 on the constants and at most 2 sqrt(q) on every other harmonic (Ramanujan), so the points almost cover at the
optimal volume, |S| mu(B) ~ 1, a radius ~ |S|^(-1/3) on the three-sphere.

The letters:
    the event of two   1 + u, u a unit of trace zero (a sum of two orthogonal roots of the first orbit): norm 2, prime
                       in Z[phi] with q = N(2) = 4; five classes modulo the units
    the golden gate    T60 = (2 + phi) i + j + k (Parzanchevski and Sarnak's icosahedral gate): norm 7 + 5 phi, q = 59

S(2^l) is every word of l events of two (a unit between letters) up to a unit, with the words 2 S(2^(l-2)) that turn
back; |S(2^l)| = 120 (4^(l+1) - 1)/3. A word's E8 coordinates are whole numbers of size 2^(l/2).
"""
from __future__ import annotations

import math
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import disk_cache, freeze, tick_cache
from physics.math.e8 import CARTAN, ROOTS
from physics.math.e8 import icosian
from physics.machine import tick

Vec = tuple[int, ...]
def unit_count() -> int:
    """|D| = 120, the binary icosahedral group: the ring's units (of the tick in use, read at the call)"""
    return len(icosian.binary_icosahedral(tick.applied()))


def turn() -> float:
    """the full turn (alphabet.turn), read at call time"""
    return alphabet.turn()


# ---- the ring, its units and a Hamilton frame ------------------------------------------------------------------

def ring() -> icosian.Icosians:
    """the tick's icosian ring, a root of the first orbit as 1"""
    return _ring(tick.applied())


@lru_cache(maxsize=1)
def _ring(order: tuple[int, ...]) -> icosian.Icosians:
    return icosian.Icosians(icosian.orbits(order)[0][0], order)


@disk_cache
def units() -> tuple[Vec, ...]:
    """the 120 unit icosians (the first orbit of roots)"""
    return tuple(tuple(int(c) for c in ROOTS[i]) for i in icosian.orbits(tick.applied())[0])


def zphi(a: int, b: int, x: Vec) -> NDArray[np.int64]:
    """(a + b phi) x: Phi is the multiplication by phi (central)"""
    return a * np.array(x, dtype=np.int64) + b * (icosian.phi_matrix(tick.applied()) @ np.array(x, dtype=np.int64))


@disk_cache
def frame() -> tuple[Vec, Vec, Vec, Vec]:
    """(1, i, j, k): units of the ring with i^2 = j^2 = -1, k = i j, in which (1 + i + j + k)/2 and (i + j/phi + phi k)/2
    are units, as in Parzanchevski and Sarnak's icosians (section 4.1.4); the first such pair (i, j) in the roots' order."""
    R = ring()
    one = tuple(int(c) for c in R.e)
    pure = [u for u in units() if R.trace_norm(u)[0] == (0, 0)]
    U = set(units())
    for i in pure:
        for j in pure:
            k = R.mul(i, j)
            if R.mul(j, i) != tuple(-c for c in k) or k not in U:
                continue
            h1 = np.array(one) + np.array(i) + np.array(j) + np.array(k)
            h2 = np.array(i) + zphi(-1, 1, j) + zphi(0, 1, k)              # 1/phi = phi - 1
            if (h1 % 2 == 0).all() and (h2 % 2 == 0).all() and tuple(h1 // 2) in U and tuple(h2 // 2) in U:
                return one, i, j, k
    raise ValueError("no frame of the paper's icosians among the units")


@disk_cache
def hamilton() -> NDArray[np.float64]:
    """Q (4 x 8): Q x = the Hamilton coordinates of sigma_1(x) in the frame, sum (Q x)^2 = sigma_1(N(x)). On the screen
    half the E8 form is (1 + 1/sqrt5) Re(sigma_1(x) conj sigma_1(y)) (test_icosian: the first orbit's screen norm)."""
    Gp, _ = icosian.galois_halves(tick.applied())
    A = CARTAN.astype(np.float64)
    s5 = 2 * icosian.PHI - 1
    return freeze(np.array([A @ Gp @ np.array(b, dtype=np.float64) for b in frame()]) / (1 + 1 / s5))


def su2(x: Vec | NDArray[np.int64]) -> NDArray[np.complex128]:
    """s(x~) = [[a0 + i a1, a2 + i a3], [-a2 + i a3, a0 - i a1]] (PS (3.5)) for the normalised point x~"""
    a = hamilton() @ np.asarray(x, dtype=np.float64)
    a = a / np.linalg.norm(a)
    i = alphabet.i()
    return np.array([[a[0] + i * a[1], a[2] + i * a[3]], [-a[2] + i * a[3], a[0] - i * a[1]]])


# ---- the letters -----------------------------------------------------------------------------------------------

def _classes(elements: list[Vec]) -> list[Vec]:
    """one representative of each class g D (g modulo right multiplication by the units)"""
    R = ring()
    left, reps = set(elements), []
    for g in elements:
        if g in left:
            reps.append(g)
            left -= {R.mul(g, u) for u in units()}
    return reps


@disk_cache
def event_of_two_letters() -> tuple[Vec, ...]:
    """the q + 1 = 5 classes of norm 2: 1 + u, u a unit of trace zero, and their right multiples by units"""
    R = ring()
    one = np.array(R.e)
    sums = [tuple(int(c) for c in one + np.array(u)) for u in units() if R.trace_norm(u)[0] == (0, 0)]
    allg = sorted({R.mul(g, u) for g in sums for u in units()})
    assert all(R.norm(g) == (2, 0) for g in allg)
    return tuple(_classes(allg))


@disk_cache
def golden_gate() -> Vec:
    """T60 = (2 + phi) i + j + k in the frame (PS section 4.1.4)"""
    _, i, j, k = frame()
    return tuple(int(c) for c in zphi(2, 1, i) + np.array(j) + np.array(k))


@disk_cache
def golden_letters() -> tuple[Vec, ...]:
    """the q + 1 = 60 classes of norm 7 + 5 phi: u T60 for u in the units, one per class"""
    R = ring()
    T = golden_gate()
    return tuple(_classes(sorted({R.mul(u, T) for u in units()})))


# ---- the points S(m) -------------------------------------------------------------------------------------------

def _left(g: Vec) -> NDArray[np.int64]:
    return ring().left(g)


@disk_cache
def primitive(l: int) -> NDArray[np.int64]:
    """every icosian of norm 2^l not divisible by 2: words of l events of two that do not turn back (rows: E8 coords)"""
    if l == 0:
        return freeze(np.array(units(), dtype=np.int64))
    prev = primitive(l - 1)
    out = np.concatenate([prev @ _left(g).T for g in event_of_two_letters()])
    return freeze(out[~(out % 2 == 0).all(axis=1)])


def shell(l: int) -> NDArray[np.int64]:
    """S(2^l): every icosian of norm 2^l, 2^((l - j)/2) times the primitive ones of norm 2^j, j = l, l - 2, ..."""
    return np.concatenate([2 ** ((l - j) // 2) * primitive(j) for j in range(l % 2, l + 1, 2)])


@tick_cache()
def projective_units() -> tuple[Vec, ...]:
    """The 60 projective unit icosians U / {+-1} (canonical positive representative from units())."""
    seen: set[Vec] = set()
    out: list[Vec] = []
    for u in units():
        neg = tuple(-c for c in u)
        if neg not in seen:
            seen.add(u)
            out.append(u)
    return tuple(out)


@tick_cache()
def primitive_projective(l: int) -> NDArray[np.int64]:
    """Non-backtracking words of l events of two starting from the 60 projective units U / {+-1} (already distinct in PU(2))."""
    if l == 0:
        return freeze(np.array(projective_units(), dtype=np.int64))
    prev = primitive_projective(l - 1)
    out = np.concatenate([prev @ _left(g).T for g in event_of_two_letters()])
    return freeze(out[~(out % 2 == 0).all(axis=1)])


@disk_cache
def directions(l: int) -> NDArray[np.float64]:
    """the points of S(2^l) in PU(2): unit Hamilton 4-vectors, one of each +-x (from the 60 projective units;
    by the LPS Bruhat-Tits tree theorem, non-backtracking words are already distinct without np.unique)."""
    X = np.concatenate([primitive_projective(j) for j in range(l % 2, l + 1, 2)]).astype(np.float64)
    P = X @ hamilton().T
    P /= np.linalg.norm(P, axis=1)[:, None]
    s = np.sign(P[np.arange(len(P)), np.argmax(np.abs(P) > 1e-9, axis=1)])
    return freeze(P * s[:, None])


def points_in_pu2(l: int) -> int:
    """|S~(2^l)| = |S(2^l)|/2 = 60 (4^(l+1) - 1)/3"""
    return len(directions(l))


# ---- distances on SU(2) ----------------------------------------------------------------------------------------

def haar_volume(r: float) -> float:
    """the Haar measure of a ball of geodesic radius r on S^3 (and on PU(2), r <= quarter turn): (2r - sin 2r)/(turn/2)
    over the sphere's 2 (turn/2)^2, i.e. (2r - sin 2r)/turn"""
    return (2 * r - math.sin(2 * r)) / turn()


def haar_radius(v: float, steps: int = 200) -> float:
    """the inverse of haar_volume (bisection, `steps` halvings: numerics)"""
    lo, hi = 0.0, turn() / 4
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if haar_volume(mid) < v else (lo, mid)
    return (lo + hi) / 2


def random_targets(n: int = 1000, seed: int = 2714) -> NDArray[np.float64]:
    """n Haar-random points of SU(2) (normal 4-vectors, normalised): numerics"""
    T = np.random.default_rng(seed).normal(size=(n, 4))
    return T / np.linalg.norm(T, axis=1)[:, None]


def phase_targets(n: int = 1000, seed: int = 2714) -> NDArray[np.float64]:
    """n phases cos theta + i sin theta, theta uniform over the turn, i the frame's unit"""
    th = np.random.default_rng(seed + 1).uniform(0, turn(), n)
    return np.stack([np.cos(th), np.sin(th), 0 * th, 0 * th], axis=1)


def unit_targets(n_per: int = 8, rad: float = 1e-3, seed: int = 2714) -> NDArray[np.float64]:
    """points close to each of the 120 units (where the points of S(m) are repelled): radius rad around each"""
    rng = np.random.default_rng(seed + 2)
    U = np.array(units(), dtype=np.float64) @ hamilton().T
    U /= np.linalg.norm(U, axis=1)[:, None]
    T = np.repeat(U, n_per, axis=0) + rad * rng.normal(size=(len(U) * n_per, 4))
    return T / np.linalg.norm(T, axis=1)[:, None]


def distances(l: int, targets: NDArray[np.float64], chunk: int = 20000) -> NDArray[np.float64]:
    """for each target t the PU(2) distance to the nearest point of S(2^l): min arccos |<p, t>|, read as the chord
    2 asin(|p - t|/2) of the nearest one (exact near zero)"""
    return nearest(directions(l), targets, chunk)


def nearest(P: NDArray[np.float64], targets: NDArray[np.float64], chunk: int = 20000) -> NDArray[np.float64]:
    best = np.full(len(targets), -1.0)
    arg = np.zeros(len(targets), dtype=np.int64)
    for s in range(0, len(P), chunk):
        D = np.abs(P[s:s + chunk] @ targets.T)
        i = D.argmax(axis=0)
        v = D[i, np.arange(len(targets))]
        better = v > best
        best[better], arg[better] = v[better], s + i[better]
    p = P[arg] * np.sign(np.einsum("ij,ij->i", P[arg], targets))[:, None]
    return 2 * np.arcsin(np.minimum(1.0, np.linalg.norm(p - targets, axis=1) / 2))


# ---- Ramanujan: the Hecke eigenvalues --------------------------------------------------------------------------

def sym(U: NDArray[np.complex128], d: int) -> NDArray[np.complex128]:
    """rho_d(U): U acting on the binary forms of degree d, in the unitary basis sqrt(C(d, k)) x^(d-k) y^k"""
    (a, b), (c, e) = U
    M = np.zeros((d + 1, d + 1), dtype=np.complex128)
    for k in range(d + 1):                       # image of x^(d-k) y^k, x -> a x + c y, y -> b x + e y
        p = np.array([1.0 + 0j])
        for _ in range(d - k):
            p = np.convolve(p, [a, c])
        for _ in range(k):
            p = np.convolve(p, [b, e])
        M[:, k] = p
    nrm = np.sqrt([math.comb(d, k) for k in range(d + 1)])
    return (M * nrm[None, :]) / nrm[:, None]


def invariants(d: int) -> NDArray[np.complex128]:
    """an orthonormal basis (columns) of the degree-d forms fixed by the 120 units: the common fixed forms of the two
    units (1 + i + j + k)/2 and (i + j/phi + phi k)/2, which generate them (checked in run 2714's notes)"""
    A = np.concatenate([sym(su2(g), d) - np.eye(d + 1) for g in unit_generators()])
    _, s, Vh = np.linalg.svd(A)
    rank = int((s > 1e-8).sum())
    return Vh[rank:].conj().T


@disk_cache
def unit_generators() -> tuple[Vec, Vec]:
    """(1 + i + j + k)/2 and (i + j/phi + phi k)/2 in the frame"""
    one, i, j, k = (np.array(v) for v in frame())
    h1, h2 = (one + i + j + k) // 2, (i + zphi(-1, 1, tuple(j)) + zphi(0, 1, tuple(k))) // 2
    return tuple(int(c) for c in h1), tuple(int(c) for c in h2)


@disk_cache
def _hecke_eigenvalues(letters: tuple[Vec, ...], d: int) -> tuple[float, ...]:
    B = invariants(d)
    if B.shape[1] == 0:
        return ()
    M = B.conj().T @ sum(sym(su2(g), d) for g in letters) @ B
    return tuple(sorted(float(x) for x in np.linalg.eigvalsh((M + M.conj().T) / 2)))


def hecke_eigenvalues(letters: tuple[Vec, ...], d: int) -> list[float]:
    """the eigenvalues of sum_i rho_d(g~_i) over the q + 1 classes, on the unit-invariant forms of degree d (empty when
    there are none); at d = 0 the single eigenvalue q + 1"""
    return list(_hecke_eigenvalues(letters, d))


def ramanujan_w(l: int, q: int = 4) -> float:
    """Ramanujan's bound on the spectral norm of S(2^l)'s averaging operator: |units| (l + 1) q^(l/2) / |S(2^l)| (the
    Hecke recursion E_(l+1) = M E_l - q E_(l-1) with |mu| <= 2 sqrt(q) gives |E_l| <= (l + 1) q^(l/2))"""
    return unit_count() * (l + 1) * q ** (l / 2) / (unit_count() * (q ** (l + 1) - 1) // (q - 1))


# ---- the golden gates' circuits --------------------------------------------------------------------------------

@disk_cache
def golden_circuits(t: int) -> int:
    """the number of distinct PU(2) elements among the circuits c0 T c1 ... T ct (c in the 60 units modulo +-1, interior
    c != 1): PS (1.1) says |C|^2 (|C| - 1)^(t - 1)"""
    R = ring()
    one = tuple(int(c) for c in R.e)
    C = []
    for u in units():
        if tuple(-c for c in u) not in C:
            C.append(u)
    Ls = {u: R.left(u) for u in C}
    LT = R.left(golden_gate())
    V = np.array(C, dtype=np.int64)                                   # c_t
    for step in range(t):
        V = V @ LT.T                                                   # T c_t ...
        mids = C if step == t - 1 else [u for u in C if u != one]      # c_0 any, interior c != 1
        V = np.concatenate([V @ Ls[u].T for u in mids])
    P = V.astype(np.float64) @ hamilton().T
    P /= np.linalg.norm(P, axis=1)[:, None]
    s = np.sign(P[np.arange(len(P)), np.argmax(np.abs(P) > 1e-9, axis=1)])
    return len(np.unique(np.round(P * s[:, None], 10), axis=0))


# ---- the cost of a precision -----------------------------------------------------------------------------------

@tick_cache()
def _median_constant(start: int, stop: int, step: int) -> float:
    vals = [haar_volume(float(np.median(distances(l, random_targets())))) * points_in_pu2(l)
            for l in range(start, stop, step)]
    return float(np.mean(vals))


def median_constant(levels: range = range(2, 7)) -> float:
    """c = mu(B_1/2) |S~|, averaged over the levels: the median target's ball volume times the number of points"""
    return _median_constant(levels.start, levels.stop, levels.step)


def letters_needed(eps: float, c: float, q: int = 4) -> int:
    """the least l with |S~(2^l)| = 60 (q^(l+1) - 1)/(q - 1) >= c / mu(B_eps): the letters that reach the median
    target to eps (a geodesic angle on S^3)"""
    need = c / haar_volume_small(eps)
    l = 0
    while unit_count() // 2 * (q ** (l + 1) - 1) / (q - 1) < need:
        l += 1
    return l


def haar_volume_small(r: float) -> float:
    """haar_volume without cancellation for small r: (2r - sin 2r) = (2r)^3/3! - (2r)^5/5! + ..."""
    if r > 1e-3:
        return haar_volume(r)
    x = 2 * r
    return (x ** 3 / math.factorial(3) - x ** 5 / math.factorial(5)) / turn()


def golden_letters_needed(eps: float, c: float) -> int:
    """the least T-count t with sum_(s <= t) |C|^2 (|C| - 1)^(s - 1) + |C| >= c / mu(B_eps) (golden gates, |C| = 60)"""
    need, C = c / haar_volume_small(eps), unit_count() // 2
    t, total = 0, C
    while total < need:
        t += 1
        total += C ** 2 * (C - 1) ** (t - 1)
    return t


def reached(letters: int, c: float, q: int = 4) -> float:
    """the median precision (radians on S^3) that `letters` events of two reach: mu(B) = c / |S~(2^letters)|; for
    large counts the small-ball volume (2/(3 pi)) r^3 is inverted in logs"""
    logn = math.log(unit_count() / 2) + (letters + 1) * math.log(q) - math.log(q - 1)
    logv = math.log(c) - logn
    if logv > math.log(1e-9):
        return haar_radius(math.exp(logv))
    return math.exp((logv + math.log(turn() * 6 / 8)) / 3)       # mu = (2r)^3/(6 turn) -> r^3 = 6 turn mu / 8


def size_of_counts(letters: int) -> float:
    """|sigma_1(x)| = |sigma_2(x)| = 2^(l/2) for x of norm 2^l: the size of the whole numbers a word carries"""
    return 2 ** (letters / 2)
