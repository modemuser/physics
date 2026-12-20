"""The X's spin with both turns of the link quaternion, and its parts (run 2578).

On the four links the left turns L_a (u -> e_a u) and the right turns R_a (u -> u e_a) commute and generate
so(4) = su(2)_L + su(2)_R; the links themselves are (1/2, 1/2), a four-vector.

1. The year's amplitude u(a) = sum_t g_t e_l(t) = -6 Y(a) (1, 1, 1, 1) (modem.translation.walk_spin) is linear in the root with
   rank one: it is the root's hypercharge. Every non-zero u spans the four links under both turns, Casimirs 3/4 and
   3/4, (j_L, j_R) = (1/2, 1/2), and is fixed by an so(3) (u is its j = 0, time). Under the left turn alone it is
   spin 1/2 (run 2573); either way the X and the families read alike, since u sees only Y.

2. The year's density. With psi_t = x_t + i p_t (x_t the link counts before tick t, p_t = g_t e_l(t)),
   rho(a) = sum_t psi_t psi_t^dag splits into the four so(4) pieces of (1/2, 1/2) x (1/2, 1/2):

       (0, 0)  N = sum_t |x_t|^2 + |p_t|^2,
       (1, 0)  S^L_b = sum_t psi_t^dag s_L (i/2) L_b psi_t,   (0, 1)  S^R_b = sum_t psi_t^dag s_R (i/2) R_b psi_t,
       (1, 1)  T_bc = sum_t x_t^T L_b R_c x_t + p_t^T L_b R_c p_t        (L_b R_c is symmetric and traceless).

   (j_L, j_R) of a year: j_L = 1/2 when S^L or T is non-zero, else 0; j_R likewise. The plane test: the year's area
   A = sum_t x_t p_t^T - p_t x_t^T has self-dual part S^L and anti-self-dual part S^R, and
   |S^L|^2 = |S^R|^2 iff A turns one plane (a vector's circular motion).

3. The parts. A root sum a + b = c of two family roots with c of grade 0 (gluon, W, X) has grades k and -k, so hands
   +1 and -1 (particles.Particle.hand): (1/2, 0) x (0, 1/2) = (1/2, 1/2). The spin is quadratic,
   S(a + b) = S(a) + S(b) + C(a, b).

4. The drift's rest frame. A loop with u != 0 is open; with x~_t = x_t - (t / YEAR) u, p~_t = p_t - u / YEAR it closes
   every year, and its area is the root's own. There every root has S~L = S~R along the screen's axis (one plane, the
   two chronons aligned); only the W and the gluons reach 1/2 in each hand, the X has 1/24.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from typing import Any

import numpy as np

from physics.math.alphabet import BETH, DALETH
from physics.cache import disk_cache
from physics.math.e8 import ROOTS, Root
from physics.modem.translation import walk_spin as WS
from physics.machine import tick
from physics.modem import kind
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

LINKS = WS.LINKS
SPACE = WS.SPACE
HALF = Fraction(1, 2)
def family_names() -> frozenset[str]:
    """the names of the family roots (the roots with a hand) under the tick in use"""
    return frozenset(dictionary.name(b, order=tick.order_in_use()) for b in ROOTS if kind.particle(b).hand)


_ROOTSET = frozenset(ROOTS)


def _turns() -> tuple[list[np.ndarray], list[np.ndarray]]:
    return WS._whole(WS.LEFT), WS._whole(WS.RIGHT)


# ---- 1. the amplitude ----------------------------------------------------------------------------------------------

def amplitude_rank() -> int:
    """Rank of the linear map a -> u(a) on the eight simple roots."""
    m = np.array([WS.year_amplitude(Root(e)) for e in np.eye(len(WS.CARTAN), dtype=np.int64)])
    return int(np.linalg.matrix_rank(m))


def amplitude_so4(u) -> tuple[int, Fraction, Fraction, int]:
    """(dim of the span of u under both turns, left Casimir, right Casimir, dim of u's stabiliser in so(4)).
    Casimirs <u| -sum (G_a / 2)^2 |u> / <u|u>, exact."""
    lw, rw = _turns()
    uw = np.asarray(u, dtype=np.int64)
    vecs = [uw] + [g @ uw for g in lw + rw] + [l @ r @ uw for l in lw for r in rw]
    span = int(np.linalg.matrix_rank(np.array(vecs)))
    norm = int(uw @ uw)
    cas_l = Fraction(sum(int(uw @ (-(g @ g)) @ uw) for g in lw), LINKS * norm)
    cas_r = Fraction(sum(int(uw @ (-(g @ g)) @ uw) for g in rw), LINKS * norm)
    stab = len(lw + rw) - int(np.linalg.matrix_rank(np.array([g @ uw for g in lw + rw])))
    return span, cas_l, cas_r, stab


# ---- 2. the year's density ----------------------------------------------------------------------------------------

def _path(a: Root, years: int = 1) -> list[tuple[np.ndarray, np.ndarray]]:
    """(x_t, p_t) over the given years."""
    x = np.zeros(LINKS, dtype=np.int64)
    out = []
    for _ in range(years):
        for l, g in WS.link_steps(a):
            p = np.zeros(LINKS, dtype=np.int64)
            p[l] = g
            out.append((x.copy(), p))
            x = x + p
    return out


def loop_end(a: Root, years: int = 1) -> tuple[int, ...]:
    """x after the given years (the year's bits repeat: the day divides the year)."""
    assert BETH % DALETH == 0
    x = np.zeros(LINKS, dtype=np.int64)
    for xt, p in _path(a, years):
        x = xt + p
    return tuple(int(v) for v in x)


@disk_cache
def density(a: Root) -> tuple[int, tuple[int, ...], tuple[int, ...], tuple[tuple[int, ...], ...]]:
    """(N, S^L, S^R, T) of the year's density, whole numbers (S per year, not per tick)."""
    lw, rw = _turns()
    path = _path(a)
    n = sum(int(x @ x + p @ p) for x, p in path)
    sl = tuple(int(v * BETH) for v in WS.root_walk_spin(a, WS.LEFT))
    sr = tuple(int(v * BETH) for v in WS.root_walk_spin(a, WS.RIGHT))
    t = tuple(tuple(sum(int(x @ l @ r @ x + p @ l @ r @ p) for x, p in path) for r in rw) for l in lw)
    return n, sl, sr, t


def content(a: Root) -> frozenset:
    """The non-zero so(4) pieces of the year's density, labelled by (j_L, j_R) of the piece: (0, 0), (1, 0),
    (0, 1), (1, 1): trace, left spin, right spin, correlation."""
    n, sl, sr, t = density(a)
    pieces = {(0, 0): n, (1, 0): any(sl), (0, 1): any(sr), (1, 1): any(any(r) for r in t)}
    return frozenset(k for k, v in pieces.items() if v)


def j_pair(a: Root) -> tuple[Fraction, Fraction]:
    """(j_L, j_R) of the year: j_L = 1/2 if S^L or T is non-zero, j_R = 1/2 if S^R or T is."""
    c = content(a)
    return (HALF if c & {(1, 0), (1, 1)} else Fraction(0), HALF if c & {(0, 1), (1, 1)} else Fraction(0))


def halves(a: Root) -> tuple[int, int, int, int]:
    """(|S^L|^2, |S^R|^2, |T|^2, N)."""
    n, sl, sr, t = density(a)
    return sum(v * v for v in sl), sum(v * v for v in sr), sum(v * v for r in t for v in r), n


def plane(a: Root) -> bool:
    """|S^L|^2 = |S^R|^2: the year's area turns one plane."""
    sl2, sr2, _, _ = halves(a)
    return sl2 == sr2


def plane_table() -> dict[str, Counter]:
    out: dict[str, Counter] = {}
    for b in ROOTS:
        out.setdefault(dictionary.name(b, order=tick.order_in_use()), Counter())[plane(b)] += 1
    return out


def halves_by_kind() -> dict[str, Counter]:
    out: dict[str, Counter] = {}
    for b in ROOTS:
        out.setdefault(dictionary.name(b, order=tick.order_in_use()), Counter())[halves(b)] += 1
    return out


# ---- 3. the parts ----------------------------------------------------------------------------------------------------

def part_pairs(name: str) -> list[tuple[Root, Root]]:
    """Every unordered pair (a, b) of family roots with a + b a root of the given name, the left part first."""
    fam = [b for b in ROOTS if kind.particle(b).hand]
    out = []
    for i, a in enumerate(fam):
        for b in fam[i + 1:]:
            c = a + b
            if c in _ROOTSET and dictionary.name(c, order=tick.order_in_use()) == name:
                out.append((a, b) if kind.particle(a).hand >= kind.particle(b).hand else (b, a))
    return out


def part_hands(name: str) -> Counter:
    """Counter of (hand of b, hand of a) sorted, over the pairs a + b = a root of the given name."""
    return Counter(tuple(sorted((kind.particle(a).hand, kind.particle(b).hand))) for a, b in part_pairs(name))


def part_names(name: str) -> Counter:
    return Counter((dictionary.name(a, order=tick.order_in_use()), dictionary.name(b, order=tick.order_in_use())) for a, b in part_pairs(name))


def same_hand_sums() -> Counter:
    """Names of the roots a + b for family roots a, b of one hand."""
    fam = [b for b in ROOTS if kind.particle(b).hand]
    out: Counter = Counter()
    for i, a in enumerate(fam):
        for b in fam[i + 1:]:
            c = a + b
            if kind.particle(a).hand == kind.particle(b).hand and c in _ROOTSET:
                out[dictionary.name(c, order=tick.order_in_use())] += 1
    return out


def cross_term(a: Root, b: Root) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """C(a, b) = S(a + b) - S(a) - S(b) for the left and the right hand."""
    _, sl, sr, _ = density(a + b)
    _, al, ar, _ = density(a)
    _, bl, br, _ = density(b)
    return (tuple(x - y - z for x, y, z in zip(sl, al, bl)), tuple(x - y - z for x, y, z in zip(sr, ar, br)))


# ---- 4. the drift's rest frame -------------------------------------------------------------------------------------

@disk_cache
def rest_spins(a: Root) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    """(S~L, S~R): the two hands' walk spins per tick in the screen's axes (walk_spin.chronon_frame) for the loop in the
    rest frame of its drift, x~_t = x_t - (t / YEAR) u, p~_t = p_t - u / YEAR. The rest loop repeats every year, so its
    area does not depend on where the year starts."""
    lw, rw = _turns()
    sign_l, sign_r = WS.rest_sector_spin(WS.LEFT)[1], WS.rest_sector_spin(WS.RIGHT)[1]
    fa, fb = (np.rint(m).astype(np.int64) for m in WS.chronon_frame())
    u = [Fraction(v) for v in WS.year_amplitude(a)]
    sl, sr = [Fraction(0)] * SPACE, [Fraction(0)] * SPACE
    for t, (x, p) in enumerate(_path(a)):
        xt = [x[i] - Fraction(t, BETH) * u[i] for i in range(LINKS)]
        pt = [p[i] - u[i] / BETH for i in range(LINKS)]
        for b in range(SPACE):
            sl[b] -= sign_l * sum(xt[i] * int(lw[b][i, j]) * pt[j] for i in range(LINKS) for j in range(LINKS))
            sr[b] -= sign_r * sum(xt[i] * int(rw[b][i, j]) * pt[j] for i in range(LINKS) for j in range(LINKS))
    tl = tuple(sum(int(fa[i, j]) * sl[j] for j in range(SPACE)) / BETH for i in range(SPACE))
    tr = tuple(sum(int(fb[i, j]) * sr[j] for j in range(SPACE)) / BETH for i in range(SPACE))
    return tl, tr


@disk_cache
def _rest_sigma_by_kind_cached() -> tuple[tuple[str, tuple[tuple[Any, int], ...]], ...]:
    out: dict[str, Counter] = {}
    for b in ROOTS:
        tl, tr = rest_spins(b)
        out.setdefault(dictionary.name(b, order=tick.order_in_use()), Counter())[tl if tl == tr else (tl, tr)] += 1
    return tuple((k, tuple(c.items())) for k, c in out.items())


def rest_sigma_by_kind() -> dict[str, Counter]:
    """{name: Counter of the rest frame's (S~L, S~R) when equal, else the pair}."""
    return {k: Counter(dict(items)) for k, items in _rest_sigma_by_kind_cached()}
