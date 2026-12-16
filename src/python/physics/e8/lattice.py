"""Lattice facts of E8 and E10 that published targets quote: the 120 lines, the 2025 orthogonal frames and the parity
proof of the Kochen-Specker theorem, the theta series, the Coxeter plane radii, the D5 x A3 split of the 248, the levels of E10.
Exact integers; the Coxeter radii are floats (digits).  Convention of e8.py (simple-root coordinates, Cartan form)."""
from __future__ import annotations

import itertools
from functools import lru_cache
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.alphabet import DALETH
from physics.cache import freeze
from physics.e8 import CARTAN, ROOTS, ROOT_ARRAY, Root, labels_p, word
from physics.counts import RANK


# ---- the 120 lines, the 2025 frames, the parity proof ------------------------------------------------
@lru_cache(maxsize=None)
def gram_of_roots() -> NDArray[np.int64]:
    return freeze(ROOT_ARRAY @ CARTAN @ ROOT_ARRAY.T)


@lru_cache(maxsize=None)
def line_indices() -> tuple[int, ...]:
    """Index (into ROOTS) of one root from each of the 120 lines {r, -r}."""
    seen: set[Root] = set()
    out: list[int] = []
    for i, r in enumerate(ROOTS):
        if -Root(r) in seen:
            continue
        seen.add(r)
        out.append(i)
    return tuple(out)


@lru_cache(maxsize=None)
def frames() -> tuple[tuple[int, ...], ...]:
    """The orthogonal 8-sets of lines (Kochen-Specker bases): tuples of positions 0..119 in line_indices()."""
    idx = line_indices()
    g_mat = gram_of_roots()[np.ix_(idx, idx)]
    orth = (g_mat == 0)
    n = len(idx)
    out: list[tuple[int, ...]] = []

    def ext(cl: list[int], cand: list[int]) -> None:
        if len(cl) == RANK:
            out.append(tuple(cl))
            return
        for c in cand:
            ext(cl + [c], [d for d in cand if d > c and bool(orth[c, d])])

    ext([], list(range(n)))
    return tuple(out)


def frames_per_line() -> set[int]:
    cnt = [0] * len(line_indices())
    for f in frames():
        for ln_idx in f:
            cnt[ln_idx] += 1
    return set(cnt)


def parity_proof_exists() -> bool:
    """True if some set of frames covers every line an even number of times and the set has an odd size: then no 0/1 colouring
    with exactly one 1 in each frame exists (each frame would add 1, each line an even number: odd = even).  Solved over GF(2)
    with Python integers as bit-rows."""
    f_list = frames()
    n_f = len(f_list)
    rows: list[int] = []
    n_lines = len(line_indices())                        # the 120 lines: the roots up to sign
    for ln_idx in range(n_lines):
        bits = 0
        for j, f in enumerate(f_list):
            if ln_idx in f:
                bits |= 1 << j
        rows.append(bits)
    rows.append((1 << n_f) - 1)                        # sum of the chosen frames' count is odd
    rhs = [0] * n_lines + [1]
    # eliminate; inconsistent system means 'no x': but we ask the dual: does an x with A x = 0 and 1.x = 1 exist?
    r = len(rows)
    rows = [rows[i] | (rhs[i] << n_f) for i in range(r)]
    piv_row = 0
    for c in range(n_f):
        p = next((i for i in range(piv_row, r) if (rows[i] >> c) & 1), None)
        if p is None:
            continue
        rows[piv_row], rows[p] = rows[p], rows[piv_row]
        for i in range(r):
            if i != piv_row and (rows[i] >> c) & 1:
                rows[i] ^= rows[piv_row]
        piv_row += 1
    inconsistent = any((rows[i] >> n_f) & 1 and (rows[i] & ((1 << n_f) - 1)) == 0 for i in range(piv_row, r))
    return not inconsistent


def frame_function_rank() -> tuple[int, int]:
    """Rank of the 2025 x 120 incidence matrix of lines in frames over the rationals, and the nullity (frame functions that
    vanish on every frame): 85 and 35 = dim of the traceless symmetric 8 x 8 matrices [CRY-627 / CRY-096]."""
    f_list = frames()
    n_lines = len(line_indices())
    a_mat = np.zeros((len(f_list), n_lines), dtype=np.float64)
    for j, f in enumerate(f_list):
        a_mat[j, list(f)] = 1.0
    rank = int(np.linalg.matrix_rank(a_mat))
    return rank, n_lines - rank


# ---- the theta series --------------------------------------------------------------------------------
def theta_series(nmax: int = 3) -> list[int]:
    """Numbers of E8 lattice vectors of norm 2, 4, ..., 2 nmax (nmax <= 3): 240, 2160, 6720.  E8 = D8 + (1/2)^8 glue:
    all coordinates integers or all half integers, with even coordinate sum; enumerated directly."""
    assert nmax <= 3
    out = [0] * nmax
    ints = np.array(list(itertools.product(range(-2, 3), repeat=RANK)), dtype=np.int64)
    ev = ints[ints.sum(1) % 2 == 0]
    nn = (ev * ev).sum(1)
    for n in range(1, nmax + 1):
        out[n - 1] += int((nn == 2 * n).sum())
    odd = np.array(list(itertools.product((-3, -1, 1, 3), repeat=RANK)), dtype=np.int64)      # twice the half-integer coordinates
    odd = odd[odd.sum(1) % 4 == 0]
    nn = (odd * odd).sum(1)
    for n in range(1, nmax + 1):
        out[n - 1] += int((nn == 8 * n).sum())
    return out


# ---- the Coxeter plane ------------------------------------------------------------------------------
def coxeter_element() -> NDArray[np.int64]:
    """c = s_1 s_2 ... s_8 (a Coxeter element of E8: order 30), s_8 applied first."""
    return word(tuple(range(RANK, 0, -1)))


def first_root_of_the_day(w: NDArray[np.complex128]) -> int:
    """The index of zeta_DAY among eigenvalues w of an element whose clock is the day: of those with w^DAY = 1 and no
    smaller power one, the one in the upper half plane with the largest real part (the smallest angle). No turn."""
    def order(z: complex) -> int | None:
        return next((d for d in range(1, DALETH + 1) if abs(z ** d - 1) < 1e-9), None)
    up = [idx for idx in range(len(w)) if complex(w[idx]).imag > 0 and order(complex(w[idx])) == DALETH]
    assert up, "no eigenvalue of order DAY"
    return max(up, key=lambda idx: complex(w[idx]).real)


def coxeter_orbit_radii() -> list[float]:
    """Radii of the eight orbits of the Coxeter element in its first plane, sorted, divided by the smallest.
    The plane's functional is the left eigenvector of c for the day's first root zeta_30 (c^DAY = 1, and zeta_30 is
    the eigenvalue of upper half plane with the largest real part: no turn is read); |f(r)| is constant along an orbit."""
    c = coxeter_element()
    w, v = np.linalg.eig(c.T.astype(float))
    k = first_root_of_the_day(w)
    u = v[:, k]
    radii: dict[Root, float] = {}
    x_seen: set[Root] = set()
    for r in ROOTS:
        if r in x_seen:
            continue
        orb: list[Root] = []
        x = r
        while x not in x_seen:
            x_seen.add(x)
            orb.append(x)
            x = tuple(int(t) for t in c @ np.array(x, dtype=np.int64))
        vals = [float(abs(complex(np.array(o, dtype=np.complex128) @ u))) for o in orb]
        assert max(vals) - min(vals) < 1e-9 and len(orb) == DALETH
        radii[orb[0]] = vals[0]
    rs = sorted(radii.values())
    return [x / rs[0] for x in rs]


# ---- the D5 x A3 split of the 248 -------------------------------------------------------------------
def d5_a3_split() -> dict[str, Any]:
    """E8 > D5 x A3 (nodes 1..5 and the nodes 7, 8, 0 of E9).  Counts of the 240 roots by type:
    roots in D5: 40, in A3: 12, and the other 188 by the squared length of their D5 weight (in D5's form):
    1 -> (10,6): 60 roots; 5/4 -> (16,4) and (16bar,4bar): 128 roots.  With the 8 Cartan elements: 45 + 15 + 60 + 64 + 64 = 248."""
    d5 = [r for r in ROOTS if all(r[k] == 0 for k in (5, 6, 7))]
    a3 = [r for r in ROOTS if all(labels_p(r)[k] == 0 for k in range(5))]
    from fractions import Fraction
    # D5 weight of a root: its pairings p_1..p_5 with nodes 1..5, norm via the inverse Cartan of D5 (nodes 1,3,4,2,5 as a D5 diagram)
    nodes = [0, 2, 3, 1, 4]                                   # chain 1-3-4 with 2 and 5 on 4: D5
    c5 = [[int(CARTAN[a, b]) for b in nodes] for a in nodes]
    from physics.e8 import exact_inverse
    inv = exact_inverse(c5)
    rest: dict[Fraction, int] = {}
    for r in ROOTS:
        if r in d5 or r in a3:
            continue
        p = labels_p(r)
        w = [p[k] for k in nodes]
        n2 = sum((Fraction(w[i]) * inv[i][j] * w[j] for i in range(5) for j in range(5)), Fraction(0))
        rest[n2] = rest.get(n2, 0) + 1
    return dict(d5=len(d5), a3=len(a3), rest={str(k): v for k, v in sorted(rest.items())})


# ---- E10 by level ------------------------------------------------------------------------------------
def e10_real_roots_by_level(maxlevel: int = 2) -> dict[int, int]:
    """Numbers of positive real roots of E10 whose coefficient on node 2 (the level, deleting node 2 leaves the chain A9 = gl(10)'s
    diagram) is 0, 1, ..., maxlevel: 45, 120, 210 = C(10,2), C(10,3), C(10,6)  [H-047: the levels of 11D supergravity: the 3-form,
    the 6-form].  Generated from the simple roots by reflections that raise a root; no imaginary roots are produced."""
    from physics.e8.en import cartan
    c_mat = cartan(10)
    n = 10
    simple = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    seen: set[tuple[int, ...]] = set(simple)
    frontier = list(simple)
    while frontier:
        new: list[tuple[int, ...]] = []
        for b in frontier:
            for i in range(n):
                pair = sum(b[j] * c_mat[j][i] for j in range(n))
                if pair < 0:
                    g_list = list(b)
                    g_list[i] -= pair
                    g_tup = tuple(g_list)
                    if g_tup[1] <= maxlevel and g_tup not in seen:
                        seen.add(g_tup)
                        new.append(g_tup)
        frontier = new
    out = {lv: 0 for lv in range(maxlevel + 1)}
    for b in seen:
        out[b[1]] += 1
    return out
