"""The Born rule from E8's own frames (run 2328).

A reading of a complete set of outcomes adds to one (the first premise: shares add to one). On E8 the complete sets
are there already: the 120 lines of its roots hold 2025 frames of eight mutually orthogonal lines. Three facts:

  1. The machine's step keeps one total only: the tick, written in orthonormal coordinates, is orthogonal, so it keeps
     sum x_i^2 and changes every other sum |x_i|^p (tick_keeps).
  2. Every reading that adds to the same total over each of the 2025 frames is a quadratic form, f(r) = r^T M r: the
     frame sums have rank 85 on the 120 lines, the readings are a space of dimension 36, exactly the symmetric 8 x 8
     matrices (discrete Gleason; Lean: Physics/Particles/E8DiscreteGleasonBornRule, CRY-096, CRY-461).
  3. A reading certain on the line of a state psi is M = psi psi^T, the Born rule (r . psi)^2, only when it is not
     below nothing in every direction. Not below nothing on the lattice's lines alone is not enough: the largest
     departure from psi psi^T allowed (the operator norm of M - psi psi^T) is 1/2 on the roots' 120 lines, 1/(2 sqrt3) with
     the second shell, 1/(2 sqrt7) with the third (certainty_gap): it narrows and closes only in the continuum of directions, which is the observer's.

So the counted stage forces the square (1, 2), and the observer's continuum of directions forces the state to be read as
itself (3). Put in: the observer's directions are continuous (config: observer_directions_continuous). Tests in
tests/test_born.py.
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.cache import disk_cache, freeze
from physics.machine import tick as machine_tick
from physics.math.counts import RANK

BORROWED_LAWS: tuple[str, ...] = ("law_born_rule",)

Mat = NDArray[np.float64]


@disk_cache(maxsize=1)
def _to_orthonormal() -> Mat:
    """L^T with Cartan = L L^T: root coordinates c -> orthonormal coordinates x = L^T c (|x|^2 = <c, c>)."""
    return freeze(np.asarray(np.linalg.cholesky(e8.CARTAN.astype(np.float64)).T, dtype=np.float64))


def _lines(vectors: list[NDArray[np.int64]]) -> Mat:
    """Unit vectors in orthonormal coordinates, one for each line (v and -v are one line)."""
    seen: dict[tuple[int, ...], NDArray[np.int64]] = {}
    for v in vectors:
        t = tuple(int(c) for c in v)
        if t in seen or tuple(-c for c in t) in seen:
            continue
        seen[t] = v
    lt = _to_orthonormal()
    xs = np.array([lt @ v for v in seen.values()], dtype=np.float64)
    return np.asarray(xs / np.linalg.norm(xs, axis=1)[:, None], dtype=np.float64)


@disk_cache(maxsize=1)
def root_lines() -> Mat:
    """E8's 120 root lines, as unit vectors in R^8."""
    return freeze(_lines([np.array(r, dtype=np.int64) for r in e8.ROOTS]))


@disk_cache(maxsize=4)
def shell_lines(shell: int) -> Mat:
    """The lines of the E8 lattice's vectors of norm 2 shell (shell 1: the roots; 2: a + b with <a, b> = 0, norm 4;
    3: a + b with <a, b> = 1, norm 6)."""
    roots = [np.array(r, dtype=np.int64) for r in e8.ROOTS]
    if shell == 1:
        return root_lines()
    want = {2: 0, 3: 1}[shell]
    return freeze(_lines([a + b for a in roots for b in roots if e8.inner(a, b) == want]))


@disk_cache(maxsize=1)
def frames() -> tuple[tuple[int, ...], ...]:
    """All sets of eight mutually orthogonal root lines (complete sets of outcomes on E8's lines): 2025 of them."""
    x = root_lines()
    orth = np.abs(x @ x.T) < 1e-9
    nbr = [frozenset(int(j) for j in np.nonzero(orth[i])[0]) for i in range(len(x))]
    out: list[tuple[int, ...]] = []

    def grow(clique: list[int], cand: frozenset[int]) -> None:
        if len(clique) == RANK:
            out.append(tuple(clique))
            return
        for j in sorted(cand):
            if j > clique[-1]:
                grow(clique + [j], cand & nbr[j])

    for i in range(len(x)):
        grow([i], nbr[i])
    return tuple(out)


def frame_matrix() -> Mat:
    """Rows: frames; columns: lines; 1 where the line is in the frame."""
    fr = frames()
    a = np.zeros((len(fr), len(root_lines())), dtype=np.float64)
    for k, f in enumerate(fr):
        a[k, list(f)] = 1.0
    return a


_IDX = [(i, j) for i in range(RANK) for j in range(i, RANK)]


def _quadratic_row(x: NDArray[np.float64]) -> NDArray[np.float64]:
    """x^T M x as a linear function of the 36 entries M_ij (i <= j)."""
    return np.array([x[i] * x[j] * (1.0 if i == j else 2.0) for i, j in _IDX], dtype=np.float64)


@disk_cache
def frame_readings_dimension() -> int:
    """Dimension of the readings f on the 120 lines with the same sum over every frame (f and its total together)."""
    a = frame_matrix()
    return int(a.shape[1] + 1 - np.linalg.matrix_rank(np.hstack([a, -np.ones((a.shape[0], 1))])))


@disk_cache
def frame_readings_are_quadratic() -> bool:
    """Every reading with the same sum over every frame is r^T M r for a symmetric M (and every such form is one)."""
    a = frame_matrix()
    q = np.array([_quadratic_row(x) for x in root_lines()])
    rank = int(np.linalg.matrix_rank(a))
    null = np.linalg.svd(a)[2][rank:].T
    span = np.hstack([q, null, np.ones((a.shape[1], 1))])
    return int(np.linalg.matrix_rank(q)) == 36 == int(np.linalg.matrix_rank(span)) == frame_readings_dimension()


def tick_orthonormal() -> Mat:
    """The tick (E8's affine reflections' turn on the eight dimensions) in orthonormal coordinates."""
    lt = _to_orthonormal()
    return np.asarray(lt @ machine_tick.tick_matrix().astype(np.float64) @ np.linalg.inv(lt), dtype=np.float64)


def tick_keeps(p: float, seed: int = 0) -> bool:
    """Whether one tick keeps sum |x_i|^p of a random state."""
    x = np.random.default_rng(seed).normal(size=8)
    m = tick_orthonormal()
    return bool(abs(np.sum(np.abs(m @ x) ** p) - np.sum(np.abs(x) ** p)) < 1e-10)


def certain_reading(psi: NDArray[np.float64]) -> Mat:
    """The reading certain on the line of psi, read under config 'observer_directions_continuous' (put in): with the
    observer's directions continuous, a reading not below nothing in every direction and certain on psi is
    M = psi psi^T (|psi| = 1), the Born rule. Under any other value only the stage's lines constrain M, and M is not
    fixed: certainty_gap gives how far it may depart.
    ansatz: observer_directions_continuous"""
    from physics import config
    name = "observer_directions_continuous"
    if config.get(name) != config.DEFAULTS[name].value:
        raise ValueError(f"{name} = {config.get(name)!r}: on the lattice's lines alone the reading certain on psi is "
                         "not fixed (certainty_gap: 1/2 on the roots' lines)")
    u = np.asarray(psi, dtype=np.float64) / np.linalg.norm(psi)
    return np.outer(u, u)


def reading(state: Mat, line: NDArray[np.float64]) -> float:
    """The share read on a line: r^T M r (M = psi psi^T for a state psi: the Born rule (r . psi)^2)."""
    r = line / np.linalg.norm(line)
    return float(r @ state @ r)


def _sym(m: NDArray[np.float64]) -> Mat:
    """The symmetric 8 x 8 matrix of the 36 entries M_ij (i <= j)."""
    out = np.zeros((RANK, RANK), dtype=np.float64)
    for k, (i, j) in enumerate(_IDX):
        out[i, j] = out[j, i] = m[k]
    return out


def certainty_gap(psi: NDArray[np.float64], lines: Mat, starts: int = 16) -> float:
    """The largest departure of a quadratic reading with trace 1, certain on psi (psi^T M psi = 1) and not below nothing on
    the given lines, from the Born rule psi psi^T, measured as the operator norm ||M - psi psi^T||: the largest departure
    of the reading r^T M r from (r . psi)^2 over every unit direction r of the observer. Zero would mean the lines alone
    force the Born rule.

    The operator norm does not depend on the basis (an orthogonal change of coordinates carries psi, the lines and M
    along and leaves it unchanged). The first version took the largest single entry |M_ij - psi_i psi_j|, which does
    depend on how the coordinate axes lie against psi: it gave 1/2, 0.433, 0.333 for different root lines as psi.

    Computed: the maximum over the polytope of M of a convex function, found by ascent from `starts` seeded directions r:
    the linear program for the M that most departs at r (either sign), then r the top eigenvector of M - psi psi^T,
    repeated until it stops. Every start reached the same value in the shells 1 to 3 (checked with 80 starts)."""
    from scipy.optimize import linprog
    p = np.outer(psi, psi)
    tr = np.array([1.0 if i == j else 0.0 for i, j in _IDX])
    q = np.array([_quadratic_row(x) for x in lines])
    a_eq = np.vstack([tr, _quadratic_row(psi)])
    rng = np.random.default_rng(0)
    best = 0.0
    for _ in range(starts):
        r = rng.normal(size=8)
        r = r / np.linalg.norm(r)
        prev = -1.0
        for _it in range(60):
            val, r_next = 0.0, r
            for sgn in (1.0, -1.0):
                res = linprog(sgn * _quadratic_row(r), A_ub=-q, b_ub=np.zeros(len(lines)), A_eq=a_eq, b_eq=[1.0, 1.0],
                              bounds=[(None, None)] * 36, method="highs")
                assert res.status == 0, res.message
                w, u = np.linalg.eigh(_sym(res.x) - p)
                k = 0 if abs(w[0]) >= abs(w[-1]) else -1
                if abs(w[k]) > val:
                    val, r_next = float(abs(w[k])), np.asarray(u[:, k], dtype=np.float64)
            r = r_next
            if abs(val - prev) < 1e-10:
                break
            prev = val
        best = max(best, val)
    return best
