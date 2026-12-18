"""Signed histories: a line that ticks and meets the standing roots at corners (run 2282).

E8's structure constants: [E_a, E_b] = eps(a, b) E_(a+b) when a + b is a root, with the standard bimultiplicative sign
eps(a, b) = prod_ij e_ij^(a_i b_j) on simple-root coordinates, e_ii = -1, e_ij = -1 for i < j joined in the diagram,
+1 otherwise (Frenkel-Kac). A line is a root that ticks (a -> w a); on a tick it may meet a standing root h with
<a, h> = -1 and become a + h, with amplitude g eps(a, h). The amplitude for a line to come back to itself after N ticks
with k corners is a sum over histories, signed (Feynman) or unsigned (counting). Put in: the set of standing roots (the roots the tick keeps standing for every meeting to borrow from; seen
through the modem, the Higgs field),
that one tick allows at most one corner. The tick moves E_a to eta(a) E_(wa), its lift to the signs (run 2313,
tick_signs, signed_tick); before run 2313 it moved E_a with no sign (a put-in).

The sum over histories is the matrix power ((1 + g C) S)^N (Feynman's paths as a product of one-step kernels):
histories_one_by_one walks every history singly, collapse sets their counts (all, returning, signed) against the
power's multiply-adds, N (k + 1) (240 + nnz C) through order k (tests/modem/screen/test_feynman.py).
"""
from __future__ import annotations

from functools import lru_cache
from typing import Iterable, Mapping, NamedTuple

import numpy as np
from numpy.typing import NDArray

from physics.math.e8 import CARTAN, INDEX, ROOTS, Root, act, inner
from physics.machine.tick import DAY, tick_matrix
from physics.math.counts import RANK
from physics.cache import tick_cache

N_ROOTS = len(ROOTS)


@lru_cache(maxsize=None)
def _e() -> tuple[tuple[int, ...], ...]:
    out: list[tuple[int, ...]] = []
    for i in range(RANK):
        row: list[int] = []
        for j in range(RANK):
            row.append(-1 if i == j or (i < j and int(CARTAN[i][j]) == -1) else 1)
        out.append(tuple(row))
    return tuple(out)


def eps(a: Root, b: Root) -> int:
    """The sign of [E_a, E_b] = eps(a, b) E_(a+b)."""
    e = _e()
    s = 0
    for i in range(RANK):
        if a[i] % 2 == 0:
            continue
        for j in range(RANK):
            if b[j] % 2 and e[i][j] == -1:
                s += 1
    return -1 if s % 2 else 1


@lru_cache(maxsize=None)
def _perm_of(entries: bytes) -> NDArray[np.int64]:
    """The permutation of the roots by the matrix of these entries: made once for each matrix, not to be written to."""
    w = np.frombuffer(entries, dtype=np.int64).reshape(RANK, RANK)
    perm = np.array([INDEX[act(w, r)] for r in ROOTS], dtype=np.int64)
    perm.setflags(write=False)
    return perm


def tick_perm() -> NDArray[np.int64]:
    """Index of w a for every root a (the tick asked at the call; one permutation a tick, read only)."""
    return _perm_of(np.ascontiguousarray(tick_matrix(), dtype=np.int64).tobytes())


def corner_matrix(standing: Iterable[Root], signed: bool = True) -> NDArray[np.int64]:
    """M[b, a] = sum over standing roots h with <a, h> = -1 and a + h = b of eps(a, h) (or 1).
    Every corner is checked against the laws in physics.math.kind.invariants (charge kept, colour kept)."""
    from physics.modem import kind as P
    from physics.math.kind.invariants import check_charge_kept, check_colour_kept
    M = np.zeros((N_ROOTS, N_ROOTS), dtype=np.int64)
    vac = list(standing)
    for ia, a in enumerate(ROOTS):
        for h in vac:
            if inner(a, h) == -1:
                b = Root(a) + h
                pa, ph, pb = P.particle(a), P.particle(h), P.particle(b)
                check_charge_kept(pa, ph, pb)
                check_colour_kept(pa, ph, pb)
                M[INDEX[b], ia] += eps(a, h) if signed else 1
    return M


def histories(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int, lifted: bool = True) -> NDArray[np.int64]:
    """amp[N, k, b]: sum over histories of N ticks with k corners from `start` to root b. The tick is lifted to the
    signs (S E_a = eta(a) E_(wa), run 2313) unless lifted=False (the unlifted tick of runs 2282 to 2312)."""
    perm = tick_perm()
    eta = np.array(tick_signs(DAY) if lifted else (1,) * N_ROOTS, dtype=np.int64)
    v = np.zeros((k_max + 1, N_ROOTS), dtype=np.int64)
    v[0, INDEX[start]] = 1
    out = np.zeros((n_ticks + 1, k_max + 1, N_ROOTS), dtype=np.int64)
    out[0] = v
    for n in range(1, n_ticks + 1):
        w = np.zeros_like(v)
        w[:, perm] = v * eta[None, :]
        new = w.copy()
        new[1:] += (M @ w[:-1].T).T
        v = new
        out[n] = v
    return out


def returns(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int, lifted: bool = True) -> NDArray[np.int64]:
    """A[N, k]: amplitude to come back to `start` after N ticks with k corners."""
    return histories(start, M, n_ticks, k_max, lifted)[:, :, INDEX[start]]



def histories_one_by_one(start: Root, amplitudes: Mapping[Root, int], n_ticks: int, k_max: int
                         ) -> list[tuple[int, int, tuple]]:
    """Every history of n_ticks ticks with at most k_max corners, walked one by one with the lifted tick and the corners
    c_h eps(a, h) (the same weights as tick() and corner_matrix_with(amplitudes)): (k, sign, steps), a step being (root
    index after the tick and the corner, the tick's sign, the standing root met or None, the corner's sign or 0)."""
    perm, eta = tick_perm(), tick_signs(DAY)
    c = dict(amplitudes)
    corners = [[(h, INDEX[Root(b) + h], c[h] * eps(b, h)) for h in c if inner(b, h) == -1] for b in ROOTS]
    out: list[tuple[int, int, tuple]] = []

    def go(n: int, i: int, k: int, sign: int, steps: tuple) -> None:
        if n == n_ticks:
            out.append((k, sign, steps))
            return
        j, s = int(perm[i]), sign * int(eta[i])
        go(n + 1, j, k, s, steps + ((j, int(eta[i]), None, 0),))
        if k < k_max:
            for h, jj, w in corners[j]:
                go(n + 1, jj, k + 1, s * w, steps + ((jj, int(eta[i]), h, w),))

    go(0, INDEX[start], 0, 1, ())
    return out


def multiply_adds(n_ticks: int, k_max: int, M: NDArray[np.int64]) -> int:
    """The matrix power's work through order k_max: on each tick and each order the signed tick (one sign a root) and
    the corner table (its nonzero entries), n_ticks (k_max + 1) (240 + nnz(M))."""
    return n_ticks * (k_max + 1) * (N_ROOTS + int(np.count_nonzero(M)))


class Collapse(NamedTuple):
    """Per order k = 0..k_max over n_ticks: every history counted once, those back at the start, their signed sum, and the
    matrix power's multiply-adds through order k."""
    histories: tuple[int, ...]
    returning: tuple[int, ...]
    signed: tuple[int, ...]
    multiply_adds: tuple[int, ...]


def collapse(start: Root, amplitudes: Mapping[Root, int], n_ticks: int, k_max: int) -> Collapse:
    """What the matrix power collapses: the counts of single histories (the unsigned power, every corner at one) against
    the signed sum and the work of the signed power (corners c_h eps(a, h))."""
    M = corner_matrix_with(dict(amplitudes))
    counted = histories(start, corner_matrix_with({h: 1 for h in amplitudes}, signed=False), n_ticks, k_max,
                        lifted=False)[n_ticks]
    signed = histories(start, M, n_ticks, k_max)[n_ticks]
    s0 = INDEX[start]
    ks = range(k_max + 1)
    return Collapse(tuple(int(counted[k].sum()) for k in ks), tuple(int(counted[k, s0]) for k in ks),
                    tuple(int(signed[k, s0]) for k in ks), tuple(multiply_adds(n_ticks, k, M) for k in ks))

def theta_bits() -> NDArray[np.int64]:
    """<a, theta> for every root: the level step a line with root a takes on a tick."""
    from physics.modem.readout import _THETA_ROW  # pyright: ignore[reportPrivateUsage]
    return np.array([int(_THETA_ROW @ np.array(r, dtype=np.int64)) for r in ROOTS], dtype=np.int64)


def histories_stack(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                    span: int = 200, lifted: bool = True) -> NDArray[np.int64]:
    """amp[k, n + span, b] after n_ticks: histories on E9's stack (root, level), level -= <a, theta> before each tick,
    a corner with a standing root at level 0 keeps the level."""
    perm, g = tick_perm(), theta_bits()
    eta = np.array(tick_signs(DAY) if lifted else (1,) * N_ROOTS, dtype=np.int64)
    v = np.zeros((k_max + 1, 2 * span + 1, N_ROOTS), dtype=np.int64)
    v[0, span, INDEX[start]] = 1
    for _ in range(n_ticks):
        w = np.zeros_like(v)
        for step in np.unique(g):
            idx = np.where(g == step)[0]
            sh = -int(step)
            src = v[:, :, idx] * eta[idx][None, None, :]
            if sh >= 0:
                w[:, sh:, perm[idx]] += src[:, :2 * span + 1 - sh, :]
            else:
                w[:, :sh, perm[idx]] += src[:, -sh:, :]
        new = w.copy()
        new[1:] += np.einsum("ij,klj->kli", M, w[:-1])
        v = new
    return v


# ---- the tick lifted to the signs (run 2313) ----------------------------------------------------------------------
# sigma(E_a) = eta(a) E_(wa), sigma(h) = w h, an automorphism of E8's algebra when
#     eta(a + b) = eta(a) eta(b) eps(wa, wb) eps(a, b)   and   eta(-a) = eta(a) eps(a, -a) eps(wa, -wa).
# eta is fixed by its values on the simple roots (a torus's worth of freedom). The freedom multiplies S^30 by
# sigma^f(a) (f the drift), sigma = prod_i s_i^(b_i): two classes (run 2313). With +1 on every simple root S has order
# 60 and S^30 = (-1)^f (the weak doublets Q, L, X come back with a minus sign after a day); flipping the first simple
# root gives order 30. tick_signs(order) returns either.

def _act_on(w: tuple[tuple[int, ...], ...], r: Root) -> Root:
    return act(w, r)


@tick_cache()
def tick_signs(order: int = DAY) -> tuple[int, ...]:
    """eta(a) for every root (in ROOTS order): order 30 (eta = -1 on the first simple root, +1 on the others) or
    order 60 (+1 on every simple root); raises if the rules contradict each other."""
    if order not in (DAY, 2 * DAY):
        raise ValueError("the lifted tick has order 30 or 60")
    w = tick_matrix()
    img = {r: act(w, r) for r in ROOTS}
    eta: dict[Root, int] = {}
    simple = [tuple(1 if i == j else 0 for i in range(RANK)) for j in range(RANK)]
    for i, s in enumerate(simple):
        eta[s] = -1 if (order == DAY and i == 0) else 1
    frontier = list(simple)
    roots = set(ROOTS)
    while frontier:
        new: list[Root] = []
        for a in frontier:
            na = -Root(a)
            if na not in eta:
                eta[na] = eta[a] * eps(a, na) * eps(img[a], img[na])
                new.append(na)
            for b in list(eta):
                c = Root(a) + b
                if c in roots and c not in eta:
                    eta[c] = eta[a] * eta[b] * eps(img[a], img[b]) * eps(a, b)
                    new.append(c)
        frontier = new
    if len(eta) != len(ROOTS):
        raise ValueError(f"the lift reached {len(eta)} roots")
    for a in ROOTS:                                    # every rule, every pair
        na = -Root(a)
        if eta[na] != eta[a] * eps(a, na) * eps(img[a], img[na]):
            raise ValueError("eta(-a) rule fails")
        for b in ROOTS:
            c = Root(a) + b
            if c in roots and eta[c] != eta[a] * eta[b] * eps(img[a], img[b]) * eps(a, b):
                raise ValueError(f"no lift: the rule fails at {a}, {b}")
    return tuple(eta[r] for r in ROOTS)


def signed_tick(order: int = DAY) -> NDArray[np.int64]:
    """S on the 240 root vectors: S E_a = eta(a) E_(wa)."""
    perm, eta = tick_perm(), tick_signs(order)
    S = np.zeros((N_ROOTS, N_ROOTS), dtype=np.int64)
    S[perm, np.arange(N_ROOTS)] = eta
    return S


def standing_amplitudes(standing: Iterable[Root], order: int = DAY, power: int = 6) -> dict[Root, int]:
    """Amplitudes c_h = +-1 on the standing roots that the lifted tick's power S^p carries: c_(w^p h) = eta_p(h) c_h,
    eta_p the sign S^p puts on h (+1 at the first root of each orbit). Raises if an orbit closes with a minus sign:
    then no amplitude on it is carried by the tick."""
    S = np.linalg.matrix_power(signed_tick(order), power)
    st = list(standing)
    c: dict[Root, int] = {}
    for h0 in st:
        if h0 in c:
            continue
        c[h0], h = 1, h0
        while True:
            j = int(np.flatnonzero(S[:, INDEX[h]])[0])
            nxt, sign = ROOTS[j], int(S[j, INDEX[h]])
            if nxt == h0:
                if c[h] * sign != c[h0]:
                    raise ValueError(f"no amplitude carried by S^{power} on the orbit of {h0}")
                break
            if nxt not in st:
                raise ValueError("the standing set is not closed under the tick's power")
            c[nxt] = c[h] * sign
            h = nxt
    return c


def corner_matrix_with(amplitudes: dict[Root, int], signed: bool = True) -> NDArray[np.int64]:
    """sum_h c_h M_h."""
    return sum((c * corner_matrix([h], signed) for h, c in amplitudes.items()), np.zeros((N_ROOTS, N_ROOTS), dtype=np.int64))


def tick() -> NDArray[np.int64]:
    """The tick on the algebra's root vectors: the lift of order 30 (the one the standing roots force, run 2313).
    tick_perm() stays the tick on roots as points (where a root goes; labels, bits, counts)."""
    return signed_tick(DAY)


def standing_corners(standing: Iterable[Root]) -> NDArray[np.int64]:
    """sum_h c_h M_h with the amplitudes the lifted tick carries (standing_amplitudes): the corners to use with tick()."""
    return corner_matrix_with(standing_amplitudes(standing, DAY, 6))


def standing_orbits(roots: Iterable[Root], power: int = 6) -> list[list[Root]]:
    """The orbits of the tick's power S^power (on roots as points, tick_perm) that the given roots fall into, in the
    order their first root appears; each orbit starts at that root and follows w^power. With power 6 the Q = 0 colourless
    roots fall into 8 orbits of 5 (run 2315: 2 neutral L, 2 neutral Lbar, 4 ring), the unit a standing set is built
    from (standing_corners, standing_amplitudes). The orbit is the full orbit among all 240 roots, whether or not
    the rest of it is in the given set."""
    perm = tick_perm()
    pw = np.arange(N_ROOTS)
    for _ in range(power):
        pw = perm[pw]
    seen: set[Root] = set()
    out: list[list[Root]] = []
    for r in roots:
        if r in seen:
            continue
        orbit, j = [r], int(pw[INDEX[r]])
        while ROOTS[j] != r:
            orbit.append(ROOTS[j])
            j = int(pw[j])
        seen |= set(orbit)
        out.append(orbit)
    return out
