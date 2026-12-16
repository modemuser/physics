"""The tower's net and the Grover walk on regular graphs.  Paper, Part III section 2 (the scattering walk).

A place of the net has k links; the tick scatters the amplitudes of the k links of a place with S = (2/k) J - 1 (k = 8: J/4 - 1 = S8)
and sends each amplitude along its link to the next place, where it arrives on the same link read from the other end (flip-flop).
The torus (Z/n)^D has k = 2D links a place; the body-centred cubic lattice has k = 8.   U = P S,  P the arc reversal [C run 1669].
Functions of the Grover walk: spectrum from the graph's (cos theta = lambda/k plus the +-1 flat bands), the support of a state
(light cone), the trapping probability on the torus Z_N^2.  Dense matrices; use small sizes.
"""
from __future__ import annotations

import itertools
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet

BORROWED_LAWS: tuple[str, ...] = ("law_born_rule",)


def torus(D: int, n: int) -> list[list[int]]:
    """(Z/n)^D with 2D neighbours a place, ordered (+e_1, -e_1, +e_2, ...); n >= 3 so the graph is simple."""
    total = n ** D
    nb: list[list[int]] = [[] for _ in range(total)]
    for c in itertools.product(range(n), repeat=D):
        v = int(np.ravel_multi_index(c, [n] * D))
        for a in range(D):
            for s in (+1, -1):
                d = list(c)
                d[a] = (d[a] + s) % n
                nb[v].append(int(np.ravel_multi_index(d, [n] * D)))
    return nb


def bcc(L: int) -> list[list[int]]:
    """Body-centred cubic lattice on the torus Z_(2L)^3 (points with x, y, z of equal parity): 8 neighbours (+-1, +-1, +-1)."""
    side = 2 * L
    pts: list[tuple[int, int, int]] = [
        (x, y, z) for x in range(side) for y in range(side) for z in range(side) if x % 2 == y % 2 == z % 2
    ]
    ix = {p: i for i, p in enumerate(pts)}
    return [
        [ix[((p[0] + s[0]) % side, (p[1] + s[1]) % side, (p[2] + s[2]) % side)] for s in itertools.product((1, -1), repeat=3)]
        for p in pts
    ]


def reverse_arcs(nb: Sequence[Sequence[int]]) -> NDArray[np.int64]:
    n, k = len(nb), len(nb[0])
    rev = np.zeros(n * k, dtype=np.int64)
    for v in range(n):
        for j, w in enumerate(nb[v]):
            jj = [t for t, x in enumerate(nb[w]) if x == v]
            assert len(jj) == 1, "multi-edge"
            rev[v * k + j] = w * k + jj[0]
    return rev


def scatter_matrix(n: int, k: int) -> NDArray[np.float64]:
    block = 2.0 / k * np.ones((k, k), dtype=np.float64) - np.eye(k, dtype=np.float64)
    res: NDArray[np.float64] = np.asarray(np.kron(np.eye(n, dtype=np.float64), block), dtype=np.float64)
    return res


def tick_matrix(nb: Sequence[Sequence[int]]) -> NDArray[np.float64]:
    """U = P S on the arcs of the graph: orthogonal, size n k."""
    n, k = len(nb), len(nb[0])
    rev = reverse_arcs(nb)
    p_mat = np.zeros((n * k, n * k), dtype=np.float64)
    p_mat[rev, np.arange(n * k)] = 1.0
    res: NDArray[np.float64] = p_mat @ scatter_matrix(n, k)
    return res


def adjacency(nb: Sequence[Sequence[int]]) -> NDArray[np.float64]:
    a_mat = np.zeros((len(nb), len(nb)), dtype=np.float64)
    for v, ws in enumerate(nb):
        for w in ws:
            a_mat[v, w] += 1.0
    return a_mat


def spectrum_report(nb: Sequence[Sequence[int]]) -> dict[str, Any]:
    """Checks of the spectral map: the non-flat eigenvalues cos(theta) = lambda/k (twice each, lambda != +-k excluded for the
    top one only where the graph is regular), and the multiplicities of +1 and -1."""
    n, k = len(nb), len(nb[0])
    u_mat = tick_matrix(nb)
    ev = np.linalg.eigvals(u_mat)
    lam = np.linalg.eigvalsh(adjacency(nb))
    e_cnt, v_cnt = n * k // 2, n
    p1 = int(np.sum(np.abs(ev - 1) < 1e-7))
    m1 = int(np.sum(np.abs(ev + 1) < 1e-7))
    nonflat = ev[(np.abs(ev - 1) > 1e-7) & (np.abs(ev + 1) > 1e-7)]
    c_vals = np.array(sorted(float(v.real) for v in nonflat), dtype=np.float64)
    pred_list: list[float] = []
    for l_val in lam:
        lf = float(l_val)
        if abs(abs(lf) - k) < 1e-9:
            continue
        pred_list.extend([lf / k, lf / k])
    pred = np.array(sorted(pred_list), dtype=np.float64)
    ok = len(pred) == len(c_vals) and bool(np.max(np.abs(pred - c_vals)) < 1e-8)
    bip = bool(np.max(np.abs(lam + lam[::-1])) < 1e-8)
    return dict(V=v_cnt, k=k, E=e_cnt, bipartite=bip, plus1=p1, minus1=m1, spectral_map_ok=ok)


def graph_distance(nb: Sequence[Sequence[int]], source: int) -> NDArray[np.int64]:
    d = -np.ones(len(nb), dtype=np.int64)
    d[source] = 0
    frontier = [source]
    while frontier:
        new: list[int] = []
        for v in frontier:
            for w in nb[v]:
                if int(d[w]) < 0:
                    d[w] = int(d[v]) + 1
                    new.append(w)
        frontier = new
    return d


def support_after(nb: Sequence[Sequence[int]], source_arc: int, t: int) -> set[int]:
    """Places that carry amplitude after t ticks from a unit on one arc (as the set of arc indices' places)."""
    u_mat = tick_matrix(nb)
    x = np.zeros(u_mat.shape[0], dtype=np.float64)
    x[source_arc] = 1.0
    for _ in range(t):
        x = u_mat @ x
    k = len(nb[0])
    return {int(i) // k for i in np.nonzero(np.abs(x) > 1e-12)[0]}


def trapping_probability(N: int, component: int | None = None) -> float:
    """Time-averaged probability at the origin of the Grover walk on the N x N torus (coin J/2 - 1 on R, L, U, D, then the shift),
    started on |R> at the origin: exactly 1/8 + 5/(4 N^2) - 2/N^3 + 5/(4 N^4) for odd N [Inui, Konishi, Konno 2004].
    Computed from the eigen-decomposition of the 4 x 4 blocks U(k), grouping equal eigenvalues across k."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    c_mat = np.ones((4, 4), dtype=np.float64) / 2.0 - np.eye(4, dtype=np.float64)
    psi0 = np.array([1, 0, 0, 0], dtype=np.complex128)
    groups: dict[tuple[float, float], NDArray[np.complex128]] = {}
    for a in range(N):
        for b in range(N):
            kx, ky = full_turn * a / N, full_turn * b / N
            s_diag = np.exp(I * np.array([kx, -kx, ky, -ky], dtype=np.float64))
            s_mat = np.eye(4, dtype=np.complex128) * s_diag[:, None]
            w, v_mat = np.linalg.eig(s_mat @ c_mat)
            vi = np.linalg.inv(v_mat)
            for j in range(4):
                key = (round(float(w[j].real), 7) + 0.0, round(float(w[j].imag), 7) + 0.0)
                if key not in groups:
                    groups[key] = np.zeros(4, dtype=np.complex128)
                groups[key] += (np.outer(v_mat[:, j], vi[j]) @ psi0) / (N ** 2)
    if component is not None:
        return float(sum(float(abs(v[component])) ** 2 for v in groups.values()))
    return float(sum(float(np.vdot(v, v).real) for v in groups.values()))


def trapping_formula(N: int) -> float:
    return 1 / 8 + 5 / (4 * N ** 2) - 2 / N ** 3 + 5 / (4 * N ** 4)


def trapping_infinite(N: int = 80) -> float:
    """The same average on the infinite lattice: only the flat bands +1 and -1 keep amplitude at the origin, each with its own
    phase, so the sum of the two squared integrals of the projectors applied to |R>.  By Riemann sum over N x N midpoints.
    Exactly 1/2 + 3/pi^2 - 2/pi = 0.16734... in the limit [Inui, Konishi, Konno]."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    c_mat = np.ones((4, 4), dtype=np.float64) / 2.0 - np.eye(4, dtype=np.float64)
    p0 = np.array([1, 0, 0, 0], dtype=np.complex128)
    vp, vm = np.zeros(4, dtype=np.complex128), np.zeros(4, dtype=np.complex128)
    for a in range(N):
        for b in range(N):
            kx, ky = full_turn * (a + 0.5) / N, full_turn * (b + 0.5) / N
            s_diag = np.exp(I * np.array([kx, -kx, ky, -ky], dtype=np.float64))
            s_mat = np.eye(4, dtype=np.complex128) * s_diag[:, None]
            w, v_mat = np.linalg.eig(s_mat @ c_mat)
            vi = np.linalg.inv(v_mat)
            for j in range(4):
                if abs(w[j] - 1) < 1e-8:
                    vp += (np.outer(v_mat[:, j], vi[j]) @ p0) / (N ** 2)
                if abs(w[j] + 1) < 1e-8:
                    vm += (np.outer(v_mat[:, j], vi[j]) @ p0) / (N ** 2)
    return float(np.vdot(vp, vp).real + np.vdot(vm, vm).real)


def classical_return_probability(L: int, steps: int) -> list[float]:
    """The classical count walk of the same net (the coin's squared entries: back 9/16, each other link 1/16) on the BCC torus of
    side 2L: probability to be at the origin place after 0..steps ticks, started uniformly on the origin's eight links."""
    nb = bcc(L)
    n, k = len(nb), 8
    rev = reverse_arcs(nb)
    p = np.zeros(n * k, dtype=np.float64)
    p[:k] = 1.0 / k
    out = [float(p[:k].sum())]
    for _ in range(steps):
        pl = p.reshape(n, k)
        q = (pl.sum(1, keepdims=True) / 16 + pl * 0.5).reshape(-1)       # 1/16 to every link plus 1/2 extra on the back link
        new = np.zeros_like(p)
        new[rev] = q
        p = new
        out.append(float(p[:k].sum()))
    return out


def spectral_dimension(P: list[float], sigma: int, half_window: int = 4) -> float:
    """d_s = -2 d ln P / d ln sigma, central difference over +-half_window ticks."""
    a, b = sigma - half_window, sigma + half_window
    return float(-2 * (np.log(P[b]) - np.log(P[a])) / (np.log(b) - np.log(a)))
