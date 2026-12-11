"""The tower's net and the Grover walk on regular graphs.  Paper, Part III section 2 (the scattering walk).

A place of the net has k links; the tick scatters the amplitudes of the k links of a place with S = (2/k) J - 1 (k = 8: J/4 - 1 = S8)
and sends each amplitude along its link to the next place, where it arrives on the same link read from the other end (flip-flop).
The torus (Z/n)^D has k = 2D links a place; the body-centred cubic lattice has k = 8.   U = P S,  P the arc reversal [C run 1669].
Functions of the Grover walk: spectrum from the graph's (cos theta = lambda/k plus the +-1 flat bands), the support of a state
(light cone), the trapping probability on the torus Z_N^2.  Dense matrices; use small sizes.
"""
from __future__ import annotations

import itertools

import numpy as np


def torus(D: int, n: int) -> list[list[int]]:
    """(Z/n)^D with 2D neighbours a place, ordered (+e_1, -e_1, +e_2, ...); n >= 3 so the graph is simple."""
    N = n ** D
    nb = [[] for _ in range(N)]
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
    M = 2 * L
    pts = [(x, y, z) for x in range(M) for y in range(M) for z in range(M) if x % 2 == y % 2 == z % 2]
    ix = {p: i for i, p in enumerate(pts)}
    return [[ix[tuple((p[i] + s[i]) % M for i in range(3))] for s in itertools.product((1, -1), repeat=3)] for p in pts]


def reverse_arcs(nb) -> np.ndarray:
    n, k = len(nb), len(nb[0])
    rev = np.zeros(n * k, dtype=int)
    for v in range(n):
        for j, w in enumerate(nb[v]):
            jj = [t for t, x in enumerate(nb[w]) if x == v]
            assert len(jj) == 1, "multi-edge"
            rev[v * k + j] = w * k + jj[0]
    return rev


def scatter_matrix(n: int, k: int) -> np.ndarray:
    return np.kron(np.eye(n), 2.0 / k * np.ones((k, k)) - np.eye(k))


def tick_matrix(nb) -> np.ndarray:
    """U = P S on the arcs of the graph: orthogonal, size n k."""
    n, k = len(nb), len(nb[0])
    rev = reverse_arcs(nb)
    P = np.zeros((n * k, n * k))
    P[rev, np.arange(n * k)] = 1
    return P @ scatter_matrix(n, k)


def adjacency(nb) -> np.ndarray:
    A = np.zeros((len(nb), len(nb)))
    for v, ws in enumerate(nb):
        for w in ws:
            A[v, w] += 1
    return A


def spectrum_report(nb) -> dict:
    """Checks of the spectral map: the non-flat eigenvalues cos(theta) = lambda/k (twice each, lambda != +-k excluded for the
    top one only where the graph is regular), and the multiplicities of +1 and -1."""
    n, k = len(nb), len(nb[0])
    U = tick_matrix(nb)
    ev = np.linalg.eigvals(U)
    lam = np.linalg.eigvalsh(adjacency(nb))
    E, V = n * k // 2, n
    p1 = int(np.sum(abs(ev - 1) < 1e-7))
    m1 = int(np.sum(abs(ev + 1) < 1e-7))
    nonflat = ev[(abs(ev - 1) > 1e-7) & (abs(ev + 1) > 1e-7)]
    c = np.sort(np.real(nonflat))
    pred = []
    for l in lam:
        if abs(abs(l) - k) < 1e-9:
            continue
        pred += [l / k, l / k]
    pred = np.sort(pred)
    ok = len(pred) == len(c) and bool(np.max(np.abs(pred - c)) < 1e-8)
    bip = bool(np.max(np.abs(lam + lam[::-1])) < 1e-8)
    return dict(V=V, k=k, E=E, bipartite=bip, plus1=p1, minus1=m1, spectral_map_ok=ok)


def graph_distance(nb, source: int) -> np.ndarray:
    d = -np.ones(len(nb), dtype=int)
    d[source] = 0
    frontier = [source]
    while frontier:
        new = []
        for v in frontier:
            for w in nb[v]:
                if d[w] < 0:
                    d[w] = d[v] + 1
                    new.append(w)
        frontier = new
    return d


def support_after(nb, source_arc: int, t: int) -> set:
    """Places that carry amplitude after t ticks from a unit on one arc (as the set of arc indices' places)."""
    U = tick_matrix(nb)
    x = np.zeros(U.shape[0])
    x[source_arc] = 1.0
    for _ in range(t):
        x = U @ x
    k = len(nb[0])
    return {int(i) // k for i in np.nonzero(np.abs(x) > 1e-12)[0]}


def trapping_probability(N: int, component=None) -> float:
    """Time-averaged probability at the origin of the Grover walk on the N x N torus (coin J/2 - 1 on R, L, U, D, then the shift),
    started on |R> at the origin: exactly 1/8 + 5/(4 N^2) - 2/N^3 + 5/(4 N^4) for odd N [Inui, Konishi, Konno 2004].
    Computed from the eigen-decomposition of the 4 x 4 blocks U(k), grouping equal eigenvalues across k."""
    C = np.ones((4, 4)) / 2 - np.eye(4)
    psi0 = np.array([1, 0, 0, 0], complex)
    groups: dict = {}
    for a in range(N):
        for b in range(N):
            kx, ky = 2 * np.pi * a / N, 2 * np.pi * b / N
            S = np.diag(np.exp(1j * np.array([kx, -kx, ky, -ky])))
            w, V = np.linalg.eig(S @ C)
            Vi = np.linalg.inv(V)
            for j in range(4):
                key = (round(float(w[j].real), 7) + 0.0, round(float(w[j].imag), 7) + 0.0)
                groups.setdefault(key, np.zeros(4, complex))
                groups[key] += np.outer(V[:, j], Vi[j]) @ psi0 / N ** 2
    if component is not None:
        return float(sum(abs(v[component]) ** 2 for v in groups.values()))
    return float(sum(np.vdot(v, v).real for v in groups.values()))


def trapping_formula(N: int) -> float:
    return 1 / 8 + 5 / (4 * N ** 2) - 2 / N ** 3 + 5 / (4 * N ** 4)


def trapping_infinite(N: int = 80) -> float:
    """The same average on the infinite lattice: only the flat bands +1 and -1 keep amplitude at the origin, each with its own
    phase, so the sum of the two squared integrals of the projectors applied to |R>.  By Riemann sum over N x N midpoints.
    Exactly 1/2 + 3/pi^2 - 2/pi = 0.16734... in the limit [Inui, Konishi, Konno]."""
    C = np.ones((4, 4)) / 2 - np.eye(4)
    p0 = np.array([1, 0, 0, 0], complex)
    vp, vm = np.zeros(4, complex), np.zeros(4, complex)
    for a in range(N):
        for b in range(N):
            kx, ky = 2 * np.pi * (a + .5) / N, 2 * np.pi * (b + .5) / N
            S = np.diag(np.exp(1j * np.array([kx, -kx, ky, -ky])))
            w, V = np.linalg.eig(S @ C)
            Vi = np.linalg.inv(V)
            for j in range(4):
                if abs(w[j] - 1) < 1e-8:
                    vp += np.outer(V[:, j], Vi[j]) @ p0 / N ** 2
                if abs(w[j] + 1) < 1e-8:
                    vm += np.outer(V[:, j], Vi[j]) @ p0 / N ** 2
    return float(np.vdot(vp, vp).real + np.vdot(vm, vm).real)


def classical_return_probability(L: int, steps: int) -> list[float]:
    """The classical count walk of the same net (the coin's squared entries: back 9/16, each other link 1/16) on the BCC torus of
    side 2L: probability to be at the origin place after 0..steps ticks, started uniformly on the origin's eight links."""
    nb = bcc(L)
    n, k = len(nb), 8
    rev = reverse_arcs(nb)
    p = np.zeros(n * k)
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
