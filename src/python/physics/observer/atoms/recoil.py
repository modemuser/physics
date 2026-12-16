"""The recoil from a coupled two-body walk (run 2325): the reduced mass, found on the net.

The electron and the proton walk on one BCC net, each along the eight links with its own rate t = 1/(2m) (one rate per
body; the ratio m_p/m_e is put in, config mass_ratio_mp_me), and meet by observer.light.exchange (run 2324). The eight links come
in opposite pairs, so a hop of the proton by -d moves the relative place r = x_e - x_p as a hop of the electron by +d:
at zero total momentum the two bodies are exactly one walker in r with rate t_e + t_p, that is 1/mu = 1/m_e + 1/m_p.
"""

from __future__ import annotations

from collections.abc import Callable

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from numpy.typing import NDArray

from physics.observer.light import exchange
from physics.observer.atoms.walkers.feynman_kac import lattice_green_function
from physics.observer.spacetime.net import box

BORROWED_LAWS: tuple[str, ...] = ("law_reduced_mass", "law_the_thread")


def rate(m: float) -> float:
    """A body's hop rate along the links, t = 1/(2m)."""
    return 1.0 / (2.0 * m)


def relative_rate(m_e: float, m_p: float) -> float:
    """The relative walker's rate at zero total momentum: t_e + t_p (opposite links pair up)."""
    return rate(m_e) + rate(m_p)


def recoil_factor(mp_me: float) -> float:
    """How much faster the relative place walks than an electron alone: (t_e + t_p)/t_e = m_e/mu = 1 + m_e/m_p."""
    return relative_rate(1.0, mp_me) / rate(1.0)


def _walk(L: int) -> tuple[int, NDArray[np.intp]]:
    lat = box(L)
    return int(lat.n), np.asarray(lat.links)


def _relative_index(L: int) -> NDArray[np.intp]:
    """rel[i, j] = the place of x_i - x_j."""
    lat = box(L)
    return np.asarray(lat.place_at[(lat.xs[:, None] - lat.xs[None, :]) % L, (lat.ys[:, None] - lat.ys[None, :]) % L,
                                      (lat.zs[:, None] - lat.zs[None, :]) % L], dtype=np.intp)


def coulomb(L: int, alpha: float) -> NDArray[np.float64]:
    """The electron-proton meeting at each relative place: alpha * (sign from observer.light.exchange, charges -1, +1) * G."""
    return alpha * exchange.interaction(-1.0, 1.0) * lattice_green_function(L)


def one_body(L: int, t: float, v: NDArray[np.float64]) -> sp.csr_matrix:
    """One walker at rate t in the potential v: H = t sum_d (1 - shift_d) + v."""
    n, nbr = _walk(L)
    rows = np.repeat(np.arange(n), 8)
    hop = sp.csr_matrix((np.full(8 * n, -t), (rows, nbr.reshape(-1))), shape=(n, n))
    return sp.csr_matrix(hop + sp.diags(8 * t + v))


def two_body(L: int, m_e: float, m_p: float, v_rel: NDArray[np.float64]) -> sp.csr_matrix:
    """Electron and proton on one net, each at its own rate, meeting by v_rel(x_e - x_p): states (x_e, x_p)."""
    n, _ = _walk(L)
    eye = sp.identity(n, format="csr")
    h_e, h_p = one_body(L, rate(m_e), np.zeros(n)), one_body(L, rate(m_p), np.zeros(n))
    meet = v_rel[_relative_index(L)].reshape(-1)
    return sp.csr_matrix(sp.kron(h_e, eye) + sp.kron(eye, h_p) + sp.diags(meet))


def ground(h: sp.csr_matrix) -> float:
    vals: NDArray[np.float64] = np.asarray(spla.eigsh(h, k=1, which="SA")[0])
    return float(vals[0])


def levels(L: int, m_e: float, m_p: float, alpha: float,
           v: Callable[[int, float], NDArray[np.float64]] = coulomb) -> dict[str, float]:
    """Ground levels: the full two-body walk, one walker with mu (rate t_e + t_p), and one with an infinite proton."""
    vr = v(L, alpha)
    return {"two_body": ground(two_body(L, m_e, m_p, vr)),
            "relative_mu": ground(one_body(L, relative_rate(m_e, m_p), vr)),
            "static_proton": ground(one_body(L, rate(m_e), vr))}
