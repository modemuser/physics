"""The first molecule on the net: H2+ and H2 (run 2334).

Two protons held at A and B (the Born-Oppenheimer step: no recoil). One electron on the net feels
H = T + V_A + V_B, with T the walk's dispersion and V the kernel potential, as for the atom (matter.atom); its two
lowest states are sigma_g and sigma_u. Two electrons in those two places, everything else exact on the net:

    singlet (gerade):  lowest of [[2 e_g + J_gg, K_gu], [K_gu, 2 e_u + J_uu]] + V_pp
    triplet:           e_g + e_u + J_gu - K_gu + V_pp

J and K are the net's two-electron integrals over the same alpha K(x - y) (by FFT). The sign of each pair comes from
light.exchange with the charges from the roots (matter.manybody._charges): e-p attract, e-e and p-p repel. Two atoms
in the same box are the reference (2 e_1s).
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any

import numpy as np
import scipy.sparse.linalg as spla

from physics.light import exchange
from physics.matter import atom, manybody


class Net:
    """The BCC net of side L with the atom's kinetic operator and coupling (atom._resolve_net_params)."""

    def __init__(self, L: int | None = None, a_B: float | None = None) -> None:
        L_val, m, _k, _pot, g, *_ = atom._resolve_net_params(L, a_B, None, 5, None, "kernel")
        self.L, self.m, self.g = L_val, m, g
        self.kinf, self.n = atom.kernel_table()
        ii = np.indices((L_val,) * 3).reshape(3, -1)
        sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
        self.xs, self.ys, self.zs = ii[0][sel], ii[1][sel], ii[2][sel]
        q = 2 * np.pi * np.fft.fftfreq(L_val)
        qh = 2 * np.pi * np.fft.rfftfreq(L_val)
        c = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
        self.eq = np.arccos(np.clip(math.cos(m) * c, -1.0, 1.0)) - m
        q_e, q_p = manybody._charges(1)
        self.c_ep = exchange.interaction(q_e, q_p)
        self.c_ee = exchange.interaction(q_e, q_e)
        self.c_pp = exchange.interaction(q_p, q_p)
        full = np.indices((L_val,) * 3)
        self.kgrid_hat = np.fft.rfftn(self.kernel(full[0], full[1], full[2]))

    def kernel(self, dx: Any, dy: Any, dz: Any) -> Any:
        """K at a displacement (periodic): the table near, 1/(pi r) far."""
        L = self.L
        a = [np.minimum(np.abs(d) % L, L - np.abs(d) % L) for d in (dx, dy, dz)]
        r = np.sqrt(a[0] ** 2.0 + a[1] ** 2 + a[2] ** 2)
        out = 1.0 / (np.pi * np.maximum(r, 1.0))
        inside = (a[0] < self.n) & (a[1] < self.n) & (a[2] < self.n)
        out = np.asarray(out, dtype=float)
        if np.ndim(out) == 0:
            return float(self.kinf[a[0], a[1], a[2]]) if inside else float(out)
        out[inside] = self.kinf[a[0][inside], a[1][inside], a[2][inside]]
        return out

    def to_grid(self, p: np.ndarray) -> np.ndarray:
        grid = np.zeros((self.L,) * 3)
        grid[self.xs, self.ys, self.zs] = p
        return grid

    def states(self, centres: tuple[tuple[int, int, int], ...], k: int = 2) -> tuple[np.ndarray, np.ndarray]:
        """The k lowest one-electron states with protons at the given centres: (energies, states as columns)."""
        v = np.zeros(len(self.xs))
        for c in centres:
            v += self.c_ep * self.g * self.kernel(self.xs - c[0], self.ys - c[1], self.zs - c[2])

        def mv(p: np.ndarray) -> np.ndarray:
            p = np.ravel(p)
            out = np.fft.irfftn(self.eq * np.fft.rfftn(self.to_grid(p)), s=(self.L,) * 3)
            return out[self.xs, self.ys, self.zs] + v * p

        op = spla.LinearOperator((len(v), len(v)), matvec=mv, dtype=np.float64)
        e, s = spla.eigsh(op, k=k, which="SA", tol=1e-10)
        o = np.argsort(e)
        return e[o], s[:, o]

    def coulomb(self, rho_a: np.ndarray, rho_b: np.ndarray) -> float:
        """sum_{x, y} rho_a(x) c_ee alpha K(x - y) rho_b(y)."""
        u = np.fft.irfftn(self.kgrid_hat * np.fft.rfftn(self.to_grid(rho_b)), s=(self.L,) * 3)
        return float(self.c_ee * self.g * np.dot(rho_a, u[self.xs, self.ys, self.zs]))


@lru_cache(maxsize=4)
def net(L: int | None = None, a_B: float | None = None) -> Net:
    return Net(L, a_B)


def atom_reference(L: int | None = None, a_B: float | None = None) -> dict[str, float]:
    """The hydrogen atom in the same box: e_1s and its own size a = <r>/(3/2)."""
    nt = net(L, a_B)
    e, s = nt.states(((0, 0, 0),), k=1)
    w = s[:, 0] ** 2
    d = [np.where(c > nt.L // 2, c - nt.L, c) for c in (nt.xs, nt.ys, nt.zs)]
    r = np.sqrt(d[0] ** 2.0 + d[1] ** 2 + d[2] ** 2)
    return {"e_1s": float(e[0]), "a": float(np.sum(r * w)) / 1.5}


def h2(b: tuple[int, int, int], L: int | None = None, a_B: float | None = None) -> dict[str, float]:
    """H2+ and H2 with protons at the origin and at b: energies with V_pp, and the parity of the two states."""
    nt = net(L, a_B)
    e, s = nt.states(((0, 0, 0), b), k=2)
    R = math.sqrt(sum(x * x for x in b))
    v_pp = nt.c_pp * nt.g * nt.kernel(*b)
    g_, u_ = s[:, 0], s[:, 1]
    j_gg = nt.coulomb(g_ * g_, g_ * g_)
    j_uu = nt.coulomb(u_ * u_, u_ * u_)
    j_gu = nt.coulomb(g_ * g_, u_ * u_)
    k_gu = nt.coulomb(g_ * u_, g_ * u_)
    ci = np.array([[2 * e[0] + j_gg, k_gu], [k_gu, 2 * e[1] + j_uu]])
    singlet = float(np.linalg.eigvalsh(ci)[0]) + v_pp
    triplet = float(e[0] + e[1] + j_gu - k_gu) + v_pp
    return {"R": R, "e_g": float(e[0]), "e_u": float(e[1]), "v_pp": float(v_pp),
            "h2plus_g": float(e[0]) + v_pp, "h2plus_u": float(e[1]) + v_pp,
            "singlet": singlet, "triplet": triplet, "one_config": float(2 * e[0] + j_gg) + v_pp}
