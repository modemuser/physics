"""The first molecule on the net: H2+ and H2 (run 2334).

Two protons held at A and B (the Born-Oppenheimer step: no recoil). One electron on the net feels
H = T + V_A + V_B, with T the walk's dispersion and V the kernel potential, as for the atom (data.nist); its two
lowest states are sigma_g and sigma_u. Two electrons in those two places, everything else exact on the net:

    singlet (gerade):  lowest of [[2 e_g + J_gg, K_gu], [K_gu, 2 e_u + J_uu]] + V_pp
    triplet:           e_g + e_u + J_gu - K_gu + V_pp

J and K are the net's two-electron integrals over the same alpha K(x - y) (by FFT). The sign of each pair comes from
observer.light.exchange with the charges from the roots (observer.atoms.walkers.signed._charges): e-p attract, e-e and p-p repel. Two atoms
in the same box are the reference (2 e_1s).
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from typing import Any

import numpy as np
import scipy.sparse.linalg as spla

from physics.math import alphabet
from physics.cache import disk_cache, freeze
from physics.observer.light import exchange
from physics.observer.atoms import on_the_net
from physics.observer.atoms.walkers import signed as manybody
from physics.observer.spacetime.net import box

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)      # eigsh: the lowest states of a Hamiltonian


class Net:
    """The BCC net of side L with the atom's kinetic operator and coupling (on_the_net._resolve_net_params)."""

    __frozen__ = True

    def __init__(self, L: int | None = None, a_B: float | None = None) -> None:
        L_val, m, _k, _pot, g, *_ = on_the_net._resolve_net_params(L, a_B, None, 5, None, "kernel")
        self.L, self.m, self.g = L_val, m, g
        self.kinf, self.n = on_the_net.kernel_table()
        self.places = box(L_val)
        self.xs, self.ys, self.zs = self.places.xs, self.places.ys, self.places.zs
        self.eq = freeze(self.places.dispersion(m))
        q_e, q_p = manybody._charges(1)
        self.c_ep = exchange.interaction(q_e, q_p)
        self.c_ee = exchange.interaction(q_e, q_e)
        self.c_pp = exchange.interaction(q_p, q_p)
        full = np.indices((L_val,) * 3)
        self.kgrid_hat = freeze(np.fft.rfftn(self.kernel(full[0], full[1], full[2])))

    def __setattr__(self, name: str, value: Any) -> None:
        if hasattr(self, "kgrid_hat"):
            raise AttributeError("Net is immutable")
        object.__setattr__(self, name, value)

    def __delattr__(self, name: str) -> None:
        raise AttributeError("Net is immutable")

    def kernel(self, dx: Any, dy: Any, dz: Any) -> Any:
        """K at a displacement (periodic): the table near, 1/(pi r) far."""
        L = self.L
        a = [np.minimum(np.abs(d) % L, L - np.abs(d) % L) for d in (dx, dy, dz)]
        r = np.sqrt(a[0] ** 2.0 + a[1] ** 2 + a[2] ** 2)
        out = 1.0 / (alphabet.half_turn() * np.maximum(r, 1.0))     # 1/(pi r), pi the half turn
        inside = (a[0] < self.n) & (a[1] < self.n) & (a[2] < self.n)
        out = np.asarray(out, dtype=float)
        if np.ndim(out) == 0:
            return float(self.kinf[a[0], a[1], a[2]]) if inside else float(out)
        out[inside] = self.kinf[a[0][inside], a[1][inside], a[2][inside]]
        return out

    def to_grid(self, p: np.ndarray) -> np.ndarray:
        return self.places.to_grid(p)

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


@disk_cache(maxsize=4)
def net(L: int | None = None, a_B: float | None = None) -> Net:
    return Net(L, a_B)


@disk_cache
def _atom_reference_cached(L: int | None, a_B: float | None) -> Mapping[str, float]:
    nt = net(L, a_B)
    e, s = nt.states(((0, 0, 0),), k=1)
    w = s[:, 0] ** 2
    d = [np.where(c > nt.L // 2, c - nt.L, c) for c in (nt.xs, nt.ys, nt.zs)]
    r = np.sqrt(d[0] ** 2.0 + d[1] ** 2 + d[2] ** 2)
    return freeze({"e_1s": float(e[0]), "a": float(np.sum(r * w)) / 1.5})


def atom_reference(L: int | None = None, a_B: float | None = None) -> dict[str, float]:
    """The hydrogen atom in the same box: e_1s and its own size a = <r>/(3/2)."""
    return dict(_atom_reference_cached(L, a_B))


@disk_cache
def _h2_cached(b: tuple[int, int, int], L: int | None, a_B: float | None) -> Mapping[str, float]:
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
    return freeze({"R": R, "e_g": float(e[0]), "e_u": float(e[1]), "v_pp": float(v_pp),
                   "h2plus_g": float(e[0]) + v_pp, "h2plus_u": float(e[1]) + v_pp,
                   "singlet": singlet, "triplet": triplet, "one_config": float(2 * e[0] + j_gg) + v_pp})


def h2(b: tuple[int, int, int], L: int | None = None, a_B: float | None = None) -> dict[str, float]:
    """H2+ and H2 with protons at the origin and at b: energies with V_pp, and the parity of the two states."""
    return dict(_h2_cached(b, L, a_B))


# -- Let go (run 2335): the protons move on E(R) with their own mass -----------------------------------------------

def let_go(R_a: "np.ndarray", E_e1s: "np.ndarray", release_at: float = 1.2) -> dict[str, Any]:
    """The protons released on the curve E(R) (R in the net 1s's a, E in |e_1s| from two atoms), reduced mass m_p/2
    (config mass_ratio_mp_me, put in); a stands for the Bohr radius and |e_1s| for half a Hartree. Holding the protons
    while the electrons settle (Born-Oppenheimer) is good to order m_e/m_p. Returns the classical swing after release at
    rest, the bound vibrational levels (J = 0), the zero-point energy and omega_e in cm^-1."""
    from scipy.integrate import solve_ivp
    from scipy.interpolate import CubicSpline
    from scipy.linalg import eigh_tridiagonal
    from physics import config
    from physics.observer import si
    hartree_cm = si.convert(1, "E_h", "cm^-1")
    R = np.append(np.asarray(R_a, float), [R_a[-1] + 1.2, R_a[-1] + 2.6])
    E = np.append(0.5 * np.asarray(E_e1s, float), [0.0, 0.0])
    V = CubicSpline(R, E)
    mu = float(config.get("mass_ratio_mp_me")) / 2
    xs = np.linspace(R[0], R_a[-1], 4000)
    r_e = float(xs[np.argmin(V(xs))])
    d_e = float(-V(r_e))
    sol = solve_ivp(lambda t, y: [y[1], -V(y[0], 1) / mu], (0, 4000), [release_at, 0.0], max_step=1, rtol=1e-9)
    x = np.linspace(max(R[0], 0.6), R[-1], 6000)
    h = x[1] - x[0]
    w, _ = eigh_tridiagonal(1 / (mu * h * h) + V(x), -np.ones(len(x) - 1) / (2 * mu * h * h))
    bound = w[w < 0]
    return {"R_e": r_e, "D_e": d_e / 0.5, "swing": (float(sol.y[0].min()), float(sol.y[0].max())),
            "omega_e_cm": float(np.sqrt(V(r_e, 2) / mu)) * hartree_cm, "levels": len(bound),
            "bound_energies_ha": [float(e) for e in bound],
            "zero_point": float(bound[0] + d_e) / 0.5, "zero_point_cm": float(bound[0] + d_e) * hartree_cm,
            "D_0": float(-bound[0]) / 0.5}
