"""Water on the net (run 2400): ten electrons, an oxygen and two protons, closed-shell Hartree-Fock.

The same net as the first molecule (matter.molecule.Net): the walk's dispersion as the kinetic term, the found kernel
K (1/r from the four links' walks) for every pair, with the signs from the roots (light.exchange). Nuclei of charge Z
sit on net sites, held still (the Born-Oppenheimer step). Five orbitals are each held by two electrons of opposite
spin; their antisymmetry (Pauli, a found law) gives the exchange term. The Fock operator on orbital phi:

    F phi = T phi + V_nuclei phi + v_H phi - sum_j phi_j (K * (phi_j phi))            v_H = K * (2 sum_j phi_j^2)

with every K weighted by c_ee g (electrons) or c_ep g Z (nuclei). The energy E = sum_i (h_ii + e_i) + V_nn,
h = T + V_nuclei. No pseudopotential: the net softens the kernel at its own scale, so oxygen's 1s is a deep state on
a few sites and only differences of energy are read (angles, bond lengths).
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any

import numpy as np
import scipy.sparse.linalg as spla

from physics.matter import molecule

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)      # lobpcg/eigsh: the lowest states of an operator


def _conv(nt: molecule.Net, f: np.ndarray) -> np.ndarray:
    """K * f on the net's sites (unweighted)"""
    u = np.fft.irfftn(nt.kgrid_hat * np.fft.rfftn(nt.to_grid(f)), s=(nt.L,) * 3)
    return u[nt.xs, nt.ys, nt.zs]


def hartree_fock(nuclei: tuple[tuple[int, tuple[int, int, int]], ...], n_orb: int, L: int | None = None,
                 iterations: int = 40, tol: float = 1e-6, mix: float = 0.5) -> dict[str, Any]:
    """closed-shell HF for 2 n_orb electrons around nuclei ((Z, site), ...) on the net: energy, orbital energies"""
    nt = molecule.net(L)
    g = nt.g
    v_nuc = np.zeros(len(nt.xs))
    for Z, c in nuclei:
        v_nuc += Z * nt.c_ep * g * nt.kernel(nt.xs - c[0], nt.ys - c[1], nt.zs - c[2])
    v_nn = 0.0
    for a in range(len(nuclei)):
        for b in range(a + 1, len(nuclei)):
            (Za, ca), (Zb, cb) = nuclei[a], nuclei[b]
            v_nn += Za * Zb * nt.c_pp * g * nt.kernel(*(ca[q] - cb[q] for q in range(3)))
    w = nt.c_ee * g

    def kinetic(p: np.ndarray) -> np.ndarray:
        out = np.fft.irfftn(nt.eq * np.fft.rfftn(nt.to_grid(p)), s=(nt.L,) * 3)
        return out[nt.xs, nt.ys, nt.zs]

    def h(p: np.ndarray) -> np.ndarray:
        return kinetic(p) + v_nuc * p

    n = len(nt.xs)
    op0 = spla.LinearOperator((n, n), matvec=lambda p: h(np.ravel(p)), dtype=np.float64)
    e, orb = spla.eigsh(op0, k=n_orb, which="SA", tol=1e-8)
    orb = orb[:, np.argsort(e)]
    v_h = w * _conv(nt, 2 * np.sum(orb ** 2, axis=1))
    energy_old, history = None, []
    for it in range(iterations):
        occ = orb.copy()
        vh = v_h

        def fock(p: np.ndarray) -> np.ndarray:
            p = np.ravel(p)
            out = h(p) + vh * p
            for j in range(n_orb):
                out -= w * occ[:, j] * _conv(nt, occ[:, j] * p)
            return out

        op = spla.LinearOperator((n, n), matvec=fock, dtype=np.float64)
        e, orb = spla.eigsh(op, k=n_orb, which="SA", tol=1e-7, v0=occ[:, 0])
        o = np.argsort(e)
        e, orb = e[o], orb[:, o]
        hii = np.array([orb[:, i] @ h(orb[:, i]) for i in range(n_orb)])
        energy = float(np.sum(hii + e) + v_nn)
        history.append(energy)
        v_h = mix * w * _conv(nt, 2 * np.sum(orb ** 2, axis=1)) + (1 - mix) * v_h
        if energy_old is not None and abs(energy - energy_old) < tol:
            break
        energy_old = energy
    return {"energy": energy, "orbital_energies": e.tolist(), "v_nn": float(v_nn), "iterations": it + 1,
            "history": history}


def water(b1: tuple[int, int, int], b2: tuple[int, int, int], L: int | None = None, **kw: Any) -> dict[str, Any]:
    """H2O with the oxygen at the origin and the protons at b1, b2 (net sites): HF energy and the angle"""
    out = hartree_fock(((8, (0, 0, 0)), (1, b1), (1, b2)), n_orb=5, L=L, **kw)
    c = sum(x * y for x, y in zip(b1, b2)) / math.sqrt(sum(x * x for x in b1) * sum(x * x for x in b2))
    out["angle"] = math.degrees(math.acos(max(-1.0, min(1.0, c))))
    return out


@lru_cache(maxsize=1)
def bent_pairs(r2: int = 52) -> list[tuple[float, tuple[int, int, int], tuple[int, int, int]]]:
    """the available H-O-H angles at |b|^2 = r2 on the BCC net: (angle, b1, b2), one pair an angle, b1 = first site"""
    m = int(math.isqrt(r2)) + 1
    sites = [(x, y, z) for x in range(-m, m + 1) for y in range(-m, m + 1) for z in range(-m, m + 1)
             if x % 2 == y % 2 == z % 2 and x * x + y * y + z * z == r2]
    b1 = max(sites)
    seen: dict[float, tuple] = {}
    for b2 in sites:
        if b2 == b1:
            continue
        a = round(math.degrees(math.acos(sum(p * q for p, q in zip(b1, b2)) / r2)), 1)
        seen.setdefault(a, (a, b1, b2))
    return sorted(seen.values())
