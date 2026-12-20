"""Water on the net (run 2400): ten electrons, an oxygen and two protons, closed-shell Hartree-Fock.

The same net as the first molecule (observer.molecules.hydrogen.Net): the walk's dispersion as the kinetic term, the found kernel
K (1/r from the four links' walks) for every pair, with the signs from the roots (observer.light.exchange). Nuclei of charge Z
sit on net sites, held still (the Born-Oppenheimer step). Five orbitals are each held by two electrons of opposite
spin; their antisymmetry (Pauli, a found law) gives the exchange term. The Fock operator on orbital phi:

    F phi = T phi + V_nuclei phi + v_H phi - sum_j phi_j (K * (phi_j phi))            v_H = K * (2 sum_j phi_j^2)

with every K weighted by c_ee g (electrons) or c_ep g Z (nuclei). The energy E = sum_i (h_ii + e_i) + V_nn,
h = T + V_nuclei. No pseudopotential: the net softens the kernel at its own scale, so oxygen's 1s is a deep state on
a few sites and only differences of energy are read (angles, bond lengths).
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from typing import Any

import numpy as np
import scipy.fft as sfft
import scipy.sparse.linalg as spla

from physics.cache import disk_cache, freeze
from physics.observer.molecules import hydrogen as molecule

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)      # eigsh: the lowest states of an operator

_FFT_WORKERS = 4


def _conv(nt: molecule.Net, f: np.ndarray) -> np.ndarray:
    """K * f on the net's sites (unweighted)"""
    return nt.places.apply(nt.kgrid_hat, f)


def _fourier_batch(nt: molecule.Net, op_hat: np.ndarray, cols: np.ndarray) -> np.ndarray:
    """Apply a diagonal Fourier multiplier op_hat to columns of shape (n_sites, m) via (L/2)^3 folding."""
    return nt.places.apply_batch(op_hat, cols, workers=_FFT_WORKERS)


def _polar(y: np.ndarray) -> np.ndarray:
    """Polar orthonormalization y (y^T y)^(-1/2), preserving column continuity."""
    evals, evecs = np.linalg.eigh(y.T @ y)
    evals = np.maximum(evals, 1e-14)
    inv_sqrt = evecs @ ((1.0 / np.sqrt(evals))[:, None] * evecs.T)
    return y @ inv_sqrt


@disk_cache
def _hartree_fock_cached(nuclei: tuple[tuple[int, tuple[int, int, int]], ...], n_orb: int, L: int | None,
                         iterations: int, tol: float, mix: float, return_orb: bool) -> Mapping[str, Any]:
    return freeze(_hartree_fock_uncached(nuclei, n_orb, L=L, iterations=iterations, tol=tol, mix=mix,
                                         init_orb=None, return_orb=return_orb))


def _thaw_hf(res: Mapping[str, Any]) -> dict[str, Any]:
    out = dict(res)
    out["orbital_energies"] = list(out["orbital_energies"])
    out["history"] = list(out["history"])
    if "orbitals" in out:
        out["orbitals"] = out["orbitals"].copy()
    return out


def hartree_fock(nuclei: tuple[tuple[int, tuple[int, int, int]], ...], n_orb: int, L: int | None = None,
                 iterations: int = 200, tol: float = 1e-7, mix: float = 0.5,
                 init_orb: np.ndarray | None = None, return_orb: bool = False) -> dict[str, Any]:
    """closed-shell HF for 2 n_orb electrons around nuclei ((Z, site), ...) on the net: energy, orbital energies"""
    if init_orb is None:
        return _thaw_hf(_hartree_fock_cached(nuclei, int(n_orb), L, int(iterations), float(tol), float(mix),
                                             bool(return_orb)))
    return _hartree_fock_uncached(nuclei, n_orb, L=L, iterations=iterations, tol=tol, mix=mix, init_orb=init_orb,
                                  return_orb=return_orb)


def _hartree_fock_uncached(nuclei: tuple[tuple[int, tuple[int, int, int]], ...], n_orb: int, L: int | None,
                           iterations: int, tol: float, mix: float,
                           init_orb: np.ndarray | None, return_orb: bool) -> dict[str, Any]:
    del mix  # kept in signature for caller compatibility; energy is minimized directly by Grassmann PCG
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
    pairs = [(i, j) for i in range(n_orb) for j in range(i, n_orb)]
    ii_p = np.array([p[0] for p in pairs])
    jj_p = np.array([p[1] for p in pairs])

    def kinetic(p: np.ndarray) -> np.ndarray:
        return nt.places.apply(nt.eq, p)

    def h(p: np.ndarray) -> np.ndarray:
        return kinetic(p) + v_nuc * p

    def fock_and_energy(orb: np.ndarray) -> tuple[float, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        h_orb = _fourier_batch(nt, nt.eq, orb) + v_nuc[:, None] * orb
        rho = 2.0 * np.sum(orb * orb, axis=1)
        v_h = w * _conv(nt, rho)
        prods = orb[:, ii_p] * orb[:, jj_p]
        k_vals = _fourier_batch(nt, nt.kgrid_hat, prods)
        f_orb = h_orb + v_h[:, None] * orb
        for idx, (i, j) in enumerate(pairs):
            kv = w * k_vals[:, idx]
            f_orb[:, i] -= orb[:, j] * kv
            if i != j:
                f_orb[:, j] -= orb[:, i] * kv
        energy = float(np.sum(orb * (h_orb + f_orb)) + v_nn)
        lam = orb.T @ f_orb
        lam = 0.5 * (lam + lam.T)
        grad = f_orb - orb @ lam
        return energy, grad, lam, h_orb, f_orb

    def precondition(orb: np.ndarray, grad: np.ndarray, lam: np.ndarray) -> np.ndarray:
        pg = np.empty_like(grad)
        places = nt.places
        if places.L % 4:
            L_box = nt.L
            grid = np.zeros((n_orb, L_box, L_box, L_box), dtype=np.float64)
            grid[:, nt.xs, nt.ys, nt.zs] = grad.T
            g_hat = sfft.rfftn(grid, axes=(1, 2, 3), workers=_FFT_WORKERS)
            for i in range(n_orb):
                shift = max(0.08, -float(lam[i, i]))
                g_hat[i] /= (nt.eq + shift)
            u = sfft.irfftn(g_hat, s=(L_box, L_box, L_box), axes=(1, 2, 3), workers=_FFT_WORKERS)
            pg[:] = u[:, nt.xs, nt.ys, nt.zs].T
        else:
            h = places.L // 2
            ev = places._even_order()
            grid = np.empty((n_orb, 2, h, h, h), dtype=np.float64)
            grid.reshape(n_orb, -1)[:, ev] = grad.T
            f = sfft.rfftn(grid, axes=(2, 3, 4), workers=_FFT_WORKERS)
            g = np.empty_like(f)
            for i in range(n_orb):
                shift = max(0.08, -float(lam[i, i]))
                _, A, B, w = places._folded(1.0 / (nt.eq + shift))
                fe, fo = f[i, 0], f[i, 1]
                g[i, 0] = A * fe + w * B * fo
                g[i, 1] = np.conj(w) * B * fe + A * fo
            u = sfft.irfftn(g, s=(h, h, h), axes=(2, 3, 4), workers=_FFT_WORKERS)
            pg[:] = u.reshape(n_orb, -1)[:, ev].T / 8.0
        pg -= orb @ (orb.T @ pg)
        return pg

    n = len(nt.xs)
    if init_orb is not None:
        orb = _polar(np.asarray(init_orb, dtype=np.float64))
    else:
        op0 = spla.LinearOperator((n, n), matvec=lambda p: h(np.ravel(p)), dtype=np.float64)
        e0, orb0 = spla.eigsh(op0, k=n_orb, which="SA", tol=1e-6)
        orb = orb0[:, np.argsort(e0)]

    energy, grad, lam, h_orb, f_orb = fock_and_energy(orb)
    # Canonicalize initially so diagonal preconditioning aligns with orbital energies
    evals, U = np.linalg.eigh(lam)
    orb, h_orb, f_orb, grad = orb @ U, h_orb @ U, f_orb @ U, grad @ U
    lam = np.diag(evals)

    history = [energy]
    grad_prev = None
    g_dot_pg_prev = None
    direction = None
    step_guess = 0.5
    it = 0

    for it in range(iterations):
        grad_rms = float(np.linalg.norm(grad)) / math.sqrt(n_orb)
        if grad_rms < 1e-5 or (it > 0 and grad_rms < 1e-4 and abs(energy - history[-2]) < tol):
            break

        if it > 0 and it % 40 == 0:
            evals, U = np.linalg.eigh(lam)
            orb, h_orb, f_orb, grad = orb @ U, h_orb @ U, f_orb @ U, grad @ U
            lam = np.diag(evals)
            direction = None
            grad_prev = None

        pg = precondition(orb, grad, lam)
        g_dot_pg = float(np.sum(grad * pg))
        is_steepest = False
        if direction is None or grad_prev is None or g_dot_pg_prev is None or g_dot_pg_prev <= 0.0:
            direction = -pg
            is_steepest = True
        else:
            beta = max(0.0, float(np.sum((grad - grad_prev) * pg)) / g_dot_pg_prev)
            direction = -pg + beta * direction
            direction -= orb @ (orb.T @ direction)
            if float(np.sum(grad * direction)) >= 0.0:
                direction = -pg
                is_steepest = True

        dE0 = 4.0 * float(np.sum(grad * direction))
        if dE0 >= 0.0:
            direction = -pg
            is_steepest = True
            dE0 = 4.0 * float(np.sum(grad * direction))

        t = step_guess
        accepted = False
        best_trial = None
        for _ in range(8):
            orb_t = _polar(orb + t * direction)
            e_t, g_t, l_t, ho_t, fo_t = fock_and_energy(orb_t)
            if best_trial is None or e_t < best_trial[0]:
                best_trial = (e_t, orb_t, g_t, l_t, ho_t, fo_t, t)
            if e_t < energy:
                # One quadratic interpolation step if strictly bracketed
                denom = e_t - energy - dE0 * t
                if denom > 1e-16:
                    t_opt = -0.5 * dE0 * t * t / denom
                    if 0.1 * t < t_opt < 2.2 * t and abs(t_opt - t) > 0.1 * t:
                        orb_q = _polar(orb + t_opt * direction)
                        e_q, g_q, l_q, ho_q, fo_q = fock_and_energy(orb_q)
                        if e_q < e_t:
                            best_trial = (e_q, orb_q, g_q, l_q, ho_q, fo_q, t_opt)
                accepted = True
                break
            t *= 0.5

        if not accepted and best_trial is not None and best_trial[0] < energy:
            accepted = True

        if not accepted:
            if not is_steepest:
                direction = None
                continue
            break

        e_new, orb_new, g_new, l_new, ho_new, fo_new, t_used = best_trial
        step_guess = min(2.0, max(0.05, t_used))
        grad_prev = grad
        g_dot_pg_prev = g_dot_pg
        energy, orb, grad, lam, h_orb, f_orb = e_new, orb_new, g_new, l_new, ho_new, fo_new
        direction = direction - orb @ (orb.T @ direction)
        history.append(energy)

    evals, U = np.linalg.eigh(lam)
    orb = orb @ U
    out: dict[str, Any] = {
        "energy": float(energy),
        "orbital_energies": evals.tolist(),
        "v_nn": float(v_nn),
        "iterations": it + 1,
        "history": history,
    }
    if return_orb:
        out["orbitals"] = orb
    return out


def water(b1: tuple[int, int, int], b2: tuple[int, int, int], L: int | None = None, **kw: Any) -> dict[str, Any]:
    """H2O with the oxygen at the origin and the protons at b1, b2 (net sites): HF energy and the angle"""
    out = hartree_fock(((8, (0, 0, 0)), (1, b1), (1, b2)), n_orb=5, L=L, **kw)
    c = sum(x * y for x, y in zip(b1, b2)) / math.sqrt(sum(x * x for x in b1) * sum(x * x for x in b2))
    out["angle"] = math.degrees(math.acos(max(-1.0, min(1.0, c))))
    return out


def _is_bcc(site: tuple[int, int, int]) -> bool:
    """True if site (x, y, z) lies on the BCC sublattice (all coordinates even or all odd)."""
    return site[0] % 2 == site[1] % 2 == site[2] % 2


@disk_cache
def _dimer_cached(shift: tuple[int, int, int],
                  b1_a: tuple[int, int, int], b2_a: tuple[int, int, int],
                  b1_b: tuple[int, int, int], b2_b: tuple[int, int, int],
                  L: int, want_orb: bool, kw_items: tuple[tuple[str, Any], ...]) -> Mapping[str, Any]:
    return freeze(_dimer_uncached(shift, b1_a, b2_a, b1_b, b2_b, L=L, want_orb=want_orb, **dict(kw_items)))


def dimer(shift: tuple[int, int, int],
          b1_a: tuple[int, int, int], b2_a: tuple[int, int, int],
          b1_b: tuple[int, int, int], b2_b: tuple[int, int, int],
          L: int = 80, **kw: Any) -> dict[str, Any]:
    """Water dimer (20 electrons, 10 orbitals): donor A at origin with protons b1_a, b2_a (b1_a donor);
    acceptor B at shift with protons shift + b1_b, shift + b2_b. Binding = E(dimer) - E(A) - E(B) in the same box."""
    want_orb = bool(kw.pop("return_orb", False))
    if "init_orb" in kw:
        return _dimer_uncached(shift, b1_a, b2_a, b1_b, b2_b, L=L, want_orb=want_orb, **kw)
    kw_items = tuple(sorted((str(k), v) for k, v in kw.items()))
    out = dict(_dimer_cached(shift, b1_a, b2_a, b1_b, b2_b, int(L), want_orb, kw_items))
    out["orbital_energies"] = list(out["orbital_energies"])
    if "orbitals" in out:
        out["orbitals"] = out["orbitals"].copy()
    return out


def _dimer_uncached(shift: tuple[int, int, int],
                    b1_a: tuple[int, int, int], b2_a: tuple[int, int, int],
                    b1_b: tuple[int, int, int], b2_b: tuple[int, int, int],
                    L: int, want_orb: bool, **kw: Any) -> dict[str, Any]:
    hb1 = (shift[0] + b1_b[0], shift[1] + b1_b[1], shift[2] + b1_b[2])
    hb2 = (shift[0] + b2_b[0], shift[1] + b2_b[1], shift[2] + b2_b[2])
    nuc_a = ((8, (0, 0, 0)), (1, b1_a), (1, b2_a))
    nuc_b = ((8, shift), (1, hb1), (1, hb2))
    for _, site in nuc_a + nuc_b:
        if not _is_bcc(site):
            raise ValueError(f"nuclear site {site} is not on the BCC net")
    hf_kw = {"tol": 1e-8, "iterations": 250, **kw}
    res_a = hartree_fock(nuc_a, n_orb=5, L=L, return_orb=True, **hf_kw)
    res_b = hartree_fock(nuc_b, n_orb=5, L=L, return_orb=True, **hf_kw)
    init_orb = np.hstack([res_a["orbitals"], res_b["orbitals"]])
    res_ab = hartree_fock(nuc_a + nuc_b, n_orb=10, L=L, init_orb=init_orb, return_orb=want_orb, **hf_kw)
    v = (shift[0] - b1_a[0], shift[1] - b1_a[1], shift[2] - b1_a[2])
    b1_len = math.sqrt(sum(x * x for x in b1_a))
    v_len = math.sqrt(sum(x * x for x in v))
    cos_oho = -(b1_a[0] * v[0] + b1_a[1] * v[1] + b1_a[2] * v[2]) / (b1_len * v_len)
    out: dict[str, Any] = {
        "binding": float(res_ab["energy"] - res_a["energy"] - res_b["energy"]),
        "energy_dimer": float(res_ab["energy"]),
        "energy_a": float(res_a["energy"]),
        "energy_b": float(res_b["energy"]),
        "R_oo": math.sqrt(sum(x * x for x in shift)),
        "oh_o_angle": math.degrees(math.acos(max(-1.0, min(1.0, cos_oho)))),
        "L": L,
        "iterations": res_ab["iterations"],
        "iterations_a": res_a["iterations"],
        "iterations_b": res_b["iterations"],
        "orbital_energies": res_ab["orbital_energies"],
        "shift": shift,
    }
    if want_orb:
        out["orbitals"] = res_ab["orbitals"]
    return out
