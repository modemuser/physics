"""Charge in the relativistic, statistical and Newtonian views (run 2471)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics.observer import light
from physics.observer.light import exchange, kernel
from physics.modem.screen import reflect
from physics.modem.modulation import CARRIERS, brightness
from physics.observer.spacetime import net
from physics.observer.matter.thermo import information

BORROWED_LAWS: tuple[str, ...] = ()


def root_energy(a: e8.Root) -> Fraction:
    """Seesaw energy E(a) = E_e + E_o of an E8 root, used as a coupling observable."""
    ev, od = reflect.sides(a)
    return Fraction(ev + od)


def gravity_charge_audit() -> dict[str, Any]:
    """Audit E(a) = E_e + E_o as a rank-2 quadratic charge on E8 and its four-clock wave decomposition."""
    roots = [e8.Root(r) for r in e8.ROOTS]
    energies_by_root = {tuple(r): root_energy(r) for r in roots}
    all_pos_even = all(
        energies_by_root[tuple(r)] > 0 and energies_by_root[tuple(r)] == energies_by_root[tuple(e8.neg(r))]
        for r in roots
    )
    zeros = {d: 0 for d in CARRIERS}
    sum_two = True
    wave_id = True
    for r in roots:
        b = brightness(r)
        if sum(b.values()) != 2:
            sum_two = False
        if b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5] != energies_by_root[tuple(r)]:
            wave_id = False
        for d in CARRIERS:
            if b[d] == 0:
                zeros[d] += 1
    rank = exchange.coupling_rank(root_energy)
    return {
        "coupling_rank": rank,
        "exchange_factor_2": exchange.exchange_factor(2),
        "sign_2": exchange.sign(2),
        "all_positive_and_even": all_pos_even,
        "energies": {int(v) for v in energies_by_root.values()},
        "min_energy": min(int(v) for v in energies_by_root.values()),
        "brightness_sum_two": sum_two,
        "wave_energy_identity": wave_id,
        "clock_zeros": zeros,
    }


def comoving_link_exchange(shares: tuple[Fraction, ...]) -> tuple[Fraction, Fraction]:
    """On E12's four null links, return (-2 <s, s>, (3/2)(1 - v^2)) for a comoving pair with link shares `shares`."""
    s = exchange.source(shares)
    exch = -2 * exchange.pair_form(s, s)
    v2 = exchange.speed_squared(shares)
    return exch, Fraction(3, 2) * (1 - v2)


def maxwell_covariant_check() -> dict[str, bool]:
    """SymPy verification of covariant Maxwell equations and magnetic pinch on a boosted Coulomb 4-potential."""
    import sympy as sp

    t, x, y, z, v, q = sp.symbols("t x y z v q", real=True)
    coords = (t, x, y, z)
    gamma = 1 / sp.sqrt(1 - v ** 2)
    rp = sp.sqrt(gamma ** 2 * (x - v * t) ** 2 + y ** 2 + z ** 2)
    phi = gamma * q / rp
    ax = gamma * v * q / rp
    a_cov = (-phi, ax, sp.Integer(0), sp.Integer(0))  # eta = diag(-1, 1, 1, 1)

    f_cov = [[sp.diff(a_cov[nu], coords[mu]) - sp.diff(a_cov[mu], coords[nu]) for nu in range(4)] for mu in range(4)]
    eta = (-1, 1, 1, 1)
    f_contra = [[eta[mu] * eta[nu] * f_cov[mu][nu] for nu in range(4)] for mu in range(4)]

    # d_mu d_nu F^{mu nu} = 0 identically by antisymmetry (implies d_mu J^mu = 0)
    div2 = sum(sp.diff(sp.diff(f_contra[mu][nu], coords[mu]), coords[nu]) for mu in range(4) for nu in range(4))
    div_antisym_zero = sp.simplify(div2) == 0

    # Homogeneous Maxwell / Bianchi identity: d_lam F_{mu nu} + cyclic = 0
    bianchi_ok = True
    for lam in range(4):
        for mu in range(lam + 1, 4):
            for nu in range(mu + 1, 4):
                cyc = (
                    sp.diff(f_cov[mu][nu], coords[lam])
                    + sp.diff(f_cov[nu][lam], coords[mu])
                    + sp.diff(f_cov[lam][mu], coords[nu])
                )
                if sp.simplify(cyc) != 0:
                    bianchi_ok = False

    # Check Lorentz invariant E^2 - B^2 and comoving pinch q(E_y - v B_z) = (1 - v^2) q E_y at (t=0, x=0, z=0, y>0)
    y0 = sp.Symbol("y0", positive=True)
    subs_pt = {t: 0, x: 0, z: 0, y: y0}
    e_vec = [-f_cov[0][i].subs(subs_pt) for i in (1, 2, 3)]
    b_vec = [f_cov[2][3].subs(subs_pt), f_cov[3][1].subs(subs_pt), f_cov[1][2].subs(subs_pt)]
    e2_minus_b2 = sp.simplify(sum(c ** 2 for c in e_vec) - sum(c ** 2 for c in b_vec) - (q / y0 ** 2) ** 2)
    pinch_err = sp.simplify((e_vec[1] - v * b_vec[2]) - (1 - v ** 2) * e_vec[1])

    return {
        "divergence_antisym_zero": bool(div_antisym_zero),
        "bianchi_zero": bool(bianchi_ok),
        "invariant_E2_minus_B2_kept": bool(e2_minus_b2 == 0),
        "comoving_force_pinch_exact": bool(pinch_err == 0),
    }


def root_charge_ensemble(eps: float | None = None) -> dict[str, Any]:
    """Jaynes max-entropy ensemble over all 240 E8 roots weighted by seesaw energy E, measuring Q and Q^2."""
    roots = [e8.Root(r) for r in e8.ROOTS]
    energies = [float(sum(reflect.sides(r))) for r in roots]
    charges = [float(light.light_charge(r)) for r in roots]
    res = information.maxent_at_eps(energies, eps=eps)
    probs = res["probs"]
    mean_q = sum(pr * q for pr, q in zip(probs, charges))
    mean_q2 = sum(pr * q * q for pr, q in zip(probs, charges))
    return {"eps": res["eps"], "mean_Q": mean_q, "mean_Q2": mean_q2, "mean_E": res["mean_E"], "H_bits": res["H_bits"]}


def root_high_T_q2() -> Fraction:
    """Exact high-temperature mean squared electric charge <Q^2> = sum Q^2 / 240 over the 240 E8 roots."""
    tot = sum((light.light_charge(e8.Root(r)) ** 2 for r in e8.ROOTS), Fraction(0))
    return tot / len(e8.ROOTS)


def debye_continuum_ode() -> dict[str, Any]:
    """Solve the continuum radial Debye-Huckel ODE (r Phi)'' - kappa^2 (r Phi) = 0 symbolically via SymPy."""
    import sympy as sp

    r, kappa = sp.symbols("r kappa", positive=True)
    phi = sp.Function("Phi")
    ode = sp.Eq(sp.diff(r * phi(r), r, 2) - kappa ** 2 * r * phi(r), 0)
    sol = sp.dsolve(ode, phi(r))
    # Decaying branch is exp(-kappa * r) / r
    decaying = sp.exp(-kappa * r) / r
    res = sp.simplify(sp.diff(r * decaying, r, 2) - kappa ** 2 * r * decaying)
    return {"solution": str(sol.rhs), "ode_satisfied": bool(res == 0)}


def debye_screened_green_box(L: int, kappa_d: float) -> NDArray[np.float64]:
    """Solve (1 - P + kappa_d^2/2) G_D = (pi/2) delta_0 on net.box(L) by FFT; pi/2 is the quarter turn."""
    lat = net.box(L)
    lam = 1.0 - lat.symbol()
    inv = (alphabet.turn() / 4) / (lam + 0.5 * float(kappa_d) ** 2)
    src = np.zeros(lat.n, dtype=np.float64)
    src[lat.origin] = 1.0
    return lat.apply(inv, src)


def coulomb_potential_and_force(
    q1: Fraction,
    q2: Fraction,
    alpha: float,
    r_sites: tuple[int, ...] = (10, 20, 30, 40),  # number: 30 sites: one of the distances the Coulomb law is evaluated at
) -> dict[str, Any]:
    """Evaluate Coulomb V(r) = interaction(q1, q2, 1) * alpha * pi * K_walk(r), radial force -dV/dr, and Gauss check."""
    lat = net.box(32)
    lam = 1.0 - lat.symbol()
    inv = np.zeros_like(lam, dtype=np.float64)
    nz = lam > 1e-12
    inv[nz] = 1.0 / (2.0 * lam[nz])
    src = np.full(lat.n, -1.0 / lat.n, dtype=np.float64)
    src[lat.origin] += 1.0
    k_box = lat.apply(inv, src)
    gauss_res = float(np.max(np.abs(2.0 * (k_box - lat.hop @ k_box) - src)))

    coeff = exchange.interaction(float(q1), float(q2), k=1) * float(alpha) * alphabet.half_turn()       # pi, the half turn
    k_inf, _n_tab = kernel.walk_green_table()
    vs: list[float] = []
    fs: list[float] = []
    for r in r_sites:
        v_r = coeff * float(k_inf[r, 0, 0])
        v_lo = coeff * float(k_inf[r - 2, 0, 0])
        v_hi = coeff * float(k_inf[r + 2, 0, 0])
        vs.append(v_r)
        fs.append(-(v_hi - v_lo) / 4.0)
    return {"gauss_residual": gauss_res, "r": r_sites, "V": vs, "F_radial": fs}
