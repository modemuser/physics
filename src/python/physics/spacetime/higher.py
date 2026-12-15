"""Higher storeys above E9 (E10..E16, run 2541): d = n - 9 space directions and k = n - 8 null links.

Generalises the screen's null-link kinematics, d-dimensional sphere area and Green's function fall-off,
Tangherlini black holes from the modem's shares (d >= 3), Coxeter-boost shares, and d = 3 uniqueness.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import spacetime
from physics.alphabet import BETH, DALETH
from physics.e8 import series as S
from physics.counts import RANK, REFLECTIONS


def space_dim(n: int) -> int:
    """Number of spatial directions beside E8 in E_n (n >= 10): d = n - 9."""
    if n < 10:
        raise ValueError(f"Expected n >= 10, got {n}")
    return n - REFLECTIONS


def link_count(n: int) -> int:
    """Number of null links spanning the complement of E8 in E_n (n >= 9): k = n - 8."""
    if n < REFLECTIONS:
        raise ValueError(f"Expected n >= 9, got {n}")
    return n - RANK


def link_kinematics(counts: Sequence[int | Fraction], n: int) -> dict[str, Fraction]:
    """Exact Minkowski kinematics on k = n - 8 null links with Gram matrix I_k - J_k.

    With E = (sum c_j)/k, T^2 = ((k - 1)/k)(sum c_j)^2, and |p|^2 = sum (c_j - E)^2,
    the invariant mass squared m^2 = (sum c_j)^2 - sum c_j^2 equals T^2 - |p|^2 identically.
    """
    k = link_count(n)
    cs = [Fraction(x) for x in counts]
    if len(cs) != k:
        raise ValueError(f"Expected {k} link counts for E{n}, got {len(cs)}")
    s = sum(cs, Fraction(0))
    e_avg = s / k
    t_sq = Fraction(k - 1, k) * s * s
    p_sq = sum(((c - e_avg) ** 2 for c in cs), Fraction(0))
    mass_sq = s * s - sum((c * c for c in cs), Fraction(0))
    return {
        "E": e_avg,
        "T_sq": t_sq,
        "p_sq": p_sq,
        "mass_sq": mass_sq,
        "norm_sq": -mass_sq,
    }


def simplex_vectors(d: int) -> NDArray[np.float64]:
    """Tight-frame simplex vectors v_1..v_(d+1) in R^d with sum v_j = 0, <v_i, v_j> = delta_ij - 1/(d+1),
    and sum v_j v_j^T = I_d (projection of the k = d + 1 null links orthogonal to observer time)."""
    if d < 1:
        raise ValueError(f"Expected d >= 1, got {d}")
    k = d + 1
    proj = np.eye(k, dtype=np.float64) - np.ones((k, k), dtype=np.float64) / k
    vals, vecs = np.linalg.eigh(proj)
    keep = vals > 0.5
    return np.asarray(vecs[:, keep], dtype=np.float64)


def walk_symbol(q: Sequence[float] | NDArray[np.float64], d: int) -> float:
    """Scalar hop symbol P_d(q) = (1/k) sum_{j=1}^k cos(q . v_j) on the k-link A_d^* lattice."""
    verts = simplex_vectors(d)
    q_arr = np.asarray(q, dtype=np.float64)
    return float(np.mean(np.cos(verts @ q_arr)))


def walk_light_speed(n: int) -> float:
    """Long-wavelength scalar walk light speed 1/sqrt(k) on k = n - 8 tight-frame simplex links."""
    return 1.0 / math.sqrt(link_count(n))


def walk_scale_unit(n: int) -> float:
    """Walk length unit sqrt(d daleth / 2) in d = n - 9 spatial directions (3 sqrt(5) at E12)."""
    return math.sqrt(space_dim(n) * DALETH / 2.0)


def period_energy_fraction(n: int) -> Fraction:
    """Single-link share of a k-day period on k = n - 8 links: E_{k daleth}/(mc^2) = 1/(n - 8)."""
    return Fraction(1, link_count(n))


def sphere_area_coeff(d: int) -> tuple[Fraction, int]:
    """Exact (rational_coeff, pi_power) such that the (d-1)-sphere area Omega_{d-1} = coeff * pi**pi_power."""
    if d < 1:
        raise ValueError(f"Expected d >= 1, got {d}")
    if d == 1:
        return Fraction(2), 0
    if d == 2:
        return Fraction(2), 1
    prev_c, prev_p = sphere_area_coeff(d - 2)
    return prev_c * Fraction(2, d - 2), prev_p + 1


def green_falloff(d: int) -> dict[str, Any]:
    """Behaviour of the d-dimensional Laplacian Green's function (point source)."""
    if d == 1:
        return {"d": 1, "kind": "linear", "decays": False, "asymptotically_flat_horizon": False}
    if d == 2:
        return {"d": 2, "kind": "logarithmic", "decays": False, "asymptotically_flat_horizon": False}
    if d >= 3:
        c, p = sphere_area_coeff(d)
        return {
            "d": d,
            "kind": "power",
            "exponent": d - 2,
            "force_exponent": d - 1,
            "omega_coeff": c,
            "omega_pi_power": p,
            "decays": True,
            "asymptotically_flat_horizon": True,
        }
    raise ValueError(f"Expected d >= 1, got {d}")


def tangherlini_clock_ruler(mu: Fraction, rho: Fraction, d: int) -> dict[str, Fraction]:
    """Isotropic Tangherlini shares for d >= 3: u = mu/(4 rho^(d-2)), N = (1-u)/(1+u), psi^2 = (1+u)^2,
    areal power R^(d-2) = rho^(d-2) psi^2, satisfying N^2 = 1 - mu / R^(d-2) identically over Fractions."""
    if d < 3:
        raise ValueError(f"Asymptotically flat Tangherlini horizon requires d >= 3, got d={d}")
    mu_f, rho_f = Fraction(mu), Fraction(rho)
    rho_pow = rho_f ** (d - 2)
    u = mu_f / (4 * rho_pow)
    n_clk = (1 - u) / (1 + u)
    psi2 = (1 + u) ** 2
    r_pow = rho_pow * psi2
    return {
        "u": u,
        "N": n_clk,
        "psi2": psi2,
        "R_pow": r_pow,
        "horizon_R_pow": mu_f,
    }


def ehrenfest_stable_orbits(d: int) -> bool:
    """Stable bound Kepler/Coulomb orbits exist iff d > 2 and 4 - d > 0 (d = 3 only)."""
    return d > 2 and (4 - d) > 0


def gauge_coupling_length_dim(d: int) -> int:
    """Classical length dimension [g^2] = d - 3 of a gauge coupling in d space dimensions (zero iff d = 3)."""
    return d - 3


def has_four_link_year(n: int) -> bool:
    """True iff k * daleth == beth for k = n - 8 links (E12 only)."""
    return link_count(n) * DALETH == BETH


def coxeter_boost_state(n: int, turns: int = 1) -> dict[str, Any]:
    """Modem shares, thermodynamics, clocks, and link-stack counts on E_n (n >= 10) after `turns` Coxeter turns."""
    lam = S.stretch_exact(n)
    y = float(turns) * math.log(lam)
    u = math.tanh(y)
    n_clk = lam ** (-2 * turns)
    alpha = 1.0 / (1.0 + lam ** (2 * turns))
    omega = 1.0 / (1.0 + lam ** (-2 * turns))
    four_ao = 1.0 / (math.cosh(y) ** 2)
    psi = 2.0 * omega
    inv_t = -2.0 * y
    entropy_nat = math.log(2.0 * math.cosh(y)) - y * math.tanh(y)
    clks = S.clocks(n)
    k = link_count(n)
    return {
        "n": n,
        "d": space_dim(n),
        "k": k,
        "lambda": lam,
        "y": y,
        "u": u,
        "N": n_clk,
        "alpha": alpha,
        "omega": omega,
        "four_alpha_omega": four_ao,
        "psi": psi,
        "inv_T": inv_t,
        "entropy_nat": entropy_nat,
        "topological_entropy": math.log(lam),
        "link_bits": math.log2(k),
        "link_stacks": len(spacetime.link_stacks(n)),
        "clocks": clks,
        "has_clock_3": any(c % 3 == 0 for c in clks),
        "has_step": spacetime.has_step(k),
        "turns_available": spacetime.turns_available(k),
    }
