"""Statistical views of momentum, mass and velocity (run 2464)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import numpy as np

from physics.math import e8
from physics.modem.screen import reflect as F
from physics.observer.matter.thermo import information


def root_momentum_ensemble(eps: float | None = None) -> dict[str, Any]:
    """Jaynes max-entropy ensemble over all 240 E8 roots weighted by seesaw energy E = E_e + E_o."""
    sides_list = [F.sides(e8.Root(r)) for r in e8.ROOTS]
    energies = [float(ev + od) for ev, od in sides_list]
    momenta = [float(ev - od) for ev, od in sides_list]
    res = information.maxent_at_eps(energies, eps=eps)
    probs = res["probs"]
    mean_p = sum(pr * p for pr, p in zip(probs, momenta))
    mean_p2 = sum(pr * p * p for pr, p in zip(probs, momenta))
    return {"eps": res["eps"], "mean_p": mean_p, "mean_p2": mean_p2, "mean_E": res["mean_E"], "H_bits": res["H_bits"]}


def root_high_T_p2() -> Fraction:
    """Exact high-temperature mean squared momentum <p^2> = sum p^2 / 240 over the 240 E8 roots."""
    tot = sum((ev - od) ** 2 for r in e8.ROOTS for ev, od in (F.sides(e8.Root(r)),))
    return Fraction(tot, len(e8.ROOTS))


def maxwell_boltzmann_moments_symbolic() -> tuple[Any, Any, dict[str, Any]]:
    """Symbolic Boltzmann/Jaynes moments integrated from w(p) = exp(-(m + p^2/(2m))/T) over (-oo, oo)."""
    import sympy as sp

    p = sp.Symbol("p", real=True)
    m_sym, T_sym = sp.symbols("m T", positive=True)
    E_slow = m_sym + p ** 2 / (2 * m_sym)
    w = sp.exp(-E_slow / T_sym)
    Z = sp.integrate(w, (p, -sp.oo, sp.oo))
    mean_p = sp.simplify(sp.integrate(p * w, (p, -sp.oo, sp.oo)) / Z)
    mean_p2 = sp.simplify(sp.integrate(p ** 2 * w, (p, -sp.oo, sp.oo)) / Z)
    mean_E = sp.simplify(sp.integrate(E_slow * w, (p, -sp.oo, sp.oo)) / Z)
    v = p / m_sym
    mean_v = sp.simplify(sp.integrate(v * w, (p, -sp.oo, sp.oo)) / Z)
    mean_v2 = sp.simplify(sp.integrate(v ** 2 * w, (p, -sp.oo, sp.oo)) / Z)
    return m_sym, T_sym, {
        "Z": Z,
        "mean_p": mean_p,
        "mean_p2": mean_p2,
        "mean_E": mean_E,
        "mean_v": mean_v,
        "mean_v2": mean_v2,
    }


def maxwell_boltzmann_moments(m: float, T: float) -> dict[str, float]:
    """Slow Boltzmann/Jaynes moments computed by integrating the weight exp(-(m + p^2/(2m))/T)."""
    import sympy as sp

    if m <= 0 or T <= 0:
        raise ValueError(f"m and T must be positive, got m={m}, T={T}")
    p = sp.Symbol("p", real=True)
    m_r = sp.nsimplify(float(m), rational=True)
    T_r = sp.nsimplify(float(T), rational=True)
    E_slow = m_r + p ** 2 / (2 * m_r)
    w = sp.exp(-E_slow / T_r)
    Z = sp.integrate(w, (p, -sp.oo, sp.oo))
    return {
        "mean_p": float(sp.integrate(p * w, (p, -sp.oo, sp.oo)) / Z),
        "mean_p2": float(sp.integrate(p ** 2 * w, (p, -sp.oo, sp.oo)) / Z),
        "mean_E": float(sp.integrate(E_slow * w, (p, -sp.oo, sp.oo)) / Z),
        "mean_v": float(sp.integrate((p / m_r) * w, (p, -sp.oo, sp.oo)) / Z),
        "mean_v2": float(sp.integrate((p / m_r) ** 2 * w, (p, -sp.oo, sp.oo)) / Z),
    }


def discrete_boltzmann_moments(
    m: float,
    T: float,
    n_grid: int = 401,
    p_max_sigma: float = 8.0,
) -> dict[str, float]:
    """Numerical Jaynes ensemble over a uniform momentum grid weighted by information.maxent_at_eps."""
    if m <= 0 or T <= 0:
        raise ValueError(f"m and T must be positive, got m={m}, T={T}")
    p_max = p_max_sigma * math.sqrt(float(m) * float(T))
    p_grid = np.linspace(-p_max, p_max, n_grid)
    energies = [float(m) + float(p * p) / (2.0 * float(m)) for p in p_grid]
    res = information.maxent_at_eps(energies, eps=float(T) * math.log(2.0))
    probs = np.asarray(res["probs"], dtype=np.float64)
    v_grid = p_grid / float(m)
    return {
        "mean_p": float(np.sum(probs * p_grid)),
        "mean_p2": float(np.sum(probs * (p_grid ** 2))),
        "mean_E": float(res["mean_E"]),
        "mean_v": float(np.sum(probs * v_grid)),
        "mean_v2": float(np.sum(probs * (v_grid ** 2))),
    }


def stream_mass_variance(B: int, alpha: Fraction, omega: Fraction) -> tuple[Fraction, Fraction]:
    """Exact stream variances for B draws of +-1 with shares alpha + omega = 1: ((m/B)^2 = 4 alpha omega, Var(u_hat) = 4 alpha omega / B)."""
    a, w = Fraction(alpha), Fraction(omega)
    assert a + w == 1
    var_pm = 4 * a * w
    return var_pm, var_pm / int(B)


def ruler_variance(B: int, alpha: Fraction, omega: Fraction) -> tuple[Fraction, Fraction]:
    """The ruler psi = 2 omega read from B ticks, psi_hat = 2 omega_hat (run 2510): (Var(psi_hat), Var(psi_hat)/psi^2) =
    ((1 - u^2)/B, N/B) exact, N = alpha/omega the clock; the mean is psi (unbiased). Ticks drawn independently."""
    a, w = Fraction(alpha), Fraction(omega)
    assert a + w == 1
    return 4 * a * w / int(B), a / (w * int(B))
