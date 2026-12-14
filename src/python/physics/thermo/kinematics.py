"""Statistical views of momentum, mass and velocity (run 2464)."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from physics import e8
from physics.machine import reflect as F
from physics.thermo import information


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


def maxwell_boltzmann_moments(m: float, T: float) -> dict[str, float]:
    """Slow Boltzmann/Jaynes moments for E = m + p^2/(2m) at temperature T."""
    m_f, t_f = float(m), float(T)
    return {
        "mean_p": 0.0,
        "mean_p2": m_f * t_f,
        "mean_E": m_f + 0.5 * t_f,
        "mean_v": 0.0,
        "mean_v2": t_f / m_f,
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
