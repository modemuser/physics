"""Reheating: the creation window as a temperature, the vacuum today, and the two routes to temperature (run 2791;
chapter tests/observer/spacetime/test_reheating.py).

The start is cold (modem.cold_start: lambda = 0, alpha = 1, omega = 0, T = 0); run 2790's creation window is the
reheating. A temperature in kelvin comes by two routes:

THE CROWD'S (the package's one temperature). 1/T = ln(alpha/omega) at the density lambda (modem.cold_start, the ansatz
density_to_shares), in the package's own unit: energy one per nat, every axis one (observer.si), so the unit is the
Planck temperature T_P = E_P/k_B, passed in as `unit`:

    T(lambda) = unit / ln(alpha/omega).

THE RULER'S (CRY-1570: radiation's temperature goes as one over the ruler, T = T_0 (1 + z)). With the chronons fixed
and places made by meetings, the lights' density falls as the volume grows, lambda proportional to (1 + z)^3, and a
black body's count of lights goes as T^3 (the borrowed law law_light_count_cubed), so

    T(lambda) = T_0 (lambda / lambda_today)^(1/3).

TODAY'S DENSITY by three routes: from T_0 through the shares (log_density_from_temperature); from the measured age
through the meetings, lambda^-2 = lambda_0^-2 + p_2 t_0 (density_after_age); and from the measured light count, a
black body's n = (2 zeta(3)/pi^2)(k T/hbar c)^3 per place of one link cubed, (2 zeta(3)/pi^2)(T_0/T_P)^3
(lights_per_place).

THE VACUUM TODAY. Bodies per Hubble volume per Hubble time: places x ticks x lambda x (bodies per chronon per tick),
the last sum_(k>=4) p_k lambda^(k-1) e^-lambda / k! (run 2790), (p_4/24) lambda^3 at small lambda; kept in logarithms,
since lambda from T_0 is far below what a float holds.
"""
from __future__ import annotations

import math

from scipy import special

from physics.math import alphabet
from physics.modem import coincidence as C
from physics.modem import cold_start as S

BORROWED_LAWS: tuple[str, ...] = ("law_light_count_cubed",)


# ================================================================================================ the crowd's route


def crowd_kelvin(lam: float, unit: float) -> float:
    """ansatz: density_to_shares. T(lambda) = unit / ln(alpha/omega): 0 at the cold start, +-infinity at the equator,
    negative beyond."""
    return unit * S.temperature(lam)


def window_inverse_temperatures() -> dict[str, float]:
    """1/T (in the unit) at the window's start, peak and end (modem.cold_start)."""
    return S.window_inverse_temperatures()


def end_of_creation_kelvin(unit: float) -> float:
    """The crowd's temperature at the window's end, its low-density edge (the density falls in time)."""
    return crowd_kelvin(S.window_inverse_temperatures()["end density"], unit)


def log_density_from_temperature(t: float, unit: float) -> float:
    """ln lambda at a positive temperature t (kelvin) through the shares: 1/T = unit/t."""
    return S.log_density_of_inverse_temperature(unit / t)


def crowd_rise_excess(t0: float, unit: float, z: float) -> float:
    """T(lambda_today (1 + z)^3) / T(lambda_today) - 1, lambda_today from t0 through the shares: how much the crowd's
    temperature rises as the lights' density rises by (1 + z)^3 (1/T_0 drop over 1/T_z)."""
    ln_lam = log_density_from_temperature(t0, unit)
    d = 3 * math.log1p(z)
    drop = S.inverse_temperature_drop(ln_lam, d)
    return drop / S.inverse_temperature_of_log_density(ln_lam + d)


def crowd_rise(t0: float, unit: float, z: float) -> float:
    """T(lambda_today (1 + z)^3) / T(lambda_today)."""
    return 1 + crowd_rise_excess(t0, unit, z)


# ================================================================================================ the ruler's route


def density_after_age(age_ticks: float) -> float:
    """Today's lambda from run 2790's meetings after the age in ticks, the start forgotten."""
    return S.density_after(age_ticks)


def ruler_kelvin(lam: float, lam_today: float, t0: float) -> float:
    """law_light_count_cubed: T = T_0 (lambda / lambda_today)^(1/3), the ruler's T_0 (1 + z)."""
    assert "law_light_count_cubed" in BORROWED_LAWS
    return t0 * (lam / lam_today) ** (1 / 3)                                # number: the cube root of three directions


def window_by_the_ruler_mev(t0: float, age_ticks: float, kelvin_per_mev: float) -> dict[str, float]:
    """The window's start, peak and end by the ruler, in MeV, today's density from the meetings after the age."""
    lo, peak, hi = C.creation_window()
    lam_today = density_after_age(age_ticks)
    return {k: ruler_kelvin(v, lam_today, t0) / kelvin_per_mev for k, v in (("start", hi), ("peak", peak), ("end", lo))}


def lights_per_place(t0: float, unit: float) -> float:
    """law_light_count_cubed: a black body's lights at t0 per place of one link cubed, (2 zeta(3)/pi^2) (t0/T_P)^3."""
    half_turn = alphabet.turn() / 2
    return 2 * float(special.zeta(3)) / half_turn ** 2 * (t0 / unit) ** 3


# ================================================================================================ the vacuum today


def _log_bodies_per_chronon(ln_lam: float) -> float:
    """ln of sum_(k>=4) p_k lambda^(k-1) e^-lambda / k! at lambda = e^(ln_lam), by log-sum-exp."""
    lam = math.exp(ln_lam)
    ks = range(C.BODY_FROM, C.largest_all_meeting() + 1)
    terms = [math.log(C.all_meeting_chance(k)) + (k - 1) * ln_lam - lam - math.lgamma(k + 1) for k in ks]
    top = max(terms)
    return top + math.log(sum(math.exp(t - top) for t in terms))


def log10_bodies_per_hubble_volume(ln_lam: float, places: float, ticks: float) -> float:
    """log10 of the bodies made in a Hubble volume in a Hubble time at lambda = e^(ln_lam): places x ticks x lambda x
    bodies per chronon per tick."""
    ln_n = math.log(places) + math.log(ticks) + ln_lam + _log_bodies_per_chronon(ln_lam)
    return ln_n / math.log(10)


def bodies_per_hubble_volume(ln_lam: float, places: float, ticks: float) -> float:
    """The bodies made in a Hubble volume in a Hubble time at lambda = e^(ln_lam) (0.0 where it is below what a float
    holds)."""
    return 10 ** log10_bodies_per_hubble_volume(ln_lam, places, ticks)
