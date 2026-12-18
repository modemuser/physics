"""The laws with the ticks: the familiar laws with the machine's durations written in (14 Dec).

The durations are physics.math.alphabet's: the tick ℵ = 1, the hour ℷ = 10, the day ℸ = 30, the year ℶ = 120.

    window_energy(k, mc^2)      E_k = m c^2 ℸ/k                       a window of k ticks, the day's at the rest energy
    walk_scale(mc^2)            kappa = m c^2/ℸ,  unit sqrt(3ℸ/2) hbar/(mc) = 3 sqrt5 hbar/(mc)
    holon_scales()              kappa/(m c^2) = E/ℸ over E8's roots
    weak_coupling()             alpha_W = weak_per_day/ℸ = 1/ℸ
    strong_coupling()           alpha_s = strong_per_day/ℸ = 3/ℸ = 1/ℷ
    year()                      ℶ = 4ℸ
    fine_structure(u)           alpha_em = alpha_W (1 - u^2)/4 = (1 - u^2)/ℶ = alpha omega/ℸ;  1/128 at u = -1/4
    gravitational_coupling(u)   alpha_G = alpha_em 2^-gravity_halvings = alpha_em 2^-ℶ
    weak_count_halved()         weak_per_day 2^-gravity_halvings = 2^-ℶ: the two settings as one number (CRY-NEW-579)
    universe_count(alpha_G)     N = universe_combinations/alpha_G^2,  N alpha_G^2 = 16ℶ = 1920

PUT IN (config): strong_per_day = 3; ansätze (config, since 16 Dec): weak_per_day = 1, gravity_halvings = 120 = ℶ,
universe_combinations = |W(E5)| = 16ℶ = 1920 (built from E8, chosen to reach Planck's H0); each is read here with config.get, so it can be turned. The rest energy of a window or a walk is the caller's (one
scale). The old homes (modem.modulation.windows.energy_gev, observer.nuclei.few_body.walk_scale, modem.projection's couplings and body,
observer.cosmos.count) call into this module.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics import config
from physics.math.alphabet import DALETH


def window_energy(k: int, rest_energy: float) -> float:
    """E_k = m c^2 ℸ/k: a window of k ticks, with the day's window at the rest energy (the day m c^2, the hour
    3 m c^2, the tick ℸ m c^2, the year m c^2/4)."""
    if k < 1:
        raise ValueError("no window is shorter than one tick")
    return rest_energy * DALETH / k


def walk_scale(rest_energy: float, per: int | None = None) -> tuple[float, float]:
    """(kappa, u / (hbar/(m c))): kappa = m c^2/ℸ, a day's share of the rest energy (CRY-NEW-174); with
    kappa = 3 hbar^2/(2 m u^2) the raster's unit is u = sqrt(3ℸ/2) hbar/(m c) = 3 sqrt5 hbar/(m c).
    per: the divisor, ℸ unless given (run 2371 used 24, u = 6 hbar/(m c), as a count match; kept for its test)."""
    d = DALETH if per is None else per
    return rest_energy / d, math.sqrt(1.5 * d)


def holon_scales() -> list[Fraction]:
    """kappa = E/ℸ over E8's roots, E = E_e + E_o the day's two sides: each holon's walk scale in units of its rest
    energy times c^2 (kappa = m c^2/ℸ at rest), in order."""
    from physics.math import e8                                             # read when called: the import stays light
    from physics.modem.screen import reflect
    return sorted({Fraction(sum(reflect.sides(e8.Root(r))), DALETH) for r in e8.ROOTS})


def weak_coupling(day: int | None = None) -> Fraction:
    """alpha_W = g^2/(4 pi) = weak_per_day/ℸ = 1/ℸ: one per tick of a day (run 2372).
    ansatz: weak_per_day"""
    return Fraction(config.get("weak_per_day"), DALETH if day is None else day)


def strong_coupling(day: int | None = None) -> Fraction:
    """alpha_s = strong_per_day/ℸ = 3/ℸ = 1/ℷ: the hour, a third of a day, three times the weak's 1/ℸ (CRY-NEW-182)."""
    return Fraction(config.get("strong_per_day"), DALETH if day is None else day)


def year(day: int | None = None) -> int:
    """ℶ = 4ℸ: four frames, one a day."""
    return 4 * (DALETH if day is None else day)


def fine_structure(u: Fraction) -> Fraction:
    """alpha_em = alpha_W (1 - u^2)/4 = (1 - u^2)/ℶ = 4 alpha omega/ℶ = alpha omega/ℸ = cos^2 theta/ℶ (run 2373):
    1/ℶ at u = 0, 1/128 at the hinge u = -1/4."""
    u = Fraction(u)
    return weak_coupling() * (1 - u * u) / 4


def weak_count_halved() -> Fraction:
    """weak_per_day x 2^-gravity_halvings: the one number through which the two settings enter gravity's coupling,
    alpha_G(u) = (1 - u^2)/(4ℸ) x weak_per_day 2^-gravity_halvings (gravitational_coupling).
    The relation (run 2796, CRY-NEW-579; found by a scan of the ledger, not derived):

        weak_per_day x 2^-gravity_halvings = 2^-ℶ,   ℶ = 4ℸ = 120 the year (year()),

    so the bare alpha_G is 2^-127 at the hinge on the whole line (gravity_halvings, weak_per_day) = (120 + k, 2^k), and
    the two settings are one constraint for gravity, not two dials. What breaks the line back to (120, 1):
    alpha_W = weak_per_day/ℸ and alpha_em = alpha_W (1 - u^2)/4 double with every step along it, and with them the
    proton's screening of alpha_G (1/alpha_em = 128/weak_per_day at the hinge) and the weak freeze-out; they pin
    weak_per_day = 1, and the relation then pins gravity_halvings = ℶ.
    Tested: tests/modem/modulation/test_mass_scale.test_the_weak_count_halved_is_two_to_the_minus_the_year.
    ansatz: weak_per_day
    ansatz: gravity_halvings"""
    return Fraction(config.get("weak_per_day"), 2 ** config.get("gravity_halvings"))


def gravitational_coupling(u: Fraction) -> Fraction:
    """alpha_G = G m^2/(hbar c) = alpha_em 2^-gravity_halvings = (1 - u^2)/ℶ x 2^-ℶ; 2^-127 at the hinge (run 2530).
    The settings weak_per_day and gravity_halvings enter only as weak_count_halved() (CRY-NEW-579):
    alpha_G = (1 - u^2)/(4ℸ) x weak_per_day 2^-gravity_halvings.
    pi-free: the pi of Gauss and Einstein (4 pi G, 8 pi G) comes with the projection onto a sphere.
    ansatz: gravity_halvings"""
    u = Fraction(u)
    return (1 - u * u) / (4 * DALETH) * weak_count_halved()


def universe_count(alpha_G: float | Fraction) -> float:
    """N = universe_combinations/alpha_G^2: the universe's mass in proton masses (runs 2531, 2532), N alpha_G^2 = 16ℶ.

    ansatz: universe_combinations (N alpha_G^2 = |W(E5)| = 16ℶ, built from E8, chosen to reach Planck's H0)."""
    return config.get("universe_combinations") / float(alpha_G) ** 2

