"""Creation stops as the universe cools: the freeze-out of pairs (run 2789; chapter
tests/observer/spacetime/test_pair_freeze_out.py).

Two lights make a body and its antibody only when the meeting's energy squared reaches s = (2 m)^2
(modem.interaction.creation_open). In a bath of temperature T the pairs are held at their equilibrium number

    n_eq = g (m T / turn)^(3/2) exp(-m / T)       (turn = 2 pi; slow pairs, Maxwell and Boltzmann)

while the meetings outrun the expansion. With CP exact (freeze_out.baryons_per_photon() = 0) nothing is left over by an
excess: the pairs freeze as a symmetric relic, by the Boltzmann equation for Y = n / s, x = m / T,

    dY/dx = -(s <sigma v> / (x H)) (Y^2 - Y_eq^2),        freeze-out at Y = (1 + c) Y_eq,  c (c + 2) = 1,

with Dirac's slow annihilation sigma v = pi alpha^2 / m^2 and Friedmann's H in radiation (freeze_out.radiation_hubble_s,
M_Pl = m_p / sqrt(alpha_G), alpha_G = 2^-127). Measured scales are passed by the caller.
"""
from __future__ import annotations

import math
from typing import Any

from scipy import integrate, optimize

from physics.math import alphabet
from physics.observer.spacetime import freeze_out

BORROWED_LAWS: tuple[str, ...] = ("law_slow_pair_annihilation", "law_boltzmann_freeze_out")

_SPIN_STATES = 2                              # the relic's internal states: a positron's two spins
_GEV_PER_MEV = 1e-3
_X_START = 1.0                                # numerics: start the solve at x = 1, the pairs in equilibrium
_X_END = 200.0                                # number: numerics, end the solve far past freeze-out


def equilibrium_pairs(m: float, T: float, g: int = _SPIN_STATES) -> float:
    """n_eq = g (m T / turn)^(3/2) exp(-m/T), in the units of m and T cubed: the slow pairs the bath holds above the
    threshold's tail."""
    return g * (m * T / alphabet.turn()) ** 1.5 * math.exp(-m / T)  # number: slow pairs' phase space (m T)^(3/2)


def annihilation_rate(m_gev: float, alpha: float) -> float:
    """Dirac's (1930) slow annihilation, sigma v = pi alpha^2 / m^2 (GeV^-2): the borrowed s-wave sigma_0."""
    return alphabet.half_turn() * alpha ** 2 / m_gev ** 2


def _g_after_the_pairs() -> tuple[float, float]:
    """(g_*, g_*s) once the pairs are gone: lights and three neutrinos at (4/11)^(1/3) of the lights' temperature."""
    nu = 2 * 3 * float(freeze_out._FERMI_STAT_FACTOR)
    ratio = 1 / float(freeze_out._ENTROPY_AFTER_EE_RATIO)
    return 2 + nu * ratio ** (4 / 3), 2 + nu * ratio  # number: energy goes as T^4, entropy as T^3


def pair_freeze_out(m_e_mev: float, alpha: float, m_p_gev: float) -> dict[str, Any]:
    """Solve the pairs' Boltzmann equation from x = 1 and return x_f (Y = (1 + c) Y_eq, c (c + 2) = 1), T_f in keV, the
    relic Y, g_* and M_Pl in GeV."""
    m = m_e_mev * _GEV_PER_MEV
    M_Pl = freeze_out.planck_mass_gev(m_p_gev)
    g_star, g_star_s = _g_after_the_pairs()
    sv = annihilation_rate(m, alpha)
    pi = alphabet.half_turn()

    def entropy(T: float) -> float:
        return 2 * pi ** 2 / 45 * g_star_s * T ** 3  # number: the entropy of radiation, s = (2 pi^2/45) g_*s T^3

    def y_eq(x: float) -> float:
        T = m / x
        return equilibrium_pairs(m, T) / entropy(T)

    def lam(x: float) -> float:
        T = m / x
        H = freeze_out.radiation_hubble_s(T / _GEV_PER_MEV, M_Pl, 1.0, g_star=g_star)    # hbar = 1: H in GeV
        return entropy(T) * sv / (x * H)

    def rhs(x: float, w: list[float]) -> list[float]:
        y, ye = math.exp(w[0]), y_eq(x)
        return [-lam(x) * (y - ye * ye / y)]

    sol = integrate.solve_ivp(rhs, (_X_START, _X_END), [math.log(y_eq(_X_START))], method="Radau",
                              rtol=1e-9, atol=1e-12, dense_output=True)
    c = math.sqrt(2) - 1
    dev = lambda x: math.exp(sol.sol(x)[0]) - (1 + c) * y_eq(x)
    lo = _X_START + 1
    x_f = float(optimize.brentq(dev, lo, _X_END / 2))
    return {"x_f": x_f, "T_f_kev": m_e_mev * 1e3 / x_f, "Y_relic": math.exp(float(sol.y[0, -1])),
            "g_star": g_star, "g_star_s": g_star_s, "M_Pl_gev": M_Pl}
