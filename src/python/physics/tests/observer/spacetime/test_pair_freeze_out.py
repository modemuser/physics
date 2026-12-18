"""Creation stops as the universe cools: the freeze-out of e+e- pairs (run 2789, target I3 of
tests/modem/test_interaction.py).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Closeness read as the meeting's energy: two lights make a pair only above s = (2 m)^2 (modem.interaction.creation_open),
so in a bath of temperature T the pairs are held at their equilibrium number n_eq ~ (m T)^(3/2) exp(-m/T) while the
meetings outrun the expansion; with CP exact (observer.spacetime.freeze_out.baryons_per_photon = 0, CRY-NEW-513) no excess
is left over, and the pairs freeze as a symmetric relic. The package's part: the threshold, the freeze-out rule
(Gamma > H goes on), M_Pl from alpha_G = 2^-127 and eta = 0. Borrowed: Friedmann's H in radiation, the Boltzmann equation
for a pair that annihilates, Dirac's (1930) slow annihilation sigma v = pi alpha^2 / m_e^2.

The textbook values used (stated with their source):
  - Kolb and Turner, The Early Universe (1990), eq. (5.43): for an s-wave cross-section sigma_0,
        x_f = ln[0.038 (g / g_*^(1/2)) m_Pl m sigma_0] - (1/2) ln ln[0.038 (g / g_*^(1/2)) m_Pl m sigma_0],
    which for e+e- with Dirac's sigma_0 gives x_f = m_e / T_f near 38, T_f near 13 keV.
  - The brief's 'T near m_e / 20': x_f near 20 is the same formula at a weak-scale cross-section (Kolb and Turner
    sect. 5.2; Jungman, Kamionkowski and Griest, Phys. Rep. 267 (1996) 195), not at e+e-'s.

Run: python -m physics.tests.observer.spacetime.test_pair_freeze_out
"""
from __future__ import annotations

import math
import sys

from physics.data import codata
from physics.math import alphabet
from physics.observer import si
from physics.tests.targets import run_module


def _P():
    from physics.observer.spacetime import pair_freeze_out  # type: ignore[attr-defined]
    return pair_freeze_out


def _inputs() -> dict[str, float]:
    """Caller-supplied scales (measured, from physics.data): m_e, alpha, m_p (for M_Pl = m_p / sqrt(alpha_G))."""
    return dict(
        m_e_mev=codata.value("electron mass energy equivalent in MeV")[0],
        alpha=codata.value("fine-structure constant")[0],
        m_p_gev=si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV"),
    )


def _kolb_turner_x_f(m_gev: float, sigma0_gev_m2: float, g: float, g_star: float, m_pl_gev: float) -> float:
    """Kolb and Turner (1990), eq. (5.43), s-wave (n = 0): the published freeze-out x_f = m / T_f."""
    # source: Kolb & Turner (1990), The Early Universe, eq. (5.43) coefficient 0.038 (not yet in physics.data)
    a = 0.038 * (g / math.sqrt(g_star)) * m_pl_gev * m_gev * sigma0_gev_m2
    return math.log(a) - 0.5 * math.log(math.log(a))


def test_creation_is_open_only_above_threshold() -> None:
    """The bath makes pairs only from light pairs with s >= (2 m)^2; the equilibrium number of pairs falls as
    exp(-m/T) below T ~ m: n_eq(T) / T^3 at T = m/20 is below 1e-3 of its value at T = m."""
    from fractions import Fraction
    from physics.modem import interaction
    assert not interaction.creation_open(Fraction(399, 100), 1, 1)
    assert interaction.creation_open(4, 1, 1) and interaction.creation_open(5, 1, 1)
    P = _P()
    m = _inputs()["m_e_mev"]
    assert P.equilibrium_pairs(m, m / 20) / (m / 20) ** 3 < 1e-3 * P.equilibrium_pairs(m, m) / m ** 3


def test_target_pair_creation_freezes_out() -> None:
    """Target (Kolb and Turner 1990, eq. 5.43): with CP exact (eta = 0) the e+e- pairs freeze out at x_f = m_e/T_f from
    the published formula with Dirac's sigma_0 = pi alpha^2 / m_e^2, g = 2, g_* after the pairs are gone; the package's
    Boltzmann solve (its M_Pl, its H, its rule) within 3 per cent of it."""
    P = _P()
    inp = _inputs()
    r = P.pair_freeze_out(**inp)
    m_gev = inp["m_e_mev"] * 1e-3
    sigma0 = alphabet.half_turn() * inp["alpha"] ** 2 / m_gev ** 2
    g_star = 2 + 2 * 3 * (7 / 8) * (4 / 11) ** (4 / 3)
    m_pl_gev = codata.value("Planck mass energy equivalent in GeV")[0]
    want = _kolb_turner_x_f(m_gev, sigma0, 2.0, g_star, m_pl_gev)
    # tolerance: 0.03 (3%), ~1/x_f (~2.6%) asymptotic truncation of Kolb & Turner eq. (5.43) plus evolving g_*(T) and package M_Pl
    assert abs(r["x_f"] / want - 1) < 0.03, (r["x_f"], want)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
