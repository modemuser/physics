"""Established physics targets for Chapter 19 (Atomic and nuclear physics).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.math import alphabet
from physics.data import codata, pdg
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.atoms.hyperfine", "no spin-spin Fermi contact hyperfine coupling predicting the 21 cm H 1s splitting"))
def test_target_H_199_hydrogen_hyperfine_21cm() -> None:
    """Target (Fermi 1930, doi:10.1007/BF01339933; Essen et al. 1971, doi:10.1038/229110a0): ground-state
    hydrogen 1s hyperfine splitting from Fermi contact interaction computed from CODATA constants."""
    from physics.observer.atoms import hyperfine  # type: ignore[attr-defined]
    alpha, _, _ = codata.value("fine-structure constant")
    m_e, _, _ = codata.value("electron mass")
    m_p, _, _ = codata.value("proton mass")
    mu_ratio, _, _ = codata.value("proton mag. mom. to Bohr magneton ratio")
    hbar, _, _ = codata.value("reduced Planck constant")
    c, _, _ = codata.value("speed of light in vacuum")
    fermi_hz = (
        (8.0 / 3.0)
        * (alpha ** 4)
        * m_e
        * (c ** 2)
        * ((m_p / (m_p + m_e)) ** 3)
        * mu_ratio
        / (alphabet.turn() * hbar)
    )
    pred_hz = hyperfine.hydrogen_1s_splitting_hz()
    # tolerance: 1e-2 covers omitted O(alpha) electron anomalous moment (a_e ~ 1.16e-3), QED, and proton finite-size shifts vs Essen 1971 (not yet in physics.data)
    assert abs(pred_hz / fermi_hz - 1.0) < 1e-2


@expected_failure(_absent("physics.observer.atoms.external_fields", "no dynamical Zeeman g_J magnetic splitting or hydrogen Stark Hamiltonian"))
def test_target_H_200_anomalous_zeeman_and_stark() -> None:
    """Target (Lande 1923, doi:10.1007/BF01330473; Epstein 1916, doi:10.1002/andp.19163551302): anomalous
    Zeeman Lande g_J factors and linear hydrogen Stark splitting derived from spin-orbit walk states."""
    from physics.observer.atoms import external_fields  # type: ignore[attr-defined]
    for l, s, j in (
        (0, 0.5, 0.5),
        (1, 0.5, 0.5),
        (1, 0.5, 1.5),
        (2, 0.5, 1.5),
        (2, 0.5, 2.5),
        (1, 1.0, 1.0),
        (1, 1.0, 2.0),
    ):
        want_g = 1.0 + (j * (j + 1.0) + s * (s + 1.0) - l * (l + 1.0)) / (2.0 * j * (j + 1.0))
        # tolerance: 1e-9 allows numerical eigensolver / float64 rounding on Lande g_J
        assert abs(external_fields.lande_g(l=l, s=s, j=j) - want_g) < 1e-9, (l, s, j)
    for n, n1, n2 in ((2, 1, 0), (2, 0, 1), (2, 0, 0), (3, 2, 0), (3, 1, 0), (3, 1, 1), (4, 3, 0)):
        want_s = 1.5 * n * (n1 - n2)
        # tolerance: 1e-6 allows finite-field numerical extraction / eigensolver rounding on linear Stark coefficient
        assert abs(external_fields.linear_stark_coeff(n=n, n1=n1, n2=n2) - want_s) < 1e-6, (n, n1, n2)


@expected_failure(_absent("physics.observer.nuclei.beta_decay", "no weak V-A beta-decay matrix elements predicting neutron lifetime tau_n"))
def test_target_H_201_fermi_beta_decay_neutron_lifetime() -> None:
    """Target (Fermi 1934, doi:10.1007/BF01351864; PDG 2024 S017T): weak beta-decay transition rate
    and free neutron mean life tau_n matching PDG 2024 measurement uncertainty."""
    from physics.observer.nuclei import beta_decay  # type: ignore[attr-defined]
    tau_n = pdg.value("S017T")
    pred_s = beta_decay.neutron_mean_life_s()
    assert abs(pred_s - tau_n.value) <= 3.0 * max(tau_n.error_positive, tau_n.error_negative)


@expected_failure(_absent("physics.observer.nuclei.alpha_decay", "no dynamical alpha-cluster Coulomb-barrier tunneling or Geiger-Nuttall decay rate"))
def test_target_H_202_gamow_alpha_decay() -> None:
    """Target (Gamow 1928, doi:10.1007/BF01343196): alpha-cluster Coulomb-barrier quantum tunneling
    reproducing the Geiger-Nuttall Gamow exponent slope."""
    from physics.observer.nuclei import alpha_decay  # type: ignore[attr-defined]
    alpha_em, _, _ = codata.value("fine-structure constant")
    m_alpha_mev, _, _ = codata.value("alpha particle mass energy equivalent in MeV")
    gamow_slope = alphabet.turn() * alpha_em * math.sqrt(2.0 * m_alpha_mev)
    for z_d in (82, 86):
        q1, q2 = 5.0, 7.5
        lam1 = alpha_decay.decay_rate_s(z_daughter=z_d, q_mev=q1)
        lam2 = alpha_decay.decay_rate_s(z_daughter=z_d, q_mev=q2)
        pred_slope = -math.log(lam2 / lam1) / (z_d / math.sqrt(q2) - z_d / math.sqrt(q1))
        # tolerance: 0.05 (5%) covers finite nuclear-radius and WKB pre-exponential Q-dependence corrections to the point-nucleus Gamow slope
        assert abs(pred_slope / gamow_slope - 1.0) < 0.05, (z_d, pred_slope, gamow_slope)


@expected_failure(_absent("physics.observer.nuclei.saturation", "nuclear radius and volume-surface saturation are currently put-in fits (weizsaecker), not derived from nucleon force"))
def test_target_H_203_nuclear_saturation_radius() -> None:
    """Target (Bethe & Bacher 1936, doi:10.1103/RevModPhys.8.82; Hofstadter 1956, doi:10.1103/RevModPhys.28.214):
    nuclear charge radius saturation R(A) ~ r0 A^(1/3) and constant interior density from nucleon force."""
    from physics.observer.nuclei import saturation  # type: ignore[attr-defined]
    densities = []
    for a in (16, 40, 64, 120, 208):
        r_rms = saturation.rms_radius_fm(a=a)
        r0_rms = r_rms / (a ** (1.0 / 3.0))
        # tolerance: 0.85 < r0_rms < 1.05 fm covers empirical Hofstadter charge-radius saturation (uniform-sphere rms sqrt(3/5)*1.2 ~ 0.93 fm) plus surface-skin variation
        assert 0.85 < r0_rms < 1.05, (a, r0_rms)
        densities.append(a / ((4.0 / 3.0) * alphabet.half_turn() * (r_rms ** 3)))
    # tolerance: 0.15 (15%) covers surface-thickness and Coulomb-expansion variation in interior density across A=16..208
    assert max(densities) / min(densities) - 1.0 < 0.15, densities


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
