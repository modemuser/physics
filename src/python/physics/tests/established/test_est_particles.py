"""Established physics targets for Chapter 20 (Particle physics: the masses).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import sys

from physics.math import alphabet
from physics.data import pdg
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.math.kind.chiral", "no dynamical QCD chiral condensate or pseudo-Goldstone pion mass relation"))
def test_target_H_204_gmor_chiral_relation() -> None:
    """Target (Gell-Mann, Oakes, Renner 1968, doi:10.1103/PhysRev.175.2195): spontaneous chiral symmetry
    breaking predicting pion mass squared via m_pi^2 f_pi^2 = -(m_u + m_d) <qbar q>."""
    from physics.math.kind import chiral  # type: ignore[attr-defined]
    m_pi = chiral.pion_mass_mev()
    f_pi = chiral.pion_decay_constant_mev()
    m_u = chiral.quark_mass_mev("u")
    m_d = chiral.quark_mass_mev("d")
    qq = chiral.chiral_condensate_mev3()
    lhs = (m_pi ** 2) * (f_pi ** 2)
    rhs = -(m_u + m_d) * qq
    # tolerance: 0.1 (10%) covers NLO O(m_pi^2 / (4 pi f_pi)^2) chiral corrections (~5%) to leading-order GMOR
    assert qq < 0.0 and lhs > 0.0 and abs(lhs - rhs) / lhs < 0.1


@expected_failure(_absent("physics.math.kind.hadron_masses", "E8 roots count multiplet charges (H-115) without dynamical hadron masses or SU(3) mass splitting"))
def test_target_H_205_gell_mann_okubo_baryon_masses() -> None:
    """Target (Gell-Mann 1962, doi:10.1103/PhysRev.125.1067; Okubo 1962, doi:10.1143/PTP.27.949): flavour
    SU(3) baryon octet mass relation 2(m_N + m_Xi) = 3 m_Lambda + m_Sigma against PDG baryon masses."""
    from physics.math.kind import hadron_masses  # type: ignore[attr-defined]
    m_n = 0.5 * (pdg.mass("S016").value + pdg.mass("S017").value)
    m_lam = pdg.mass("S018").value
    m_sig = 0.5 * (pdg.mass("S019").value + pdg.mass("S021").value)
    m_xi = 0.5 * (pdg.mass("S022").value + pdg.mass("S023").value)
    p_n = hadron_masses.baryon_mass_mev("N")
    p_lam = hadron_masses.baryon_mass_mev("Lambda")
    p_sig = hadron_masses.baryon_mass_mev("Sigma")
    p_xi = hadron_masses.baryon_mass_mev("Xi")
    for name, pred, obs in (("N", p_n, m_n), ("Lambda", p_lam, m_lam), ("Sigma", p_sig, m_sig), ("Xi", p_xi, m_xi)):
        # tolerance: 0.02 (2%) is the dynamical hadron mass target band (above ~0.7% isospin/EM splitting)
        assert abs(pred / obs - 1.0) < 0.02, (name, pred, obs)
    # tolerance: 0.025 (2.5%) covers O(m_s^2) second-order SU(3) breaking in GMO (PDG octet residual is ~2.1%)
    assert abs(2.0 * (p_n + p_xi) - (3.0 * p_lam + p_sig)) / p_lam < 0.025


@expected_failure(_absent("physics.math.kind.scattering", "no unitary partial-wave S-matrix scattering amplitude or Breit-Wigner resonance profile"))
def test_target_H_206_optical_theorem_breit_wigner() -> None:
    """Target (Breit & Wigner 1936, doi:10.1103/PhysRev.49.519): unitarity optical theorem sigma_tot =
    (4 pi / k) Im f(0) and relativistic Breit-Wigner resonance cross section."""
    from physics.math.kind import scattering  # type: ignore[attr-defined]
    for e_gev in (0.5, 1.0, 2.0):
        sigma_tot = scattering.total_cross_section(e_gev)
        k = scattering.cm_momentum(e_gev)
        f0 = scattering.forward_amplitude(e_gev)
        want = (2.0 * alphabet.turn() / k) * f0.imag
        # tolerance: 1e-6 allows partial-wave truncation / numerical S-matrix evaluation rounding
        assert sigma_tot > 0.0 and abs(sigma_tot - want) < 1e-6 * sigma_tot, (e_gev, sigma_tot, want)
    m_res, gamma = scattering.resonance_params()
    s_peak = m_res ** 2
    sig_peak = scattering.resonance_cross_section(s_peak)
    for delta in (-2.0, -0.5, 0.0, 0.5, 2.0):
        s = (m_res + delta * gamma) ** 2
        want_bw = sig_peak * ((m_res * gamma) ** 2) / (((s - s_peak) ** 2) + (m_res * gamma) ** 2)
        pred_bw = scattering.resonance_cross_section(s)
        # tolerance: 1e-6 allows numerical resonance line-shape evaluation rounding
        assert abs(pred_bw / want_bw - 1.0) < 1e-6, (delta, pred_bw, want_bw)


@expected_failure(_absent("physics.math.kind.dis", "no quark parton distribution functions or deep inelastic scattering structure functions"))
def test_target_H_207_callan_gross_dis() -> None:
    """Target (Callan & Gross 1969, doi:10.1103/PhysRevLett.22.156): deep inelastic scattering of spin-1/2
    quarks gives longitudinal-to-transverse relation F_2(x) = 2 x F_1(x)."""
    from physics.math.kind import dis  # type: ignore[attr-defined]
    for x in (0.1, 0.2, 0.3, 0.5, 0.7):
        f1 = dis.f1(x)
        f2 = dis.f2(x)
        # tolerance: 0.05 (5%) covers O(alpha_s) longitudinal F_L and finite-Q^2 target-mass corrections to Callan-Gross
        assert f1 > 0.0 and abs(f2 - 2.0 * x * f1) / f2 < 0.05, (x, f1, f2)


@expected_failure(_absent("physics.math.kind.neutrinos", "no derived neutrino mixing angles or mass-squared splittings matching PDG PMNS table (cf. H-049)"))
def test_target_H_208_pmns_neutrino_oscillations_table() -> None:
    """Target (Super-K 1998, doi:10.1103/PhysRevLett.81.1562; PDG 2024, doi:10.1103/PhysRevD.110.030001):
    three-flavour PMNS oscillation parameters matching PDG normal-ordering table with max |delta| / sigma <= 2."""
    from physics.math.kind import neutrinos  # type: ignore[attr-defined]
    pmns = pdg.pmns("normal")
    keys = ("sin2_theta12", "sin2_theta23", "sin2_theta13", "dm2_21", "dm2_32")
    devs = []
    for k in keys:
        obs = pmns[k]
        pred = neutrinos.pmns_parameter(k)
        devs.append(abs(pred - obs.value) / max(obs.error_positive, obs.error_negative))
    assert max(devs) <= 2.0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
