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

from physics.data import pdg
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.particles.chiral", "no dynamical QCD chiral condensate or pseudo-Goldstone pion mass relation"))
def test_target_H_204_gmor_chiral_relation() -> None:
    """Target (Gell-Mann, Oakes, Renner 1968, doi:10.1103/PhysRev.175.2195): spontaneous chiral symmetry
    breaking predicting pion mass squared via m_pi^2 f_pi^2 = -(m_u + m_d) <qbar q>."""
    from physics.particles import chiral  # type: ignore[attr-defined]
    assert chiral.gmor_relative_residual() < 0.1


@expected_failure(_absent("physics.particles.hadron_masses", "E8 roots count multiplet charges (H-115) without dynamical hadron masses or SU(3) mass splitting"))
def test_target_H_205_gell_mann_okubo_baryon_masses() -> None:
    """Target (Gell-Mann 1962, doi:10.1103/PhysRev.125.1067; Okubo 1962, doi:10.1143/PTP.27.949): flavour
    SU(3) baryon octet mass relation 2(m_N + m_Xi) = 3 m_Lambda + m_Sigma against PDG baryon masses."""
    from physics.particles import hadron_masses  # type: ignore[attr-defined]
    m_n = 0.5 * (pdg.mass("S016").value + pdg.mass("S017").value)
    m_lam = pdg.mass("S018").value
    m_sig = 0.5 * (pdg.mass("S019").value + pdg.mass("S021").value)
    m_xi = 0.5 * (pdg.mass("S022").value + pdg.mass("S023").value)
    assert abs(2.0 * (m_n + m_xi) - (3.0 * m_lam + m_sig)) / m_lam < 0.02
    assert hadron_masses.gmo_octet_residual() < 0.02


@expected_failure(_absent("physics.particles.scattering", "no unitary partial-wave S-matrix scattering amplitude or Breit-Wigner resonance profile"))
def test_target_H_206_optical_theorem_breit_wigner() -> None:
    """Target (Breit & Wigner 1936, doi:10.1103/PhysRev.49.519): unitarity optical theorem sigma_tot =
    (4 pi / k) Im f(0) and relativistic Breit-Wigner resonance cross section."""
    from physics.particles import scattering  # type: ignore[attr-defined]
    assert scattering.optical_theorem_residual() < 1e-6
    assert scattering.breit_wigner_residual() < 1e-6


@expected_failure(_absent("physics.particles.dis", "no quark parton distribution functions or deep inelastic scattering structure functions"))
def test_target_H_207_callan_gross_dis() -> None:
    """Target (Callan & Gross 1969, doi:10.1103/PhysRevLett.22.156): deep inelastic scattering of spin-1/2
    quarks gives longitudinal-to-transverse relation F_2(x) = 2 x F_1(x)."""
    from physics.particles import dis  # type: ignore[attr-defined]
    assert dis.callan_gross_residual(x=0.3) < 0.05


@expected_failure(_absent("physics.particles.neutrinos", "no derived neutrino mixing angles or mass-squared splittings matching PDG PMNS table (cf. H-049)"))
def test_target_H_208_pmns_neutrino_oscillations_table() -> None:
    """Target (Super-K 1998, doi:10.1103/PhysRevLett.81.1562; PDG 2024, doi:10.1103/PhysRevD.110.030001):
    three-flavour PMNS oscillation parameters matching PDG normal-ordering table with max |delta| / sigma <= 2."""
    from physics.particles import neutrinos  # type: ignore[attr-defined]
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
