"""Established physics targets for Chapter 11 (The day: thirty ticks, kinds and charges).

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


@expected_failure(_absent("physics.gauge.yang_mills", "no dynamical SU(N) Yang-Mills gauge field strength or equations beyond E8 root labels"))
def test_target_H_168_yang_mills_equations() -> None:
    """Target (Yang & Mills 1954, doi:10.1103/PhysRev.96.191): non-abelian SU(N) gauge dynamics with field strength
    F = dA + A wedge A and dynamical equations D_mu F^{mu nu} = J^nu (unlike root labels/charges alone)."""
    from physics.gauge import yang_mills  # type: ignore[attr-defined]
    res = yang_mills.su3_field_strength_residual()
    assert res == 0


@expected_failure(_absent("physics.gauge.electroweak", "no dynamical electroweak Higgs VEV or W/Z mass mechanism predicting G_F"))
def test_target_H_169_electroweak_symmetry_breaking() -> None:
    """Target (Glashow 1961, Weinberg 1967, doi:10.1103/PhysRevLett.19.1264): dynamical SU(2)xU(1) -> U(1)_EM
    breaking predicting G_F = 1 / (sqrt(2) v^2) within PDG 2024 measurement uncertainty."""
    from physics.gauge import electroweak  # type: ignore[attr-defined]
    gf = pdg.review("G_F")
    pred = electroweak.fermi_constant_gev2()
    assert abs(pred - gf.value) <= 3.0 * max(gf.error_positive, gf.error_negative)


@expected_failure(_absent("physics.gauge.qcd", "no SU(3) color beta-function running or dynamical prediction of alpha_s(M_Z)"))
def test_target_H_170_qcd_asymptotic_freedom() -> None:
    """Target (Gross-Wilczek 1973, Politzer 1973, doi:10.1103/PhysRevLett.30.1343): SU(3) color beta0 = 11 - 2 n_f / 3 > 0
    and running coupling alpha_s(M_Z) within PDG 2024 measurement uncertainty."""
    from physics.gauge import qcd  # type: ignore[attr-defined]
    alpha_s = pdg.review("alpha_s_mz")
    pred = qcd.alpha_s_at_mz()
    assert qcd.beta_zero(n_flavors=6) > 0
    assert abs(pred - alpha_s.value) <= 3.0 * max(alpha_s.error_positive, alpha_s.error_negative)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
