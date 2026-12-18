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
    import numpy as np
    cfg = yang_mills.su3_probe_configuration()
    a_mu = cfg.a_mu
    da = cfg.d_a
    f_mn = cfg.f_mn
    g_ym = cfg.coupling
    has_nonabelian = False
    for mu in range(4):
        for nu in range(4):
            comm = a_mu[mu] @ a_mu[nu] - a_mu[nu] @ a_mu[mu]
            if float(np.max(np.abs(comm))) > 1e-6:
                has_nonabelian = True
            want_f = da[mu][nu] - da[nu][mu] + g_ym * comm
            assert float(np.max(np.abs(f_mn[mu][nu] - want_f))) < 1e-9, (mu, nu)
    assert has_nonabelian
    for nu in range(4):
        assert float(np.max(np.abs(cfg.cov_div_f[nu] - cfg.current[nu]))) < 1e-9, nu


@expected_failure(_absent("physics.gauge.electroweak", "no dynamical electroweak Higgs VEV or W/Z mass mechanism predicting G_F"))
def test_target_H_169_electroweak_symmetry_breaking() -> None:
    """Target (Glashow 1961, Weinberg 1967, doi:10.1103/PhysRevLett.19.1264): dynamical SU(2)xU(1) -> U(1)_EM
    breaking predicting G_F = 1 / (sqrt(2) v^2) within PDG 2024 measurement uncertainty."""
    from physics.gauge import electroweak  # type: ignore[attr-defined]
    gf = pdg.review("G_F")
    pred = electroweak.fermi_constant_gev2()
    assert abs(pred - gf.value) <= 3.0 * max(gf.error_positive, gf.error_negative)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
