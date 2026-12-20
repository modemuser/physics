"""Established physics targets for Chapter 16 (Cosmology: the universe as a whole).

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
from physics.data import fields2020_bbn, planck
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.spacetime.friedmann", "FLRW Friedmann metric is put in via spacetime.cosmology (CRY-640/CRY-775), not derived"))
def test_target_H_183_friedmann_equations() -> None:
    """Target (Friedmann 1922, doi:10.1007/BF01332580): dynamical FLRW Friedmann equations
    (dot a / a)^2 = 8 pi G rho / 3 - k / a^2 + Lambda / 3 derived without putting in continuum GR."""
    from physics.observer.spacetime import friedmann  # type: ignore[attr-defined]
    for a in (0.5, 1.0, 2.0):
        for k in (-1, 0, 1):
            for rho, p, lam in ((0.2, 0.0, 0.0), (1.0, 1.0 / 3.0, 0.3)):
                h_sq = friedmann.hubble_rate_sq(a=a, rho=rho, k=k, lam=lam)
                want_h_sq = 4.0 * alphabet.turn() * rho / 3.0 - k / (a * a) + lam / 3.0
                assert abs(h_sq - want_h_sq) < 1e-9 * max(1.0, abs(want_h_sq))
                acc = friedmann.acceleration_ratio(a=a, rho=rho, p=p, lam=lam)
                want_acc = -2.0 * alphabet.turn() * (rho + 3.0 * p) / 3.0 + lam / 3.0
                assert abs(acc - want_acc) < 1e-9 * max(1.0, abs(want_acc))


@expected_failure(_absent("physics.observer.spacetime.friedmann", "depends on derived Friedmann evolution (H-183) to predict H0"))
def test_target_H_184_hubble_lemaitre_law_limit() -> None:
    """Target (Hubble 1929, doi:10.1073/pnas.15.3.168; Planck 2018 Table 2 H0): linear low-redshift
    expansion law v = H0 d as the z << 1 limit of Friedmann dynamics matching Planck H0."""
    from physics.observer.spacetime import friedmann  # type: ignore[attr-defined]
    h0_obs, h0_p, h0_m = planck.table2("H0")
    h0_pred = friedmann.hubble_constant_km_s_mpc()
    assert abs(h0_pred - h0_obs) <= 3.0 * max(h0_p, h0_m)
    for z in (1e-4, 1e-3, 1e-2):
        v = friedmann.recession_velocity_km_s(z)
        d = friedmann.distance_mpc(z)
        assert d > 0.0 and abs((v / d) / h0_pred - 1.0) < 5.0 * z, z


@expected_failure(_absent("physics.observer.spacetime.dark_energy", "no derived dark-energy scale or Omega_Lambda matching Planck"))
def test_target_H_185_dark_energy_acceleration() -> None:
    """Target (Riess 1998, doi:10.1086/300499; Perlmutter 1999, doi:10.1086/307221; Planck 2018 Table 2):
    late-time cosmic acceleration with dark-energy density parameter Omega_Lambda matching Planck within 3 sigma."""
    from physics.observer.spacetime import dark_energy  # type: ignore[attr-defined]
    om_l, err_p, err_m = planck.table2("Omega_Lambda")
    pred = dark_energy.omega_lambda()
    assert abs(pred - om_l) <= 3.0 * max(err_p, err_m)
    assert dark_energy.deceleration_parameter(z=0.0) < 0.0
    assert dark_energy.scale_factor_second_derivative(z=0.0) > 0.0
    assert dark_energy.deceleration_parameter(z=3.0) > 0.0


@expected_failure(_absent("physics.observer.spacetime.bbn", "no dynamical primordial nucleosynthesis network predicting N_nu and Omega_b h^2"))
def test_target_H_187_bbn_abundances_table() -> None:
    """Target (Fields et al. 2020, doi:10.1088/1475-7516/2020/03/010; Planck 2018): Big Bang Nucleosynthesis
    constraints (effective neutrino species N_nu and baryon density Omega_b h^2) with max |delta| / sigma <= 2."""
    from physics.observer.spacetime import bbn  # type: ignore[attr-defined]
    n_nu, n_p, n_m = fields2020_bbn.bbn("N_nu")
    ob_obs, ob_p, ob_m = planck.table2("omega_b")
    devs = [
        abs(bbn.n_nu_effective() - n_nu) / max(n_p, n_m),
        abs(bbn.omega_b_h2() - ob_obs) / max(ob_p, ob_m),
    ]
    assert max(devs) <= 2.0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
