"""Big-bang nucleosynthesis and the light nuclei as targets (run 2755, the Answers page's low-hanging experiments).

The TARGETS, each with its source (physics.data.published, data.iaea, data.codata):
  1. the primordial helium share Y_p = 0.2453 +- 0.0034 (Aver et al. 2021) from the package's neutron-proton step,
     with the textbook freeze-out (PDG 2024, review 24: n/p ~ 1/6 at freeze-out, ~ 1/7 when nuclei form,
     Y_p = 2 (n/p)/(1 + n/p)); a guard pins the same formula on the measured step;
  2. the temperature where deuterium survives, eta^-1 exp(-B_d/T) = 1 at T ~ 0.1 MeV (PDG 2024), from the package's
     own deuteron and the CMB's eta (Fields et al. 2020); a guard pins it on the measured binding;
  3. the light nuclei from the package's own scale with no measured pin: the deuteron, triton and helium-3 (IAEA)
     within 2 per cent.
Run: PYTHONPATH=src/python python -m physics.tests.observer.nuclei.test_bbn_targets
"""
from __future__ import annotations

import math
from functools import lru_cache

from physics.data import codata, iaea
from physics.data import published as PB
from physics.tests.targets import expected_failure, run_module

SIGMAS = 2
X_D_AT_THE_SCALE = 7 / 8   # run 2371's deuteron strength, a count match (tests/observer/nuclei/test_few_body.py)


def _textbook_freeze_out(step_mev: float) -> tuple[float, float, float, float]:
    """(T_fr, n/p at freeze-out, the decay's factor, n/p when nuclei form) for a neutron-proton step: T_fr is the
    textbook's, read off PDG's n/p = exp(-Q/T_fr) = 1/6 with the measured Q (CODATA); n/p = exp(-step/T_fr) at
    freeze-out; the decay's factor is the PDG's 1/7 over 1/6."""
    q = codata.value("neutron-proton mass difference energy equivalent in MeV")[0]
    at_freeze = PB.value("pdg24_bbn_np_freezeout")
    t_fr = q / math.log(1 / at_freeze)
    x_fr, decay = math.exp(-step_mev / t_fr), PB.value("pdg24_bbn_np_at_bbn") / at_freeze
    return t_fr, x_fr, decay, x_fr * decay


def _helium_share(step_mev: float) -> float:
    """Y_p = 2x/(1 + x), x = n/p when nuclei form in the textbook's freeze-out (_textbook_freeze_out)."""
    x = _textbook_freeze_out(step_mev)[3]
    return 2 * x / (1 + x)


def _the_miss_in_the_textbooks_freeze_out() -> str:
    """The reason of the helium target below, every number computed here: the package's step, the measured step and
    the target from the data modules."""
    from physics.observer.particles import pdg_views
    step = pdg_views.row("neutron_proton_step").predicted
    q = codata.value("neutron-proton mass difference energy equivalent in MeV")[0]
    t_fr, x_fr, decay, x = _textbook_freeze_out(step)
    r = PB.row("aver21_yp")
    return (f"the package's neutron-proton step is {step:.3f} MeV (observer.particles.pdg_views, row "
            f"neutron_proton_step) against {q:.3f}. This test puts it into the TEXTBOOK's freeze-out: T_fr = "
            f"{q:.3f}/ln {1 / PB.value('pdg24_bbn_np_freezeout'):.0f} = {t_fr:.3f} MeV, n/p = exp(-step/T_fr) = "
            f"{x_fr:.3f} at freeze-out, times the PDG's decay factor {decay:.3f} is n/p = {x:.3f} when nuclei form, so "
            f"Y_p = 2 (n/p)/(1 + n/p) = {_helium_share(step):.3f} against {r.value} +- {r.err_plus}. The same step in "
            "the PACKAGE's own freeze-out (the n <-> p rates integrated, the free neutron not decaying since the step "
            "is below m_e) is the other helium target, observer/spacetime/test_freeze_out.py::"
            "test_nucleosynthesis_gives_the_light_elements: its n/p is larger, and so is its Y_p")


def test_the_textbook_freeze_out_gives_the_measured_helium_share_from_the_measured_step() -> None:
    """Guard: with the measured step m_n - m_p = 1.2933 MeV (CODATA 2022) the formula gives Y_p = 0.250, within two
    errors of Aver et al. (JCAP 03 (2021) 027) and of Fields et al. 2020 (0.2449 +- 0.0040): the formula holds."""
    y = _helium_share(codata.value("neutron-proton mass difference energy equivalent in MeV")[0])
    for key in ("aver21_yp", "fields20_yp_obs"):
        r = PB.row(key)
        assert abs(y - r.value) < SIGMAS * r.err_plus, (key, y)


@expected_failure(_the_miss_in_the_textbooks_freeze_out)
def test_the_helium_share_from_the_packages_neutron_step_is_avers() -> None:
    """Target: Y_p = 0.2453 +- 0.0034 (Aver et al., JCAP 03 (2021) 027) with the package's own neutron-proton step in
    the textbook freeze-out."""
    from physics.observer.particles import pdg_views
    y = _helium_share(pdg_views.row("neutron_proton_step").predicted)
    r = PB.row("aver21_yp")
    assert abs(y - r.value) < SIGMAS * r.err_plus, y


def _deuterium_temperature(b_d_mev: float) -> float:
    """eta^-1 exp(-B_d/T) = 1: T = B_d/ln(1/eta), eta the CMB's (Fields et al. 2020, Table IV)."""
    eta = PB.value("fields20_eta10_cmb") * 1e-10
    return b_d_mev / math.log(1 / eta)


def test_deuterium_survives_at_a_tenth_of_an_mev_from_the_measured_binding() -> None:
    """Guard: with the measured deuteron binding (IAEA, 2.2246 MeV) and eta = 6.104e-10, T = 0.105 MeV: the PDG's
    'T ~ 0.1 MeV' (review 24, Sect. 24.2) to its one digit."""
    t = _deuterium_temperature(iaea.binding(1, 1))
    assert round(t, 1) == PB.value("pdg24_bbn_deuterium_t"), t


@lru_cache(maxsize=None)
def _package_deuteron() -> float:
    """The deuteron's binding (MeV) from the package's own scale, kappa = m c^2 / the day (observer.nuclei.few_body.walk_scale,
    CRY-NEW-174), at run 2371's strength 7/8, in a ball of R2 = 400 (as test_few_body)."""
    from physics.observer.nuclei import few_body as F
    kappa, _ = F.walk_scale(F.nucleon_rest_energy())
    return F.gain(2, X_D_AT_THE_SCALE, 400) * kappa


@expected_failure("with the package's own scale (the day, m c^2/30) the deuteron binds 1.76 MeV against 2.2246, so "
                  "deuterium survives at 0.083 MeV, not 0.105; run 2371's 1.7 per cent used m c^2/24, a count match")
def test_deuterium_survives_where_the_packages_deuteron_says() -> None:
    """Target: the deuterium bottleneck from the package's own deuteron equals the one from the measured binding, to
    the precision eta's error allows (0.058 in 6.104 moves T by 4.5e-4 of itself)."""
    t_pkg = _deuterium_temperature(_package_deuteron())
    t_meas = _deuterium_temperature(iaea.binding(1, 1))
    eta = PB.row("fields20_eta10_cmb")
    tol = (eta.err_plus / eta.value) / math.log(1 / (eta.value * 1e-10))
    assert abs(t_pkg / t_meas - 1) < SIGMAS * tol, (t_pkg, t_meas)


@expected_failure("with the package's own scale (the day) the deuteron binds 1.76 MeV, 21 per cent below the IAEA's "
                  "2.2246 (run 2371's 1.7 per cent needs m c^2/24 and the strength 7/8, two count matches)")
def test_the_light_nuclei_come_from_the_package_with_no_measured_pin() -> None:
    """Target: the bindings of the deuteron, the triton and helium-3 (IAEA: 2.2246, 8.4818, 7.7180 MeV) from the
    package's own scale with no measured value pinned, each within 2 per cent (the deuteron first: fails fast)."""
    # tolerance: 0.02 (2%), matching finite-ball discretization step (~1-2% at R2=400, 50; IAEA error < 2e-7)
    assert abs(_package_deuteron() / iaea.binding(1, 1) - 1) < 0.02, _package_deuteron()
    from physics import config
    from physics.observer.nuclei import few_body as F
    from physics.observer.nuclei import spin_isospin
    m_n = F.nucleon_rest_energy()
    kappa, _ = F.walk_scale(m_n)
    x3 = X_D_AT_THE_SCALE * spin_isospin.pull_per_pair(3, 1) / spin_isospin.pull_per_pair(2, 1)
    bt = F.gain(3, x3, 50) * kappa
    light = F.light_per_unit(float(config.get("alpha_em")), m_n / kappa) * F.mean_inverse_distance(3, x3, 50) * kappa
    # tolerance: 0.02 (2%), matching finite-ball discretization step above
    assert abs(bt / iaea.binding(1, 2) - 1) < 0.02 and abs((bt - light) / iaea.binding(2, 1) - 1) < 0.02


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
