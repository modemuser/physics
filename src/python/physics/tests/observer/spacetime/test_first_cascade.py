"""The first cascade: from one chronon to a universe, and reheating (the owner's side chat, 16 Dec).

The owner: "We started with nothing ... the first distinction ... only one chronon. So it needs kind of to cascade to create
something out of nothing. Otherwise, we have no universe."

The picture to test (physics.observer.spacetime.cascade): energy per place stays constant while places multiply, so the total
grows while E_matter + E_gravity = 0 (Guth's free lunch): inflation. Then reheating: the places' energy is turned into
bodies once, at the start ("places turn into bodies" belongs here, not today: today it is ruled out by a steady state and
the proton's lifetime > 1e34 yr). Inflation and dark energy are one mechanism with two values of the energy per place:
a large e0 early, converted to bodies, and today's tiny e, never converted (tests/observer/spacetime/test_dark_energy.py).
Against it, on the record: the stack's own growth is a pure boost that changes no distance between places, so it is
not inflation (CRY-583), and CRY-1572's 140 e-folds come from one constant-rate line that never ends. The cascade of
places must be a different growth: places made by meetings, not frames stacked.
"""
from __future__ import annotations

import math

from physics.data import planck
from physics.math import alphabet
from physics.observer import si
from physics.tests.targets import expected_failure, run_module


def _cascade():
    from physics.observer.spacetime import cascade  # type: ignore[attr-defined]
    return cascade


@expected_failure("no cascade of places in the package: the number of e-folds from one chronon is not computed")
def test_about_sixty_e_folds() -> None:
    """Flatness and the horizon need N >= ~ 60 e-folds (Guth 1981; Liddle and Lyth 2000 ch. 3); the package's count of
    doublings from the first distinction, as e-folds, between 50 and 70."""
    # tolerance: [50, 70] e-folds, standard horizon/flatness range across allowed reheating histories (Liddle & Lyth 2000 ch. 3; not yet in physics.data)
    assert 50 <= _cascade().e_folds() <= 70


@expected_failure("no spectrum of the cascade's fluctuations: n_s is not computed")
def test_the_spectral_index_is_plancks() -> None:
    """Planck 2018 table 2: n_s = 0.9665 +- 0.0038; the package's tilt within two sigma."""
    ns, sp, sm = planck.table2("n_s")
    assert abs(_cascade().spectral_index() - ns) <= 2 * max(sp, sm)


@expected_failure("no tensor-to-scalar ratio; BICEP/Keck 2021's r < 0.036 (95 per cent) is not yet a row of physics.data")
def test_the_tensor_ratio_is_below_bicep_keck() -> None:
    """BICEP/Keck (PRL 127, 151301 (2021)): r_0.05 < 0.036 at 95 per cent; the package's r below it."""
    from physics.data import bicep_keck  # type: ignore[attr-defined]
    assert _cascade().tensor_to_scalar() < bicep_keck.r_upper_95()


@expected_failure("no reheating: the conversion of the places' early energy into bodies, and its temperature, are not "
                  "in the package; the measured floor (de Salas et al. 2015) is not yet a row of physics.data")
def test_reheating_is_above_nucleosynthesis() -> None:
    """The reheating temperature must lie above a few MeV so that the weak meetings and nucleosynthesis happen as
    measured (Kawasaki, Kohri and Sugiyama 1999; de Salas et al. 2015: T_RH > 4.7 MeV); the package's T_RH above it."""
    from physics.data import reheating  # type: ignore[attr-defined]
    assert _cascade().reheating_temperature_mev() > reheating.floor_mev()


@expected_failure("the early and late energies per place are not read from one ladder at two rungs")
def test_one_ladder_two_rungs() -> None:
    """Inflation's e0 and today's dark energy per place come from the same ladder at two rungs the structure counts,
    each against its target (e0 from n_s and the amplitude A_s, Planck 2018; today's from rho_Lambda)."""
    c = _cascade()
    ns, sns_p, sns_m = planck.table2("n_s")
    as9, sas_p, sas_m = planck.table2("10^9A_s")
    ol, _, _ = planck.table2("Omega_Lambda")
    G, cl, hbar = si.value("G"), si.value("c"), si.value("hbar")
    rho_lambda = ol * 3 * planck.hubble() ** 2 * cl ** 2 / (4 * alphabet.turn() * G)
    rho_planck = cl ** 7 / (hbar * G ** 2)
    rho_target = rho_lambda / rho_planck
    assert c.early_rung() != c.late_rung()
    assert abs(c.spectral_index() - ns) <= 2 * max(sns_p, sns_m)
    assert abs(c.scalar_amplitude() - as9 * 1e-9) <= 2 * max(sas_p, sas_m) * 1e-9
    assert abs(math.log(c.late_density_in_planck_units() / rho_target)) < math.log(1.1)


@expected_failure("the heat death: whether the count of states grows with the places or is capped by the horizon is "
                  "not computed; target the de Sitter entropy S = 3 pi c^3/(G hbar Lambda)")
def test_the_late_entropy_is_de_sitters() -> None:
    """Gibbons and Hawking (1977): a chronons dominated by a constant energy per place ends with the horizon's entropy
    S = 3 pi c^3/(G hbar Lambda) = pi c^5/(G hbar Omega_Lambda H0^2) ~ 3.3e122 k_B; the package's cap within 10 per cent.
    (Constant energy per place gives w = -1 exactly, so no Big Rip, which needs w < -1.)"""
    ol, _, _ = planck.table2("Omega_Lambda")
    G, cl, hbar = si.value("G"), si.value("c"), si.value("hbar")
    lam = 3 * ol * planck.hubble() ** 2 / cl ** 2
    s_ds = 3 * alphabet.half_turn() * cl ** 3 / (G * hbar * lam)
    assert abs(_cascade().entropy_cap() / s_ds - 1) < 0.1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
