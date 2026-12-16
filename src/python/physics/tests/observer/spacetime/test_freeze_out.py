"""Freeze-out: bodies are made by meetings, but not every meeting makes a body (Tom's side chat, 16 Dec).

Tom: "bodies are made by meeting only, but not every meeting makes a body ... at the beginning ... all the chronons
constantly meet each other ... after a few minutes there's so many places that the chronons meet each other less, and
fewer bodies are created ... then ... when they meet, they're just light. Like it is nowadays."

The rule to put in the package (physics.observer.spacetime.freeze_out): a kind of meeting goes on while its rate per chronon,
Gamma = n sigma v, exceeds the rate at which places are made, H; when Gamma < H it freezes. (Not spacetime/freeze,
which is light at the clock's stop.) The abundances themselves are also tests/established H_187 (physics.observer.spacetime.bbn).
"""
from __future__ import annotations

from physics.data import planck
from physics.tests.targets import expected_failure, run_module


def _fo():
    from physics.observer.spacetime import freeze_out  # type: ignore[attr-defined]
    return freeze_out


@expected_failure("no meeting rate against the rate of places made: the weak meetings' freeze-out (Gamma = H near "
                  "T ~ 0.8 MeV, t ~ 1 s) is not in the package")
def test_the_weak_meetings_freeze_at_about_a_second() -> None:
    """Weinberg, Cosmology (2008) ch. 3.1; Kolb and Turner (1990) ch. 4: the n <-> p meetings freeze at T_f ~ 0.8 MeV,
    t ~ 1 s, n/p = exp(-Q/T_f) ~ 1/6, decaying to ~ 1/7 by the start of nucleosynthesis; the package's freeze time
    within a factor 2 and n/p at the start of nucleosynthesis within 10 per cent of 1/7."""
    fo = _fo()
    assert 0.5 < fo.weak_freeze_out_seconds() < 2.0
    assert abs(fo.neutron_to_proton_at_nucleosynthesis() * 7 - 1) < 0.10


@expected_failure("no helium or deuterium from freezing meetings; Y_p and D/H (Fields et al. 2020 table) are not yet "
                  "rows of physics.data.fields2020_bbn")
def test_nucleosynthesis_gives_the_light_elements() -> None:
    """Fields, Olive, Yeh, Young (JCAP 03 (2020) 010): Y_p = 0.245 +- 0.003, D/H = (2.55 +- 0.03)e-5, from the package's
    meetings at 3 to 20 minutes, within two sigma."""
    from physics.data import fields2020_bbn as F
    fo = _fo()
    for q, got in (("Y_p", fo.helium_mass_fraction()), ("D/H", fo.deuterium_to_hydrogen())):
        v, sp, sm = F.bbn(q)
        assert abs(got - v) <= 2 * max(sp, sm), q


@expected_failure("no eta: nearly every pair annihilated to light leaves 6.1e-10 baryons per photon; the remainder needs "
                  "CP violation: CP is exact for every meeting built from E8's reflections (CRY-NEW-513) and breaks only where a "
                  "pair radiates on E12's chronons (CRY-NEW-545), which no test yet ties to baryon number (the thirds' "
                  "hand is parity, not CP); "
                  "Fields et al.'s eta_10 is not yet a row of physics.data.fields2020_bbn")
def test_the_baryons_per_photon() -> None:
    """eta = n_b/n_gamma = 6.1e-10 (Fields et al. 2020, eta_10 = 6.09 +- 0.06, from Planck's omega_b); the package's eta
    from meetings that freeze on E12's chronons, where radiation breaks CP (CRY-NEW-545), within two sigma."""
    from physics.data import fields2020_bbn as F
    eta = _fo().baryons_per_photon()
    v, sp, sm = F.bbn("eta_10")
    assert abs(eta * 1e10 - v) <= 2 * max(sp, sm)


@expected_failure("light's last meeting with matter (recombination, Gamma_Thomson = H) is not computed from meetings")
def test_light_decouples_at_planck_z_star() -> None:
    """Planck 2018 table 2: z_* = 1089.9 +- 0.2; the package's decoupling redshift within 1 per cent."""
    z, _, _ = planck.table2("z_star")
    assert abs(_fo().decoupling_redshift() / z - 1) < 0.01


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
