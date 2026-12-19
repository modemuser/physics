"""Cosmology's measured values as targets (run 2755, the Answers page's low-hanging experiments, 16 Dec 2026).

The TARGETS, each with its source (physics.data.published):
  1. space is flat: Omega_K = 0.0007 +- 0.0019 (Planck 2018 VI, Eq. 47b), from the package's expansion law;
  2. the matter dipole: the quasars' number-count dipole, 0.01554 (Secrest et al. 2021), against ~0.007 expected
     from the CMB's motion through Ellis and Baldwin's formula; the package reads the CMB dipole as motion
     (observer.matter.thermo.moving, CRY-NEW-505) and must give the quasars' amplitude;
  3. Sakharov's first step on the chronons: from the CP-even source, the CP-breaking radiation of a pair (CRY-NEW-545)
     moves baryon number (a guard for the matter excess, eta_10 = 6.104 +- 0.058, Fields et al. 2020);
  4. the rows the cosmology tests wait for are in physics.data (Planck's w0 and Omega_K, BICEP/Keck's r, de Salas's
     reheating bound, SH0ES's H0, DESI DR2's w0 wa and sum of masses, the observed abundances): a guard.
Run: PYTHONPATH=src/python python -m physics.tests.observer.spacetime.test_cosmology_bounds
"""
from __future__ import annotations

from physics.data import published as PB
from physics.tests.targets import expected_failure, run_module


@expected_failure("no expansion law in the package (spacetime.friedmann does not exist): Omega_K is not computed")
def test_space_is_flat_as_plancks() -> None:
    """Target: Omega_K = 0.0007 +- 0.0019 (Planck 2018 VI, A&A 641, A6, Sect. 7.3, Eq. 47b, TT,TE,EE+lowE+lensing+BAO),
    from the package's expansion law, within two errors."""
    from physics.observer.spacetime import friedmann
    r = PB.row("planck18_omega_k")
    assert abs(friedmann.omega_k() - r.value) < 2 * r.err_plus


@expected_failure("the package reads the dipole as motion only (observer.matter.thermo.moving) and has no count of distant sources: "
                  "the kinematic reading gives about 0.007 (Secrest et al.), the quasars show 0.01554, 4.9 sigma more")
def test_the_quasar_dipole_is_the_packages() -> None:
    """Target: the quasar number-count dipole D = 0.01554 (Secrest et al., ApJL 908, L51, 2021, Sect. 4), from the
    package's lens and its count of sources, against the ~0.007 that the CMB's velocity gives in Ellis and Baldwin's
    formula with the sample's mean spectral index 1.26."""
    from physics.observer.matter.thermo import moving
    d = moving.number_count_dipole(PB.value("secrest21_alpha_mean"))
    # tolerance: 0.1 (10%, ~1 sigma: Secrest et al. 2021 find 0.01554 at 4.9 sigma above ~0.007; published.csv has no err_plus)
    assert abs(d / PB.value("secrest21_quasar_dipole") - 1) < 0.1, d


@expected_failure("no function counts baryon number over a run of the chronons with the radiating meeting: whether B moves "
                  "from the CP-even source when radiation breaks CP is not computed")
def test_radiation_moves_baryon_number_from_the_even_source() -> None:
    """Target (Sakharov 1967, the first step toward eta_10 = 6.104 +- 0.058, Fields et al. 2020, Table IV): from the
    CP-even source, with the meeting that radiates a pair into two headings (CP broken, CRY-NEW-545), baryon number
    leaves zero."""
    from physics.modem.screen import chronons as chronons
    assert chronons.baryon_number_after_radiation(ticks=60) != 0
    assert PB.value("fields20_eta10_cmb") > 0


def test_the_rows_the_cosmology_targets_read_are_in_the_data() -> None:
    """Guard: every row the waiting cosmology tests name is in physics.data.published with a reference carrying a doi
    or the PDG's edition."""
    for key in ("planck18_w0", "planck18_omega_k", "planck18_n_eff", "bk18_r", "desalas_t_rh_bbn", "riess22_h0",
                "desi_dr2_sum_mnu", "desi_dr2_w0_desy5", "desi_dr2_wa_desy5", "fields20_yp_obs", "fields20_dh_obs",
                "fields20_li7h_obs", "fields20_li7h_bbn", "aver21_yp", "secrest21_quasar_dipole"):
        r = PB.row(key)
        assert "doi:" in r.reference or "PDG" in r.reference, key
    assert PB.limit("bk18_r") > 0 and PB.limit("desalas_t_rh_bbn") > 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
