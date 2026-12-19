"""Ions and phonons: the gap run 2749 named, as targets (the owner, 16 Dec: "It sounds like a bunch of new tests that we
need. And dictionary definitions.").

Run 2749 reached BCS's universal numbers but none of the metals' own: the package has no ions, so no phonon spectrum,
no attraction strength and no cutoff of its own. These are the measured tables that the ions must reach, each from its
source; the physics goes in the package (the ion on the atom's nucleus and closed shells; the phonon on the ions'
vibration), and the names in the dictionary's solid layer (tests/observer/test_dictionary.py::test_entry_the_solids_layer).
The data rows marked below are not yet in physics.data: the run that turns these green fetches them from the source.
"""
from __future__ import annotations

from physics.tests.targets import expected_failure, run_module


def _ions():
    from physics.observer.matter.thermo import ions  # type: ignore[attr-defined]
    return ions


def _solids():
    from physics.data import solids  # type: ignore[attr-defined]
    return solids


def test_an_ion_is_the_atoms_nucleus_and_closed_core() -> None:
    """For Na, Al, Pb: the valence Z_v is Z minus the closed inner shells the package's atoms fill, matching the
    outermost-shell electron count of NIST's measured ground configurations (run 2738; ion masses are tested below)."""
    from physics.data import iaea
    from physics.observer.atoms import valence as atom_valence
    ions = _ions()
    for s in ("Na", "Al", "Pb"):
        z = iaea.element_z(s)
        cfg = atom_valence.measured_configuration(z)
        n_max = max(int(lvl[:-1]) for lvl in cfg)
        zv_nist = sum(k for lvl, k in cfg.items() if int(lvl[:-1]) == n_max)
        assert ions.valence(s) == zv_nist, (s, ions.valence(s), zv_nist)
        assert ions.core_electrons(s) == z - zv_nist, s


@expected_failure("Bohm-Staver longitudinal c_L + Ewald Coulomb shear c_T gives Theta_D = 182.3 K (Na, +15%), 757.1 K "
                  "(Al, +77%), 263.9 K (Pb, +151%), 644.8 K (Nb, +134%), 2095.4 K (Cu, +511% at built Z_v=11; 199.2 K "
                  "at NIST Z_v=1): point-ion jellium lacks ion-core pseudopotentials, d-band screening, and the crystal's dynamical matrix")
def test_debye_temperatures_are_kittels() -> None:
    """Theta_D of Al 428 K, Pb 105 K, Nb 275 K, Cu 343 K, Na 158 K (Kittel ISSP 8th ed. ch. 5, Table 1), from the
    package's phonons within 10 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Al", "Pb", "Nb", "Cu", "Na"):
        assert abs(ions.debye_temperature(s) / solids.debye_temperature(s) - 1) < 0.10, s  # tolerance: 10% covers isotropic Debye averaging and calorimetric-vs-elastic Theta_D variation (Kittel Table 1 gives no errors)


@expected_failure("Bohm-Staver gives Na 3011 m/s vs CRC 3200 (-5.9%, within 15%), but overshoots Al (9128 vs 6420, "
                  "+42%) and Pb (3426 vs 2160, +59%): point-ion jellium lacks ion-core pseudopotential repulsion and "
                  "local-field screening")
def test_sound_speeds_are_measured() -> None:
    """The longitudinal sound speed of Na, Al, Pb (CRC Handbook, 'Elastic constants and sound speeds') from the
    package's ions and electron gas within 15 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Na", "Al", "Pb"):
        assert abs(ions.sound_speed(s) / solids.sound_speed(s) - 1) < 0.15, s  # tolerance: 15% covers crystal-orientation and annealed/rolled sample spread in CRC longitudinal sound speeds (Na -5.9% passes; Al +42%, Pb +59% fail)


@expected_failure("Thomas-Fermi jellium gives lambda = 0.234 (Al vs 0.43), 0.246 (Pb vs 1.55), 0.219 (Nb vs 1.04): "
                  "point-ion jellium omits Umklapp scattering, ion-core pseudopotentials, phonon softening in Pb, and "
                  "d-band DOS in Nb")
def test_the_coupling_lambda_is_mcmillans() -> None:
    """lambda = 2 int alpha^2F(w)/w dw from the package's phonons and electrons, against the tunnelling values
    (McMillan 1968; Allen and Dynes 1975) within 20 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Al", "Pb", "Nb"):
        assert abs(ions.electron_phonon_coupling(s) / solids.electron_phonon_coupling(s) - 1) < 0.20, s  # tolerance: 20% covers tunneling-inversion mu* model dependence in McMillan (1968) / Allen & Dynes (1975) lambda


@expected_failure("from the package's ions alone (M in Bohm-Staver/Ewald Theta_D, BCS T_c, mu* = 0), alpha = 0.500: "
                  "reaches Hg (0.50 +- 0.03) but misses Sn (0.47 +- 0.02) by 0.01 outside error because mu* is not "
                  "coupled to a real lambda (with McMillan's lambda and mu*, alpha = 0.484 and 0.450)")
def test_the_isotope_effect() -> None:
    """T_c ~ M^(-a): a = 0.50 +- 0.03 for Hg, 0.47 +- 0.02 for Sn (Maxwell 1950; Reynolds et al. 1950; Kittel ch. 10),
    from the package's ions: the exponent within the measured error."""
    ions, solids = _ions(), _solids()
    for s in ("Hg", "Sn"):
        a, sa = solids.isotope_exponent(s)
        assert abs(ions.isotope_exponent(s) - a) <= sa, s


@expected_failure("pure jellium (lambda_jellium, Bohm-Staver/Ewald Theta_D, Morel-Anderson mu*) gives T_c = 0.006 K "
                  "(Al vs 1.20), 0.010 K (Pb vs 7.23), 0.004 K (Nb vs 9.31): jellium lambda ~ 0.22-0.25 is too small "
                  "without Umklapp, pseudopotentials, and real phonon omega_ln")
def test_critical_temperatures_from_the_ions() -> None:
    """T_c of Al, Pb, Nb from the package's own lambda and Debye cutoff (McMillan's formula, or the gap equation with
    the package's alpha^2F), against Kittel ch. 10 Table 3's E_g/(ratio k_B) (physics.data.superconductor_gaps)
    within 20 per cent."""
    from physics.data import superconductor_gaps as G
    ions = _ions()
    for s in ("Al", "Pb", "Nb"):
        assert abs(ions.critical_temperature(s) / G.critical_temperature(s) - 1) < 0.20, s  # tolerance: 20% matches McMillan (1968) Tc formula accuracy relative to full Eliashberg inversion (especially at strong coupling)


def test_ion_mass_is_iaea_nuclear_plus_core_electrons() -> None:
    """Ion mass of Na, Al, Pb from IAEA isotopic abundances and AME masses less the valence electrons."""
    from physics.data import codata
    ions = _ions()
    u = codata.value("atomic mass constant")[0]
    m_e = codata.value("electron mass")[0]
    assert abs(ions.ion_mass("Na") - (22.99 * u - 1 * m_e)) < 5e-3 * u  # tolerance: half-ULP (5e-3 u) of 4-digit IUPAC atomic weight 22.99; not yet in physics.data
    assert abs(ions.ion_mass("Al") - (26.98 * u - 3 * m_e)) < 5e-3 * u  # tolerance: half-ULP (5e-3 u) of 4-digit IUPAC atomic weight 26.98; not yet in physics.data
    assert abs(ions.ion_mass("Pb") - (207.2 * u - 4 * m_e)) < 0.05 * u  # tolerance: half-ULP (0.05 u) of 1-decimal IUPAC atomic weight 207.2 (natural isotopic spread); not yet in physics.data


def test_bohm_staver_reaches_sodium_sound_speed() -> None:
    """Bohm-Staver sound speed from the package's Na ion and Kittel's density agrees with CRC's 3200 m/s within 15 per cent."""
    ions, solids = _ions(), _solids()
    assert abs(ions.sound_speed("Na") / solids.sound_speed("Na") - 1) < 0.15


def test_allen_dynes_and_mcmillan_formulas_on_published_parameters() -> None:
    """Allen-Dynes T_c and McMillan isotope exponent formulas evaluated on published (lambda, omega_ln, omega_2, mu*)
    reproduce T_c of Pb, Sn, Hg, Al within 20 per cent and the isotope exponents of Hg and Sn within their errors."""
    from physics.data import superconductor_gaps as G
    ions, solids = _ions(), _solids()
    for s in ("Pb", "Sn", "Hg", "Al"):
        tc = ions.allen_dynes_tc(
            solids.electron_phonon_coupling(s),
            solids.omega_ln(s),
            solids.omega_2(s),
            solids.mu_star(s),
        )
        assert abs(tc / G.critical_temperature(s) - 1) < 0.20, (s, tc)  # tolerance: 20% covers Allen & Dynes (1975) fit-formula accuracy across weak-to-strong coupling (~11% on Al) and 2-3 digit rounding of tabulated parameters
    for s in ("Hg", "Sn"):
        a, sa = solids.isotope_exponent(s)
        got = ions.mcmillan_isotope_exponent(solids.electron_phonon_coupling(s), solids.mu_star(s))
        assert abs(got - a) <= sa, (s, got, a, sa)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
