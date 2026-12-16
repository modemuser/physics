"""Ions and phonons: the gap run 2749 named, as targets (Tom, 16 Dec: "It sounds like a bunch of new tests that we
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


@expected_failure("no ion in the package: the nucleus with its closed core, its charge Z_v = Z - core and its mass M, "
                  "read from atoms and nuclei")
def test_an_ion_is_the_atoms_nucleus_and_closed_core() -> None:
    """For Na, Al, Pb: the valence Z_v (1, 3, 4) is Z minus the closed shells the package's atoms fill (atoms' ground
    terms are NIST's, run 2738), and the ion's mass is the nucleus's (AME/IAEA via physics.data)."""
    ions = _ions()
    assert [ions.valence(s) for s in ("Na", "Al", "Pb")] == [1, 3, 4]


@expected_failure("no phonon spectrum: the ions' vibration (the dynamical matrix of ions in the electron gas) is not "
                  "in the package; Kittel ch. 5 Table 1's Debye temperatures are not yet in physics.data")
def test_debye_temperatures_are_kittels() -> None:
    """Theta_D of Al 428 K, Pb 105 K, Nb 275 K, Cu 343 K, Na 158 K (Kittel ISSP 8th ed. ch. 5, Table 1), from the
    package's phonons within 10 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Al", "Pb", "Nb", "Cu", "Na"):
        assert abs(ions.debye_temperature(s) / solids.debye_temperature(s) - 1) < 0.10, s


@expected_failure("no sound speed from the ions: Bohm-Staver's v = sqrt(Z m/(3M)) v_F is borrowed in "
                  "observer.matter.thermo.superconductivity, not computed from the package's ions; measured longitudinal sound speeds "
                  "are not yet in physics.data")
def test_sound_speeds_are_measured() -> None:
    """The longitudinal sound speed of Na, Al, Pb (CRC Handbook, 'Elastic constants and sound speeds') from the
    package's ions and electron gas within 15 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Na", "Al", "Pb"):
        assert abs(ions.sound_speed(s) / solids.sound_speed(s) - 1) < 0.15, s


@expected_failure("no electron-phonon coupling of the package's own; McMillan's lambda (Al 0.43, Pb 1.55, Nb 1.04; "
                  "Allen and Dynes 1975) not yet in physics.data")
def test_the_coupling_lambda_is_mcmillans() -> None:
    """lambda = 2 int alpha^2F(w)/w dw from the package's phonons and electrons, against the tunnelling values
    (McMillan 1968; Allen and Dynes 1975) within 20 per cent."""
    ions, solids = _ions(), _solids()
    for s in ("Al", "Pb", "Nb"):
        assert abs(ions.electron_phonon_coupling(s) / solids.electron_phonon_coupling(s) - 1) < 0.20, s


@expected_failure("no isotope effect: T_c depends on the ions' mass only once the package has ions")
def test_the_isotope_effect() -> None:
    """T_c ~ M^(-a): a = 0.50 +- 0.03 for Hg, 0.47 +- 0.02 for Sn (Maxwell 1950; Reynolds et al. 1950; Kittel ch. 10),
    from the package's ions: the exponent within the measured error."""
    ions, solids = _ions(), _solids()
    for s in ("Hg", "Sn"):
        a, sa = solids.isotope_exponent(s)
        assert abs(ions.isotope_exponent(s) - a) <= sa, s


@expected_failure("no T_c of a metal from the package: the attraction and the cutoff come from the ions")
def test_critical_temperatures_from_the_ions() -> None:
    """T_c of Al, Pb, Nb from the package's own lambda and Debye cutoff (McMillan's formula, or the gap equation with
    the package's alpha^2F), against Kittel ch. 10 Table 3's E_g/(ratio k_B) (physics.data.superconductor_gaps)
    within 20 per cent."""
    from physics.data import superconductor_gaps as G
    ions = _ions()
    for s in ("Al", "Pb", "Nb"):
        assert abs(ions.critical_temperature(s) / G.critical_temperature(s) - 1) < 0.20, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
