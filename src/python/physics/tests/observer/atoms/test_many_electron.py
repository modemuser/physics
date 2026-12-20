"""Run 2738: many-electron atoms, the gate to any material (record ONE-467).

The targets come first, each a test that states it: lithium's first ionization (NIST ASD), the first ionization
energies and the shell closures H to Ca (NIST), the ground configurations and ground terms H to Ca (NIST's Ground
Shells and Ground Level). Ground-level J is tested at its source in test_spin_orbit.py::test_the_ground_levels_h_to_ca_are_nists.
Helium's targets (the published ground-state eigenvalue, the first ionization, the 1s2s split and levels) are the
correlated solver's own chapter, test_correlated.

The package's answer: the net's walkers in the limit alpha -> 0 (H_inf, observer.atoms.correlated) solved with explicitly
correlated Gaussians antisymmetrized by the modes' swap sign; heavier atoms by the exact-exchange field with
second-order correlation (observer.atoms.field); the ground term from the open subshell's electrons put in by the modes, their
repulsion diagonalized (observer.atoms.many_electron).

Tolerances: 1e-3 relative on lithium's measured energy (the package is nonrelativistic with a fixed nucleus; the
recoil, relativity and QED are smaller); 1 per cent on each ionization H to Ca (an exact nonrelativistic answer reaches
it).
"""
from __future__ import annotations

import sys

from physics.observer import si
from physics.data import nist
from physics.tests.targets import expected_failure, run_module

SLOW: list[str] = ["test_lithiums_first_ionization_is_nists"]   # lithium's 300 Gaussians: 1.5 minutes cold; CORE_SLOW=1

HARTREE_EV = si.convert(1, "E_h", "eV")
UP_TO_CA = range(1, 21)


# ------------------------------------------------------------------------------------------------ lithium
# helium's targets (ground state, ionization, 1s2s) are the correlated solver's chapter: test_correlated

def test_lithiums_first_ionization_is_nists() -> None:
    """Target (NIST ASD): lithium's first ionization energy 5.391715 eV, reached to 1e-3 relative."""
    from physics.observer.atoms import correlated
    ie = nist.ionization_energies(0)[3][1].x
    assert abs(correlated.ionization(3) / ie - 1) < 1e-3


# ------------------------------------------------------------------------------------------------ the table H to Ca

@expected_failure("run 2738: H, He, Li (correlated Gaussians) and O, Na, K are within 1 per cent; the exact-exchange "
                  "field with second order (observer.atoms.field.correlation) leaves 14 outside: Be +6.0, B +3.1, C +6.0, N +7.7, "
                  "F +2.4, Ne +3.5, Mg -2.3, Al +36.9, Si +10.0, P +9.5, S -1.1, Cl +2.6, Ar +4.8, Ca -1.6 per cent; "
                  "second order on the spherical average overshoots the open shells (Al's 3p: E2 -0.311 against the "
                  "ion's -0.212 E_h)")
def test_the_first_ionization_energies_h_to_ca_are_nists() -> None:
    """Target (NIST ASD): the first ionization energy of every element H to Ca, each reached to 1 per cent."""
    from physics.observer.atoms import many_electron
    ie = nist.ionization_energies(0)
    for z in reversed(UP_TO_CA):                                      # from Ca down: a miss is seen fast
        off = many_electron.first_ionization(z) / ie[z][1].x - 1
        assert abs(off) < 1e-2, (z, round(off, 4))


def test_the_shells_close_where_nists_ionizations_drop() -> None:
    """Target (NIST ASD): the shells close at Z = 2, 10, 18 below Ca, read where the measured first ionization drops by
    more than config's shell_drop (data.nist.closed_shells); the computed ionizations drop at the same Z.
    Pure numerics (59.0 s cold): correlated Gaussian solver for Z=1-3 plus HF/MP2 across open-shell Z=4-20 (down from 179.2 s)."""
    from physics.observer.atoms import many_electron
    measured = [z for z in nist.closed_shells() if z + 1 in UP_TO_CA]
    assert measured == [2, 10, 18]
    assert many_electron.closures(max(UP_TO_CA)) == measured


def test_the_ground_configurations_h_to_ca_are_nists() -> None:
    """Target (NIST ASD, Ground Shells): the configuration of every element H to Ca, as the screened field fills it."""
    from physics.observer.atoms import valence
    assert all(valence.built_configuration(z) == valence.measured_configuration(z) for z in UP_TO_CA)


# ------------------------------------------------------------------------------------------------ Hund's rules

def test_the_ground_terms_h_to_ca_are_nists() -> None:
    """Target (NIST ASD, Ground Level): the ground term 2S+1 L of every element H to Ca (including C 3P, N 4S, O 3P)."""
    from physics.observer.atoms import many_electron, spin_orbit as so
    assert [nist.ground_level(z)[0] for z in (6, 7, 8)] == ["3P", "4S", "3P"]
    assert {z: many_electron.ground_term(z) for z in UP_TO_CA} == {z: nist.ground_level(z)[0] for z in UP_TO_CA}
    assert all(many_electron.ground_level(z) == so.ground_level(z) for z in (6, 7, 8))


# ------------------------------------------------------------------------------------------------ guards

def test_the_term_solver_reads_good_spin_and_orbital_momentum() -> None:
    """Guard: the open p shell's lowest Coulomb states are eigenstates of S^2 and L^2; p^2 has the three terms 3P, 1D,
    1S with the published Slater-Condon spacing E(1D) - E(3P) : E(1S) - E(1D) = 6 : 9 (Condon and Shortley)."""
    from physics.observer.atoms import many_electron
    terms = many_electron.terms(1, 2, f_k={0: 0.0, 2: 1.0})
    names = [t for t, _ in terms]
    assert names == ["3P", "1D", "1S"], names
    e = [x for _, x in terms]
    assert abs((e[1] - e[0]) * 9 - (e[2] - e[1]) * 6) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
