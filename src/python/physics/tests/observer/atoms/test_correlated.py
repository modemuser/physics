"""Helium from the net's walkers in the limit alpha -> 0: the correlated-Gaussian solver's chapter (run 2738).

The targets come first, each a test that states it and its source:
    (a) helium's ground state, the published nonrelativistic eigenvalue -2.903724377 E_h (Aznabaev, Bekbaev and
        Korobov 2018; Drake et al. 2002; Pekeris 1959 first to -2.90372), to 1e-5 E_h
                                                               test_heliums_ground_state_is_the_published_eigenvalue
    (b) helium's first ionization energy, 24.587389 eV (NIST ASD), to 1e-3 relative
                                                               test_heliums_first_ionization_is_nists
    (c) helium's 1s2s singlet-triplet split, 6421.4659 cm^-1 (NIST ASD, He I), to 1e-3 relative
                                                               test_heliums_1s2s_singlet_triplet_split_is_nists
    (d) helium's 2 3S and 2 1S eigenvalues (Aznabaev, Bekbaev and Korobov 2018), to 1e-4 E_h
                                                               test_heliums_1s2s_levels_are_the_published_eigenvalues
Guards: the one-electron ion has -Z^2/2 exactly; the solver's permutation signs are the modes'.

The package's answer: H_inf (observer.atoms.correlated), the walkers' continuum limit, solved with explicitly
correlated Gaussians antisymmetrized by the modes' swap sign; the basis is config 'ecg_basis' (functions per electron
count, trials, widths, seed, sweeps). These targets are what that setting is read for: a smaller basis leaves helium's
ground state about 3e-3 E_h high (run 2795: -2.90070 against -2.90372).

Lithium's first ionization (300 Gaussians, 1.5 minutes cold) and the table H to Ca stay in test_many_electron.
Tolerances: 1e-5 E_h on helium's eigenvalue (the same Hamiltonian as the published one); 1e-3 relative on helium's
measured energies (the package is nonrelativistic with a fixed nucleus: the recoil m_e/M is 1.4e-4 for helium,
relativity and QED smaller).
"""
from __future__ import annotations

import sys

from physics.observer import si
from physics.data import aznabaev2018, nist
from physics.tests.targets import run_module

CM_HARTREE = si.convert(1, "cm^-1", "E_h")


# ------------------------------------------------------------------------------------------------ targets

def test_heliums_ground_state_is_the_published_eigenvalue() -> None:
    """(a) Target (Aznabaev, Bekbaev, Korobov 2018; Drake et al. 2002; Pekeris 1959 first to -2.90372): helium's ground
    state -2.903724377 E_h, reached by the package's H_inf to 1e-5 E_h."""
    from physics.observer.atoms import correlated
    assert abs(correlated.ground(2, 2) - aznabaev2018.energy("1 1S")) < 1e-5


def test_heliums_first_ionization_is_nists() -> None:
    """(b) Target (NIST ASD): helium's first ionization energy 24.587389 eV, reached to 1e-3 relative."""
    from physics.observer.atoms import correlated
    ie = nist.ionization_energies(0)[2][1].x
    assert abs(correlated.ionization(2) / ie - 1) < 1e-3


def test_heliums_1s2s_singlet_triplet_split_is_nists() -> None:
    """(c) Target (NIST ASD, He I): E(1s2s 1S0) - E(1s2s 3S1) = 6421.4659 cm^-1 = 0.0292584 E_h (the quantity of run
    2264's 0.0689 against 0.05855 R_H), reached to 1e-3 relative."""
    from physics.observer.atoms import correlated
    split = (nist.level("He I", "1s.2s", "0").x - nist.level("He I", "1s.2s", "1").x) * CM_HARTREE
    triplet, singlet = correlated.helium_1s2s()
    assert abs((singlet - triplet) / split - 1) < 1e-3


def test_heliums_1s2s_levels_are_the_published_eigenvalues() -> None:
    """(d) Target (Aznabaev, Bekbaev, Korobov 2018): 2 3S -2.175229378 and 2 1S -2.145974046 E_h, to 1e-4 E_h."""
    from physics.observer.atoms import correlated
    triplet, singlet = correlated.helium_1s2s()
    assert abs(triplet - aznabaev2018.energy("2 3S")) < 1e-4
    assert abs(singlet - aznabaev2018.energy("2 1S")) < 1e-4


# ------------------------------------------------------------------------------------------------ guards

def test_the_correlated_solver_gives_the_one_electron_ion_exactly() -> None:
    """Guard: one electron of H_inf at charge Z has -Z^2/2 (the hydrogen-like ground), to 1e-6 E_h."""
    from physics.observer.atoms import correlated
    for z in (1, 2, 3):
        assert abs(correlated.ground(z, 1) + z * z / 2) < 1e-6, z


def test_the_swap_sign_comes_from_the_modes() -> None:
    """Guard: the solver's sign of each permutation of the electrons is the modes' amplitude for it (fermions), and the
    spatial swap sign of two electrons is +1 in the singlet, -1 in the triplet (fermions.space_sign)."""
    from physics.observer.atoms import correlated
    from physics.observer.quantum import fermions
    assert correlated.permutation_signs(3) == {(0, 1, 2): 1, (0, 2, 1): -1, (1, 0, 2): -1, (1, 2, 0): 1,
                                                (2, 0, 1): 1, (2, 1, 0): -1}
    assert correlated.space_sign(0) == fermions.space_sign("singlet") == 1
    assert correlated.space_sign(2) == fermions.space_sign("triplet") == -1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
