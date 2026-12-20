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


def test_closed_form_small_elements_and_newton_secular_match_direct() -> None:
    """Guard: closed-form symmetric 1x1/2x2/3x3 Gaussian elements match general _elements to 1e-13; self-element
    permutation symmetry <a|P a> == <a|P^-1 a> holds for the 3-cycles of S_3; safeguarded Newton-Secular
    _bordered_root matches _bordered_root_bisection to 1e-14 for k = 0, 1, 2."""
    import numpy as np
    from physics.observer.atoms import correlated as C
    rng = np.random.default_rng(2738)
    for n in (1, 2, 3):
        ra = rng.normal(size=(7, n, n))
        rb = rng.normal(size=(11, n, n))
        a = np.einsum("aij,akj->aik", ra, ra) + 0.5 * np.eye(n)
        b = np.einsum("bij,bkj->bik", rb, rb) + 0.5 * np.eye(n)
        s_ref, h_ref = C._elements(a[:, None], b[None, :], 3)
        s_new, h_new = C._elements_small(a[:, None], b[None, :], 3)
        assert np.allclose(s_new, s_ref, rtol=1e-13, atol=1e-14), (n, np.abs(s_new - s_ref).max())
        assert np.allclose(h_new, h_ref, rtol=1e-13, atol=1e-14), (n, np.abs(h_new - h_ref).max())
    # Self-element inverse permutation symmetry for S_3 3-cycles (1, 2, 0) and (2, 0, 1)
    r3 = rng.normal(size=(5, 3, 3))
    a3 = np.einsum("aij,akj->aik", r3, r3) + 0.5 * np.eye(3)
    p1 = np.zeros((3, 3))
    p2 = np.zeros((3, 3))
    for i, k in enumerate((1, 2, 0)):
        p1[i, k] = 1.0
    for i, k in enumerate((2, 0, 1)):
        p2[i, k] = 1.0
    s1, h1 = C._elements_small(a3, np.einsum("ji,ajk,kl->ail", p1, a3, p1), 3)
    s2, h2 = C._elements_small(a3, np.einsum("ji,ajk,kl->ail", p2, a3, p2), 3)
    assert np.allclose(s1, s2, rtol=1e-13, atol=1e-14)
    assert np.allclose(h1, h2, rtol=1e-13, atol=1e-14)
    # Safeguarded Newton-Secular vs bisection
    lam = np.array([-7.4, -6.2, -5.1, -3.9, -2.5])
    u = np.array([0.12, -0.08, 0.05, -0.03, 0.02])
    v = np.array([-0.7, 0.4, -0.25, 0.11, -0.06])
    s0, h0 = 1.0, -5.8
    for k in (0, 1, 2):
        e_bis = C._bordered_root_bisection(lam, u, v, s0, h0, k)
        e_new = C._bordered_root(lam, u, v, s0, h0, k)
        assert abs(e_new - e_bis) < 1e-14 * (1 + abs(e_bis)), (k, e_new, e_bis)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
