"""Run 2741: spin-orbit coupling from the package's Dirac; Hund's third rule; the fine structure (record CRY-NEW-537).

The targets come first, each a test that states it:
  hydrogen's 2P3/2 - 2P1/2 (NIST ASD, H I), already reached by the package's levels (CRY-NEW-444: the lens is Dirac's
  levels to all orders, tests/observer/atoms/test_binding.py), read here as the one row the run names;
  the Foldy-Wouthuysen reduction of the package's Dirac to Pauli's two components with the Breit-Pauli coefficients
  (Bjorken and Drell 1964, sec. 4.3; Bethe and Salpeter 1957, sec. 12 and 13), and with them Dirac's alpha^4 levels;
  Hund's third rule on carbon, nitrogen and oxygen and the J of every ground level H to Ca (NIST Ground Level);
  Lande's interval rule in carbon's 3P (NIST C I); the sodium D doublet (NIST Na I) and helium's 2 3P fine structure
  (NIST He I; the published theory Drake 2006, Springer Handbook of Atomic, Molecular and Optical Physics, ch. 11, and
  Pachucki and Yerokhin 2010) as stretch targets.

The package's answer: physics.observer.atoms.spin_orbit. The two-body Breit-Pauli terms (spin-other-orbit, spin-spin) are not
in the package: the many-electron spin-orbit term is the one-body sum_i zeta(r_i) l_i.s_i in the atom's own field.
"""
from __future__ import annotations

import os
import sys
from fractions import Fraction

import numpy as np

from physics.observer import si
from physics.data import nist
from physics.tests.targets import expected_failure, run_module

UP_TO_CA = range(1, 21)
CM_HARTREE = si.convert(1, "cm^-1", "E_h")


def _have(spectrum: str) -> None:
    """The NIST table of a spectrum is in physics.data (registry/data/nist_levels_<spectrum>.csv)."""
    path = os.path.join(nist.DATA, "nist_levels_" + spectrum.replace(" ", "_") + ".csv")
    assert os.path.exists(path), f"NIST's {spectrum} table is not in physics.data (fetch_nist_atoms.py, when a new table is approved)"


# ------------------------------------------------------------------------------------------------ hydrogen

def test_hydrogens_2p_fine_structure_is_nists() -> None:
    """Target (NIST ASD, H I): 2P3/2 - 2P1/2 = 0.365871 cm^-1 (10.969 GHz), from the package's levels (the lens, Dirac's
    levels through the projection, and what the lens leaves out: observer.atoms.transitions.level_energy), within NIST's error
    of the two levels added in quadrature. The lens is Dirac's E(n, j) to every order (test_binding, CRY-NEW-444)."""
    from physics.observer.atoms import transitions
    a, b = nist.level("H I", "2p", "3/2"), nist.level("H I", "2p", "1/2")
    measured, err = a.x - b.x, float(np.hypot(a.s, b.s))
    split = si.convert(transitions.level_energy("2P3/2", "H") - transitions.level_energy("2P1/2", "H"), "eV", "cm^-1")
    assert abs(split - measured) <= err, (split, measured, err)


# ------------------------------------------------------------------------------------------------ the package's Dirac

def test_guard_the_dirac_pocket_has_the_walks_dispersion() -> None:
    """Guard: the package's Dirac (the walk's Weyl step and its mirror, coupled by the mass meeting) has the dispersion
    of the walk's mass tick near k = 0: among mass_tick(k, m)'s phases is arccos(cos m prod cos(k_a/2)), and the
    Dirac pocket's E(k) = sqrt(m^2 + c^2 k^2), c = 1/2, agrees with it to relative O(k^2, m^2) (1e-4 here)."""
    from physics.observer.atoms import spin_orbit as so
    from physics.observer.quantum import walk
    m, k = 0.01, np.array([0.004, -0.007, 0.011])
    phases = np.abs(np.angle(np.linalg.eigvals(walk.mass_tick(k, m))))
    tick = np.arccos(np.cos(m) * np.prod(np.cos(k / 2)))
    assert np.min(np.abs(phases - tick)) < 1e-12
    e = np.linalg.eigvalsh(so.dirac_hamiltonian(k, m))
    assert abs(so.light_speed() - 0.5) < 1e-9
    assert np.allclose(e, [-tick, -tick, tick, tick], rtol=1e-4, atol=0), (e, tick)


def test_guard_the_dirac_generators_obey_cliffords_algebra() -> None:
    """Guard: {A_a, A_b} = 2 c^2 delta_ab, {A_a, B} = 0, B^2 = 1; the rest spinors (B = +1) carry Pauli's algebra
    sigma_a sigma_b = delta_ab + i eps_abc sigma_c with sigma_a = -(i / (2 c^2)) eps_abc A_b A_c."""
    from physics.math import alphabet
    from physics.observer.atoms import spin_orbit as so
    A, B, c = so.dirac_generators()
    I4 = np.eye(4)
    for a in range(3):
        assert np.allclose(A[a] @ B + B @ A[a], 0, atol=1e-9)
        for b in range(3):
            assert np.allclose(A[a] @ A[b] + A[b] @ A[a], 2 * c * c * (a == b) * I4, atol=1e-9)
    assert np.allclose(B @ B, I4, atol=1e-12)
    s = so.rest_spin()
    i = alphabet.i()
    eps = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}
    for a in range(3):
        for b in range(3):
            rhs = (a == b) * np.eye(2) + i * sum(eps.get((a, b, cc), 0) * s[cc] for cc in range(3))
            assert np.allclose(s[a] @ s[b], rhs, atol=1e-8)


def test_foldy_wouthuysen_gives_the_breit_pauli_coefficients() -> None:
    """Target (Foldy and Wouthuysen 1950; Bjorken and Drell 1964, eq. 4.5; Berestetskii, Lifshitz and Pitaevskii sec. 83):
    the package's Dirac reduced to the electron's two components to order 1/m^2 is Pauli's
        H = m + p^2/(2m) - p^4/(8 m^3 c^2) + V + (1/(8 m^2 c^2)) lap V + (1/(4 m^2 c^2)) sigma.(grad V x p):
    the positive-energy vertex u(p')^+ u(p) = 1 - c^2 q^2/(8 m^2) + i c^2 sigma.(p' x p)/(4 m^2), q = p' - p, and
    E(p) = m + c^2 p^2/(2m) - c^4 p^4/(8 m^3). Coefficients 1/8, 1/4, 1/8 to 1e-6.
    tolerance: 1e-6 covers the O(eps^4) Richardson remainder from FW_EPS_STEPS = (2e-2, 1e-2) (~1.6e-7)."""
    from physics.observer.atoms import spin_orbit as so
    k = so.foldy_wouthuysen()
    assert abs(k["darwin"] - 1 / 8) < 1e-6, k
    assert abs(k["spin_orbit"] - 1 / 4) < 1e-6, k
    assert abs(k["kinetic"] - 1 / 8) < 1e-6, k


def test_breit_pauli_gives_diracs_levels_to_alpha_four() -> None:
    """Target (Dirac 1928; Bethe and Salpeter 1957, eq. 16.1 and sec. 17): the Breit-Pauli alpha^2 terms with the
    coefficients of the reduction (mass-velocity, Darwin, spin-orbit (1/(2 m^2 c^2)) (1/r) dV/dr L.S), averaged over
    Schroedinger's hydrogen states, give the alpha^4 term of the package's exact Dirac level, -(1/(2 n^3)) (1/(j + 1/2)
    - 3/(4 n)) in units m alpha^4, for every n <= 4, l, j, to 1e-6; and the spin-orbit term alone gives the j doublet's
    split 1/(2 n^3 l (l + 1)). The level is read as the lens gives it, -m u^2/(1 + sqrt(1 - u^2)) at
    u = modem.projection.lens.level_speed (equal to observer.quantum.spin.dirac_level, test_binding; this form keeps its digits)."""
    from physics.observer.atoms import spin_orbit as so
    from physics.observer.atoms.transitions import lens_binding
    from physics.modem.projection import lens
    for n in range(1, 5):
        for l in range(n):
            for j in ([l + 0.5, l - 0.5] if l else [0.5]):
                dirac = so.alpha4_coefficient(lambda a: -lens_binding(1.0, lens.level_speed(n, j, a)))
                assert abs(so.breit_pauli_alpha4(n, l, j) - dirac) < 1e-6 * abs(dirac), (n, l, j)
                assert abs(dirac + (1 / (j + 0.5) - 3 / (4 * n)) / (2 * n ** 3)) < 1e-6 * abs(dirac)
            if l:
                split = so.breit_pauli_alpha4(n, l, l + 0.5, part="spin_orbit") - so.breit_pauli_alpha4(
                    n, l, l - 0.5, part="spin_orbit")
                assert abs(split - 1 / (2 * n ** 3 * l * (l + 1))) < 1e-9, (n, l, split)


# ------------------------------------------------------------------------------------------------ guards on many electrons

def test_guard_spin_orbit_is_rotation_and_time_reversal_even_and_nought_on_closed_subshells() -> None:
    """Guard (rule 5, CPT): sum_i l_i.s_i on a subshell's modes commutes with J (rotations) and with time reversal
    exp(-i pi J_y) K; parity and charge conjugation act as one number on a subshell; on a closed subshell and on s
    electrons it is nought; on one p electron its eigenvalues are 1/2 (j = 3/2) and -1 (j = 1/2)."""
    from physics.observer.atoms import spin_orbit as so
    for l, k in ((1, 1), (1, 2), (1, 3), (1, 4)):
        ls, jx, jy, jz = so.subshell_operators(l, k)
        for J in (jx, jy, jz):
            assert np.allclose(ls @ J, J @ ls, atol=1e-10)
        assert np.allclose(so.time_reversed(ls, jy), ls, atol=1e-10)
    assert np.allclose(so.subshell_operators(1, 6)[0], 0, atol=1e-12)
    assert np.allclose(so.subshell_operators(0, 1)[0], 0, atol=1e-12)
    ev = sorted(set(np.round(np.linalg.eigvalsh(so.subshell_operators(1, 1)[0]), 9)))
    assert ev == [-1.0, 0.5], ev


# ------------------------------------------------------------------------------------------------ Hund's third rule

def test_the_ground_levels_h_to_ca_are_nists() -> None:
    """Target (NIST ASD, Ground Level): the ground level 2S+1 L J of every element H to Ca (including C 3P0, N 4S3/2,
    O 3P2; single-open-subshell solver spin_orbit.ground_level, also called by many_electron.ground_level; the
    multi-configuration H to Kr sweep is in test_nist_levels.py)."""
    from physics.observer.atoms import spin_orbit as so
    assert [nist.ground_level(z) for z in (6, 7, 8)] == [("3P", "0"), ("4S", "3/2"), ("3P", "2")]
    assert {z: so.ground_level(z) for z in UP_TO_CA} == {z: nist.ground_level(z) for z in UP_TO_CA}


# ------------------------------------------------------------------------------------------------ the multiplets

def _carbon_today() -> str:
    from physics.observer.atoms import spin_orbit as so
    e = so.ground_multiplet(6)
    e1, e2 = (e[Fraction(1)] - e[Fraction(0)]) / CM_HARTREE, (e[Fraction(2)] - e[Fraction(1)]) / CM_HARTREE
    return (f"the package gives E(J=1) - E(J=0) = {e1:.2f}, E(J=2) - E(J=1) = {e2:.2f} cm^-1, ratio {e2 / e1:.4f} "
            f"(zeta_2p = {so.zeta(6, '2p') / CM_HARTREE:.2f} cm^-1; off Lande's 2 by the mixing with 1D2 and 1S0); the measured 16.42, 27.00 "
            f"cm^-1, ratio 1.645, need the two-body Breit-Pauli terms (spin-spin, spin-other-orbit), not in the package")


@expected_failure(_carbon_today)
def test_landes_interval_rule_in_carbons_ground_triplet_is_nists() -> None:
    """Target (NIST ASD, C I 2s2 2p2 3P): (E(J=2) - E(J=1))/(E(J=1) - E(J=0)) as measured (1.645; Lande's interval rule
    for pure LS coupling says 2), to 1 per cent; and each interval to 5 per cent.
    tolerance: 1e-2 on Lande's ratio and 5e-2 on intervals set the one-body spin-orbit target band before two-body Breit-Pauli and correlation corrections (NIST C I uncertainty 0.0013 cm^-1)."""
    from physics.observer.atoms import spin_orbit as so
    _have("C I")
    lv = {J: nist.level("C I", "2s2.2p2", J).x for J in ("0", "1", "2")}
    e = so.ground_multiplet(6)
    pkg = [(e[Fraction(1)] - e[Fraction(0)]) / CM_HARTREE, (e[Fraction(2)] - e[Fraction(1)]) / CM_HARTREE]
    meas = [lv["1"] - lv["0"], lv["2"] - lv["1"]]
    assert abs((pkg[1] / pkg[0]) / (meas[1] / meas[0]) - 1) < 1e-2, (pkg, meas)
    assert all(abs(p / q - 1) < 5e-2 for p, q in zip(pkg, meas)), (pkg, meas)


def _sodium_today() -> str:
    from physics.observer.atoms import spin_orbit as so
    d = so.doublet(11, "3p") / CM_HARTREE
    return (f"the package's 3p doublet (3/2) zeta_3p = {d:.3f} cm^-1 in sodium's own field (the 3p electron outside the "
            f"neon core, one-body spin-orbit, no core polarization) against the measured 17.196 cm^-1 (NIST Na I)")


@expected_failure(_sodium_today)
def test_the_sodium_d_doublet_is_nists() -> None:
    """Target (NIST ASD, Na I): 3p 2P3/2 - 3p 2P1/2 = 17.196 cm^-1 (the D lines 588.995 and 589.592 nm), to 1 per cent.
    tolerance: 1e-2 (1 per cent) is the one-body spin-orbit target band before core polarization and correlation (NIST Na I uncertainty ~6e-5 cm^-1)."""
    from physics.observer.atoms import spin_orbit as so
    _have("Na I")
    measured = nist.level("Na I", "2p6.3p", "3/2").x - nist.level("Na I", "2p6.3p", "1/2").x
    assert abs(so.doublet(11, "3p") / CM_HARTREE / measured - 1) < 1e-2


def _helium_today() -> str:
    from physics.observer.atoms import spin_orbit as so
    e = so.helium_2_3p()
    a, b = (e[Fraction(0)] - e[Fraction(1)]) / CM_HARTREE, (e[Fraction(1)] - e[Fraction(2)]) / CM_HARTREE
    lv = {J: nist.level("He I", "1s.2p", J).x for J in ("0", "1", "2")}
    return (f"the one-body spin-orbit term in helium's own 1s2p field gives 2 3P0 - 2 3P1 = {a:+.4f}, 2 3P1 - 2 3P2 = "
            f"{b:+.4f} cm^-1, a regular triplet; NIST's are {lv['0'] - lv['1']:+.5f} and {lv['1'] - lv['2']:+.5f} "
            f"(J = 0 on top): helium's 2 3P is set by "
            f"the spin-spin and spin-other-orbit terms of the two electrons (Breit-Pauli's two-body part, not in the "
            f"package) and its correlated p state")


@expected_failure(_helium_today)
def test_heliums_2_3p_fine_structure_is_nists() -> None:
    """Target (NIST ASD, He I 1s2p 3P; Drake 2006, Pachucki and Yerokhin 2010): 2 3P0 - 2 3P1 = 0.98792 cm^-1
    (29.617 GHz) and 2 3P1 - 2 3P2 = 0.07642 cm^-1 (2.291 GHz), each to 1 per cent.
    tolerance: 1e-2 (1 per cent) is the one-body spin-orbit target band before two-body Breit-Pauli and correlation corrections (NIST He I uncertainty 2.3e-5 cm^-1)."""
    from physics.observer.atoms import spin_orbit as so
    lv = {J: nist.level("He I", "1s.2p", J).x for J in ("0", "1", "2")}
    e = so.helium_2_3p()
    pkg = [(e[Fraction(0)] - e[Fraction(1)]) / CM_HARTREE, (e[Fraction(1)] - e[Fraction(2)]) / CM_HARTREE]
    meas = [lv["0"] - lv["1"], lv["1"] - lv["2"]]
    assert all(abs(p / q - 1) < 1e-2 for p, q in zip(pkg, meas)), (pkg, meas)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
