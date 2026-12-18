"""Run 2745: two-body Breit-Pauli, two of the package's Dirac walkers exchanging one light (record CRY-NEW-540).

The targets come first, each a test that states it:
  the current of the package's Dirac between its positive-energy spinors is Gordon's (convection 1/2, spin 1/2, g = 2;
  Gordon 1928, Bjorken and Drell 1964 sec. 3.x and 4.x, Bethe and Salpeter 1957 sec. 38);
  one light exchanged between two of the package's walkers (Coulomb gauge at zero frequency, Breit 1929) is the
  Breit-Pauli kernel of Berestetskii, Lifshitz and Pitaevskii (Quantum Electrodynamics, sec. 83, eq. 83.9) to O(p^4);
  the two-body coefficients are Bethe and Salpeter's (eq. 39.14): spin-same-orbit 1, spin-other-orbit 2, spin-spin 1,
  orbit-orbit 1, the electrons' Darwin 1;
  helium's 1s2p 3P nonrelativistic energy (Drake 2006, Springer Handbook of Atomic, Molecular and Optical Physics,
  ch. 11: -2.13316419077928 E_h) to 1e-6;
  helium's 2 3P fine structure (NIST He I; the published theory: Drake 2002, Can. J. Phys. 80, 1195; Pachucki and
  Yerokhin 2010, Phys. Rev. Lett. 104, 070403): 2 3P0 - 2 3P1 = 0.98792 cm^-1, 2 3P1 - 2 3P2 = 0.07642 cm^-1;
  carbon's ground 3P (NIST C I): intervals 16.42 and 27.00 cm^-1 and their ratio 1.645;
  sodium's D doublet (NIST Na I): 17.196 cm^-1.
Guards (rule 5, CPT): the kernel is even under parity, time reversal and the swap of the electrons; the helium
fine-structure operator commutes with J and with time reversal.

The package's answer: physics.observer.atoms.breit.
"""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer import si
from physics.data import aznabaev2018, nist
from physics.tests.targets import expected_failure, run_module

CM_HARTREE = si.convert(1, "cm^-1", "E_h")


# ------------------------------------------------------------------------------------------------ the vertices

def test_the_current_of_the_package_dirac_is_gordons() -> None:
    """Target (Gordon 1928; Bjorken and Drell 1964, eq. 3.x; Bethe and Salpeter 1957, sec. 38): the package's velocity
    operator A_a = dH/dp_a between its positive-energy spinors is
        u(p')^+ (A_a/c) u(p) = (c/m) [kappa (p + p')_a + i g_s (sigma x q)_a] + O(p^3),   q = p' - p,
    with kappa = 1/2 (the convection current) and g_s = 1/2 (the spin current: g = 4 g_s = 2), to 1e-6."""
    from physics.observer.atoms import breit
    v = breit.current_vertex()
    assert abs(v["convection"] - 0.5) < 1e-6, v
    assert abs(v["spin"] - 0.5) < 1e-6, v


def _breit_pauli_kernel(p1: np.ndarray, p2: np.ndarray, q: np.ndarray) -> np.ndarray:
    """The textbook kernel (Berestetskii, Lifshitz and Pitaevskii, sec. 83, eq. 83.9, two electrons, m = 1, the
    package's c), in units e^2 = 1, on the two spins sigma_1 (x) sigma_2 (the package's rest spin as Pauli's matrices):
        (4 pi/q^2) { 1 - c^2 q^2/4 + (i c^2/4) [s1.(q x p1) - s2.(q x p2)] - (i c^2/2) [s1.(q x p2) - s2.(q x p1)]
                     - c^2 [p1.p2 - (p1.q)(p2.q)/q^2] - (c^2/4) (s1 x q).(s2 x q) },
    q the momentum the first electron takes (p1 -> p1 + q, p2 -> p2 - q)."""
    from physics.observer.atoms import spin_orbit as so
    c = so.light_speed()
    s = so.rest_spin()
    I2 = np.eye(2)
    s1 = [np.kron(x, I2) for x in s]
    s2 = [np.kron(I2, x) for x in s]
    dot = lambda ops, v: sum(v[a] * ops[a] for a in range(3))
    cross_q = lambda ops: [ops[(a + 1) % 3] * q[(a + 2) % 3] - ops[(a + 2) % 3] * q[(a + 1) % 3] for a in range(3)]
    q2 = float(q @ q)
    i = alphabet.i()
    k = (np.eye(4) * (1 - c * c * q2 / 4)
         + (i * c * c / 4) * (dot(s1, np.cross(q, p1)) - dot(s2, np.cross(q, p2)))
         - (i * c * c / 2) * (dot(s1, np.cross(q, p2)) - dot(s2, np.cross(q, p1)))
         - c * c * (float(p1 @ p2) - float(p1 @ q) * float(p2 @ q) / q2) * np.eye(4)
         - (c * c / 4) * sum(x @ y for x, y in zip(cross_q(s1), cross_q(s2))))
    return 4 * alphabet.half_turn() / q2 * k


def test_one_light_between_two_package_walkers_is_breits_kernel() -> None:
    """Target (Breit 1929; Berestetskii, Lifshitz and Pitaevskii, sec. 83, eq. 83.9): one transverse light exchanged
    at zero frequency between two of the package's Dirac walkers, (4 pi/q^2) [rho_1 rho_2 - J_1 . (1 - q q/q^2) . J_2]
    with rho = u(p')^+ u(p) and J = u(p')^+ (A/c) u(p) from the package's matrices, is the Breit-Pauli kernel: the
    remainder is O(p^4): it falls by 16 when the momenta halve, and relative to the order-p^2 part it is below
    (c p/m)^2, p the largest of the four momenta (a remainder of order p^4 with a coefficient below one)."""
    from physics.observer.atoms import breit
    from physics.observer.atoms import spin_orbit as so
    c = so.light_speed()
    rng = np.random.default_rng(2745)
    for _ in range(3):
        d1, d2, dq = (rng.normal(size=3) for _ in range(3))
        rem, pmax = [], []
        for eps in (0.02, 0.01):
            p1, p2, q = (eps / c) * d1, (eps / c) * d2, (eps / c) * dq
            pkg, tb = breit.light_kernel(p1, p2, q), _breit_pauli_kernel(p1, p2, q)
            coulomb = 4 * alphabet.half_turn() / float(q @ q) * np.eye(4)
            rem.append(float(np.abs(pkg - tb).max()) / float(np.abs(tb - coulomb).max()))
            pmax.append(c * max(float(np.linalg.norm(v)) for v in (p1, p2, p1 + q, p2 - q)))
        assert all(r < p * p for r, p in zip(rem, pmax)), (rem, pmax)
        assert 12 < rem[0] / rem[1] * 4 < 20, rem          # remainder/(order p^2 part) goes as p^2: remainder as p^4


def test_the_two_body_breit_pauli_coefficients_are_bethe_and_salpeters() -> None:
    """Target (Bethe and Salpeter 1957, eq. 39.14; Hartree units):
        H_2 = -(alpha^2/2) sum_(i != j) (r_ij x p_i).(a s_i + b s_j)/r_ij^3
              + c_ss alpha^2 sum_(i<j) [s_i.s_j/r_ij^3 - 3 (s_i.r_ij)(s_j.r_ij)/r_ij^5 - (8 pi/3) s_i.s_j delta(r_ij)]
              - c_oo (alpha^2/2) sum_(i<j) [p_i.p_j/r_ij + r_ij.(r_ij.p_i) p_j/r_ij^3] - d pi alpha^2 sum_(i<j) delta(r_ij)
    with a = 1 (spin-same-orbit), b = 2 (spin-other-orbit), c_ss = 1, c_oo = 1, d = 1, assembled from the package's
    Coulomb vertex (run 2741) and current vertex, to 1e-6."""
    from physics.observer.atoms import breit
    k = breit.two_body_coefficients()
    want = {"spin_same_orbit": 1, "spin_other_orbit": 2, "spin_spin": 1, "orbit_orbit": 1, "darwin": 1}
    assert set(k) == set(want), k
    assert all(abs(k[key] - want[key]) < 1e-6 for key in want), k


# ------------------------------------------------------------------------------------------------ guards (CPT)

def test_guard_the_light_kernel_is_even_under_parity_time_reversal_and_the_swap() -> None:
    """Guard (rule 5, CPT): M(p1, p2, q) = <p1 + q, p2 - q| K |p1, p2> on the two spins obeys
    parity M(-p1, -p2, -q) = M(p1, p2, q); time reversal M(p1, p2, q) = U^T M(-p1 - q, -p2 + q, q)^T U*,
    U = (i sigma_y) (x) (i sigma_y); the swap of the electrons M(p1, p2, q) = P M(p2, p1, -q) P; and it is Hermitian:
    M(p1, p2, q)^+ = M(p1 + q, p2 - q, -q)."""
    from physics.observer.atoms import breit
    from physics.observer.atoms import spin_orbit as so
    c = so.light_speed()
    i = alphabet.i()
    sy = so.rest_spin()[1]
    U = np.kron(i * sy, i * sy)
    P = np.eye(4)[[0, 2, 1, 3]]
    rng = np.random.default_rng(1)
    p1, p2, q = ((0.05 / c) * rng.normal(size=3) for _ in range(3))
    M = breit.light_kernel(p1, p2, q)
    tol = 1e-9 * float(np.abs(M).max())
    assert np.allclose(breit.light_kernel(-p1, -p2, -q), M, atol=tol)
    assert np.allclose(U.T @ breit.light_kernel(-p1 - q, -p2 + q, q).T @ U.conj(), M, atol=tol)
    assert np.allclose(P @ breit.light_kernel(p2, p1, -q) @ P, M, atol=tol)
    assert np.allclose(breit.light_kernel(p1 + q, p2 - q, -q).conj().T, M, atol=tol)


def test_guard_the_fine_structure_operator_is_rotation_and_time_reversal_even() -> None:
    """Guard (rule 5, CPT): helium's 2 3P fine-structure operator (nine states: three places of L = 1 times three of
    S = 1) commutes with J and with time reversal T = U K (U: breit.time_reversal; T reverses J: U J* U^+ = -J)."""
    from physics.observer.atoms import breit
    H, J = breit.helium_fine_structure_operator()
    tol = 1e-12 * float(np.abs(H).max())
    for x in J:
        assert np.allclose(H @ x, x @ H, atol=tol)
    u = breit.time_reversal()
    for x in J:
        assert np.allclose(u @ x.conj() @ u.conj().T, -x, atol=1e-12)
    assert np.allclose(u @ H.conj() @ u.conj().T, H, atol=tol)


# ------------------------------------------------------------------------------------------------ helium

def test_guard_the_hylleraas_exponents_are_the_energys_minimum() -> None:
    """Guard: the stored exponents (A, B) of helium's 1s2p 3P are the energy's minimum: a step of 0.02 in either raises
    the variational energy (the exponents are chosen by the energy alone, no fit)."""
    from physics.observer.atoms import breit
    A, B = breit.HYLLERAAS_EXPONENTS
    powers = breit.hylleraas_powers()
    e = lambda a, b: breit._lowest(*breit._matrices(a, b, 2.0, powers))[0]
    e0 = e(A, B)
    assert all(e(A + da, B + db) > e0 for da, db in ((0.02, 0), (-0.02, 0), (0, 0.02), (0, -0.02)))


def test_heliums_2_3p_nonrelativistic_energy_is_drakes() -> None:
    """Target (Aznabaev, Bekbaev and Korobov 2018, arXiv:1810.11288, Table II; agrees with Drake 2006, Springer Handbook
    of Atomic, Molecular and Optical Physics, ch. 11: -2.13316419077928 E_h; infinite nuclear mass): helium's 1s2p 3P
    nonrelativistic energy to 1e-6 relative, from Hylleraas functions solved variationally (no fit).
    tolerance: 1e-6 relative covers the OMEGA = 7 (120-function) Hylleraas basis truncation error (~4.5e-8) against the 18000-function benchmark."""
    from physics.observer.atoms import breit
    e = breit.helium_2_3p_energy()
    assert abs(e / aznabaev2018.energy("2 3P") - 1) < 1e-6, e


def _helium_split() -> tuple[list[float], list[float]]:
    from physics.observer.atoms import breit
    e = breit.helium_2_3p()
    pkg = [(e[Fraction(0)] - e[Fraction(1)]) / CM_HARTREE, (e[Fraction(1)] - e[Fraction(2)]) / CM_HARTREE]
    lv = {J: nist.level("He I", "1s.2p", J).x for J in ("0", "1", "2")}
    return pkg, [lv["0"] - lv["1"], lv["1"] - lv["2"]]


def test_heliums_2_3p0_2_3p1_interval_is_nists() -> None:
    """Target (NIST ASD, He I 1s2p 3P; Drake 2002; Pachucki and Yerokhin 2010): 2 3P0 - 2 3P1 = 0.98792 cm^-1
    (29.617 GHz; J = 0 on top), to 1 per cent, from the one-body and two-body Breit-Pauli terms of the package's Dirac
    walkers on helium's own 1s2p 3P.
    tolerance: 1e-2 (1 per cent) is the O(alpha^2) Breit-Pauli target band without anomalous magnetic moment a_e, QED, or mass-polarization corrections (NIST He I uncertainty 2.3e-5 cm^-1)."""
    pkg, meas = _helium_split()
    assert abs(pkg[0] / meas[0] - 1) < 1e-2, (pkg, meas)


def _helium_reason() -> str:
    from physics.observer.atoms import breit
    from physics.data import codata
    pkg, meas = _helium_split()
    a_e = codata.value("electron mag. mom. anomaly")[0]
    e = breit.helium_2_3p(anomaly=a_e)
    w = [(e[Fraction(0)] - e[Fraction(1)]) / CM_HARTREE, (e[Fraction(1)] - e[Fraction(2)]) / CM_HARTREE]
    return (f"with g = 2 (the package's Dirac) 2 3P1 - 2 3P2 = {pkg[1]:.5f} cm^-1 against NIST's {meas[1]:.5f} "
            f"({pkg[1] / meas[1] - 1:+.2%}; 2 3P0 - 2 3P1 = {pkg[0]:.5f}, {pkg[0] / meas[0] - 1:+.2%}): a small "
            f"difference of the spin-orbit and spin-spin parts, it needs the electron's anomalous moment; with "
            f"CODATA's a_e (physics.data) in place of g = 2 the same operator gives {w[0]:.5f} and {w[1]:.5f} "
            f"({w[0] / meas[0] - 1:+.3%}, {w[1] / meas[1] - 1:+.2%}); the package's own one-loop moment is not "
            f"Schwinger's (tests/observer/particles/test_anomalous_moment.py)")


@expected_failure(_helium_reason)
def test_heliums_2_3p1_2_3p2_interval_is_nists() -> None:
    """Target (NIST ASD, He I 1s2p 3P; Drake 2002; Pachucki and Yerokhin 2010): 2 3P1 - 2 3P2 = 0.07642 cm^-1
    (2.291 GHz), to 1 per cent.
    tolerance: 1e-2 (1 per cent) is the O(alpha^2) Breit-Pauli target band without anomalous magnetic moment a_e and QED corrections (NIST He I uncertainty 2.3e-5 cm^-1)."""
    pkg, meas = _helium_split()
    assert abs(pkg[1] / meas[1] - 1) < 1e-2, (pkg, meas)


# ------------------------------------------------------------------------------------------------ carbon and sodium

def _carbon() -> tuple[list[float], list[float]]:
    from physics.observer.atoms import breit
    e = breit.carbon_ground_triplet()
    pkg = [(e[Fraction(1)] - e[Fraction(0)]) / CM_HARTREE, (e[Fraction(2)] - e[Fraction(1)]) / CM_HARTREE]
    lv = {J: nist.level("C I", "2s2.2p2", J).x for J in ("0", "1", "2")}
    return pkg, [lv["1"] - lv["0"], lv["2"] - lv["1"]]


def _carbon_reason() -> str:
    from physics.observer.atoms import breit
    pkg, meas = _carbon()
    return (f"the open shell's two-body terms (2p-2p spin-same-orbit, spin-other-orbit, spin-spin) move Lande's ratio "
            f"from run 2741's 1.986 to {pkg[1] / pkg[0]:.3f} (NIST {meas[1] / meas[0]:.3f}); the intervals "
            f"{pkg[0]:.2f} and {pkg[1]:.2f} cm^-1 against {meas[0]:.2f} and {meas[1]:.2f} "
            f"({pkg[0] / meas[0] - 1:+.0%}, {pkg[1] / meas[1] - 1:+.0%}; zeta_core = "
            f"{breit._carbon_parts()[1] / CM_HARTREE:.2f} cm^-1): the closed core's exchange spin-other-orbit and "
            f"spin-same-orbit (Blume and Watson 1962), the core's mixing beyond the 2p^2 modes and correlation are "
            f"left out")


@expected_failure(_carbon_reason)
def test_landes_ratio_in_carbons_ground_triplet_is_nists() -> None:
    """Target (NIST ASD, C I 2s2 2p2 3P): (E(J=2) - E(J=1))/(E(J=1) - E(J=0)) = 26.997/16.417 = 1.645 (Lande's interval
    rule for one-body spin-orbit says 2), to 1 per cent.
    tolerance: 1e-2 (1 per cent) is the single-configuration Breit-Pauli target band without core-valence correlation or higher-order relativistic terms (NIST C I uncertainty 0.0013 cm^-1)."""
    pkg, meas = _carbon()
    assert abs((pkg[1] / pkg[0]) / (meas[1] / meas[0]) - 1) < 1e-2, (pkg, meas)


@expected_failure(_carbon_reason)
def test_carbons_ground_triplet_intervals_are_nists() -> None:
    """Target (NIST ASD, C I 2s2 2p2 3P): E(J=1) - E(J=0) = 16.417 cm^-1 and E(J=2) - E(J=1) = 26.997 cm^-1, each to
    5 per cent.
    tolerance: 5e-2 (5 per cent) is the single-configuration Hartree-Fock + Breit-Pauli target band without core-exchange spin-other-orbit or correlation (NIST C I uncertainty 0.0013 cm^-1)."""
    pkg, meas = _carbon()
    assert all(abs(p / q - 1) < 5e-2 for p, q in zip(pkg, meas)), (pkg, meas)


def _sodium_reason() -> str:
    from physics.observer.atoms import breit
    return (f"{breit.sodium_doublet() / CM_HARTREE:.3f} cm^-1 against 17.196 (NIST Na I): one electron outside closed "
            f"shells, whose two-body terms with it are here their direct part only (the core's screening, already in "
            f"run 2741's zeta); their exchange part (Blume and Watson 1962) and core polarization are left out")


@expected_failure(_sodium_reason)
def test_the_sodium_d_doublet_is_nists() -> None:
    """Target (NIST ASD, Na I 3p): 2P3/2 - 2P1/2 = 17.196 cm^-1 (the D lines), to 1 per cent, with the two-body terms.
    tolerance: 1e-2 (1 per cent) is the direct-screening Breit-Pauli target band without core-exchange spin-orbit or core polarization (NIST Na I uncertainty ~6e-5 cm^-1)."""
    from physics.observer.atoms import breit
    measured = nist.level("Na I", "2p6.3p", "3/2").x - nist.level("Na I", "2p6.3p", "1/2").x
    assert abs(breit.sodium_doublet() / CM_HARTREE / measured - 1) < 1e-2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
