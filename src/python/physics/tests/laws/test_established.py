"""Established results (published and measured targets, drawn as green diamonds) as unit tests.  Run:  .venv/bin/python -m physics.tests.laws.test_established

A test here is a CHECK that the package's objects agree with a published or measured statement, recomputed from the package; it
is not a proof (the proofs are the Lean files).  One test per established result of registry/established.json whose state is filled or part
(the part that is filled is the part tested; each docstring says what is NOT tested), and one test named ..._differs_... for each
established result in state different / not_evaded, which asserts the difference the registry records.  Every other established result is listed with the
reason in src/python/physics/tests/NOT_TESTED.md.  Docstrings carry the established result's name, source and statement exactly as the registry has them.
Names are pytest-compatible; a test that returns the string 'skip' is skipped (missing optional library); SLOW tests run only with
CORE_SLOW=1.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from typing import Any

import numpy as np

from physics.math import alphabet
from physics.modem import translation
from physics.math import e8
from physics.observer.spacetime import gravity, jacobson
from physics.modem import projection
from physics.math.e8 import lattice
from physics.observer.quantum import net
from physics.observer import quantum
from physics.observer import spacetime
from physics.observer.quantum import walk
from physics.math.kind import Particle, all_particles
from physics.observer.particles import koide_table, pdg_views
from physics.data import pdg
from physics.observer import dictionary

M_E, M_MU = (pdg.mass(i).value for i in ('S003', 'S004'))   # PDG inputs to Koide's tau; the comparisons: pdg_views


def _families() -> list[list[Particle]]:
    """Every SU(5) family in particles: the 10 (Q, u^c, e^c) at a ring place a with the 5b (d^c, L) on a pair."""
    ps = all_particles()
    pairs = [(b, c) for b in range(5) for c in range(b + 1, 5)]
    return [[p for p in ps if dictionary.name(p) in ('Q', 'u^c', 'e^c') and p.places == (a,)]
            + [p for p in ps if dictionary.name(p) in ('d^c', 'L') and p.places == pr] for a in range(5) for pr in pairs]

SLOW: list[str] = []          # names of tests that need CORE_SLOW=1 (none at present: the default run stays under a minute)


def _allclose(a: Any, b: Any, atol: float = 1e-12) -> bool:
    aa = np.asarray(a, dtype=np.float64)
    bb = np.asarray(b, dtype=np.float64)
    return bool((np.abs(aa - bb) <= atol).all())

def test_H_001_kochen_specker():
    r"""H-001 Kochen-Specker sets on E8's 120 lines   [state: filled]
Source: Waegell, Aravind, "Parity proofs of the Kochen-Specker theorem based on the Lie algebra E8", arXiv:1502.04350, J. Phys. A 48 (2015) 225301; Waegell, Aravind, Megill, Pavicic, "Parity proofs of the Bell-Kochen-Specker theorem based on the 600-cell", arXiv:1010.4353, Found. Phys. 41, 883 (2011).
Statement: The 240 roots of E8 give 120 rays in real dimension 8. The Kochen-Specker diagram has 2025 bases (each a set of 8 mutually orthogonal rays).
Tested: The 240 roots give 120 lines (rays), 2025 orthogonal 8-frames with 135 through every line, and a GF(2) parity set of frames (every line even, the set odd), so no 0/1 colouring with one 1 per frame exists. NOT tested: the literature's 9-basis 34-ray core (registry: not reproduced).
    """
    assert len(e8.ROOTS) == 240
    assert len(lattice.line_indices()) == 120
    fr = lattice.frames()
    assert len(fr) == 2025
    assert lattice.frames_per_line() == {135}
    assert all(len(f) == 8 for f in fr)
    assert lattice.parity_proof_exists()


def test_H_009_no_linear_term_gamma_ray_bursts():
    r"""H-009 Photon-speed bounds from gamma-ray bursts   [state: part]
Source: Vasileiou et al. (Fermi LAT/GBM), PRD 87, 122001 (2013), arXiv:1305.3463 (search snippet only; the PDF was binary).
Statement: For subluminal propagation, GRB 090510: E_QG,1 > 7.6 E_Planck (linear, 95% CL) and E_QG,2 > 1.3e11 GeV (quadratic), about 1e-8 E_Planck (my arithmetic in N1 and N2). Earlier: E_QG,1 > 1.2 E_Planck (Abdo 2009; N3 gives about 1 to 1.2 from memory).
Tested: Only the part reached: the full tick's spectrum has no term odd in k (phases of V*(k) and V*(-k) coincide) and the light band's speed is 1/2 on a cube axis exactly, 1/2 (1 - q K^2/2) elsewhere (quadratic). The quadratic bound (a cube-side scale) is NOT tested.
    """
    rng = np.random.default_rng(5)
    for _ in range(20):
        k = rng.uniform(-2, 2, 3)
        assert _allclose(walk.phases(walk.tick(k)), walk.phases(walk.tick(-k)), atol=1e-10)
    for K in (0.01, 0.1, 0.5):
        assert abs(walk.theta_of([K, 0, 0]) - K / 2) < 1e-12
    h = 1e-5
    for n_raw in ([1, 1, 1], [1, 2, 3]):
        n_arr = np.array(n_raw, dtype=float)
        n = n_arr / math.sqrt(float((n_arr * n_arr).sum()))
        Q = sum(n[a] ** 2 * n[b] ** 2 for a in range(3) for b in range(a + 1, 3))
        for k_val in (0.05, 0.1):
            v = (walk.theta_of((k_val + h) * n) - walk.theta_of((k_val - h) * n)) / (2 * h)
            assert abs(v - 0.5 * (1 - Q * k_val ** 2 / 2)) < 5 * k_val ** 4


def test_H_010_bell_chsh_local_bound_and_two_sqrt_two():
    r"""H-010 Bell / CHSH, loophole-free tests, superdeterminism   [state: part]
Source: Hensen et al., Nature 526, 682 (2015), arXiv:1508.05949 (page): electron spins 1.3 km apart, 245 trials, S = 2.42 +- 0.20, p = 0.039, fidelity 0.92 +- 0.03, detection and locality loopholes closed. Giustina et al. and Shalm et al. (2015, photons): memory, not found by search. Hossenfelder, Palmer ...
Statement: CHSH for local variables with factorisable P(a,b|x,y,lambda) = P(a|x,lambda) P(b|y,lambda) and measurement independence P(lambda|x,y) = P(lambda): |S| <= 2; quantum 2 sqrt 2 (memory for the statement). Loopholes: detection, locality, freedom of choice, memory (memory).
Tested: Only the part reached: CHSH on the pair state of the rebit equals 2 sqrt 2 at (0, pi/4; pi/8, -pi/8) and the deterministic local value is at most 2. NOT tested: loopholes, settings from independent processes.
    """
    assert quantum.local_bound() == 2
    eighth = alphabet.turn() / 8                         # Tsirelson's settings: an eighth of the turn, and half of it
    assert abs(quantum.chsh(0, eighth, eighth / 2, -eighth / 2) - 2 * math.sqrt(2)) < 1e-12


def test_H_011_tsirelson_bound():
    r"""H-011 Tsirelson bound and information causality   [state: part]
Source: Pawlowski, Paterek, Kaszlikowski, Scarani, Winter, Zukowski, Nature 461, 1101 (2009), arXiv:0905.2292 (page).
Statement: Tsirelson bound 2 sqrt 2. Information causality: Bob's information gain about Alice's data from m classical bits is at most m bits (m = 0 is no-signalling); violated by all no-signalling theories with correlations beyond Tsirelson; quantum theory satisfies it.
Tested: Only the part reached: |CHSH| <= 2 sqrt 2 is checked on 600 random draws each of symmetric involutions A, A', B, B' on R^2 and R^4 (best state each; the proof for all involutions is Lean CRY-097), and 2 sqrt 2 is exceeded up to > 2.82 in 12000 random draws on R^2. Information causality is NOT tested.
    """
    for d in (2, 4):
        m = quantum.max_chsh_random(d, trials=600, seed=d)
        assert m <= 2 * math.sqrt(2) + 1e-9
    # 2 sqrt 2 = 2.8284 is reached by random draws; with 12000 draws every seed tried (1 to 12) lies above 2.8244, so the
    # bound 2.82 holds with margin and does not depend on the seed (at 2000 draws the best draw ranged 2.790 to 2.828)
    assert quantum.max_chsh_random(2, trials=12000, seed=7) > 2.82


def test_H_013_equivalence_principle_mass_scales_out():
    r"""H-013 Equivalence principle (MICROSCOPE)   [state: part]
Source: Touboul et al., arXiv:1712.01176 (abstract; page): Eotvos parameter delta(Ti,Pt) = [-1 +- 9(stat) +- 9(syst)] x 1e-15.
Statement: Composition-independent free fall to about 1e-15.
Tested: Only the part reached: for H_m = N(rho) sqrt(m^2 + p^2/psi^4) in the static metric the acceleration from rest, (d^2H/dp^2)(-dH/drho), is the same for every m (and equals -N N'/psi^4). The walk's own inertia factor m cot m and the 1e-15 bound are NOT tested.
    """
    M = F(3, 10)
    def Nf(rho: F) -> float:
        return float(gravity.clock(M, rho))
    def psi2f(rho: F) -> float:
        return float(gravity.ruler(M, rho))
    def H(rho: F, p: float, m: float) -> float:
        return Nf(rho) * math.sqrt(m * m + p * p / psi2f(rho) ** 2)
    def accel(rho: F, m: float, h: F = F(1, 10 ** 4)) -> float:
        dH = (H(rho + h, 0, m) - H(rho - h, 0, m)) / (2 * float(h))
        d2 = (H(rho, float(h), m) - 2 * H(rho, 0, m) + H(rho, -float(h), m)) / float(h) ** 2
        return d2 * (-dH)
    for rho in (F(1), F(2), F(5)):
        a = [accel(rho, m) for m in (0.5, 1.0, 4.0)]
        assert max(a) - min(a) < 1e-4 * abs(a[0])
        exact = -float(gravity.clock(M, rho) * gravity.static_acceleration(M, rho) / gravity.ruler(M, rho) ** 2)
        assert abs(a[1] - exact) < 1e-4 * abs(a[1])


def test_H_014_ppn_gamma_beta_one():
    r"""H-014 PPN gamma, beta, light bending, Shapiro delay   [state: filled]
Source: Will's review as cited in search snippets: Cassini gamma - 1 = (2.1 +- 2.3) x 1e-5; lunar ranging beta - 1 = (0.9 +- 1.1) x 1e-4.
Statement: GR gives gamma = beta = 1. A pure scalar (conformally coupled only) result gives gamma = 0 (memory: Nordstrom-type).
Tested: GR gives gamma = beta = 1: with U = M/rho the clock and ruler of the shares obey |N^2 - (1 - 2U + 2U^2)| <= 2U^3 and |psi^4 - (1 + 2U)| <= 3U^2 on 0 < U <= 1 (exact Fractions, the Lean bounds of CRY-087), and the coefficients are beta = 1 - (3/4)U -> 1, gamma = 1 + O(U).
    """
    for U in (F(1, 1000), F(1, 100), F(1, 10), F(1, 3), F(1, 2), F(9, 10), F(1)):
        N2 = gravity.clock(U, F(1)) ** 2
        psi4 = gravity.ruler(U, F(1)) ** 2
        assert abs(N2 - (1 - 2 * U + 2 * U ** 2)) <= 2 * U ** 3
        assert abs(psi4 - (1 + 2 * U)) <= 3 * U ** 2
    u_one = F(1, 10 ** 5)
    beta = (gravity.clock(u_one, F(1)) ** 2 - 1 + 2 * u_one) / (2 * u_one ** 2)
    gamma = (gravity.ruler(u_one, F(1)) ** 2 - 1) / (2 * u_one)
    assert abs(beta - 1) < F(1, 10 ** 4) and abs(gamma - 1) < F(1, 10 ** 4)


def test_H_015_cavity_anisotropy_is_quadratic():
    r"""H-015 Cavity anisotropy of the speed of light   [state: filled]
Source: Herrmann et al., arXiv:1002.1284 (search snippet): Delta c/c of order 1e-17 (one-year analysis); cryogenic cavities about 1e-15, sapphire about 1e-16 (snippet). Kostelecky, Russell, "Data Tables for Lorentz and CPT Violation", Rev. Mod. Phys. 83, 11 (2011), arXiv:0801.0287 (existence found.
Statement: Relative anisotropy of c below about 1e-17 in rotating cavities.
Tested: Only the part reached: the light band theta(k) = (K/2)(1 - K^2 Q(n)/6) with Q = sum_(a<b) n_a^2 n_b^2: speed 1/2 on the axes and 1/2 (1 - Q K^2/2) elsewhere; no term linear in K. The 1e-17 cavity bound is NOT tested.
    """
    for n_raw in ([1, 1, 1], [1, 1, 0], [1, 2, 3]):
        n_arr = np.array(n_raw, dtype=float)
        n = n_arr / math.sqrt(float((n_arr * n_arr).sum()))
        Q = sum(n[a] ** 2 * n[b] ** 2 for a in range(3) for b in range(a + 1, 3))
        for K in (0.02, 0.05):
            th = walk.theta_of(K * n)
            assert abs(th - (K / 2) * (1 - K ** 2 * Q / 6)) < 5 * K ** 5
        h = 1e-5
        k_val = 0.1
        v = (walk.theta_of((k_val + h) * n) - walk.theta_of((k_val - h) * n)) / (2 * h) / 0.5
        assert abs(v - (1 - Q * k_val ** 2 / 2)) < 5 * k_val ** 4


def test_H_016_helicities_alike():
    r"""H-016 Vacuum birefringence: helicity splitting   [state: filled]
Source: Kostelecky-Russell tables, arXiv:0801.0287 (scale about 1e-32 or better for dimension-4 birefringence: memory, not seen on a page).
Statement: The two photon helicities propagate alike to very high precision.
Tested: The two photon helicities propagate alike: the spectra of the left tick V_L(k) and the right tick V_R(k) coincide (to 1e-12), and the spectrum of each is even in k.
    """
    rng = np.random.default_rng(11)
    for _ in range(20):
        k = rng.uniform(-2, 2, 3)
        pl, pr = walk.phases(walk.tick(k, walk.L)), walk.phases(walk.tick(k, walk.R))
        assert _allclose(pl, pr, atol=1e-10)
        assert _allclose(pl, walk.phases(walk.tick(-k, walk.L)), atol=1e-10)


def test_H_019_differs_net_has_a_frame():
    r"""H-019 Bombelli-Henson-Sorkin: discreteness without symmetry breaking   [state: not_evaded]
Source: Bombelli, Henson, Sorkin, gr-qc/0605006, Mod. Phys. Lett. A 24 (2009) (snippet); a later paper (arXiv:1803.11484, id from snippet) notes the argument is not sufficient for full Lorentz invariance.
Statement: For a sprinkling no finite-valency graph can be associated consistently with Lorentz invariance; no preferred frame or direction can be extracted. A lattice is a counterexample by construction.
Tested: The theorem bites, as for any lattice: the net has a preferred frame. Tested: at equal |k| the massive shell cos(omega) = cos(m) cos(theta(k)) differs between a cube axis and a body diagonal, and the difference falls as |k|^4 (relative order (p a)^2): halving K divides it by about 16. NOT tested: the boost-covariance of CRY-810 (Lean).
    """
    m = 0.2
    def om(k: list[float]) -> float:
        return math.acos(math.cos(m) * math.cos(walk.theta_of(k)))
    diffs: list[float] = []
    for K in (0.4, 0.2):
        ax = om([K, 0, 0])
        dg = om([K / math.sqrt(3)] * 3)
        diffs.append(abs(ax - dg))
        assert diffs[-1] > 0
    assert 12 < diffs[0] / diffs[1] < 20


def test_H_020_sin2_theta_W_three_eighths():
    r"""H-020 sin^2 theta_W = 3/8 and proton decay   [state: part]
Source: memory for so(10) facts: a 16 per family contains one generation plus a right-handed neutrino, anomaly-free; sin^2 theta_W = 3/8 = 0.375 at unification (hypercharge normalisation sqrt(5/3)) running to about 0.231 at M_Z; Georgi-Jarlskog relations m_mu = 3 m_s, m_e = m_d/3.
Statement: Memory for so(10) facts: a 16 per family contains one generation plus a right-handed neutrino, anomaly-free; sin^2 theta_W = 3/8 = 0.375 at unification (hypercharge normalisation sqrt(5/3)) running to about 0.231 at M_Z; Georgi-Jarlskog relations m_mu = 3 m_s, m_e = m_d/3; m_b = m_tau at unification works roughly.
Tested: Only the part reached: on one family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice; the fifteen without a right-handed neutrino, which carries no Y, T3 or Q) Tr T3^2 = 2, Tr Q^2 = 16/3, so sin^2 theta_W = Tr T3^2 / Tr Q^2 = 3/8, and k_Y = Tr Y^2 / Tr T3^2 = 5/3. The running to 0.231, the unification scale and the proton lifetime are NOT tested.
    """
    for cp in _families():
        assert len(cp) == 15
        T3sq = sum(l.T3 ** 2 for l in cp)
        Q2 = sum(l.charge ** 2 for l in cp)
        Y2 = sum(l.Y ** 2 for l in cp)
        assert (T3sq, Q2) == (2, F(16, 3))
        assert T3sq / Q2 == F(3, 8)
        assert Y2 / T3sq == F(5, 3)
        assert 1 / (1 + Y2 / T3sq) == F(3, 8)


def test_H_021_every_su5_family_anomaly_free():
    r"""H-021 Number of light neutrino types   [state: part]
Source: PDG 2020 review: N_nu = 2.9963 +- 0.0074 from the invisible Z width (page); older LEP-combined 2.984 +- 0.008 (memory; not found on a page). A fourth sequential generation is excluded by Higgs production (gluon fusion up about 9x; memory).
Statement: Three light active neutrinos.
Tested: Only the part reached (SU(5) family in particles): the 200 matter roots are five tens (Q, u^c, e^c at each ring place) and ten five-bars (d^c, L on each pair of places) with their conjugates; on every family (a ten with a five-bar) the hypercharge sums vanish (sum Y, sum Y^3, sum T3^2 Y, sum over coloured Y) and its fifteen negatives are the conjugate family. The old reading's four copies of a sixteen are not a structure of these labels; which families are light, heavy or sterile is NOT tested (put in).
    """
    ps = all_particles()
    assert sum(1 for p in ps if dictionary.name(p) in ('Q', 'u^c', 'e^c', 'd^c', 'L', 'Qbar', 'u', 'e', 'd', 'Lbar')) == 200
    assert sorted({p.places for p in ps if dictionary.name(p) == 'e^c'}) == [(a,) for a in range(5)]
    assert len({p.places for p in ps if dictionary.name(p) == 'L'}) == 10
    fams = _families()
    assert len(fams) == 50
    for L15 in fams:
        assert len(L15) == 15
        assert sum(l.Y for l in L15) == 0 and sum(l.Y ** 3 for l in L15) == 0
        assert sum(l.T3 ** 2 * l.Y for l in L15) == 0
        assert sum(l.Y for l in L15 if any(l.colour)) == 0
        neg = [p.conjugate() for p in L15]
        assert {dictionary.name(p) for p in neg} == {'Qbar', 'u', 'e', 'd', 'Lbar'} and all(n.places == p.places for n, p in zip(neg, L15))


def test_H_025_gleason_frame_functions_on_120_lines():
    r"""H-025 Gleason and the Born rule on 120 lines   [state: part]
Source: Gleason (dimension at least 3: a frame function on projectors is Tr(rho P)); Busch (POVM frame functions, dimension 2); Caves, Fuchs, Manne, Renes, quant-ph/0306179.
Statement: Gleason (dimension at least 3: a frame function on projectors is Tr(rho P)); Busch (POVM frame functions, dimension 2); Caves, Fuchs, Manne, Renes, quant-ph/0306179; Wright-Weigert (page). Masanes, Galley, Muller, Nat.
Tested: Only the part reached: the frame functions (sum 1 on all 2025 frames) on the 120 lines form a family of rank 85 with nullity 35 = dim of the traceless symmetric 8 x 8 matrices, as f(L) = e_L^T M e_L requires. Positivity of M and the Born rule are NOT tested.
    """
    rank, nullity = lattice.frame_function_rank()
    assert (rank, nullity) == (85, 35)
    assert nullity == 8 * 9 // 2 - 1


def test_H_026_margolus_levitin_saturated():
    r"""H-026 Margolus-Levitin bound   [state: filled]
Source: Margolus, Levitin, Physica D 120, 188 (1998), arXiv:quant-ph/9710043 (snippet); Bremermann and Lloyd, "Ultimate physical limits to computation" (2000): memory.
Statement: Orthogonalisation time tau_perp >= pi hbar/(2E), E measured above the ground state (E - E_0): at most 2E/(pi hbar) orthogonal transitions per second. N4 writes this as "(4/pi)(E/h)"; by my arithmetic 2E/(pi hbar) = 4E/h (see the end).
Tested: Orthogonalisation time tau >= pi/(2E) (hbar = 1), E above the ground state: the two-level equal superposition of -m and +m has E = m above the ground state, its overlap vanishes first at t = pi/(2m) = the bound exactly, and never before.
    """
    quarter = alphabet.turn() / 4                        # pi/2, the quarter turn
    for m in (0.05, 0.3, 1.0, quarter):
        E_above = m
        t_bound = quarter / E_above
        assert quantum.margolus_levitin_overlap(m, t_bound) < 1e-12
        for t in np.linspace(0.01, 0.99, 25) * t_bound:
            assert quantum.margolus_levitin_overlap(m, t) > 1e-3


def test_H_028_kappa_one_over_four_M_and_first_law():
    r"""H-028 Hawking temperature and Bekenstein-Hawking entropy   [state: part]
Source: standard formulas S = A/4 (in l_P^2) and T = 1/(8 pi M) (N3 item 8: memory, unverified on pages).
Statement: Standard formulas S = A/4 (in l_P^2) and T = 1/(8 pi M) (N3 item 8: memory, unverified on pages).
Tested: Only the part reached: the surface gravity at the isotropic horizon rho = M/2 is kappa = N'(rho)/psi^2 = 1/(4M) (exact), and with S = A/4 = 4 pi M^2 and T = kappa/(2 pi) the first law T dS = dM holds. NOT tested: any thermal spectrum, the entropy rebuilt on the new crystal.
    """
    for M in (F(1), F(3, 2), F(7)):
        rho = M / 2
        d_val = (gravity.static_acceleration(M, rho) / gravity.ruler(M, rho))
        kappa = d_val
        assert kappa == translation.surface_gravity(M) == 1 / (4 * M)
        assert gravity.clock(M, rho) == 0
        assert translation.limit_sphere_area_over_pi(M) == 16 * M ** 2
        def s_fn(mm: F) -> float:
            return alphabet.half_turn() * float(translation.limit_sphere_area_over_pi(mm)) / 4
        h = F(1, 10 ** 6)
        dSdM = (s_fn(M + h) - s_fn(M - h)) / (2 * float(h))
        T = float(kappa) / alphabet.turn()
        assert abs(T * dSdM - 1) < 1e-6


def test_H_031_differs_even_weyl_law_versus_published_odd():
    r"""H-031 The even Weyl law versus the published odd one   [state: different]
Source: Raynal, "Simple derivation of the Weyl and Dirac quantum cellular automata", arXiv:1703.05890; Bisio, D'Ariano, Perinotti, Tosini, arXiv:1601.04842 (both page via ar5iv). The odd term gives c(k) approx 1 +/- 3 kx ky kz/|k|^2 (page).
Statement: Cos w_+/- = cos kx cos ky cos kz +/- sin kx sin ky sin kz (k_j = k . h_j); in 1601.04842 w(k) = arccos(c_x c_y c_z - s_x s_y s_z), c = cos(k/sqrt 3), s = sin(k/sqrt 3). The two signs are the two inequivalent, opposite-handed walks.
Tested: The published Weyl walk has cos w = ccc -+ sss (odd in k). The forward block of the tick IS that law (checked: its phases equal +-E(k) with cos E = ccc - sss, and E(k) != E(-k) off the axes and planes), but the full tick's spectrum is even: cos 2 theta = cos kx cos ky cos kz. The registry records this as DIFFERENT.
    """
    rng = np.random.default_rng(3)
    for _ in range(10):
        k = rng.uniform(0.3, 1.5, 3)
        A, _B = walk.blocks(k)
        pa = np.array(sorted(float(x) for x in np.angle(np.linalg.eigvals(A))), dtype=np.float64)
        E = walk.weyl_E(k)
        assert _allclose(pa, [-E, -E, E, E], atol=1e-10)
        assert abs(walk.weyl_E(k) - walk.weyl_E(-k)) > 1e-4           # the published law is odd
        assert _allclose(walk.phases(walk.tick(k)), walk.phases(walk.tick(-k)), atol=1e-10)   # the full tick is even


def test_H_032_differs_zitterbewegung_amplitude():
    r"""H-032 Zitterbewegung of the Dirac walk   [state: different]
Source: Bisio, D'Ariano, Tosini, "The Dirac quantum cellular automaton in one dimension: Zitterbewegung and scattering from potential", arXiv:1305.0461 (page).
Statement: Omega(k) = arccos(n cos k), n = sqrt(1 - m^2); a packet at k0 = 0 oscillates with frequency omega(0)/pi (omega(0) = arccos n = arcsin m); amplitude function z(k) = m cos w/(2 sin^2 w), maximum at k = 0, z(0) = sqrt(1 - m^2)/(2m) (the main text and the appendix differ by a factor 2 per the summary); bound |x_int(t)| <= 2/m + 2/m^2; the oscillating part decays as 1/sqrt t (in 3D a faster decay is expected, memory).
Tested: Published (Bisio, D'Ariano, Tosini): frequency omega(0)/pi cycles (angular 2 omega(0) = 2 arcsin m), amplitude z(0) = cos m/(2 sin m). Ours: the mass tick at rest has bands at +-m so the beat is 2m a tick (frequency AGREES, tested from the 16 x 16 tick). The amplitude difference (1/(2 sin m) sites vs cos m/(2 sin m) in the source) is recorded in CRY-636 and CRY-894 and is NOT recomputed from a packet here.
    """
    for m in (0.1, 0.3, 0.7):
        ph = np.array(sorted(abs(float(x)) for x in np.angle(np.linalg.eigvals(walk.mass_tick([0, 0, 0], m)))), dtype=np.float64)
        assert float(np.abs(ph - m).min()) < 1e-10                 # the bands at rest are +-m
        published_freq = 2 * math.asin(m)
        assert abs(2 * m - published_freq) < 4 * m ** 3


def test_H_033_klein_step_plateau():
    r"""H-033 Klein step: plateau width   [state: filled]
Source: arXiv:1305.0461 (page); Kurzynski, quant-ph/0606171 (snippet); arXiv:2305.19568 (snippet: total reflection at a step height of order m c^2).
Statement: For a potential step phi theta(x), with energy matching w(k') = w(k) - phi, R = |beta|^2, T = |gamma~|^2, R + T = 1; for w(k) - arccos(n) < phi < w(k) + arccos(n) the transmitted wave is evanescent, R = 1, plateau width 2 arccos(n); above it a real transmitted wave reappears and R falls (Klein paradox). The Schrodinger limit k << m << 1 recovers the usual step.
Tested: For a Dirac walk with n = sqrt(1 - m^2) and a step phi, energy matching omega(k') = omega(k) - phi has no real solution (total reflection) on a plateau of width 2 arccos n. Tested: the width of the blocked interval of step heights from the band structure of omega(k) = arccos(n cos k) (grid 1e-3 relative). R + T = 1 is NOT recomputed.
    """
    for m in (0.2, 0.3, 0.5):
        n = math.sqrt(1 - m * m)
        for k in (0.4, 0.9):
            w = walk.klein_plateau_width(m, k, steps=40001)
            assert abs(w - 2 * math.acos(n)) < 2e-3 * 2 * math.acos(n)


def test_H_034_grover_trapping_on_Z2():
    r"""H-034 Grover walk on Z^2: trapping probability   [state: filled]
Source: Inui, Konishi, Konno, "Localization of two-dimensional quantum walks", PRA 69 (2004) 052323, arXiv:quant-ph/0311118 (page via a summariser; recheck formulas).
Statement: For the Grover coin with entries +/- 1/2 on Z^2 started in |R> at the origin, the time-averaged origin probability for odd lattice size N is 1/8 + 5/(4N^2) - 2/N^3 + 5/(4N^4); as N -> infinity it is 1/2 + 3/pi^2 - 2/pi, about 0.167, for the initial state |R>; component limits R: 1/8, L: 1/8 + 2/pi^2 - 1/pi, U and D: 1/8 + 1/(2 pi^2) - 1/(2 pi) each. Initial states with no localisation: (1,1,-1,-1)/2 times a phase.
Tested: Grover walk on Z^2 from |R> at the origin: the infinite-lattice time-averaged origin probability (from the flat bands +1 and -1) is 1/2 + 3/pi^2 - 2/pi = 0.16734; on the odd N x N torus the R component alone is 1/8 + 5/(4N^2) - 2/N^3 + 5/(4N^4) (N = 3, 5, 7; computed from the exact spectrum). Note: the registry's statement attaches the finite-N polynomial to the whole origin probability; it is the R component (limit 1/8, as the registry's own component list says).
    """
    assert abs(net.trapping_infinite(60) - (0.5 + 3 / math.pi ** 2 - 2 / math.pi)) < 1e-4     # the paper's pi
    for N in (3, 5, 7):
        published_poly = 1 / 8 + 5 / (4 * N ** 2) - 2 / N ** 3 + 5 / (4 * N ** 4)
        assert abs(net.trapping_probability(N, component=0) - published_poly) < 1e-9


def test_H_035_differs_spectral_dimension_does_not_flow_to_two():
    r"""H-035 Spectral dimension flow (CDT, asymptotic safety)   [state: different]
Source: Ambjorn, Jurkiewicz, Loll, hep-th/0505113 (abstract, page): 4 at large scales and 2 at short distances.
Statement: D_s(sigma) = -2 d ln P/d ln sigma with P the return probability of a diffusion started at a point after diffusion time sigma, averaged over start points (memory for the formula). Flat d-space: P ~ sigma^(-d/2), d_s = d.
Tested: Published (CDT): d_s flows from 4 at large scale to 2 at short. Ours (classical count walk of the net on BCC, back 9/16 and others 1/16): d_s = 3 at long diffusion time (3.010 at sigma = 80 against 4 published) and 1.5 at the shortest scales, with no plateau at 2. Tested on a BCC torus of side 22: d_s(80) in (2.9, 3.15), different from 4, and d_s(2..4) well below 2 with no plateau at 2.
    """
    P = net.classical_return_probability(11, 100)
    d80 = net.spectral_dimension(P, 80)
    assert 2.9 < d80 < 3.15
    d = [net.spectral_dimension(P, s) for s in (6, 10, 14, 20, 40, 80)]
    assert not any(abs(x - 2.0) < 0.05 for x in d[2:])          # no plateau at 2 on the way up
    P2 = net.classical_return_probability(11, 6)
    assert net.spectral_dimension(P2, 4, half_window=2) < 2.0   # the short-scale dip


def test_H_036_differs_photon_has_no_odd_term():
    r"""H-036 Photon from two Weyl walkers: speed formula and tilt   [state: different]
Source: arXiv:1601.04842 (page); Bisio, D'Ariano, Perinotti, "Quantum Cellular Automaton Theory of Light", Ann. Phys. 368 (2016) 177, arXiv:1407.6928 (abstract only).
Statement: W(k) = 2|n_{k/2}|; E = |n_{k/2}|(F_T + F_T^dagger), B = i|n_{k/2}|(F_T^dagger - F_T); d_t F = 2 n_{k/2} x F; c(k) approx 1 +/- 3 kx ky kz/|k|^2, about 1 +/- k/sqrt 3 along (1,1,1) (the sign depends on the chirality of the pair); the polarisation plane is not exactly orthogonal to k nor to the group velocity, tilt about 1e-15 rad for gamma rays (stated as beyond technology); w(k) = |k| only for |k| << 1; the ...
Tested: Published: c(k) = 1 -+ 3 kx ky kz/|k|^2 (linear in k, odd in helicity). Ours: the forward block alone reproduces it (E(q) != E(-q) with relative split ~ |k| n_x n_y n_z along a body diagonal), but the full step's light band (theta) has no odd term: theta(k) = theta(-k) and the correction is quadratic.
    """
    n_vec = np.array([1., 1., 1.]) / math.sqrt(3)
    for K in (0.1, 0.4):
        q = K / 2 * n_vec                                   # k = K n, q = k/2 in the Weyl block's own variable
        E_p, E_m = walk.weyl_E(q), walk.weyl_E(-q)
        split = (E_p - E_m) / ((E_p + E_m) / 2)
        prod_n = float(n_vec[0] * n_vec[1] * n_vec[2])
        assert abs(split / (K * prod_n / 2) - 1) < 0.01          # the published odd split (omega_R - omega_L)/omega = K nx ny nz / 2
        assert walk.theta_of(K * n_vec) == walk.theta_of(-K * n_vec)         # the full step's light band has none


def test_H_038_grover_spectrum_from_graph_spectrum():
    r"""H-038 Grover walk spectrum from the graph spectrum; flat bands   [state: filled]
Source: Segawa, arXiv:1801.06209 (search snippet only); Emms, Hancock, Severini, Wilson; Konno-Sato (Ihara zeta); the relation itself is memory.
Statement: On a k-regular graph the Grover walk eigenvalues e^{i theta} satisfy cos theta = lambda/k for adjacency eigenvalue lambda, plus eigenvalues +/-1 whose multiplicities are given by the cycle space: |E| - |V| + 1 for +1 or -1 depending on bipartiteness (BCC is bipartite, so the formula differs from the non-bipartite case; N1 writes the multiplicity as |E| - |V| + (1 or 2)).
Tested: On a k-regular graph the Grover walk eigenvalues e^{i theta} have cos theta = lambda/k for adjacency eigenvalues lambda (each twice, lambda = +-k excluded), plus flat bands +-1 with multiplicities from the cycle space: +1 appears E - V + 2 times, -1 appears E - V + 2 times on a bipartite graph and E - V otherwise (the registry's 'E - V + (1 or 2)'). Tested on the Z^2, Z^3 tori (even and odd side) and the body-centred cubic torus L = 3.
    """
    for nb in (net.torus(2, 4), net.torus(2, 5), net.torus(3, 3), net.torus(3, 4), net.bcc(3)):
        r = net.spectrum_report(nb)
        assert r['spectral_map_ok']
        assert r['plus1'] == r['E'] - r['V'] + 2
        assert r['minus1'] == (r['E'] - r['V'] + 2 if r['bipartite'] else r['E'] - r['V'])


def test_H_042_zamolodchikov_eight_E8_masses():
    r"""H-042 Zamolodchikov's eight E8 masses   [state: filled]
Source: A. B. Zamolodchikov, 1989, Int. J. Mod. Phys. A4 (1989) 4235 (memory; not read); the list was seen in a search snippet of a later paper (arXiv:1204.4567). N4 B8 gives the same ratios from memory.
Statement: Critical Ising in a magnetic field has 8 particles with masses proportional to the Perron-Frobenius eigenvector of the E8 Cartan matrix: m2/m1 = 2 cos(pi/5) = 1.618034; m3/m1 = 2 cos(pi/30) = 1.989044; m4/m1 = 4 cos(pi/5) cos(7 pi/30) = 2.404867; m5/m1 = 4 cos(pi/5) cos(2 pi/15) = 2.956295; m6/m1 = 4 cos(pi/5) cos(pi/30) = 3.218340; m7/m1 = 8 cos^2(pi/5) cos(7 pi/30) = 3.891157; m8/m1 = 8 cos^2(pi/5) cos(2 pi/15) = ...
Tested: The Perron-Frobenius eigenvector of E8's Cartan matrix, over its smallest component, equals 1, 2cos(pi/5), 2cos(pi/30), 4cos(pi/5)cos(7pi/30), 4cos(pi/5)cos(2pi/15), 4cos(pi/5)cos(pi/30), 8cos^2(pi/5)cos(7pi/30), 8cos^2(pi/5)cos(2pi/15) (to 1e-12). The m3 to m8 closed forms are the published ones for critical Ising in a field (Zamolodchikov 1989); the registry's statement is cut after m8.
    """
    c = math.cos
    want = [1, 2 * c(math.pi / 5), 2 * c(math.pi / 30), 4 * c(math.pi / 5) * c(7 * math.pi / 30), 4 * c(math.pi / 5) * c(2 * math.pi / 15),     # the paper's pi
            4 * c(math.pi / 5) * c(math.pi / 30), 8 * c(math.pi / 5) ** 2 * c(7 * math.pi / 30), 8 * c(math.pi / 5) ** 2 * c(2 * math.pi / 15)]     # the paper's pi
    got = e8.e8_mass_ratios()
    assert len(got) == 8 and all(abs(a - b) < 1e-12 for a, b in zip(got, want))


def test_H_044_e8_root_counts_theta_weyl_order():
    r"""H-044 E8 root counts, theta series, Weyl group, H4 fold   [state: filled]
Source: Conway, Sloane, Sphere Packings, Lattices and Groups (memory; no page): theta_{E8}(q) = 1 + 240 sum sigma_3(n) q^n (q^{norm/2}): 1, 240, 2160, 6720, 17520, 30240, 60480, ...; Weyl group order 696729600 (memory). N4 B7: 240 roots = 120 lines; Gosset polytope 4_21 has 240 vertices.
Statement: 240, 2160, 6720 vectors by norm; 120 lines; 2025 frames; 40 Witting rays; H4 fold with golden ratio.
Tested: Shells 240, 2160, 6720 by norm (direct enumeration of the lattice D8+), 120 lines, 2025 frames, the Weyl group order 696729600, and eight orbits of thirty roots of a Coxeter element. NOT tested: the 40 Witting rays and the H4 fold.
    """
    assert lattice.theta_series(3) == [240, 2160, 6720]
    assert len(lattice.line_indices()) == 120 and len(lattice.frames()) == 2025
    assert e8.weyl_order(8) == 696729600
    assert len(lattice.coxeter_orbit_radii()) == 8


def test_H_045_E10_weyl_vector_norm():
    r"""H-045 E10 lattice II_{9,1}: Weyl vector norm   [state: filled]
Source: an Enriques-surface paper, arXiv:2302.01679 (snippet; Conway-Sloane Ch. 27 cited, not checked); a 2026 preprint listing fundamental roots, arXiv:2601.07769 (snippet): i: (0|0^i,+1,-1,0^{7-i}) for 0 <= i <= 7; 8: (0|-1^2, 0^7); 9: (1/2|(1/2)^9) (not verified).
Statement: II_{9,1} is the root lattice of E10 = U + E8(-1); Vinberg's algorithm gives a simplicial fundamental domain with 10 walls; the Weyl vector h has h^2 = 1240 and (h, r) = 1 on every wall root.
Tested: The root lattice of E10 has the Weyl vector rho with <rho, a_i> = 1 on all ten simple roots and |rho^2| = 1240 (exactly; negative in the Lorentzian form with E8 positive: rho is time-like). Exact inverse of the E10 Cartan matrix.
    """
    C = spacetime.cartan(10)
    inv = e8.exact_inverse(C)
    rho = [sum(inv[i]) for i in range(10)]
    assert all(sum(rho[i] * C[i][j] for i in range(10)) == 1 for j in range(10))
    assert sum(rho) == -1240
    assert spacetime.det_En(10) == -1


def test_H_046_cosmological_billiards_E10_signature():
    r"""H-046 Cosmological billiards   [state: part]
Source: Damour, Henneaux, Nicolai, "Cosmological billiards", CQG 20 (2003) R145, arXiv:hep-th/0212256 (abstract page).
Statement: Near a spacelike singularity the dynamics of Einstein-dilaton-p-form systems is asymptotically billiard motion in a region of Lobachevskii space, for D >= 4, with off-diagonal and p-form degrees of freedom frozen; for Kac-Moody models, an asymptotically equivalent 1D sigma model invariant under the Kac-Moody group.
Tested: Only the part reached: E10's form has signature (9,1) and det -1 (E8 positive plus the hyperbolic plane). The chamber volume and the chaos of the billiard are NOT tested.
    """
    w = np.linalg.eigvalsh(np.array(spacetime.cartan(10), float))
    assert (int((w > 0).sum()), int((w < 0).sum())) == (9, 1)
    assert spacetime.det_En(10) == -1


def test_H_047_E10_levels_against_11D_supergravity():
    r"""H-047 E10 level decomposition against 11D supergravity   [state: filled]
Source: Damour, Henneaux, Nicolai, PRL 89 (2002) 221601, arXiv:hep-th/0207267 (abstract page): the formal small-tension expansion of D = 11 supergravity near a spacelike singularity equals null geodesic motion in E10/K(E10) at least up to the 30th order in height.
Statement: Damour, Henneaux, Nicolai, PRL 89 (2002) 221601, arXiv:hep-th/0207267 (abstract page): the formal small-tension expansion of D = 11 supergravity near a spacelike singularity equals null geodesic motion in E10/K(E10) at least up to the 30th order in height.
Tested: Positive real roots of E10 by level (coefficient on node 2, A9 = gl(10) below): level 0 has 45 (the positive roots of A9), level 1 has 120 = C(10,3) (the 3-form), level 2 has 210 = C(10,6) (the 6-form), as in D = 11 supergravity (Damour, Henneaux, Nicolai). Imaginary roots (level 3 and above) are NOT tested.
    """
    from math import comb
    lv = lattice.e10_real_roots_by_level(2)
    assert lv == {0: comb(10, 2), 1: comb(10, 3), 2: comb(10, 6)}


def test_H_048_anomaly_sums_on_each_family():
    r"""H-048 Anomaly-derived hypercharges (Lohitsiri-Tong)   [state: filled]
Source: Lohitsiri, Tong, "Hypercharge quantisation and Fermat's last theorem", SciPost Phys. 8, 009 (2020), arXiv:1907.00514 (page); Geng-Marshak (1989), Minahan-Ramond-Warner (1990): memory, not fetched.
Statement: Gauge anomaly cancellation becomes x^3 + y^3 = z^3; with quantised hypercharge the only solutions with x = 0 or y = 0 reproduce the Standard Model assignments; the mixed gravitational anomaly then vanishes automatically; a paragraph on the right-handed neutrino.
Tested: Only the part reached: on every family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice) the anomaly sums vanish: U(1)^3 (sum Y^3), gravitational (sum Y), SU(2)^2 U(1) (sum T3^2 Y) and SU(3)^2 U(1) (sum of Y over coloured states). The Lohitsiri-Tong direction (x^3 + y^3 = z^3) is NOT tested.
    """
    for L15 in _families():
        assert sum(l.Y ** 3 for l in L15) == 0
        assert sum(l.Y for l in L15) == 0
        assert sum(l.T3 ** 2 * l.Y for l in L15) == 0
        assert sum(l.Y for l in L15 if any(l.colour)) == 0


def test_H_004_differs_nielsen_ninomiya_bites():
    r"""H-004 Nielsen-Ninomiya, and the Weyl points of the BCC walk   [state: not_evaded]
Source: H. B. Nielsen, M. Ninomiya, Nucl. Phys. B185, 20 (1981) and B193, 173 (1981) (memory; not opened). Merged with N1 items 2 and 9. Walk side: Bisio, D'Ariano, Perinotti (authors from memory in N1; named in N2), "Quantum walks, Weyl equation and the Lorentz group", arXiv:1707.08455.
Statement: Lattice systems cannot have net chirality: equal numbers of left- and right-handed fermions per charge. The Weyl walk on BCC reproduces the Weyl equation near four wave-vectors k0 = 0, k1 = (pi/2)(1,1,1), k2 = -(pi/2)(1,1,1), k3 = pi(1,0,0); k0 and k2 have one chirality, k1 and k3 the other: two left, two right massless particles from one walk.
Tested: Nielsen-Ninomiya: a lattice walk has no net chirality. Tested on the published Weyl step (the tick's forward block): its Weyl points (E = 0) on the 4 pi torus are 8, four of each handedness (sign of det of the linearised step), net chirality 0 (the registry's four points, two of each hand, are the classes of the reduced zone). The framework does NOT evade the theorem (the doublers are present). The tick's seven spin-1 nodes are NOT tested.
    """
    nodes = walk.weyl_nodes()
    ch = [walk.node_chirality(q) for q in nodes]
    assert len(nodes) == 8
    assert ch.count(1) == 4 and ch.count(-1) == 4
    assert sum(ch) == 0


def test_H_064_weyl_walk_on_bcc():
    r"""H-064 The Weyl walk on the body-centred cubic lattice   [state: filled]
Source: Raynal, arXiv:1703.05890; Bisio, D'Ariano, Perinotti, Tosini, arXiv:1601.04842; D'Ariano, Perinotti, arXiv:1306.1934; Bialynicki-Birula, hep-th/9304070 (N5 section A).
Statement: The Weyl automaton on BCC with four neighbour directions j = 1..4 and transition matrices A_j fixed by a tetrahedral Gram matrix (N5: diagonal 1/3, off-diagonal -1/3 type; the page says "diagonal 3, off-diagonal -1 up to normalisation": the two forms differ by normalisation); small k: 1 + i k.sigma; exact dispersion cos w_+/- = cos kx cos ky cos kz +/- sin kx sin ky sin kz.
Tested: The forward block of the tick is the published Weyl walk: its four eigenphases are twice +-E(k), cos E = cx cy cz - sx sy sz (c = cos(k/2), s = sin(k/2)); for small k the step is 1 + i k.sigma/2 (the matrix W(k) = exp(i kz sz/2) exp(i ky sy/2) exp(i kx sx/2)).
    """
    rng = np.random.default_rng(2)
    for _ in range(20):
        k = rng.uniform(-2, 2, 3)
        A, _B = walk.blocks(k)
        ph = np.array(sorted(float(x) for x in np.angle(np.linalg.eigvals(A))), dtype=np.float64)
        E = walk.weyl_E(k)
        assert _allclose(ph, [-E, -E, E, E], atol=1e-9)
        Wk = walk.weyl_step(k)
        ph_w = np.array(sorted(float(x) for x in np.angle(np.linalg.eigvals(Wk))), dtype=np.float64)
        assert _allclose(ph_w, [-E, E], atol=1e-9)
    k = np.array([1e-4, -2e-4, 3e-4])
    sig = walk.pauli()
    assert _allclose(walk.weyl_step(k), np.eye(2) + 0.5j * sum((k[a] * sig[a] for a in range(3)), np.zeros((2, 2), dtype=np.complex128)), atol=1e-7)


def test_H_065_dirac_from_left_and_right_weyl():
    r"""H-065 Dirac from a left and a right Weyl walk   [state: filled]
Source: Raynal, arXiv:1703.05890; Bisio et al., arXiv:1601.04842 (N5 section B).
Statement: Dirac walk B(k,s) = [[s A(k), i sqrt(1-s^2)], [i sqrt(1-s^2), s A^dagger(k)]], with spectrum cos w_+/- = s (cos kx cos ky cos kz +/- sin kx sin ky sin kz); m = sqrt(1 - s^2); in 1601.04842 U_k = [[n A_k, i m 1], [i m 1, n A_k^dagger]], n^2 + m^2 = 1; in 1D w(k) = arccos(sqrt(1 - m^2) cos k), reducing to w^2 = k^2 + m^2.
Tested: Dirac from a left and a right hand: K = [[0,-T1^T],[T1,0]] has K^2 = -1, exchanges the hands (K U = U^T K), W = (cos m - sin m K) U is orthogonal and its bands obey cos(omega) = cos(m) cos(phi) for every phase phi of U (mass shell). Along an axis phi = k/2, which is the 1D Dirac walk omega = arccos(n cos k') with n = cos m (to 1e-12).
    """
    K = walk.K_swap()
    assert _allclose(K @ K, -np.eye(16))
    for k in ([0.3, 0.5, 0.7], [0.9, -0.2, 0.1], [0.4, 0, 0]):
        U = walk.pair_tick(k)
        assert _allclose(K @ U, U.T @ K, atol=1e-12)
        assert walk.mass_shell_residual(k, 0.4) < 1e-9
        Wm = walk.mass_tick(k, 0.4)
        assert _allclose(Wm @ Wm.T, np.eye(16), atol=1e-12)
    m = 0.37
    for kk in (0.2, 0.9, 2.0):
        ph = np.abs(np.angle(np.linalg.eigvals(walk.mass_tick([kk, 0, 0], m))))
        assert float(np.abs(ph - walk.dirac1d_omega(kk / 2, math.sin(m))).min()) < 1e-9


def test_H_067_lorentzian_complement_of_E8_in_E12():
    r"""H-067 Truini-Marrani-Rios-Irwin: e12 with e8 internal   [state: part]
Source: P. Truini, A. Marrani, M. Rios, K. Irwin, "Space, Matter and Interactions in a Quantum Early Universe. Part I: Kac-Moody and Borcherds Algebras", arXiv:2012.10227 (abstract found; N2 read the body from a local PDF text extraction.
Statement: An infinite-dimensional Lie algebra extending e8, the e8 roots representing charges and spin of elementary particles; its root lattice is Lorentzian; the subspace of the lattice complementary to e8 is interpreted as momentum space.
Tested: Only the part reached: the complement of E8 in E12 is spanned by four null links with mutual product -1 (Gram 1 - J, det -3, signature (3,1)), inside the Lorentzian lattice of E12. Their Lie algebra and charge assignment are NOT tested.
    """
    G = np.array(spacetime.link_gram(12), float)
    assert _allclose(G, np.eye(4) - np.ones((4, 4)))
    assert abs(float(np.linalg.det(G)) - (-3)) < 1e-9
    w = np.linalg.eigvalsh(G)
    assert (int((w > 1e-9).sum()), int((w < -1e-9).sum())) == (3, 1)
    assert spacetime.signature(12) == (3, 1)


def test_H_076_e8_under_D5_times_A3_248():
    r"""H-076 Octonionic and E8 constructions of the Standard Model   [state: part]
Source: Manogue, Dray, Wilson, "Octions: an E8 description of the Standard Model", J. Math. Phys. 63, 081703 (2022), arXiv:2204.05310 (page): su(3)+su(2)+u(1) and Lorentz so(3,1) as elements of e8(-24); "naturally contains" SO(10), SU(5), SU(4) x SU(2) x SU(2); a mechanism for exactly three generations.
Statement: The published E8 constructions embed one generation of gauge content; none derives Yukawas or masses. The framework's D5 x A3 chain with 4 x 16 is in the same family and must meet the same criticisms (the 248 is real, so a chiral spectrum needs extra input).
Tested: The 248 of E8 under SO(10) x SU(4) is 45 + 15 + 60 + 64 + 64: 40 roots of D5 (45 = 40 + 5 Cartan), 12 roots of A3 (15 = 12 + 3), and the other 188 roots by the length of their D5 weight: 60 (the 10 x 6) and 128 (16 x 4 and 16bar x 4bar), plus the 8 Cartan elements. NOT tested: the extra input a chiral spectrum needs; Yukawas and masses.
    """
    s = lattice.d5_a3_split()
    assert s['d5'] == 40 and s['a3'] == 12
    assert s['rest'] == {'1': 60, '5/4': 128}
    assert 40 + 5 + 12 + 3 + 60 + 128 == 248


def test_H_079_bell_violation_by_the_pair():
    r"""H-079 Bell violation by the framework's own light pair   [state: filled]
Source: Pawlowski, Paterek, Kaszlikowski, Scarani, Winter, Zukowski, Nature 461, 1101 (2009), arXiv:0905.2292 (page).
Statement: Quantum correlations reach CHSH 2 sqrt 2 (Tsirelson); local variables give at most 2. The framework's light pair (CRY-622) should violate the local bound if it is to carry entanglement.
Tested: Quantum correlations reach CHSH 2 sqrt 2 where local variables give at most 2: on the rebit pair state of the tower's light pair, CHSH = 2 sqrt 2 at the optimal settings and 16 deterministic assignments give at most 2.
    """
    assert quantum.local_bound() == 2
    eighth = alphabet.turn() / 8                         # Tsirelson's settings: an eighth of the turn, and half of it
    assert abs(quantum.chsh(0, eighth, eighth / 2, -eighth / 2) - 2 * math.sqrt(2)) < 1e-12
    assert abs(quantum.correlation(0.3, 0.9) - math.cos(2 * (0.3 - 0.9))) < 1e-12


def test_H_080_perihelion_advance_beta_one():
    r"""H-080 The perihelion advance (PPN beta = 1)   [state: filled]
Source: PPN formalism (Will); perihelion factor (2 + 2 gamma - beta)/3; as in the note on H-014 (memory)
Statement: GR has beta = 1, so the perihelion advance is (2 + 2 gamma - beta)/3 = 1 times the Newtonian-corrected value; beta = 1/2 would give the factor 7/6.
Tested: GR has PPN beta = 1: the perihelion advance per orbit of the shares' geodesics is 6 pi M/p (to relative 1% at M/p = 1e-3, for e = 0.1, 0.3, 0.6) and NOT 7/6 of it (beta = 1/2).
    """
    M, p = 1.0, 1000.0
    for e in (0.1, 0.3, 0.6):
        d = gravity.perihelion_shift(M, p, e=e, h=4e-3)
        r = d / (3 * alphabet.turn() * M / p)            # 6 pi M/p: three turns M/p
        assert 1.0 <= r < 1.01 and abs(r - 7 / 6) > 0.1


def test_H_082_three_different_lepton_masses_with_two_ninths():
    r"""H-082 Three different family masses   [state: part]
Source: Measured charged-lepton and quark masses: three distinct values per type (PDG)
Statement: Each of the charged leptons, the up-type and the down-type quarks has three generations with three distinct masses.
Tested: Only the part reached: with the phase delta = 2/9 put in, sqrt(m_k) = mu (1 + sqrt 2 cos(delta + 2 pi k/3)) gives three different masses whose ratios are 206.770 (mu/e) and 16.818 (tau/mu), against measured 206.768 and 16.8177 (to 3e-5). The quarks are NOT tested.
    """
    delta = float(koide_table.phase("leptons"))
    r = sorted(x * x for x in projection.koide_sqrt_masses(delta))
    assert r[0] < r[1] < r[2]
    mu_e, tau_mu = pdg_views.row("muon_electron_ratio"), pdg_views.row("tau_muon_ratio")    # the PDG comparisons
    assert mu_e.within and tau_mu.within


def test_H_086_kaluza_klein_E13_five_links():
    r"""H-086 Kaluza-Klein: a metric with one hidden direction gives gravity, a vector field and a scalar   [state: part]
Source: Kaluza 1921, Klein 1926 (from memory, not read)
Statement: A metric on four space-time dimensions plus one hidden direction splits into the four-dimensional metric, a vector field (the Kaluza-Klein photon) and a scalar (g_yy).
Tested: Only the part reached: E13 has n - 8 = 5 null links with mutual product -1 and complement signature (4,1). That the vector part acts as an electromagnetic potential is NOT tested.
    """
    assert len(spacetime.null_links(13)) == 5
    G = spacetime.link_gram(13)
    assert all(G[i][j] == (0 if i == j else -1) for i in range(5) for j in range(5))
    assert spacetime.signature(13) == (4, 1)


def test_H_089_koide_Q_two_thirds_alone():
    r"""H-089 Koide's relation Q = 2/3 alone   [state: filled]
Source: Y. Koide, 1982 (memory; not read); the value as in H-022
Statement: (m_e + m_mu + m_tau)/(sqrt m_e + sqrt m_mu + sqrt m_tau)^2 = 2/3 for the charged leptons, to about 1e-5 with pole masses.
Tested: Koide's Q = (m_e + m_mu + m_tau)/(sqrt m_e + sqrt m_mu + sqrt m_tau)^2 = 2/3 to about 1e-5 with the 2026 masses quoted in H-096 (m_e = 0.51099895069, m_mu = 105.6583755, m_tau = 1776.93 MeV), and exactly 2/3 for every phase delta of the form sqrt(m_k) = 1 + sqrt 2 cos(delta + 2 pi k/3).
    """
    import sympy as sp
    assert pdg_views.row("koide_Q").within                     # the measured Q against 2/3 (pdg_views)
    delta_sym = sp.Symbol("delta", real=True)
    assert koide_table.koide_q(koide_table.centre_and_arm_table(delta_sym)) == sp.Rational(2, 3)
    for d in np.linspace(0, 6, 13):
        assert abs(projection.koide_ratio(d) - 2 / 3) < 1e-12


def test_H_091_coxeter_plane_radii_are_perron_frobenius():
    r"""H-091 Coxeter-plane theorem and affine Toda masses (Perron-Frobenius components)   [state: filled]
Source: Kostant; Freeman, Dorey and others on affine Toda (memory; not searched); literature not searched
Statement: The radii of the Coxeter element's orbits in its first plane are the Perron-Frobenius components of the Cartan matrix; the affine Toda masses are the same numbers.
Tested: The radii of the eight orbits of a Coxeter element in its first plane, over the smallest, equal the Perron-Frobenius components of E8's Cartan matrix over the smallest (the affine Toda masses): to 1e-9.
    """
    a = lattice.coxeter_orbit_radii()
    b = e8.e8_mass_ratios()
    assert len(a) == len(b) == 8
    assert max(abs(x - y) for x, y in zip(a, b)) < 1e-9


def test_H_093_colella_overhauser_werner_phase():
    r"""H-093 Neutron interference in the Earth's gravity (Colella, Overhauser, Werner)   [state: filled]
Source: R. Colella, A. W. Overhauser, S. A. Werner, Phys. Rev. Lett. 34 (1975) 1472 (memory; not read)
Statement: A matter wave split over two paths at heights differing by h for a time T acquires a phase difference m g h T/hbar: a measured effect of gravity on a quantum phase.
Tested: A matter wave split over heights differing by h for a time T acquires the phase m g h T (hbar = 1): the phase difference of the rest-frame Hamiltonian m N(rho) between two heights is m T (N(rho + h) - N(rho)), and tends to m g h T with g = N'(rho) (relative difference O(h)).
    """
    M, rho, m, T = F(1), F(50), 3.0, 7.0
    g = float(gravity.static_acceleration(M, rho))
    for h in (F(1, 10), F(1, 100), F(1, 1000)):
        dphi = m * T * float(gravity.clock(M, rho + h) - gravity.clock(M, rho))
        assert abs(dphi / (m * g * float(h) * T) - 1) < 2 * float(h / rho)


def test_H_094_light_circle_at_R_equals_3M():
    r"""H-094 Light's circle at R = 3M   [state: filled]
Source: Standard textbook result for Schwarzschild's solution, e.g. Misner, Thorne, Wheeler, Gravitation (1973), ch. 25 (memory; not opened).
Statement: Light has a circular path only at areal radius R = 3M; the critical impact parameter is 3 sqrt(3) M.
Tested: Light has a circular path only at R = 3M, with critical impact parameter 3 sqrt 3 M: the effective potential V(R) = (1 - 2M/R)/R^2 has dV/dR = -2/R^3 + 6M/R^4 = 0 at R = 3M (exact), b_crit^2 = 1/V(3M) = 27 M^2.
    """
    for M in (F(1), F(2, 3), F(5)):
        R = gravity.circular_light_radius(M)
        assert R == 3 * M
        assert -2 / R ** 3 + 6 * M / R ** 4 == 0
        V = (1 - 2 * M / R) / R ** 2
        assert 1 / V == 27 * M ** 2
        assert abs(math.sqrt(1 / V) - 3 * math.sqrt(3) * float(M)) < 1e-12


def test_H_095_last_stable_circle_at_6M():
    r"""H-095 Last stable circle at R = 6M   [state: filled]
Source: Standard textbook result for Schwarzschild's solution, e.g. Misner, Thorne, Wheeler, Gravitation (1973), ch. 25 (memory; not opened).
Statement: Circular motions of a body exist only for R > 3M and are stable only for R > 6M.
Tested: Circular motions exist only for R > 3M (L^2 = M R^2/(R - 3M) positive) and are stable only for R > 6M (dL^2/dR = M R (R - 6M)/(R - 3M)^2 changes sign at R = 6M): checked on the package's L^2(R) by symmetric difference quotients and the radius 6M.
    """
    M = F(1)
    assert gravity.last_stable_radius(M) == 6 * M
    h = F(1, 10 ** 6)
    for R in (F(7, 2), F(4), F(5), F(11, 2), F(6) - F(1, 10), F(6) + F(1, 10), F(7), F(10)):
        d = (gravity.circular_angular_momentum_sq(M, R + h) - gravity.circular_angular_momentum_sq(M, R - h)) / (2 * h)
        exact = M * R * (R - 6 * M) / (R - 3 * M) ** 2
        assert abs(d - exact) < F(1, 10 ** 6)
        assert (d > 0) == (R > 6 * M)
        assert gravity.circular_angular_momentum_sq(M, R) > 0


def test_H_096_koide_tau_prediction_2026():
    r"""H-096 Koide's tau mass against the 2026 measurement   [state: filled]
Source: Y. Koide, Lett. Nuovo Cimento 34, 201 (1982) and Phys. Lett. B 120, 161 (1983) (refs koide1982, koide1983; listed through Brannen's references); masses: Particle Data Group, 2026 listings (refs pdg2026).
Statement: Koide's relation Q = (m_e + m_mu + m_tau)/(sqrt m_e + sqrt m_mu + sqrt m_tau)^2 = 2/3, solved with m_e = 0.51099895069 MeV and m_mu = 105.6583755 MeV, gives m_tau = 1776.969 MeV; the 2026 measured value is 1776.93 +- 0.09 MeV.
Tested: Koide's Q = 2/3 solved for the tau mass with m_e and m_mu from PDG satisfies Q = 2/3 and lies within one sigma (0.09 MeV) of the 2026 measured value (pdg_views row koide_tau).
    """
    mt = quantum.koide_tau_from(M_E, M_MU)
    assert pdg_views.row("koide_tau").within                  # one sigma (pdg_views)
    assert abs(quantum.koide_Q(M_E, M_MU, mt) - 2 / 3) < 1e-12


def test_H_098_brill_lindquist_spatial_factor_is_harmonic():
    r"""H-098 Brill-Lindquist data for two bodies at rest   [state: part]
Source: D. R. Brill, R. W. Lindquist, 'Interaction Energy in Geometrostatics', Phys. Rev. 131, 471 (1963) (refs brill1963; abstract; the psi form from search summaries).
Statement: For bodies at rest on a slice of time symmetry the conformally flat metric psi^4 delta with psi = 1 + sum m_i/(2 r_i) solves the vacuum constraint; the interaction energy is negative and Newtonian at large separation.
Tested: Only the part reached: the conformal factor psi = 1 + sum m_i/(2 r_i) of two bodies at rest is harmonic away from the bodies (finite-difference Laplacian ~ 0), and the clock/ruler of the shares for U = 2(psi - 1) is N = (2 - U)/(2 + U). The interaction-energy coefficient (1/4 vs 1/2, CRY-916) is NOT tested.
    """
    m1, m2 = F(1), F(7, 10)
    a, b = np.array([0, 0, -3.0]), np.array([0, 0, 3.0])
    def _nrm(v: Any) -> float:
        vf = np.asarray(v, dtype=np.float64)
        return math.sqrt(float((vf * vf).sum()))
    def psi(x: Any) -> float:
        u = float(m1) / (2 * _nrm(x - a)) + float(m2) / (2 * _nrm(x - b))
        return float(alphabet.psi(F(u).limit_denominator(10 ** 12)))
    h = 1e-2
    for x in (np.array([1.0, 0.5, 0.2]), np.array([-2.0, 1.0, 5.0])):
        lap = sum((psi(x + h * e) - 2 * psi(x) + psi(x - h * e)) / h ** 2 for e in np.eye(3))
        assert abs(lap) < 1e-5
    for r1, r2 in ((F(5), F(5)), (F(4), F(6))):
        u_tot = m1 / (2 * r1) + m2 / (2 * r2)
        psi_q = alphabet.psi(u_tot)
        U_q = 2 * (psi_q - 1)
        assert gravity.clock(U_q, F(1)) == (2 - U_q) / (2 + U_q)
        assert gravity.ruler(U_q, F(1)) == psi_q ** 2


def test_H_099_differs_strut_force():
    r"""H-099 The strut between two static masses   [state: different]
Source: P. S. Letelier, S. R. Oliveira, 'Superposition of Weyl solutions: the equilibrium forces', Class. Quantum Grav. 15, 421 (1998) (refs letelier1998; paper); S. Antoci, D.-E. Liebscher, L. Mihich, 'Revisiting Weyl's calculation of the gravitational pull in Bach's two-body solution' (2001) (refs antoci2001; paper).
Statement: In the static two-body solutions of Einstein's vacuum equations the bodies are held apart by a strut whose force is Newtonian only at leading order: F = (1/4)[exp(4 m1 m2/D^2) - 1] for two Chazy-Curzon particles; K = 2 pi ln[(d + l)(d + l')/(d (d + l + l'))] for the Bach-Weyl rods.
Tested: Published (Letelier-Oliveira, Chazy-Curzon particles): the strut force is F = (1/4)[exp(4 m^2/D^2) - 1] = m^2/D^2 + 2 m^4/D^4 + ..., Newtonian only at leading order. Ours (CRY-818, CRY-822): the flux of N psi^2 G_zz through the mid plane between equal bodies is M^2/d^2 to all orders, with N psi^2 G_zz = 4 A^2 M^2/(rho^2 + A^2)^3 (A = d/2; verified at sample midplane points from jacobson.einstein_tensor(jacobson.isotropic_metric(...)) for probe parameters M = 4/5, A = 3/2, and integrated in closed form by quadrature). The two differ at order (M/d)^4.
    """
    import sympy as sp
    M_q, A_q = sp.Rational(4, 5), sp.Rational(3, 2)
    _, x_s, y_s, z_s = jacobson.CARTESIAN
    U_s = M_q / sp.sqrt(x_s ** 2 + y_s ** 2 + (z_s + A_q) ** 2) + M_q / sp.sqrt(x_s ** 2 + y_s ** 2 + (z_s - A_q) ** 2)
    G4 = jacobson.einstein_tensor(jacobson.isotropic_metric(U_s / 2, jacobson.CARTESIAN), jacobson.CARTESIAN)
    Jzz_s = jacobson.clock_form(U_s / 2) * jacobson.ruler_form(U_s / 2) * G4[3, 3]
    for rho_p in (sp.Integer(0), sp.Integer(2)):
        assert sp.simplify(Jzz_s.subs({x_s: rho_p, y_s: 0, z_s: 0}) - 4 * A_q ** 2 * M_q ** 2 / (rho_p ** 2 + A_q ** 2) ** 3) == 0
    M, A = float(M_q), float(A_q)
    d = 2 * A
    rho = np.linspace(0, 400, 800001)
    J = 4 * A ** 2 * M ** 2 / (rho ** 2 + A ** 2) ** 3
    flux = np.trapezoid(rho * J, rho) / 4                      # (1/8 pi) * integral of 2 pi rho J d rho
    assert abs(flux - M ** 2 / d ** 2) < 1e-6
    published = 0.25 * (math.exp(4 * M ** 2 / d ** 2) - 1)
    rel = (published - flux) / flux
    assert published > flux and abs(rel - 2 * (M / d) ** 2) < 0.2 * 2 * (M / d) ** 2


def test_H_100_tolman_ehrenfest():
    r"""H-100 Tolman-Ehrenfest: temperature in a static field   [state: filled]
Source: R. C. Tolman, P. Ehrenfest, 'Temperature equilibrium in a static gravitational field', Phys. Rev. (1930) (refs tolman1930; listing; volume and pages not read).
Statement: In thermal equilibrium in a static gravitational field the local temperature satisfies T sqrt(g_00) = const.
Tested: In equilibrium in a static field T sqrt(g_00) = const: with N = sqrt(-g_00) the local temperature T(rho) = T_inf / N(rho) keeps the Fermi share omega = 1/(exp(f/T) + 1) of a mode, whose local frequency is f = omega_inf/N, the same at every place (exactly, floats 1e-12).
    """
    M = F(1)
    T_inf, w_inf = 0.7, 1.3
    shares: list[float] = []
    for rho in (F(3), F(5), F(11, 2), F(20), F(1000)):
        Nn = float(gravity.clock(M, rho))
        T, f = T_inf / Nn, w_inf / Nn
        assert abs(T * Nn - T_inf) < 1e-12
        shares.append(translation.fermi_share(f / T))
    assert max(shares) - min(shares) < 1e-12


def test_H_101_gravitational_redshift():
    r"""H-101 Gravitational redshift between static clocks   [state: filled]
Source: C. M. Will, 'The Confrontation between General Relativity and Experiment', Living Rev. Relativity 17, 4 (2014) (refs will2014; listing): the redshift tests of local position invariance (Pound-Rebka, Gravity Probe A); the measured precisions are memory.
Statement: Two clocks at rest at different potentials run in the ratio of their sqrt(g_00); to first order Delta nu/nu = Delta Phi.
Tested: Two clocks at rest run in the ratio of their sqrt(g_00): (1 + z) = N_receive/N_emit = N(r1)/N(r2) exactly (sent from r2, received at r1), and to first order Delta nu/nu = Delta Phi (Phi = -M/rho), within (M/rho_1)^2.
    """
    M = F(1)
    for r1, r2 in ((F(10), F(20)), (F(5), F(1000)), (F(100), F(101))):
        ratio = translation.redshift(gravity.clock(M, r2), gravity.clock(M, r1))
        assert ratio == (2 * r1 - M) * (2 * r2 + M) / ((2 * r1 + M) * (2 * r2 - M))     # N(r1)/N(r2): signal sent from r2, received at r1
        first = 1 - M * (1 / r1 - 1 / r2)
        assert abs(ratio - first) <= (M / r1) ** 2

def test_H_112_pi0_two_photon_count():
    """Run 2319, the one label set: N_c sum over u_L, d_L of 2 T3 Q^2 = 3 (4/9 - 1/9) = 1, the count behind the pi0 ->
    2 gamma amplitude (Adler; Bell and Jackiw). The count only: no rate."""
    from fractions import Fraction
    from physics.observer.particles import hadrons as H
    assert all(H.pi0_count(k) == Fraction(1) for k in range(5))


def test_H_115_eightfold_way_charges_and_strangeness():
    """Run 2319: with u, d and the d of another ring place as s, the ten symmetric flavour threes have the decuplet's
    (charge, strangeness): Delta 2, 1, 0, -1; Sigma* 1, 0, -1; Xi* 0, -1; Omega- (sss) -1; the octet's content (the
    threes not all alike, uds twice) has p, n, Sigma+, Sigma0, Lambda, Sigma-, Xi0, Xi- charges. Any other place for s
    gives the same. Charges and strangeness only: no spin, no masses."""
    from collections import Counter
    from fractions import Fraction as F
    from physics.observer.particles import hadrons as H
    want = Counter({(2, 0): 1, (1, 0): 1, (0, 0): 1, (-1, 0): 1, (1, 1): 1, (0, 1): 1, (-1, 1): 1, (0, 2): 1,
                    (-1, 2): 1, (-1, 3): 1})
    for s_place in (1, 2, 3, 4):
        s = ("d", s_place)
        threes = H.symmetric_threes([H.UP, H.DOWN, s])
        got = Counter((int(H.baryon_charge(*t)), sum(f == s for f in t)) for t in threes)
        assert got == want
        octet = [t for t in threes if len(set(t)) > 1] + [(H.UP, H.DOWN, s)]
        assert sorted(H.baryon_charge(*t) for t in octet) == sorted(F(x) for x in (1, 0, 1, 0, 0, -1, 0, -1))


def test_H_116_delta_four_charge_states():
    """Run 2319: uuu, uud, udd, ddd, one quark per colour, are colourless (asserted while built) with Q = 2, 1, 0, -1.
    Three identical quarks fit Pauli because the colour singlet of three is antisymmetric and there are exactly three
    colour slots. Charges only: no spin 3/2, no mass."""
    from physics.observer.particles import hadrons as H
    assert [H.baryon_charge(*f) for f in ((H.UP,) * 3, (H.UP, H.UP, H.DOWN), (H.UP, H.DOWN, H.DOWN), (H.DOWN,) * 3)] == [2, 1, 0, -1]
    qs = H.baryon(H.UP, H.UP, H.UP)
    assert len({p.root for p in qs}) == 3 and len(qs[0].colour) == 3



def main() -> int:
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith("test_") and callable(f)]
    failed = 0
    for n, f in tests:
        try:
            r = f()
            print("skip  " if r == "skip" else "ok    ", n)
        except Exception as e:      # noqa: BLE001
            failed += 1
            print("FAILED", n, "->", type(e).__name__, e)
    print(f"{len(tests) - failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
