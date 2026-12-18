"""The walk's spin and a root's map to the walk (modem.translation.walk_spin, run 2573). Each passing test holds a
proved or computed fact (including complete exclusions over all 240 roots of E8 and the 4D link space of E12; the
Standard Model spin-1/2 target for year_amplitude is in observer/test_dictionary.py)."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.math.alphabet import DALETH
from physics.math.e8 import ROOTS, THETA, Root
from physics.modem.translation import angular_momentum as AM
from physics.modem.translation import walk_spin as WS
from physics.observer import dictionary

FORCE_NAMES = {dictionary.KIND_NAMES[k] for k in AM.FORCE_KINDS}


# ---- 1. the sixteen-component pair step (run 2186, CRY-1975) -------------------------------------------------------

def test_the_two_hands_are_tied_by_t1() -> None:
    """Holds. T1 V_L(q) T1^T = V_R(q)^T (CRY-623) for the hands rebuilt from the quaternion turns; the mass meeting
    W = M(m) U is unitary."""
    rng = np.random.default_rng(2573)
    t1 = WS.t1()
    half = alphabet.half_turn()
    for q in rng.uniform(-half, half, (6, 3)):
        assert np.allclose(t1 @ WS.hand(q, WS.LEFT) @ t1.T, WS.hand(q, WS.RIGHT).T, atol=1e-12)
        w = WS.pair_step(q, 0.4)
        assert np.allclose(w @ w.conj().T, np.eye(16), atol=1e-12)


def test_link_fluxes_keep_continuity_and_the_real_step_is_the_momentum_step() -> None:
    """Holds. Every sub-step is a conditional shift by one unit (P+ = (1 - i G_a)/2 forward, P- backward, ranges
    orthogonal), so the flux through each link is |P+ phi(x)|^2 - |P- phi(x + e_a)|^2 and
    rho(t + 1) - rho(t) = -div j exactly; the step in real space equals U(q, m) in momentum space."""
    rng = np.random.default_rng(1)
    n = 4
    psi = rng.normal(size=(16, n, n, n)) + 1j * rng.normal(size=(16, n, n, n))
    psi /= np.linalg.norm(psi)
    out, flux = WS.real_step(psi, 0.5)
    rho0, rho1 = (np.abs(psi) ** 2).sum(0), (np.abs(out) ** 2).sum(0)
    div = sum(flux[a] - np.roll(flux[a], 1, axis=a) for a in range(3))
    assert np.max(np.abs(rho1 - rho0 + div)) < 1e-14
    assert np.max(np.abs(out - WS.momentum_step(psi, 0.5))) < 1e-12


def test_the_link_current_has_gordons_spin_curl_with_g_two() -> None:
    """Holds (computed in digits; CRY-1975 brought into the package). For a positive-energy spin-1/2 state of the pair
    step at rest, the tick's moment of the link current is sum_x x x j = 2 S / tan m (orbital part L / tan m):
    g = 2 across mass angles in (0, pi/2), to 1e-6.
    tolerance: 1e-6 allows O(fd_step^2) / tan(m) finite-difference truncation from link_current_moment's fd_step=1e-4 (actual max diff ~3.7e-7 at m=0.1)."""
    for m in (0.1, 0.2, 0.3, 0.5, 0.8, 1.0, 1.2, 1.4):
        r = WS.gordon_ratio(m)
        assert abs(r - 1) < 1e-6, (m, r)


# ---- 2. the rest sector: the walk's spin is the left quaternion turn --------------------------------------------------

def test_the_walks_spin_on_the_rest_sector_is_left_quaternion_multiplication() -> None:
    """Holds. At rest the spin-1/2 octet of one hand is (u, -u), u a quaternion on the four forward links; there the
    walk's spin generators are J_a = s (i/2) L_a (s one sign for all three), Casimir 3/4 on all four dimensions: the
    walk's spin is the left turn of one chronon."""
    j_rest, sign = WS.rest_sector_spin(WS.LEFT)
    assert sign in (1, -1)
    for a in range(3):
        assert np.allclose(j_rest[a], sign * 0.5j * WS.LEFT[a], atol=1e-8)
    cas = sum(j @ j for j in j_rest)
    assert np.allclose(cas, 0.75 * np.eye(4), atol=1e-8)
    j_right, _ = WS.rest_sector_spin(WS.RIGHT)
    for a in range(3):
        assert np.allclose(j_right[a], sign * 0.5j * WS.RIGHT[a], atol=1e-8) or \
            np.allclose(j_right[a], -sign * 0.5j * WS.RIGHT[a], atol=1e-8)


# ---- 3. a root on the walk's components, sigma against the walk's spin ------------------------------------------------

def test_sigma_from_the_link_counts_is_run_2571s_screen_spin() -> None:
    """Holds. With x_t, p_t the root's link counts (the bit of tick t on link l(t)), K_a[i][j] = (s_i x s_j)_a and
    sigma = sum_t x_t^T K_x p_t / (4 YEAR) is run 2571's screen spin for every root."""
    for b in ROOTS:
        assert WS.sigma_from_links(b) == AM.screen_spin(b)


def test_the_screens_turn_splits_into_a_left_and_a_right_chronon_of_equal_size() -> None:
    """Holds. In so(4) = su(2)_L + su(2)_R each K_a is a left turn plus a right turn of equal size,
    K_a = sum_b alpha_ab L_b + sum_b beta_ab R_b, with alpha alpha^T = beta beta^T a multiple of 1."""
    alpha, beta = WS.screen_turn_split()
    aa, bb = alpha @ alpha.T, beta @ beta.T
    assert np.allclose(aa, aa[0, 0] * np.eye(3)) and np.allclose(bb, aa)


def test_sigma_is_the_mean_of_the_two_chronons_walk_spins() -> None:
    """Holds (exact). Carried into the screen's axes (S~L = A S^L, S~R = B S^R; A, B signed permutations times one
    half's size: x <- (z, y), y <- (x, z), z <- (y, x)), the walk's spin of the left and the right hand of the chronon
    psi_t = x_t + i p_t gives sigma_a = (S~L_a + S~R_a)/2 on every axis, and the parts across the screen's axis cancel,
    S~L_y = -S~R_y, S~L_z = -S~R_z, for every root."""
    A, B = WS.chronon_frame()
    for M in (A, B):
        assert np.allclose(np.abs(M) @ np.abs(M).T, np.eye(3))
    for b in ROOTS:
        sl, sr = WS.screen_frame_spins(b)
        wl = np.array([float(x) for x in WS.root_walk_spin(b, WS.LEFT)])
        wr = np.array([float(x) for x in WS.root_walk_spin(b, WS.RIGHT)])
        assert np.allclose(A @ wl, [float(x) for x in sl]) and np.allclose(B @ wr, [float(x) for x in sr])
        assert (sl[0] + sr[0]) / 2 == WS.sigma_from_links(b)
        assert sl[1] + sr[1] == 0 and sl[2] + sr[2] == 0


def test_the_two_halves_are_equal_only_on_the_clocks_roots_and_four_up_quarks() -> None:
    """The guess P3 (sigma_L = sigma_R = sigma/2 for every root) holds on 32 roots only. The two chronons carry equal
    spin along the screen's axis and none across it on 32 roots: the 28 roots of the tick's clocks (gluons +1/2 each, W -1/2,
    ring -2/5 and -1/10) and 2 u + 2 u^c. On every other root the two chronons' spins differ and tilt off the axis."""
    equal = Counter()
    for b in ROOTS:
        sl, sr = WS.screen_frame_spins(b)
        if sl == sr:
            equal[dictionary.name(b)] += 1
            assert sl[1] == sl[2] == 0
    assert equal == Counter({"ring": 20, "gluon": 6, "W": 2, "u": 2, "u^c": 2})
    clock = Counter((dictionary.name(b), WS.screen_frame_spins(b)[0][0]) for b in ROOTS if dictionary.name(b) in ("gluon", "W", "ring"))
    assert clock == Counter({("gluon", Fraction(1, 2)): 6, ("W", Fraction(-1, 2)): 2,
                             ("ring", Fraction(-2, 5)): 10, ("ring", Fraction(-1, 10)): 10})


# ---- 4. E9's theta and the families --------------------------------------------------------------------------------

def test_the_theta_doublets_are_not_the_families() -> None:
    """Result (CRY-NEW-388, run 2573): enumerated over all 240 roots of E8 with <b, theta> odd (WS.theta_doublets) and
    all 56 doublets {b, b - theta} (WS.theta_partner_names). theta is itself a family root (Qbar); the 112 roots with
    <b, theta> = +-1 (j = 1/2 under E9's node) hold 92 family roots and 20 force and ring roots (ring 8, X 6, gluon 4,
    W 2), differing from the families' 200 in 128 roots (best class mismatch 88). The 56 doublets pair two family
    roots 36 times and a family with a force or ring root 20 times (92 = 2 x 36 + 20)."""
    assert dictionary.name(Root(THETA)) == "Qbar"
    d = WS.theta_doublets()
    fam = AM.family_roots()
    assert WS.theta_doublet_names() == Counter({"Q": 15, "Qbar": 15, "d": 14, "d^c": 14, "L": 10, "Lbar": 10,
                                                "ring": 8, "X": 6, "u": 6, "u^c": 6, "gluon": 4, "W": 2,
                                                "e": 1, "e^c": 1})
    assert len(d & fam) == 92 and len(d ^ fam) == 128 and AM.best_family_mismatch() == 88
    pairs = WS.theta_partner_names()
    both = sum(n for (x, y), n in pairs.items() if x not in FORCE_NAMES and y not in FORCE_NAMES)
    assert sum(pairs.values()) == 56 and both == 36


def test_no_involution_of_e8_has_the_families_as_its_minus_space() -> None:
    """Holds (P5). The -1 space of an involution exp(i pi h) of the torus on the 248 has dimension 0, 112 or 128; every
    involution of E8 is conjugate to one of the torus (textbook: all automorphisms of E8 are inner, and an element of
    finite order of a compact connected group lies in a maximal torus), so no involution has a 200-dimensional -1
    space, and the families' sign under a full turn is not an element of E8."""
    dims = WS.involution_minus_dimensions()
    assert set(dims) == {0, 112, 128}
    assert len(AM.family_roots()) not in dims


# ---- 5. E12's so(3) on the screen, and the chronon's half -------------------------------------------------------------

def test_e12s_rotations_give_a_roots_loop_spin_one_or_zero_only() -> None:
    """Result (CRY-NEW-388, run 2573): enumerated over the 4D link representation of E12's spatial so(3) and all 240
    roots of E8 (WS.loop_spins). The rotations of E12's three space axes keep E12's link Gram and the observer's time
    w = sum n_i, and have Casimir {0, 2, 2, 2} on the link space: j = 0 (time) + 1 (space). Every root's year loop in
    that space carries j = 0 and j = 1 only, family or force; no root carries j = 1/2."""
    gens = WS.space_rotations()
    gram = WS.e12_link_gram()
    w = np.ones(4)
    for g in gens:
        assert np.allclose(g.T @ gram + gram @ g, 0) and np.allclose(g @ w, 0)
    assert sorted(np.round(np.linalg.eigvals(WS.rotation_casimir()).real, 9)) == [0, 2, 2, 2]
    for b in ROOTS:
        assert set(WS.loop_spins(b)) <= {0, 1}


def test_the_years_link_amplitude_is_a_chronon_on_exactly_the_movers() -> None:
    """Holds (P7) on the families, and the 12 X move too. The year's link amplitude is the day sum on every link,
    u(a) = sum_t g_t e_l(t) = f(a) (1, 1, 1, 1) = 2 f(a) w, w = (1 + e_x + e_y + e_z)/2 (f = -6 Y, the hypercharge).
    It is non-zero on the 212 roots with hypercharge (the 200 of the families and the 12 X) and zero on the 28 of the
    tick's clocks (W, gluons, ring); a non-zero u is pure time for the screen's so(3) (j = 0) and spin 1/2 under the
    left turn (the walk's spin, Casimir 3/4)."""
    for b in ROOTS:
        f = sum(g for _, g in WS.link_steps(b)[:DALETH])
        assert WS.year_amplitude(b) == (f, f, f, f)
    moving = {b for b in ROOTS if any(WS.year_amplitude(b))}
    assert len(moving) == 212
    assert Counter(dictionary.name(b) for b in set(ROOTS) - moving) == Counter({"ring": 20, "gluon": 6, "W": 2})
    assert moving - AM.family_roots() == {b for b in ROOTS if dictionary.name(b) == "X"}
    for b in moving:
        u = np.asarray(WS.year_amplitude(b), dtype=float)
        assert np.allclose(WS.rotation_casimir() @ u, 0)
        assert WS.left_spin_casimir(u) == 0.75


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
