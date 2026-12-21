"""Storeys above E9 (E10, E11, E13..E16, run 2541): d = n - 9 space directions, k = n - 8 null links,
Tangherlini black holes, sphere areas, Green's functions, Coxeter boost shares, and d = 3 uniqueness."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics import config
from physics.observer import spacetime
from physics.math.alphabet import BETH, DALETH
from physics.math.e8 import series as S
from physics.observer.spacetime import higher as H
from physics.data import planck as PL
from physics.data import published as P
from physics.data import pdg as PDG
from physics.tests.targets import expected_failure, run_module

HIGHER = (10, 11, 13, 14, 15, 16)
LINKS_E16 = H.link_count(H.E16)


def test_link_kinematics_and_light_speed_in_d_space_directions() -> None:
    """For E10..E16 (k = n - 8 null links, d = n - 9 space directions):
    - m^2 = (sum c_j)^2 - sum c_j^2 = T^2 - |p|^2 with T^2 = ((k-1)/k)(sum c_j)^2 and |p|^2 = sum (c_j - E)^2;
    - single link e_i has m^2 = 0 and |p|/T = 1; rest body (1,...,1) has |p| = 0 and m^2 = k(k-1);
    - tight-frame simplex vectors v_1..v_k in R^d obey sum v_j v_j^T = I_d and 1 - P_d(q) = |q|^2/(2k) + O(q^4),
      giving walk light speed 1/sqrt(k) (1/2 at E12);
    - Hurwitz-Radon spinor step holds at k = 2, 4, 8 (E10, E12, E16) and fails at k = 3, 5, 6, 7 (E11, E13, E14, E15)."""
    for n in range(10, 17):
        d = H.space_dim(n)
        k = H.link_count(n)
        assert d == n - 9 and k == n - 8 == d + 1
        assert spacetime.signature(n) == (d, 1)

        # Single link: light (m^2 = 0, |p|/T = 1)
        e0 = tuple(1 if j == 0 else 0 for j in range(k))
        kin_l = H.link_kinematics(e0, n)
        assert kin_l["mass_sq"] == 0
        assert kin_l["p_sq"] == kin_l["T_sq"] == Fraction(k - 1, k)
        assert spacetime.link_reading(e0, n) == ("light", Fraction(0))

        # Rest body (1,...,1) and boosted body (2, 1, ..., 0)
        rest = (1,) * k
        kin_r = H.link_kinematics(rest, n)
        assert kin_r["p_sq"] == 0 and kin_r["mass_sq"] == k * (k - 1)
        assert spacetime.link_reading(rest, n) == ("body", Fraction(-k * (k - 1)))

        sample = tuple((j % 3) + 1 for j in range(k))
        kin_s = H.link_kinematics(sample, n)
        assert kin_s["mass_sq"] == kin_s["T_sq"] - kin_s["p_sq"]
        assert spacetime.link_reading(sample, n)[1] == -kin_s["mass_sq"]

        # Tight-frame simplex vectors in R^d and scalar walk dispersion
        V = H.simplex_vectors(d)
        assert V.shape == (k, d)
        assert np.allclose(V.sum(axis=0), 0.0, atol=1e-12)
        assert np.allclose(V @ V.T, np.eye(k) - np.ones((k, k)) / k, atol=1e-12)
        assert np.allclose(V.T @ V, np.eye(d), atol=1e-12)

        q = np.zeros(d)
        q[0] = 1e-4
        one_minus_p = 1.0 - H.walk_symbol(q, d)
        assert abs(one_minus_p / (q[0] ** 2 / (2.0 * k)) - 1.0) < 1e-6
        assert abs(H.walk_light_speed(n) - 1.0 / math.sqrt(k)) < 1e-15

    assert H.walk_light_speed(12) == 0.5
    assert [n for n in range(10, 17) if spacetime.has_step(n - 8)] == [10, 12, 16]
    assert [n for n in range(10, 17) if not spacetime.has_step(n - 8)] == [11, 13, 14, 15]


def test_sphere_area_and_green_falloff_in_d_dimensions() -> None:
    """Sphere surface coefficient Omega_{d-1} and d-dimensional Laplacian Green's function for d = 1..7 (E10..E16):
    - d = 1..7: Omega_{d-1} = 2, 2 pi, 4 pi, 2 pi^2, 8/3 pi^2, pi^3, 16/15 pi^3;
    - d = 1 (E10): linear Green's function -r/2 (no decay);
    - d = 2 (E11): logarithmic -ln(r)/(2 pi) (no decay);
    - d >= 3 (E12..E16): G(r) = r^{-(d-2)} / ((d-2) Omega_{d-1}), decaying with force ~ r^{-(d-1)}."""
    expected_omega = {
        1: (Fraction(2), 0),
        2: (Fraction(2), 1),
        3: (Fraction(4), 1),
        4: (Fraction(2), 2),
        5: (Fraction(8, 3), 2),
        6: (Fraction(1), 3),
        7: (Fraction(16, 15), 3),
    }
    r = sp.Symbol("r", positive=True)
    h = alphabet.half_turn_exact()                       # pi, the half turn (Gamma's sqrt(pi) is the library's)
    for d in range(1, 8):
        coeff, p_pow = H.sphere_area_coeff(d)
        assert (coeff, p_pow) == expected_omega[d]
        omega_sym = sp.Rational(coeff.numerator, coeff.denominator) * h ** p_pow
        gamma_exact = sp.gamma(sp.Rational(d, 2))
        assert sp.simplify(omega_sym - 2 * h ** sp.Rational(d, 2) / gamma_exact) == 0

        gf = H.green_falloff(d)
        if d == 1:
            assert gf["kind"] == "linear" and gf["decays"] is False
        elif d == 2:
            assert gf["kind"] == "logarithmic" and gf["decays"] is False
        else:
            assert gf["kind"] == "power" and gf["decays"] is True
            assert gf["exponent"] == d - 2 and gf["force_exponent"] == d - 1
            # Verify radial d-D harmonicity: (d^2/dr^2 + (d-1)/r d/dr) r^{-(d-2)} == 0
            g_sym = r ** (-(d - 2))
            lap = sp.diff(g_sym, r, 2) + sp.Rational(d - 1) / r * sp.diff(g_sym, r)
            assert sp.simplify(lap) == 0


def test_tangherlini_schwarzschild_from_modem_shares_for_d_ge_3() -> None:
    """For d >= 3 (E12..E16): with u = mu / (4 rho^{d-2}), N = (1-u)/(1+u), psi^2 = (1+u)^2, R^{d-2} = rho^{d-2} psi^2,
    the Tangherlini clock identity N^2 = 1 - mu / R^{d-2} holds identically over Fractions, and dM = T_H dS gives
    S = A_H / 4. Fails for d = 1, 2 (E10, E11: no asymptotically flat decaying potential)."""
    for d in (1, 2):
        try:
            H.tangherlini_clock_ruler(Fraction(1), Fraction(4), d)
        except ValueError:
            pass
        else:
            raise AssertionError(f"Expected ValueError for d={d}")

    mu_s, r_h = sp.symbols("mu R_H", positive=True)
    h = alphabet.half_turn_exact()                       # pi, the half turn
    for d in range(3, 8):
        for mu in (Fraction(1), Fraction(3, 2)):
            for rho in (Fraction(2), Fraction(5)):
                res = H.tangherlini_clock_ruler(mu, rho, d)
                assert res["N"] ** 2 == 1 - mu / res["R_pow"]
                assert res["horizon_R_pow"] == mu

        # Symbolic Bekenstein-Hawking check in d space dimensions (G_D = 1):
        # M(R_H) = (d - 1) Omega_{d-1} R_H^{d-2} / (16 pi), T_H = (d - 2) / (4 pi R_H),
        # so dM / T_H = ((d-1)/4) Omega_{d-1} R_H^{d-2} dR_H = d(A_H / 4).
        coeff, p_pow = H.sphere_area_coeff(d)
        omega = sp.Rational(coeff.numerator, coeff.denominator) * h ** p_pow
        mass_h = (d - 1) * omega * r_h ** (d - 2) / (16 * h)
        t_h = sp.Rational(d - 2, 4) / (h * r_h)
        area_h = omega * r_h ** (d - 1)
        assert sp.simplify(sp.diff(mass_h, r_h) / t_h - sp.diff(area_h / 4, r_h)) == 0


def test_coxeter_boost_shares_entropy_temperature_and_info_above_e9() -> None:
    """E10, E11, E13..E16 Coxeter boost state (one turn y = ln lambda_n), clocks, and tick laws:
    - every n = 10..16 has lambda_n > 1, u = tanh y, N = lambda_n^-2, 4 alpha omega = sech^2 y, 1/T = -2 ln lambda_n,
      psi = 1 + tanh y, E:Q = 1:lambda_n^2, h(y) = ln(2 cosh y) - y tanh y, k_B = 1, link bits log2(n-8);
    - gimel (clock 3 Phi_3) enters only at E12 and E15 (clocks {2: 1, 3: 1}); absent at E10, E11, E13, E14, E16;
    - k link stacks (n - 8) give E_{k daleth} = mc^2/(n - 8) and kappa walk unit sqrt(d daleth / 2)."""
    for n in HIGHER:
        st = H.coxeter_boost_state(n, turns=1)
        lam = S.stretch_exact(n)
        y = math.log(lam)
        assert lam > 1.0
        assert abs(st["y"] - y) < 1e-12
        assert abs(st["u"] - math.tanh(y)) < 1e-12
        assert abs(st["N"] - lam ** -2) < 1e-12
        assert abs(st["four_alpha_omega"] - 1.0 / math.cosh(y) ** 2) < 1e-12
        assert abs(st["inv_T"] - (-2.0 * y)) < 1e-12
        assert abs(st["psi"] - (1.0 + math.tanh(y))) < 1e-12
        assert abs(st["omega"] / st["alpha"] - lam ** 2) < 1e-11
        expected_h = math.log(2.0 * math.cosh(y)) - y * math.tanh(y)
        assert abs(st["entropy_nat"] - expected_h) < 1e-12
        assert abs(st["link_bits"] - math.log2(n - 8)) < 1e-12
        assert st["link_stacks"] == n - 8
        assert st["has_clock_3"] is (n == 15)
        assert abs(H.walk_scale_unit(n) - math.sqrt((n - 9) * DALETH / 2.0)) < 1e-12
        assert abs(H.period_energy_fraction(n) - Fraction(1, n - 8)) == 0

    assert H.walk_scale_unit(12) == 3.0 * math.sqrt(5.0)
    assert float(config.get("k_B")) == 1.0


def test_d_equals_3_uniqueness_cannot_be_above_e9() -> None:
    """Why d != 3 / k != 4 storeys (E10, E11, E13..E16) cannot hold standard 3D constants or the 4-link year:
    - Ehrenfest stability of Kepler/Coulomb bound orbits (d > 2 and 4 - d > 0) holds ONLY at d = 3 (E12);
    - gauge coupling length dimension [g^2] = L^(d-3) vanishes ONLY at d = 3 (E12), so dimensionless
      alpha, alpha_em, alpha_W, alpha_s, sin^2 theta_W cannot exist at E10, E11, E13..E16;
    - k * daleth = beth holds ONLY at k = 4 (E12); E16 (k = 8) has 8 daleth = 2 beth and C(8,4) = 70 four-link stages;
    - alpha_G = alpha_em 2^-beth and N alpha_G^2 = 16 beth both require d = 3, k = 4."""
    for n in range(10, 17):
        d = H.space_dim(n)
        k = H.link_count(n)
        assert H.ehrenfest_stable_orbits(d) is (d == 3)
        assert (H.gauge_coupling_length_dim(d) == 0) is (d == 3)
        assert H.has_four_link_year(n) is (n == 12)
        if n != 12:
            assert k * DALETH != BETH
    assert 8 * DALETH == 2 * BETH
    assert spacetime.stages_of_our_kind(8, 4) == 70


# ---- the other link sets at E16, seen from ours (run 2245, CRY-2095) --------------------------------------------------

def test_link_sets_at_e16_share_the_span_of_their_common_links() -> None:
    """E16's eight null links have Gram 1 - J (CRY-1609); a link set of our kind is the span of four of them, 70 sets
    (CRY-899). Two sets that share k links share exactly the span of those links: a (k - 1) + 1 spacetime for k >= 2,
    a ray of light for k = 1 (signature (positive, negative, zero) of the Gram on k links)."""
    assert H.shared_signature(1) == (0, 0, 1)
    for k in (2, 3, 4):
        assert H.shared_signature(k) == (k - 1, 1, 0), k


def test_a_link_outside_ours_lands_at_rest() -> None:
    """Every link outside our set projects onto our set as T/3, T the sum of our four links: time-like, along our own
    time (at rest), squared length -4/3; the sum of all eight links lands on every set as (7/3) T_S."""
    for j, proj in H.outside_link_projections().items():
        assert proj == Fraction(1, 3), j
    assert H.squared_length_of_the_outside_link() == Fraction(-4, 3)
    assert H.all_links_on_every_set() == Fraction(7, 3)


def test_the_overlap_of_whole_link_sets() -> None:
    """The product of the principal cosines between our set A and another B, |det G_AB| / sqrt|det G_AA det G_BB|, is
    1, 1/3, 0, 0, 0 for k = 4, 3, 2, 1, 0 shared links, on 1, 16, 36, 16, 1 sets; over all 70 it sums to 19/3, over the
    other 69 to 16/3 (facts of the package; that 16/3 is the measured ratio of dark to ordinary matter is the target
    below, a lead: CRY-2095)."""
    by_k = H.overlaps_by_shared_links()
    assert {k: len(v) for k, v in by_k.items()} == {4: 1, 3: 16, 2: 36, 1: 16, 0: 1}
    assert {k: set(v) for k, v in by_k.items()} == {4: {1}, 3: {Fraction(1, 3)}, 2: {0}, 1: {0}, 0: {0}}
    assert H.overlap_of_the_others() == Fraction(16, 3)


def test_the_package_mass_law_reads_another_set_as_a_vector() -> None:
    """Run 2702. The package's mass of a thing on links is m^2 = -<v, v> (spacetime.link_reading), of degree one in the
    counts, and gravity takes M linearly (observer.spacetime.gravity). Another set B's body at rest T_B, projected onto ours,
    P_A(T_B) = (the shared links) + ((4 - s)/3) T_A, has m^2 / m_A^2 = 10/9, 23/18, 3/2, 16/9 for s = 3, 2, 1, 0 shared
    links (CRY-1518) and energy along our time <T_B, T_A>/<T_A, T_A> = (16 - s)/12. Summed over the other 69: energy
    242/3, squared mass 806/9, mass sum_s N_s sqrt(m^2/m_A^2); their light along their own unshared links, each landing
    at T_A/3, 140/3. No vector reading leaves out the sets sharing two links or fewer, so none gives the overlap 16/3."""
    by_s = H.projected_mass_squared_by_shared()
    assert by_s == {3: Fraction(10, 9), 2: Fraction(23, 18), 1: Fraction(3, 2), 0: Fraction(16, 9)}
    assert H.projected_energy_of_the_others() == Fraction(242, 3)
    assert H.projected_mass_squared_of_the_others() == Fraction(806, 9)
    assert H.projected_light_of_the_others() == Fraction(140, 3)
    counts = {s: len(v) for s, v in H.overlaps_by_shared_links().items()}
    m = H.projected_mass_of_the_others()
    assert abs(m - sum(counts[s] * math.sqrt(r) for s, r in by_s.items())) < 1e-12
    assert abs(m - float(H.overlap_of_the_others())) > 1


def test_what_is_new_in_a_set_weighs_its_overlap_only_on_the_sheet_neighbours() -> None:
    """Run 2702. Read with the package's mass law, the part of B outside ours, P_A(sum of B's 4 - s unshared links) =
    ((4 - s)/3) T_A, weighs (4 - s)/3 of our body: 1/3 for the 16 sets sharing three links, exactly their overlap as
    whole sets; but 2/3, 1, 4/3 for the 53 sharing two links or fewer, whose overlap is 0 (they add 124/3). So the mass
    law and the overlap agree on the sheet neighbours and part on the rest: the 16/3 needs the sets whose four links
    land on fewer than four directions of ours (two or more links on the same T_A/3) to weigh nothing."""
    by_s = H.unshared_mass_by_shared()
    assert by_s == {3: Fraction(1, 3), 2: Fraction(2, 3), 1: Fraction(1), 0: Fraction(4, 3)}
    overlaps = H.overlaps_by_shared_links()
    assert by_s[3] == overlaps[3][0]
    assert sum(len(overlaps[s]) * by_s[s] for s in by_s) == H.projected_light_of_the_others()
    assert sum(len(overlaps[s]) * by_s[s] for s in (2, 1, 0)) == Fraction(124, 3)


def test_the_overlap_of_sets_by_storey_and_size() -> None:
    """Run 2702. On k null links with Gram 1 - J (E_(8+k)), a set of m links: a link outside the set lands on it as
    T/(m - 1); only the m (k - m) sets sharing m - 1 links overlap it, each by 1/(m - 1), so the others overlap it by
    m (k - m)/(m - 1) (16/3 at E16 with m = 4; 4 at E15, 20/3 at E17, 0 at E12), and squared by m (k - m)/(m - 1)^2
    (16/9). The signed products det G_AB / |det G_AA|, sets taken in the links' own order, are +1/(m - 1) and -1/(m - 1)
    and cancel for even m (0 at E16, 8 of each sign): the 16/3 is the unsigned overlap (the prediction of one sign
    failed, run 2702)."""
    for k in range(5, 13):
        for m in range(2, k - 1):
            assert H.landing_share(k, m) == Fraction(1, m - 1), (k, m)
            assert H.blade_overlap_sum(k, m) == Fraction(m * (k - m), m - 1), (k, m)
            assert H.blade_overlap_sum(k, m, power=2) == Fraction(m * (k - m), (m - 1) ** 2), (k, m)
            if m % 2 == 0:
                assert H.signed_blade_sum(k, m) == 0, (k, m)
    assert H.blade_overlap_sum(LINKS_E16, 4) == H.overlap_of_the_others() == Fraction(16, 3)
    assert H.blade_overlap_sum(4, 4) == 0


def test_what_is_new_in_another_set_lands_cold_and_its_whole_body_lands_hot() -> None:
    """Run 2802. Two readings of another set in ours, each with its weight and its speed here (speed^2 = the space
    part over the time part of what lands, in units of light's). What is new in the set (its links outside ours)
    lands along our time alone, at rest, for every one of the 69 sets: cold; on the 16 sets sharing three links it
    weighs 16/3. The set's whole body at rest, shared links and all, lands moving: at 3/13 of light's speed from a
    set sharing three links (CRY-1518), and that reading weighs 78.5. So the one reading that gives the measured
    ratio is the one that gives cold matter, and counting the shared links again gives hot matter and 78."""
    new, body = H.landing_speed_squared_by_shared("new"), H.landing_speed_squared_by_shared("body")
    assert new == {3: 0, 2: 0, 1: 0, 0: 0}
    assert body[3] == Fraction(9, 169) and all(v > 0 for s, v in body.items() if s > 0) and body[0] == 0
    counts = {s: len(v) for s, v in H.overlaps_by_shared_links().items()}
    assert counts[3] * H.unshared_mass_by_shared()[3] == H.overlap_of_the_others() == Fraction(16, 3)
    assert abs(H.projected_mass_of_the_others() - 78.489) < 1e-3


def test_only_the_sets_sharing_three_links_land_on_every_place_of_ours() -> None:
    """Run 2803. A place of a set is a whole-number sum of its four links; it lands in ours by the projection. For a
    set sharing three links the landing is one to one, the landed places hold ours with index 3 (one in three of its
    places is a place of ours, the overlap 1/3 counted), and every place of ours is landed on exactly once. For a set
    sharing two links, one, or none, the landing is many to one onto a plane, a line, a point of our space (with our
    time): 36 planes, 16 lines, 1 point, and no place of ours off them is reached. So a content that is everywhere
    in ours comes from the 16 sets alone; the other 53 are not weightless, they are somewhere."""
    by_s: dict[int, set] = {}
    for B in H._others(LINKS_E16, 4):
        s = len(set(range(4)) & set(B))
        by_s.setdefault(s, set()).add((H.landing_rank(B), H.share_of_its_places_on_ours(B), H.every_place_of_ours_is_reached(B)))
    assert by_s == {3: {(4, Fraction(1, 3), True)}, 2: {(3, None, False)}, 1: {(2, None, False)}, 0: {(1, None, False)}}
    assert H.space_dimensions_reached() == {3: 16, 2: 36, 1: 16, 0: 1}
    assert all(H.share_of_its_places_on_ours(B) == H.set_overlap(B) for B in H._others(LINKS_E16, 4)
               if H.landing_rank(B) == 4)
    # counted on a box of places, not only by the determinant: one to one, and each place of ours once
    assert H.landings_on_a_box((0, 1, 2, 4), 3) == {"on_ours": 1029, "places_of_ours": 1029, "most_on_one": 1}
    assert H.landings_on_a_box((0, 1, 4, 5), 3)["most_on_one"] == 7
    assert H.landings_on_a_box((4, 5, 6, 7), 3)["places_of_ours"] == 9


def test_the_shared_window_drifts_and_what_lands_through_the_whole_set_does_not() -> None:
    """Run 2804. Two sets sharing s links share a span, the window (CRY-2095, Lean CRY-902). (1) The window's own rest
    frame, the sum of the shared links, moves through ours at speed^2 1/9, 1/3, 1 for s = 3, 2, 1. (2) Between ours
    and a set sharing three links the squared principal cosines are 1, 1, 1, 1/9: three directions are the same, the
    fourth is tilted, and the overlap 1/3 is that one cosine. (3) What is new in the other set, landed by the whole
    projection, is at rest (run 2802); landed on the window alone it would drift with the window. (4) The law is the
    same both ways: ours lands on the other as the other lands on ours. (5) The sixteen windows' drifts add to zero."""
    assert H.window_speed_squared_by_shared() == {3: Fraction(1, 9), 2: Fraction(1, 3), 1: Fraction(1)}
    assert H.principal_cosines_squared((0, 1, 2, 4)) == (Fraction(1, 9), Fraction(1), Fraction(1), Fraction(1))
    assert H.landing_speed_squared_by_shared("new")[3] == 0
    assert H.new_through_the_window_speed_squared() == {3: Fraction(1, 9), 2: Fraction(1, 3)}
    ours = (0, 1, 2, 3)
    for B in H._others(LINKS_E16, 4):
        assert H.set_overlap(B, ours) == H.set_overlap(ours, B)
        assert H.speed_squared_of(H.new_in(ours, B), B) == H.speed_squared_of(H.new_in(B, ours), ours)
    assert H.speed_squared_of(H.new_in(ours, (0, 1, 2, 4)), (0, 1, 2, 4)) == 0
    drifts = [H.window_drift(B) for B in H._others(LINKS_E16, 4) if len(set(B) & set(ours)) == 3]
    assert len(drifts) == 16 and len(set(drifts)) == 4
    assert all(sum(d[i] for d in drifts) == 0 for i in range(LINKS_E16))


def test_the_sets_sharing_two_links_are_three_alike_groups_of_twelve() -> None:
    """Run 2807. A set sharing two links with ours keeps a pair of our links, and the pair with the pair left over is
    one of the three pairings of four (CRY-1620, Lean CRY-1692: the three directions of space). The 36 sets are three
    groups of twelve, a group a pairing. A permutation of our four links keeps the links' Gram and carries the groups
    into each other, so every reading of the landing (overlap, rank, cosines, the body's landed mass and speed) has
    one value on all three: by the links alone the three groups weigh the same."""
    groups = H.sets_by_pairing()
    assert sorted(groups) == [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    assert [len(v) for v in groups.values()] == [12, 12, 12]
    readings = {pairing: sorted(H.landing_readings(B) for B in sets) for pairing, sets in groups.items()}
    assert len({tuple(v) for v in readings.values()}) == 1
    assert len(set(readings[((0, 1), (2, 3))])) == 1                     # and one value inside a group
    turn = (1, 2, 0, 3, 4, 5, 6, 7)                                       # our first three links turned
    g = spacetime.link_gram(H.E16)
    assert all(g[turn[i]][turn[j]] == g[i][j] for i in range(8) for j in range(8))
    assert {tuple(sorted(turn[i] for i in B)) for B in groups[((0, 1), (2, 3))]} == set(groups[((0, 3), (1, 2))])


def test_koides_two_thirds_has_no_place_in_fractions_on_three_links() -> None:
    """Run 2807. For amounts a on three links (the links two sets sharing three have in common), with
    Q = sum a^2/(sum a)^2: speed^2 = (3 Q - 1)/2 (run 2802), so Koide's Q = 2/3 is speed^2 = 1/2, the cone
    3 sum a^2 = 2 (sum a)^2. No whole numbers but 0, 0, 0 lie on it, so no fractions do: 3 sum a^2 - 2 (sum a)^2 is
    odd or twice an odd number unless a, b, c are all even, and then a/2, b/2, c/2 lie on it too. The measured
    leptons do sit on the cone (data.pdg), so their amounts on three links are not counts."""
    three = (0, 1, 2)
    for a in ((1, 2, 3), (0, 1, 4), (5, -1, 2), (7, 7, 1)):
        v = tuple(a) + (0,) * 5
        q = Fraction(sum(x * x for x in a), sum(a) ** 2)
        assert H.speed_squared_of(v, three) == (3 * q - 1) / 2
        assert (H.koide_cone(a) == 0) == (H.speed_squared_of(v, three) == Fraction(1, 2))
    assert H.whole_points_on_koides_cone(40) == ()
    assert all(H.koide_cone((a, b, c)) % 4 != 0 for a in range(4) for b in range(4) for c in range(4)
               if (a % 2, b % 2, c % 2) != (0, 0, 0))
    roots = [math.sqrt(PDG.mass(x).value) for x in ("S003", "S004", "S035")]
    q = sum(r * r for r in roots) / sum(roots) ** 2
    assert abs((3 * q - 1) / 2 - 0.5) < 1e-4


@expected_failure("run 2807: by the links alone the three groups of twelve are carried into each other by permutations "
                  "of our links, so the landing gives the three one mass; what tells the generations apart in the "
                  "package is the day sums F, F + 1, F + 2, F + 3 under the turn of four, on E8's side, and nothing "
                  "ties a generation to a link or a pairing")
def test_target_the_charged_leptons_mass_ratios_come_from_the_landing_on_the_pairings() -> None:
    """Target (PDG, data.pdg): the masses of the muon and the tau over the electron's come from the landing of the
    three groups of sets sharing two links, one group a family."""
    m = H.family_masses_from_the_pairings()
    assert abs(m[1] / m[0] - PDG.mass("S004").value / PDG.mass("S003").value) < 1e-3 * PDG.mass("S004").value / PDG.mass("S003").value
    assert abs(m[2] / m[0] - PDG.mass("S035").value / PDG.mass("S003").value) < 1e-3 * PDG.mass("S035").value / PDG.mass("S003").value


def test_content_along_the_one_new_link_is_light_there_and_cold_mass_here_and_meets_nothing() -> None:
    """Run 2806. What is new in a set B sharing three links with ours is its one link n_j outside ours. Content that
    runs along that link alone: (1) is light in B (the link is null); (2) lands in ours at rest, as (1/3) T_A a step,
    m^2 = 4/3, and stays at one place of our space however long it runs; (3) meets nothing of its own kind: two such
    runs along the same link never share a place unless they start on one, and along two different outside links they
    cross at most once; (4) a body of B, which also steps along the shared links, moves in our space. Counted by set
    (sixteen, a third each) it weighs 16/3; counted by link (four outside links, a third each) it weighs 4/3."""
    B = (0, 1, 2, 4)
    assert H._form_k(LINKS_E16, H._link(4), H._link(4)) == 0
    assert H.speed_squared_of(H._link(4), (0, 1, 2, 3)) == 0
    start = (2, -1, 3, 0, 5, 0, 0, 0)                                    # a place of B
    assert len({H.place_in_our_space(H.run_along(start, 4, t)) for t in range(12)}) == 1
    assert len({H.place_in_our_space(H.run_along(start, 0, t)) for t in range(12)}) == 12       # a shared link moves
    other = (2, -1, 3, 0, 4, 0, 0, 0)                                    # one step behind on the same link
    assert H.steps_at_which_runs_meet(start, 4, other, 4, 50) == ()
    assert H.steps_at_which_runs_meet(start, 4, start, 4, 5) == (0, 1, 2, 3, 4, 5)
    crossing = (2, -1, 3, 0, 8, -3, 0, 0)                                # start + 3 n_4 - 3 n_5
    assert H.steps_at_which_runs_meet(start, 4, crossing, 5, 50) == (3,)
    assert H.weight_of_the_new_link_content("by set") == Fraction(16, 3)
    assert H.weight_of_the_new_link_content("by link") == Fraction(4, 3)


def test_two_link_sets_have_places_in_common_only_on_their_window() -> None:
    """Run 2805. The eight links are independent (their Gram has an inverse), so a place of the eight-link lattice has
    one writing, and a place of two sets at once is a whole sum of the links they share. Counted on a box (every
    coefficient from -3 to 3): of a set's 7^4 places, 7^s are also places of a set sharing s links. Any two of the
    sixteen sets sharing three links with ours share two or three links with each other. The share of common places
    falls as the box grows. So bodies of two different sets have no place to meet, outside a sheet."""
    assert spacetime.det(spacetime.link_gram(H.E16)) != 0
    ours = (0, 1, 2, 3)
    assert {s: H.common_places_on_a_box(ours, B, 3) for s, B in
            ((3, (0, 1, 2, 4)), (2, (0, 1, 4, 5)), (1, (0, 4, 5, 6)), (0, (4, 5, 6, 7)))} == {3: 343, 2: 49, 1: 7, 0: 1}
    sixteen = [B for B in H._others(LINKS_E16, 4) if len(set(B) & set(ours)) == 3]
    shared = sorted({len(set(B) & set(C)) for B in sixteen for C in sixteen if B != C})
    assert shared == [2, 3]
    assert all(H.common_places_on_a_box(B, C, 2) == 5 ** len(set(B) & set(C)) for B in sixteen[:4] for C in sixteen[4:8])
    assert H.share_of_common_places(ours, (0, 1, 2, 4), 3) == Fraction(1, 7)
    assert H.share_of_common_places(ours, (0, 1, 2, 4), 5) == Fraction(1, 11)
    assert H.share_of_common_places((0, 1, 2, 4), (0, 1, 2, 4), 3) == 1          # a set meets itself everywhere


@expected_failure("run 2805: two different sets have no common places outside a sheet, so another set's content passes "
                  "through ours and through the other sets'; but each set has every one of its own places in common "
                  "with itself, and with equal content in every set and the law the same both ways (run 2804) its own "
                  "gas stops on its own gas as ours does. Nothing in the package makes another set's content pass "
                  "through itself, so most of the dark mass would stay with the gas (CRY-931 found the same for "
                  "shadows of our matter)")
def test_target_in_colliding_clusters_the_mass_goes_with_the_galaxies_not_the_gas() -> None:
    """Target (Clowe et al. 2006, data.published: bullet_cluster_mass_gas_offset_significance): in the merging cluster
    1E0657-558 the centre of the total mass is displaced from the gas, where most of the ordinary matter is. The
    package's dark matter passes through itself as well as through ours."""
    assert P.value("bullet_cluster_mass_gas_offset_significance") > 5
    assert H.share_of_a_sets_content_that_stops_on_itself() == 0


def _planck_dark_to_ordinary() -> tuple[float, float]:
    """Omega_c h^2 / Omega_b h^2 from Planck 2018 VI Table 2 (data.planck's default data combination), with its
    error from the two 68 per cent errors (their correlation left out)"""
    c, cp, cm = PL.table2("omega_c")
    b, bp, bm = PL.table2("omega_b")
    r = c / b
    return r, r * math.hypot(max(cp, cm) / c, max(bp, bm) / b)


def _dark_today() -> str:
    r, e = _planck_dark_to_ordinary()
    others = H.overlap_of_the_others()
    return (f"no law of the package makes the overlap a weight (run 2702): its mass law (m^2 = -<v, v>, read on the "
            f"projection of another set's links outside ours or of its body) weighs {float(H.projected_light_of_the_others()):.1f} "
            f"to {float(H.projected_energy_of_the_others()):.1f} of ours, because the sets sharing two links or fewer "
            f"weigh too; the overlap of whole sets (product of principal cosines, linear, equal content in every set: "
            f"CRY-2095) gives {others} = {float(others):.4f}, {(float(others) - r) / e:+.2f} errors from Planck's "
            f"{r:.4f} +- {e:.4f} ({PL.BEST}), and would need a put-in reading: a set whose links land on fewer than "
            f"four directions of ours has no place here and weighs nothing; squared (Born) it gives "
            f"{H.blade_overlap_sum(LINKS_E16, 4, power=2)}")


@expected_failure(_dark_today())
def test_target_the_dark_to_ordinary_ratio_is_plancks() -> None:
    """Target (Planck 2018 VI, Table 2, data.planck): the ratio of cold dark to ordinary matter,
    Omega_c h^2 / Omega_b h^2, comes from the package within Planck's error: the weight of the other link sets in ours,
    from a law of how another set's content is read here (H-147)."""
    r, e = _planck_dark_to_ordinary()
    assert abs(float(H.dark_to_ordinary()) - r) <= e


def test_three_of_our_four_links_carry_the_charged_leptons_energy_momentum_and_mass() -> None:
    """Run 2812. The sum of s of our four null links, read in our rest frame (time along T_A): its speed^2, its mass
    over twice its energy squared, and its clock (E - p)/(E + p). For s = 3 they are 1/9, 2/9 and 1/2: the speed, the
    phase and the squared amplitude |c/d|^2 of the charged leptons' fused pair, whose sides are (9, 18) (hand_pairing).
    Its two light-like parts in the plane of the sum and T_A are the dropped link and the sum less the dropped link,
    in the ratio 1 : 2 once T_A's own parts are made equal. For s = 2: 1/3, 1/6, and a clock that is no fraction
    (2 - sqrt 3); for s = 1: light, mass 0; for s = 4: at rest, 1/4, clock 1."""
    from physics.observer.particles import composites as C
    from physics.observer.particles import hand_pairing as HP
    from physics.observer.spacetime import higher as HI
    assert HI.link_sum_reading(3) == {"speed squared": Fraction(1, 9), "mass over twice the energy, squared":
                                      Fraction(2, 9), "clock": Fraction(1, 2)}
    assert HI.link_sum_reading(4) == {"speed squared": Fraction(0), "mass over twice the energy, squared":
                                      Fraction(1, 4), "clock": Fraction(1)}
    two, one = HI.link_sum_reading(2), HI.link_sum_reading(1)
    assert (two["speed squared"], two["mass over twice the energy, squared"], two["clock"]) == \
        (Fraction(1, 3), Fraction(1, 6), None)
    assert (one["speed squared"], one["mass over twice the energy, squared"], one["clock"]) == (1, 0, 0)
    assert HI.light_like_parts_of_three_links() == (Fraction(1), Fraction(2))
    (sides,) = {C.sides(C.vsum(pair)) for pair in HP.joined_pairs("leptons")}
    E, D = C.energy_momentum(sides)
    three = HI.link_sum_reading(3)
    assert Fraction(D * D, E * E) == three["speed squared"]
    assert Fraction(C.mass_squared(sides), 4 * E * E) == three["mass over twice the energy, squared"]
    assert Fraction(min(sides), max(sides)) == three["clock"]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
