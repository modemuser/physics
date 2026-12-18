"""The tick's own screen: E8 projected on the plane where the day turns, a 30-fold screen (run 2737, CRY-NEW-533).

Run 2734 (CRY-NEW-530) found that the {3,5,3} honeycomb's boundary has twenty three-fold centres, which run 2729's
layered screen (the tick's five-fold plane, Penrose) cannot have (zeta_3 is not in Q(zeta_5)); its lead: a flat
pattern with five- and three-fold centres needs a Z[zeta_15]-module of rank 8, E8 projected on a plane where an element
of order 15 or 30 turns. The day is such an order. Which element turns E8 that way is the first target: the package's
tick w (E9's Coxeter element, the default of config tick_element) acts on E8 as 1 + w_2 + w_3 + w_5 (run 2597), not
as one turn of order 30; E8's own Coxeter element in the tick's order, c' = s_theta w (E9's node taken back, config
tick_element = 'eight reflections'), does. The screen below is c''s; all Coxeter elements are conjugate in W(E8).

The targets, each with its source (checked at Crossref):
    1. Humphreys, Reflection Groups and Coxeter Groups (CUP 1990), doi 10.1017/CBO9780511623646, sec. 3.16-3.19: a
       Coxeter element of E8 has order h = 30 and eigenvalues zeta_30^m, m = 1, 7, 11, 13, 17, 19, 23, 29 (E8's
       exponents): characteristic polynomial Phi_30, so E8 is a Z[zeta_30]-module; Masley and Montgomery 1976
       (J. reine angew. Math. 286/287, 248, doi 10.1515/crll.1976.286-287.248): Q(zeta_30) = Q(zeta_15) has class
       number 1, so the module is free of rank 1.
    2. Coxeter, Regular Polytopes (3rd ed., Dover 1973), the Petrie projection of 4_21: E8's 240 roots on the Coxeter
       plane are eight regular 30-gons; their radii are Zamolodchikov's E8 masses (Int. J. Mod. Phys. A 4, 4235 (1989),
       doi 10.1142/S0217751X8900176X), in closed form m_2 = 2 m_1 cos(pi/5), m_3 = 2 m_1 cos(pi/30),
       m_4 = 2 m_2 cos(7 pi/30), m_5 = 2 m_2 cos(2 pi/15), m_6 = 2 m_2 cos(pi/30), m_7 = 4 m_2 cos(pi/5) cos(7 pi/30),
       m_8 = 4 m_2 cos(pi/5) cos(2 pi/15).
    3. Baake and Grimm, Aperiodic Order vol. 1 (CUP 2013), doi 10.1017/CBO9781139025256, ch. 7 (cyclotomic model
       sets): Lambda = {x in Z[zeta_n] : x* in W}, * the Minkowski embedding into the other conjugate planes, W a
       window; n-fold symmetric for an n-fold symmetric window; inflated by a Pisot-Vijayaraghavan (PV) unit lambda of
       the real subfield (here Q(cos(pi/15)), degree 4) when lambda* W is inside W.
    4. Run 2734 (CRY-NEW-530, math.e8.honeycomb.icosahedral_axes): the {3,5,3} boundary's seed has 12 five-fold, 20
       three-fold, 30 two-fold centres; target: the tick screen has centres of each order, and the seed's local
       group is the screen's.
    5. Run 2729 (CRY-NEW-525, modem.screen.layers): the layered screen; how the two screens are related: the same plane, a
       sub-pattern, a projection.
    6. Washington, Introduction to Cyclotomic Fields (GTM 83, 2nd ed. 1997), doi 10.1007/978-1-4612-1934-7, Thm 2.13:
       in Q(zeta_30) the primes above 5, 3, 2 have (e, f, g) = (4, 2, 1), (2, 4, 1), (1, 4, 2); 1 - zeta_30 is a unit.
       The screen's layer classes E8 / (1 - c'^6) E8, E8 / (1 - c'^10) E8, E8 / 2 E8, against the dictionary's
       quantum numbers (6Y mod 5, run 2729's depth; triality; 2 T3 mod 2).

Run:  PYTHONPATH=src/python python -m physics.tests.modem.screen.test_tick_screen
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import alphabet as A
from physics import config
from physics.math import kind as P
from physics.math.e8 import ROOTS, THETA, Root, honeycomb as H
from physics.modem.modulation import two_ticks
from physics.modem.screen import layers
from physics.modem.screen import tick_screen as TS
from physics.tests.targets import expected_failure, run_module

DAY = 30
EXPONENTS = (1, 7, 11, 13, 17, 19, 23, 29)


# ------------------------------------------------------------------------------ 1. E8 as a Z[zeta_30]-module

@expected_failure("the tick w (E9's Coxeter element, config tick_element = 'nine reflections') acts on E8 as "
                  "1 + w_2 + w_3 + w_5, characteristic polynomial (x - 1)(x + 1) Phi_3 Phi_5: no turn of order 30, "
                  "E8 is not a Z[zeta_30]-module under it. Reached under tick_element = 'eight reflections' (c')")
def test_target_e8_is_a_free_rank_one_module_over_z_zeta_30_under_the_tick() -> None:
    """Target (Humphreys 3.16-3.19; Masley and Montgomery 1976): under the tick, E8 is a Z[zeta_30]-module of rank 1:
    Phi_30(tick) = 0 on E8, and one vector g makes g, tick g, ..., tick^7 g a Z-basis."""
    t = TS.tick()
    assert TS.is_cyclotomic(t, DAY)
    assert TS.cyclic_generator(t) is not None


def test_the_tick_is_one_plus_the_clocks_of_two_three_five() -> None:
    """Fact (run 2597): the tick w is (x - 1)(x + 1) Phi_3 Phi_5 on E8: a still line, and three clocks side by side."""
    assert two_ticks.clock_parts(TS.tick()) == ((1, 1), (2, 1), (3, 1), (5, 1))


def test_target_e8_is_a_free_rank_one_module_over_z_zeta_30_under_the_fused_tick() -> None:
    """Target (Humphreys 3.16-3.19; Masley and Montgomery 1976), for c' = s_theta w, E8's Coxeter element in the
    tick's order: Phi_30(c') = 0 on E8; a root g with g, c' g, ..., c'^7 g a Z-basis (det +-1). Every root does,
    so no generator is chosen: the package's first root, -theta (E9's node)."""
    c = TS.fused()
    assert TS.is_cyclotomic(c, DAY) and two_ticks.clock_parts(c) == ((DAY, 1),)
    g = TS.cyclic_generator(c)
    assert g is not None and Root(g) in set(ROOTS)
    B = np.array([np.linalg.matrix_power(c, j) @ np.array(g) for j in range(8)]).T
    assert round(abs(np.linalg.det(B.astype(float)))) == 1
    assert TS.generating_roots(c) == len(ROOTS) and tuple(g) == tuple(-v for v in THETA)


def test_the_fused_tick_is_the_tick_with_e9s_node_taken_back() -> None:
    """Fact: c' = s_theta w, and c' is the tick under config tick_element = 'eight reflections'."""
    with config.override(tick_element="eight reflections"):
        assert (TS.tick() == TS.fused()).all()
    from physics.math.e8 import S
    assert (S[0] @ TS.tick() == TS.fused()).all() or (TS.tick() @ S[0] == TS.fused()).all()


def test_target_the_exponents_of_e8() -> None:
    """Target (Humphreys 3.19): c' turns E8 by zeta_30^m for m in E8's exponents 1, 7, 11, 13, 17, 19, 23, 29."""
    assert TS.exponents(TS.fused()) == EXPONENTS


# ------------------------------------------------------------------------------ 2. Petrie: eight rings of thirty

def _petrie_radii() -> list[float]:
    c = math.cos
    h = A.half_turn()                                  # the published cosines of pi/5, pi/30, ..., pi the half turn
    m1 = 1.0
    m2 = 2 * m1 * c(h / 5)
    return sorted([m1, m2, 2 * m1 * c(h / 30), 2 * m2 * c(7 * h / 30), 2 * m2 * c(2 * h / 15), 2 * m2 * c(h / 30),
                   4 * m2 * c(h / 5) * c(7 * h / 30), 4 * m2 * c(h / 5) * c(2 * h / 15)])


def test_target_petrie_eight_regular_thirty_gons_at_zamolodchikovs_radii() -> None:
    """Target (Coxeter 1973; Zamolodchikov 1989): the 240 roots' shadows on the tick screen are eight regular 30-gons
    (thirty points of one radius, turned by 1/30 from each to the next along c'), radii in the closed-form ratios."""
    rings = TS.rings()
    assert len(rings) == 8 and all(len(r) == DAY for r in rings)
    radii = []
    z = A.spiral(Fraction(1, DAY))
    for ring in rings:
        rad = [abs(z) for z in ring]
        assert max(rad) - min(rad) < 1e-12
        for a, b in zip(ring, ring[1:] + ring[:1]):
            assert abs(b - a * z) < 1e-12
        radii.append(rad[0])
    radii = sorted(radii)
    assert max(abs(x / radii[0] - y) for x, y in zip(radii, _petrie_radii())) < 1e-12


# ------------------------------------------------------------------------------ 3. the cyclotomic model set

def test_guard_the_four_planes_add_to_the_norm() -> None:
    """Guard: the four planes P_1, P_7, P_11, P_13 are orthogonal and complete: sum_m |pi_m(x)|^2 = <x, x> on every
    root, and c' turns pi_m by zeta_30^m."""
    z = A.spiral(Fraction(1, DAY))
    c = TS.fused()
    for r in ROOTS:
        s = sum(abs(TS.shadow(r, m)) ** 2 for m in TS.PLANES)
        assert abs(s - 2) < 1e-12
        for m in TS.PLANES:
            assert abs(TS.shadow(tuple(c @ np.array(r)), m) - z ** m * TS.shadow(r, m)) < 1e-12


def test_target_the_shadows_are_the_minkowski_embedding() -> None:
    """Target (Baake and Grimm ch. 7): with xi_x in Z[zeta_30] the coordinate of x (x = xi_x(c') g), the shadow on
    the plane P_m is sigma_m(xi_x) pi_m(g): the star map is Galois conjugation, on all 240 roots, and the coordinates
    give x back (round trip)."""
    g = TS.cyclic_generator(TS.fused())
    for r in ROOTS:
        a = TS.coordinate(r)
        assert tuple(TS.from_coordinate(a)) == tuple(r)
        for m in TS.PLANES:
            assert abs(TS.shadow(r, m) - TS.sigma(a, m) * TS.shadow(g, m)) < 1e-10


def test_the_window_lies_between_the_balls_of_radii_one_over_root_two_and_one() -> None:
    """Fact (E8's Voronoi cell: inradius 1/sqrt2, half a root; circumradius 1, the covering radius at the deep holes):
    the window, the internal shadow of the Voronoi cell, holds the internal ball of radius 1/sqrt2 and lies inside the
    ball of radius 1; checked on internal shadows of lattice points near both radii."""
    inner, outer = TS.window_radii()
    assert abs(inner - 1 / math.sqrt(2)) < 1e-12 and abs(outer - 1) < 1e-12
    for x in TS.lattice_points(phys2=4.0, int2=1.2):
        r = TS.internal_norm(x) ** 0.5
        if r <= inner - 1e-9:
            assert TS.in_window(x)
        if r > outer + 1e-9:
            assert not TS.in_window(x)


def test_target_the_tick_screen_is_thirty_fold_symmetric() -> None:
    """Target (Baake and Grimm ch. 7): the model set is kept by the turn of 1/30 about its centre, and so by the
    half turn (c'^15), the third (c'^10) and the fifth (c'^6), each tested on the patch |pi_1 x|^2 <= 12."""
    pts = set(TS.model_set(12.0))
    assert len(pts) > 30
    c = TS.fused()
    for k in (1, 15, 10, 6):
        ck = np.linalg.matrix_power(c, k)
        assert {tuple(int(v) for v in ck @ np.array(x)) for x in pts} == pts


def test_target_the_inflation_is_a_pv_unit_of_the_real_subfield() -> None:
    """Target (Baake and Grimm ch. 7): a unit lambda of Z[2 cos(pi/15)] (degree 4) is a PV number for the screen:
    |sigma_1(lambda)| > 1 and |sigma_7|, |sigma_11|, |sigma_13| < 1; its matrix p(c' + c'^-1) is whole of det 1 and
    stretches the screen by sigma_1(lambda), the three internal planes by the others."""
    coeffs = TS.pv_unit()
    conj = TS.conjugates(coeffs)
    assert abs(conj[1]) > 1 and all(abs(conj[m]) < 1 for m in (7, 11, 13))
    assert abs(round(np.prod(list(conj.values()))) ) == 1 and abs(abs(np.prod(list(conj.values()))) - 1) < 1e-9
    M = TS.inflation()
    assert M.dtype.kind == "i" and round(abs(np.linalg.det(M.astype(float)))) == 1
    for r in ROOTS[:20]:
        for m in TS.PLANES:
            assert abs(TS.shadow(tuple(M @ np.array(r)), m) - conj[m] * TS.shadow(r, m)) < 1e-9


def test_target_the_inflation_maps_the_tick_screen_into_itself() -> None:
    """Target (Baake and Grimm ch. 7): lambda Lambda is inside Lambda: lambda* W is inside W (checked at the window's
    vertices, the shadows of the Voronoi cell's 19440 vertices, or by the inner ball), and on the patch
    |pi_1 x|^2 <= 12 / lambda^2 every inflated point is a point of the screen."""
    assert TS.inflation_keeps_the_window()
    M = TS.inflation()
    lam = abs(TS.conjugates(TS.pv_unit())[1])
    for x in TS.model_set(12.0 / lam ** 2):
        assert TS.in_window(tuple(int(v) for v in M @ np.array(x)))


# ------------------------------------------------------------------------------ 4. the {3,5,3} boundary's centres

def test_target_the_tick_screen_has_five_three_and_two_fold_centres() -> None:
    """Target (run 2734): every kind of centre the {3,5,3} boundary has (orders 5, 3, 2) is a turn of the tick
    screen: a power of c' turns its plane by 1/n and keeps E8; the turns are those of order dividing 30, no quarter
    turn (zeta_4 is not in Q(zeta_30))."""
    orders = set(H.icosahedral_axes())
    assert orders == {5, 3, 2}
    assert all(TS.admits_turn(n) for n in orders)
    assert TS.turn_orders() == {1, 2, 3, 5, 6, 10, 15, 30} and not TS.admits_turn(4)


def test_the_screens_centre_group_is_dihedral_of_order_sixty() -> None:
    """Fact (Humphreys 3.17): the bipartite Coxeter element A B (A, B the products of the commuting simple reflections
    of the two colours of E8's tree) has a plane kept by A and by B, each acting on it as a mirror; <A, B> acts on the
    plane as the dihedral group of order 60."""
    A, B = TS.bipartite_halves()
    assert (A @ A == np.eye(8, dtype=np.int64)).all() and (B @ B == np.eye(8, dtype=np.int64)).all()
    assert two_ticks.clock_parts(A @ B) == ((DAY, 1),)
    assert TS.acts_as_mirror_on_coxeter_plane(A, A @ B) and TS.acts_as_mirror_on_coxeter_plane(B, A @ B)
    assert TS.group_order_on_plane([A, B], A @ B) == 2 * DAY


@expected_failure("the seed's local group is [3,5]'s rotations (A5: order 60, elements of order at most 5, centres of "
                  "orders 5, 3, 2 at 62 distinct points of the sphere); the tick screen's centre group is cyclic of "
                  "order 30 (dihedral of order 60 with mirrors), all its turns about one point; A5 is not a finite "
                  "subgroup of O(2): the two share the turn orders 2, 3, 5 and the order 60 only")
def test_target_the_353_boundary_has_the_tick_screens_local_symmetry() -> None:
    """Target (the brief; run 2734): the {3,5,3} boundary's local group at a seed is the tick screen's local group
    at its centre: the same largest turn and the same group."""
    axes = H.icosahedral_axes()
    assert max(axes) == max(TS.turn_orders())
    assert set(axes) | {1} == TS.turn_orders()
    rot_order = 1 + sum(sum(1 for j in range(1, k) if math.gcd(j, k) == 1) * n for k, n in axes.items())
    assert rot_order == max(TS.turn_orders())


# ------------------------------------------------------------------------------ 5. the layered screen against it

def test_the_layered_screen_has_a_kernel_the_tick_screen_has_none() -> None:
    """Fact: run 2729's plane P_(5,1)(w) kills A4' = E8 cap V_4 (20 roots, rank 4): its shadow of E8 has rank 4. The
    tick screen kills no root, and its rational kernel is c'-invariant, so zero (Phi_30 is irreducible): rank 8. So
    the two planes differ (principal angles not all zero)."""
    assert TS.roots_killed_by_layered_plane() == 20
    assert all(abs(TS.shadow(r, 1)) > 1e-6 for r in ROOTS)
    assert max(TS.principal_angles_to_layered_plane()) > 1e-3


def test_the_tick_screens_module_is_two_layered_modules_a_third_apart() -> None:
    """Fact (Z[zeta_15] = Z[zeta_5] + zeta_3 Z[zeta_5]): with L5 = Z[c'^6] g (rank 4), E8 = L5 + c'^10 L5 (det +-1);
    the shadow of L5 is a Z[zeta_5]-module: c'^6 g's shadow is g's turned by a fifth; the layered screen's module
    sum n_j s_j is the same up to a similarity (s_(j+1) = s_j turned by a fifth, one way or the other)."""
    L5 = TS.five_sublattice()
    assert len(L5) == 4
    c10 = np.linalg.matrix_power(TS.fused(), 10)
    B = np.array([np.array(v) for v in L5] + [c10 @ np.array(v) for v in L5]).T
    assert round(abs(np.linalg.det(B.astype(float)))) == 1
    z5 = A.spiral(Fraction(1, 5))
    for a, b in zip(L5, L5[1:]):
        assert abs(TS.shadow(b, 1) - z5 * TS.shadow(a, 1)) < 1e-12
    s = [complex(*layers.screen_xy(tuple(1 if i == j else 0 for i in range(5)))) for j in range(5)]
    ratio = s[1] / s[0]
    assert min(abs(ratio - z5), abs(ratio - z5.conjugate())) < 1e-12
    assert all(abs(s[(j + 1) % 5] - ratio * s[j]) < 1e-12 for j in range(5))


@expected_failure("sigma_11 fixes Q(zeta_5): on L5 the internal shadow on P_11 is the screen shadow times one constant, "
                  "so a bounded window keeps only finitely many points of L5 (none beyond the window's reach), while "
                  "the Penrose set is infinite: the layered screen is not a sub-pattern of the tick screen")
def test_target_the_layered_screen_is_a_sub_pattern_of_the_tick_screen() -> None:
    """Target (the brief, item 5): the layered screen, carried onto the tick screen's L5 by the similarity
    s_j -> pi_1(c'^(6 e j) g) (e = +-1, either way), lies in the tick screen: every shown point within radius 6."""
    pts = layers.shown(6.0)
    assert len(pts) > 50
    assert any(all(TS.in_window(TS.l5_point(n, e)) for n in pts) for e in (1, -1))


def test_on_l5_the_internal_shadow_on_p11_is_the_screen_shadow_scaled() -> None:
    """Fact (sigma_11 is the Galois element fixing Q(zeta_5), 11 = 1 mod 5): |pi_11(x)| / |pi_1(x)| is one constant on
    L5's points, so the tick screen keeps finitely many of them."""
    ratios = [abs(TS.shadow(TS.l5_point(n, 1), 11)) / abs(TS.shadow(TS.l5_point(n, 1), 1))
              for n in [(1, 0, 0, 0, 0), (1, 1, 0, 0, 0), (2, -1, 3, 0, 1), (5, 2, -7, 1, 0), (0, 3, 0, -4, 9)]]
    assert max(ratios) - min(ratios) < 1e-9


@expected_failure("c'^6, the tick screen's fifth turn, is of class 2A4 (Phi_5^2, no fixed vector); the tick's clock "
                  "of five w^6 is of class A4 (Phi_5 (x - 1)^4, fixing V_4): two classes of order five, two different "
                  "planes; neither screen is a linear image of the other")
def test_target_the_layered_screen_is_a_projection_of_the_tick_screen() -> None:
    """Target (the brief, item 5): the layered screen is the tick screen seen through one linear map of the plane
    (x's shadow to x's shadow): then the two planes coincide, and the fifth turns are of one class."""
    assert max(TS.principal_angles_to_layered_plane()) < 1e-9
    assert two_ticks.clock_parts(np.linalg.matrix_power(TS.fused(), 6)) == two_ticks.clock_parts(
        np.linalg.matrix_power(layers.tick(), 6))


def test_the_two_fifth_turns_are_of_classes_2a4_and_a4() -> None:
    """Fact: c'^6 has Phi_5^2, w^6 has Phi_5 (x - 1)^4."""
    assert two_ticks.clock_parts(np.linalg.matrix_power(TS.fused(), 6)) == ((5, 2),)
    assert two_ticks.clock_parts(np.linalg.matrix_power(layers.tick(), 6)) == ((1, 4), (5, 1))


# ------------------------------------------------------------------------------ 6. the layer classes

def test_target_the_layer_classes_are_the_residue_fields_above_five_three_two() -> None:
    """Target (Washington Thm 2.13): E8 / (1 - c'^6) E8 = F_25 as a group (Z/5)^2; E8 / (1 - c'^10) E8 = (Z/3)^4;
    E8 / (1 - c'^15) E8 = E8 / 2 E8 = (Z/2)^8; 1 - c' is invertible on E8 (1 - zeta_30 a unit)."""
    assert TS.layer_invariants(6) == (1,) * 6 + (5, 5)
    assert TS.layer_invariants(10) == (1,) * 4 + (3, 3, 3, 3)
    assert TS.layer_invariants(15) == (2,) * 8
    assert TS.layer_invariants(1) == (1,) * 8


def test_the_roots_fill_the_layer_classes_evenly() -> None:
    """Fact: no root in class 0; mod (1 - c'^6) ten roots in each of the 24 other classes; mod (1 - c'^10) three in
    each of the 80; mod 2 a pair +-r in each of 120 classes."""
    for d, (n_cls, each) in ((6, (24, 10)), (10, (80, 3)), (15, (120, 2))):
        cnt = Counter(TS.layer_class(r, d) for r in ROOTS)
        assert TS.layer_class(Root((0,) * 8), d) not in cnt
        assert len(cnt) == n_cls and set(cnt.values()) == {each}


@expected_failure("6Y mod 5 is not a function of the class mod (1 - c'^6): theta, which c' = s_theta w adds to the "
                  "tick, is a Q root (6Y = -1); run 2729's depth belongs to the tick's own five-fold plane")
def test_target_the_depth_6y_mod_5_is_a_layer_class_of_the_tick_screen() -> None:
    """Target (the brief, item 6; run 2729's depth = 6Y mod 5, tests/observer/test_dictionary.py): the hypercharge's depth
    6Y mod 5 is constant on each layer class mod (1 - c'^6)."""
    assert TS.is_class_function(lambda r: (6 * P.particle(r).Y) % 5, 6)


@expected_failure("triality is not a function of the class mod (1 - c'^10) (theta is a colour triplet root, "
                  "triality -1)")
def test_target_triality_is_a_layer_class_of_the_tick_screen() -> None:
    """Target (the brief, item 6): triality (the colour weight's sum mod 3) is constant on each class mod
    (1 - c'^10), the prime above 3."""
    assert TS.is_class_function(lambda r: P.particle(r).triality % 3, 10)


def test_guard_two_t3_mod_2_is_a_class_mod_two() -> None:
    """Guard (trivial: every whole linear label is a class mod 2 E8): 2 T3 mod 2 is constant on classes mod 2."""
    assert TS.is_class_function(lambda r: int(2 * P.particle(r).T3) % 2, 15)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
