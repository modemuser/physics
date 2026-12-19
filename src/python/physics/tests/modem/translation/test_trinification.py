"""Trinification in the fused hour: what one reflection does to it, three families as E8 > E6 x SU(3), and the weak
angle where the couplings are equal (run 2600).

Run 2599 (CRY-NEW-417) built a Coxeter element c* (the fused clock) whose hour c*^10 = w* is four turns of three at once
on four orthogonal A2 (the quad): colour (the gluons), family (the ring roots on places 1, 2, 3), right (e^c, e and
the ring root on places 0, 4) and weak (W, L, Lbar on places 0, 4): colour x family x SU(3)_L x SU(3)_R. The tick's
hour w^10 turns colour alone (Phi_1^6 Phi_3). The chapter:

  A. One reflection from c* to the tick's class. The tick's hour w^10 is exactly the fused hour's colour turn:
     w* = w^10 t_family t_right t_weak. Fifteen of the 120 reflections s_r take c* into the tick's class
     (A4 + A2 + A1); they are one ring of c*, and E9's node theta is among them. Each of their hours (s_r c*)^10 turns
     one A2 alone, fifteen different A2, and NONE of them is invariant under w*: the one reflection never keeps one of
     the hour's four turns, so it does not take the four turns to colour alone. It FAILS, for every Coxeter element
     (every c with c^10 = w* is a conjugate h c* h^-1 with h commuting with w*, and every Coxeter element's pair
     (c, c^10) is conjugate to (c*, w*)); the tick's own pair (c', w) shows it: w^10's gluons are not among the four A2
     of c'^10. The steady direction each of the fifteen brings is not hypercharge's. Hypercharge lies in the span of
     the weak and right A2, |Y_weak|^2 = |T3|^2/3, |Y_right|^2 = 4|T3|^2/3, and T3 lies in the weak A2 alone.
  B. Three families. The roots orthogonal to the family A2 are E6 (72); 240 = 72 + 6 + 6 x 27 by the projection onto
     the family plane, the six weights of the 3 and the 3bar. Family j's fifteen left roots lie in one weight of the 3
     (their conjugates in the opposite weight of the 3bar), the three families on the three weights; that 27 is
     (3, 3bar, 1) + (3bar, 1, 3) + (1, 3, 3bar) under colour, weak, right: Q and a d-like triplet; d^c and u^c; the
     leptons, two ring roots and e^c. The whole-number isometries of E8 keeping the quad permute its four A2 in all 24
     ways (2592 each, 62208 in all), and 162 of each commute with the hour w*: colour and family are exchanged by an
     element of W(E8) that commutes with the fused hour. c* itself keeps the quad only at the powers c*^5k.
  C. Equal couplings at the fused point. No power of c* cycles colour -> weak -> right; elements commuting with w* and
     keeping the family A2 do, some of order three. With hypercharge's two parts, sin^2 theta_W =
     |T3|^2/(|T3|^2 + |Y_weak|^2 + |Y_right|^2 g_L^2/g_R^2), at g_L = g_R k/(1 + k) with k =
     modem.translation.unification.hypercharge_normalisation() = 3/5: 3/8, the published value (Georgi and Glashow 1974; for
     trinification de Rujula, Georgi and Glashow 1984).

Run: python -m physics.tests.modem.translation.test_trinification
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import kind as P
from physics.math.e8 import ROOTS, THETA, Root, act, reflection
from physics.modem.translation import trinification as TR
from physics.modem.modulation import two_ticks as T
from physics.machine.tick import DAY
from physics.modem.translation import unification as U
from physics.observer import dictionary

HOUR = DAY // 3
TICK_CLASS = ((1, 1), (2, 1), (3, 1), (5, 1))


def _neg(r) -> Root:
    return Root(tuple(-x for x in r))


# ---- A. one reflection from the fused clock to the tick's class -------------------------------------------------------

def test_the_fused_hour_is_the_ticks_hour_times_three_turns() -> None:
    """The tick's hour w^10 is exactly the fused hour's colour turn (w* on the gluons' plane, 1 beside it), so
    w* = w^10 t_family t_right t_weak: the fused hour is the tick's hour with the family, right and weak turns added."""
    H = np.linalg.matrix_power(T.tick(), HOUR)
    t = {n: TR.turn_in_hour(n) for n in TR.NAMES}
    assert (H == t["colour"]).all()
    assert (TR.fused_hour() == H @ t["family"] @ t["right"] @ t["weak"]).all()


def test_fifteen_reflections_take_the_fused_clock_to_the_ticks_class() -> None:
    """Of the 120 s_r c*, exactly 15 are in the tick's class; with their opposites the 30 roots are one ring of c*
    (s_{c r} c = c (s_r c) c^-1). E9's node theta is one of them: s_theta c* is in the tick's class."""
    cs = TR.fused_clock()
    assert (np.linalg.matrix_power(cs, HOUR) == TR.fused_hour()).all()
    rs = TR.tick_class_reflections(cs)
    assert len(rs) == 15
    ring = set(rs) | {_neg(r) for r in rs}
    assert any(set(o) == ring for o in TR.rings(cs))
    assert Root(THETA) in ring
    assert T.clock_parts(reflection(THETA) @ cs) == TICK_CLASS


def test_each_neighbour_hour_turns_one_a2_but_never_one_of_the_four() -> None:
    """Each hour (s_r c*)^10 of the fifteen has Phi_1^6 Phi_3 and turns one A2 alone; the fifteen A2 are different and
    none is invariant under the fused hour w* (w* keeps 40 A2, the quad's four among them). So no reflection takes the
    four turns to colour alone: the claim FAILS for c*."""
    cs, w = TR.fused_clock(), TR.fused_hour()
    kept = TR.invariant_a2s(w)
    assert len(kept) == 40 and all(frozenset(s) in kept for s in TR.quad())
    turned = []
    for r in TR.tick_class_reflections(cs):
        H = np.linalg.matrix_power(reflection(r) @ cs, HOUR)
        assert T.clock_parts(H) == ((1, 6), (3, 1))
        a2 = TR.turned_a2(H)
        assert len(a2) == 6
        turned.append(frozenset(a2))
    assert len(set(turned)) == 15
    assert not any(a in kept for a in turned)
    assert TR.quad_hit_by_one_reflection(cs) == {}


def test_e9s_node_on_the_fused_clock_turns_quarks_not_colour() -> None:
    """s_theta c* is in the tick's class, and its hour turns the A2 of two Q, two Qbar, one d and one d^c."""
    H = np.linalg.matrix_power(reflection(THETA) @ TR.fused_clock(), HOUR)
    assert Counter(dictionary.name(P.particle(r)) for r in TR.turned_a2(H)) == {"Q": 2, "Qbar": 2, "d": 1, "d^c": 1}


def test_the_failure_holds_for_every_fused_clock_with_that_hour() -> None:
    """Conjugating c* by an element h commuting with w* gives another c with c^10 = w* (all of them are such conjugates:
    both counts are |C(w*)|/|C(c*)|); its neighbour hours turn h of c*'s A2, still not invariant under w*. Checked across
    all four hour turns and all elements of C(w*) cycling colour -> weak -> right (28 distinct clocks)."""
    cs, w = TR.fused_clock(), TR.fused_hour()
    hs = [TR.turn_in_hour(n) for n in TR.NAMES] + list(TR.quad_symmetries(TR.CYCLE_COLOUR_WEAK_RIGHT, commuting_with=w))
    seen = set()
    for h in hs:
        hi = np.rint(np.linalg.inv(h)).astype(np.int64)
        c2 = h @ cs @ hi
        key = tuple(c2.ravel().tolist())
        if key in seen:
            continue
        seen.add(key)
        assert (np.linalg.matrix_power(c2, HOUR) == w).all()
        assert TR.quad_hit_by_one_reflection(c2) == {}
    assert len(seen) >= 28


def test_the_ticks_own_pair_shows_the_same() -> None:
    """For c' (the tick's order) the tick w = s_theta c' is one of its fifteen neighbours, w^10 turns the gluons, and
    the gluons' A2 is not among the 40 A2 invariant under c'^10. So the tick's colour is not one of the fused hour's
    four turns. Checked for all 128 Coxeter elements: no tick-class neighbour's hour turns an A2 kept by c^10."""
    cp = T.fused_in_tick_order()
    assert (reflection(THETA) @ cp == T.tick()).all()
    gluons = frozenset(p.root for p in P.all_particles() if dictionary.name(p) == "gluon")
    assert frozenset(TR.turned_a2(np.linalg.matrix_power(T.tick(), HOUR))) == gluons
    assert gluons not in TR.invariant_a2s(np.linalg.matrix_power(cp, HOUR))
    for c in T.coxeter_elements():
        assert TR.quad_hit_by_one_reflection(c, TR.invariant_a2s(np.linalg.matrix_power(c, HOUR))) == {}


def test_the_steady_direction_the_reflection_brings_is_not_hypercharge() -> None:
    """Each of the fifteen s_r c* keeps one direction (the steady part appears with the reflection); none is
    hypercharge's h_Y."""
    cs = TR.fused_clock()
    for r in TR.tick_class_reflections(cs):
        v = TR.steady_direction(reflection(r) @ cs)
        assert not TR.parallel(v, TR.dual_direction(lambda p: p.Y))


def test_hypercharge_lies_in_the_weak_and_right_a2() -> None:
    """h_Y has no part on colour or family; in units of |h_T3|^2 its weak part is 1/3, its right part 4/3, together
    5/3 = 1/k; T3 lies in the weak A2 alone."""
    y, t3 = TR.charge_parts(lambda p: p.Y), TR.charge_parts(lambda p: p.T3)
    assert y == {"colour": 0, "family": 0, "right": Fraction(4, 3), "weak": Fraction(1, 3)}
    assert t3 == {"colour": 0, "family": 0, "right": 0, "weak": 1}
    assert sum(y.values()) == 1 / U.hypercharge_normalisation()


# ---- B. three families from E8 > E6 x SU(3) ---------------------------------------------------------------------------

def test_the_family_a2s_centraliser_is_e6() -> None:
    """The roots orthogonal to the family A2 are 72, one component of rank 6: E6 (the simply-laced systems of rank 6
    have 42, 60 or 72 roots)."""
    e6 = TR.orthogonal_roots(TR.quad_part("family"))
    assert len(e6) == 72 and TR.rank(e6) == 6 and TR.components(e6) == 1


def test_the_roots_split_as_e6_the_family_and_six_twenty_sevens() -> None:
    """By the projection onto the family plane: 72 (zero) + 6 x 1 (the family A2) + 6 x 27 (the weights of the 3 and
    the 3bar): 240 = 72 + 6 + 81 + 81."""
    sizes = sorted(TR.family_weight_classes().values())
    assert sizes == [1] * 6 + [27] * 6 + [72]


def test_each_family_is_one_weight_and_one_twenty_seven() -> None:
    """Family j (k0 = 0): its fifteen left roots lie in one weight of the 3, its fifteen right roots in the opposite
    weight; the three families take three different weights. The 27 of that weight: Q 6, d^c 6, L 4, d 3, u^c 3,
    Lbar 2, ring 2 (places {0, j} and {j, 4}), e^c 1; under (colour, weak, right): (3, 3bar, 1) = Q + d,
    (3bar, 1, 3) = d^c + u^c, (1, 3, 3bar) = L, Lbar, the two ring roots, e^c: nine each."""
    weights = set()
    for j in (1, 2, 3):
        lam = TR.family_weight(j)
        weights.add(lam)
        assert TR.family_weight(j, hand=-1) == tuple(-x for x in lam)
        tw = TR.twenty_seven(j)
        assert Counter(dictionary.name(P.particle(r)) for r in tw) == {"Q": 6, "d^c": 6, "L": 4, "d": 3, "u^c": 3, "Lbar": 2,
                                                          "ring": 2, "e^c": 1}
        assert {P.particle(r).places for r in tw if dictionary.name(P.particle(r)) == "ring"} == {(0, j), (j, 4)}
        content = TR.trinification_content(tw)
        assert {k: Counter(v) for k, v in content.items()} == {
            ("colour", "weak"): {"Q": 6, "d": 3},
            ("colour", "right"): {"d^c": 6, "u^c": 3},
            ("right", "weak"): {"L": 4, "Lbar": 2, "ring": 2, "e^c": 1}}
    assert len(weights) == 3


def test_the_four_a2_are_alike_even_for_the_hour() -> None:
    """The whole-number isometries of E8 (= W(E8)) keeping the quad permute its four A2 in all 24 ways, 2592 for each
    permutation (62208 in all); 162 of each commute with the fused hour w* (3888 in all). So colour and family are
    swapped, and colour -> weak -> right is cycled, by elements commuting with w*."""
    w = TR.fused_hour()
    total = commuting = 0
    for perm in TR.permutations_of_the_quad():
        n, m = len(TR.quad_symmetries(perm)), len(TR.quad_symmetries(perm, commuting_with=w))
        assert (n, m) == (2592, 162)
        total, commuting = total + n, commuting + m
    assert (total, commuting) == (62208, 3888)
    for g in TR.quad_symmetries(TR.SWAP_COLOUR_FAMILY, commuting_with=w)[:3]:
        assert TR.quad_images(g) == {"colour": "family", "family": "colour", "right": "right", "weak": "weak"}


def test_the_fused_clock_keeps_the_quad_only_at_its_fifth_powers() -> None:
    """c*^k keeps the quad (each A2 to itself) for k = 5, 10, 15, 20, 25 and for no other k in 1 .. 29: c*^5 = -w*^-1,
    c*^10 = w*, c*^15 = -1. The quad's symmetry group has order 2^8 3^5, no factor five, so it cannot hold c*."""
    cs, w = TR.fused_clock(), TR.fused_hour()
    keeps = [k for k in range(1, DAY) if TR.keeps_the_quad(np.linalg.matrix_power(cs, k))]
    assert keeps == [5, 10, 15, 20, 25]
    assert all(TR.quad_images(np.linalg.matrix_power(cs, k)) == {n: n for n in TR.NAMES} for k in keeps)
    wi = np.rint(np.linalg.inv(w)).astype(np.int64)
    assert (np.linalg.matrix_power(cs, 5) == -wi).all()


# ---- C. equal couplings at the fused point ----------------------------------------------------------------------------

def test_a_turn_of_three_cycles_colour_weak_right_and_commutes_with_the_hour() -> None:
    """No power of c* sends colour to weak, weak to right and right to colour. Among the 162 elements commuting with w*
    that do (keeping the family A2), 27 have order three: a Z3 of the fused hour cycling colour, SU(3)_L, SU(3)_R."""
    cs, w = TR.fused_clock(), TR.fused_hour()
    want = {"colour": "weak", "weak": "right", "right": "colour", "family": "family"}
    assert not any(TR.quad_images(np.linalg.matrix_power(cs, k)) == want for k in range(1, DAY))
    gs = TR.quad_symmetries(TR.CYCLE_COLOUR_WEAK_RIGHT, commuting_with=w)
    assert len(gs) == 162 and all(TR.quad_images(g) == want for g in gs)
    assert sum((np.linalg.matrix_power(g, 3) == np.eye(len(g), dtype=np.int64)).all() for g in gs) == 27


def test_the_weak_angle_where_the_couplings_are_equal_is_three_eighths() -> None:
    """sin^2 theta_W = |T3|^2/(|T3|^2 + |Y_weak|^2 + |Y_right|^2 g_L^2/g_R^2): at g_L = g_R it is k/(1 + k) with k the
    package's hypercharge normalisation (3/5), i.e. 3/8, the published value (target: Georgi and Glashow 1974; de
    Rujula, Georgi and Glashow 1984 for trinification). A right coupling stronger than the left raises it."""
    k = U.hypercharge_normalisation()
    assert k == Fraction(3, 5)
    s2 = TR.weak_angle(Fraction(1))
    assert s2 == k / (1 + k) == Fraction(3, 8)
    assert TR.weak_angle(Fraction(1, 2)) > s2 > TR.weak_angle(Fraction(2))


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
