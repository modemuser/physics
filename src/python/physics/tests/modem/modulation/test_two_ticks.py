"""The product form of the three clocks read as a tool: what E8's Coxeter element c tells of the generations, of the
tick's half turn, of the order in which the clocks part, and of the rings (run 2599).

Run 2597 found the tick w = 1 (+) w_2 (+) w_3 (+) w_5 (the clocks side by side, with the steady part) and E8's
Coxeter element c ~ w_2 (x) w_3 (x) w_5 (the clocks multiplied, one fused clock), w = s_theta c'. The chapter:

  1. Generations from the fused clock. c^10 ~ w_3 on four copies, c^6 ~ w_5 on two, c^15 = -1. No power c^k
     (0 < k < DAY) of any Coxeter element keeps a direction, so none keeps hypercharge, so none keeps the gauge labels,
     not even up to the Standard Model's Weyl group S3 x S2 (hypercharge is invariant under it). At most 60 names are
     kept by a fused hour. The hour IS four turns of three at once (E8 > SU(3)^4): it can be chosen to turn colour and
     the generations 1 -> 2 -> 3 together, and then its two other turns are forced: the weak A2 (W, L, Lbar on places
     0, 4) and the right A2 (e^c, e and the ring root on places 0, 4), which hold hypercharge and T3. That hour carries
     only Q (9 roots, and 9 of Qbar) to the next generation with its name.
  2. w's half turn w^15 is the reflection in the W boson's two roots.
  3. The clocks part all at once: no element of W(E8) has a fusion of two clocks with the third apart (no Phi_5 Phi_6,
     no Phi_3 Phi_10; Phi_15 fills all eight directions). Of the eight classes one reflection away from c, only the
     tick's keeps the day. The measured couplings meet pair by pair at three scales; the clocks give no order to
     compare with: the comparison fails.
  4. The 23 rings of w and the 8 rings of c' (Zamolodchikov's radii): three w rings lie whole in one c' ring (the W
     pair, e and e^c, the last two in the heaviest); no ordering by length.

Run: python -m physics.tests.modem.modulation.test_two_ticks
"""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.math import kind as P
from physics.observer import si
from physics.math.e8 import ROOTS, act, e8_mass_ratios
from physics.modem.modulation import two_ticks as T
from physics.machine.tick import DAY
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary

HALF, HOUR, FIFTH = DAY // 2, DAY // 3, DAY // 5
PHI = T.clock_parts


# ---- 1. generations from the fused clock -----------------------------------------------------------------------------

def test_the_fused_clocks_powers_are_each_clock_on_copies() -> None:
    """c^15 = -1 (Phi_2^8), c^10 has Phi_3^4 (the clock of three on four copies), c^6 Phi_5^2 (the clock of five on two):
    for c' (the tick's order), c (node order) and all 128 Coxeter elements of E8."""
    els = T.coxeter_elements()
    assert len(els) == 128
    for c in (T.fused_in_tick_order(), T.fused_in_node_order()) + els:
        assert PHI(np.linalg.matrix_power(c, HALF)) == ((2, 8),)
        assert PHI(np.linalg.matrix_power(c, HOUR)) == ((3, 4),)
        assert PHI(np.linalg.matrix_power(c, FIFTH)) == ((5, 2),)


def test_no_power_of_any_coxeter_element_keeps_hypercharge() -> None:
    """For each of the 128 Coxeter elements and every k = 1 .. 29, c^k - 1 is invertible: c^k keeps no direction, so it
    moves hypercharge's direction h_Y; since S3 x S2 keeps Y, no c^k keeps the labels even up to the Standard Model's
    Weyl group. The tick keeps h_Y at every power."""
    hY = T.hypercharge_direction()
    for c in T.coxeter_elements():
        for k in range(1, DAY):
            assert T.fixed_dimension(np.linalg.matrix_power(c, k)) == 0
    w = T.tick()
    for k in range(DAY):
        assert (np.linalg.matrix_power(w, k) @ hY == hY).all()


def test_how_many_labels_a_fused_power_keeps() -> None:
    """Names kept (of 240) by c'^15, c'^10, c'^6: 40 (the self-conjugate roots: gluon, W, X, ring), 16, 32; hypercharge
    kept on 28, 16, 32. Over all 128 orders the most are 40, 60, 32 (c^15 = -1 for all). A root keeps Y only when it
    is orthogonal to g^-1 h_Y - h_Y, a hyperplane: at most 126 for any g that moves h_Y."""
    cp = T.fused_in_tick_order()
    got = [T.kept_labels(np.linalg.matrix_power(cp, k)) for k in (HALF, HOUR, FIFTH)]
    assert [g["names"] for g in got] == [40, 16, 32]
    assert [g["hypercharge"] for g in got] == [28, 16, 32]
    best = {k: max(T.kept_labels(np.linalg.matrix_power(c, k))["names"] for c in T.coxeter_elements())
            for k in (HALF, HOUR, FIFTH)}
    assert best == {HALF: 40, HOUR: 60, FIFTH: 32}
    for k in (HOUR, FIFTH):
        g = np.linalg.matrix_power(cp, k)
        assert T.kept_labels(g)["hypercharge"] <= T.hypercharge_hyperplane_roots(g) <= 126


def test_conjugating_by_the_labels_stabiliser_changes_no_count() -> None:
    """The tick and the reflections in gluon and ring roots permute colours, weak components and ring places, so they
    keep every name; conjugating c' by them leaves the counts of names kept by its powers unchanged."""
    from physics.math.e8 import reflection
    cp = T.fused_in_tick_order()
    w = T.tick()
    assert T.kept_labels(w)["names"] == 240
    movers = [w] + [reflection(r) for r in ROOTS if dictionary.name(P.particle(r)) in ("gluon", "ring")][:6]
    for g in movers:
        gi = np.rint(np.linalg.inv(g)).astype(np.int64)
        assert T.kept_labels(g)["names"] == 240
        h = g @ cp @ gi
        for k in (HOUR, FIFTH):
            assert T.kept_labels(np.linalg.matrix_power(h, k)) == T.kept_labels(np.linalg.matrix_power(cp, k))


def test_the_hours_frame_is_forced_by_colour_and_the_generations() -> None:
    """The roots orthogonal to the gluons and to the ring roots on places 1, 2, 3 are twelve, two A2: the weak A2
    (W, L, Lbar on places 0, 4) and the right A2 (e^c and e at places 0 and 4, the ring root between 0 and 4). The
    product of the four A2 turns has Phi_3^4 for each of the four orientations of the last two."""
    colour, family, right, weak = T.hour_frame()
    names = lambda s: Counter(dictionary.name(P.particle(r)) for r in s)
    assert names(colour) == {"gluon": 6} and names(family) == {"ring": 6}
    assert names(weak) == {"W": 2, "L": 2, "Lbar": 2}
    assert names(right) == {"e^c": 2, "e": 2, "ring": 2}
    assert all(set(P.particle(r).places) <= {0, 4} for r in weak + right)
    for oa in (0, 1):
        for ob in (0, 1):
            assert PHI(T.colour_family_hour(oa, ob)) == ((3, 4),)


def test_a_coxeter_element_whose_hour_turns_colour_and_the_generations() -> None:
    """There is a Coxeter element c with c^10 = the colour-family hour (conjugate of c' by a whole-number isometry of
    E8): c has Phi_30 and order DAY. Its hour moves the colours as the tick's hour w^10 does and the ring places
    1 -> 2 -> 3; it keeps names on 60 roots (the most found for any hour) and carries to the next generation with the
    same name only Q (9) and Qbar (9): every other kind changes its name, because hypercharge and T3 lie in the weak
    and the right A2, which the same hour turns."""
    w = T.colour_family_hour()
    c = T.coxeter_with_hour(w)
    assert PHI(c) == ((DAY, 1),)
    assert (np.linalg.matrix_power(c, HOUR) == w).all()
    H = np.linalg.matrix_power(T.tick(), HOUR)
    colour, family, _, _ = T.hour_frame()
    assert all(act(w, r) == act(H, r) for r in colour)
    assert T.kept_labels(w)["names"] == 60
    assert T.next_family_steps(w) == {"Q": 9, "Qbar": 9}


def test_the_ticks_own_fused_clock_moves_almost_no_generation() -> None:
    """Under the tick's own fused clock c', the family roots sent to the same name in the next family (1 -> 2 -> 3):
    c'^10 one Q and one Qbar, c'^6 none, c'^15 none. Over all 128 Coxeter orders at most 6 under the hour or under
    the fifth power, against 18 for the hour built to turn colour and the generations."""
    cp = T.fused_in_tick_order()
    assert T.next_family_steps(np.linalg.matrix_power(cp, HOUR)) == {"Q": 1, "Qbar": 1}
    assert T.next_family_steps(np.linalg.matrix_power(cp, FIFTH)) == {}
    assert T.next_family_steps(np.linalg.matrix_power(cp, HALF)) == {}
    for k in (HOUR, FIFTH):
        assert max(sum(T.next_family_steps(np.linalg.matrix_power(c, k)).values()) for c in T.coxeter_elements()) == 6
    assert sum(T.next_family_steps(T.colour_family_hour()).values()) == 18


# ---- 2. w's half turn ------------------------------------------------------------------------------------------------

def test_the_ticks_half_turn_is_the_reflection_in_the_w_boson() -> None:
    """w^15 negates exactly two roots, the W boson's: force weight (0, 0, 0, +-1, -+1), T3 = -+1, Y = 0, no colour,
    ring weight 0, charge -+1; and w^15 = s_W. Under c^15 = -1 every root goes to its conjugate."""
    pair = T.half_turn_roots()
    ps = [P.particle(r) for r in pair]
    assert [dictionary.name(p) for p in ps] == ["W", "W"]
    assert sorted(p.charge for p in ps) == [-1, 1] and all(p.Y == 0 and not any(p.colour) and not any(p.ring)
                                                             for p in ps)
    from physics.math.e8 import reflection
    assert (np.linalg.matrix_power(T.tick(), HALF) == reflection(pair[0])).all()


# ---- 3. the order in which the clocks part ---------------------------------------------------------------------------

def test_the_eight_classes_one_reflection_below_c() -> None:
    """s_r c' over the 120 positive roots r: eight classes, 15 reflections each, every one keeping exactly one
    direction (Phi_1 once): E7 (Phi_1 Phi_2 Phi_18), D7, A7, E6 + A1, D5 + A2, A4 + A3, A6 + A1 and the tick's
    A4 + A2 + A1. Only the tick's class keeps the day (all d | 30)."""
    nb = T.neighbours(T.fused_in_tick_order())
    assert sorted(nb.values()) == [15] * 8
    assert all(dict(parts).get(1) == 1 for parts in nb)
    assert [p for p in nb if T.keeps_the_day(p)] == [((1, 1), (2, 1), (3, 1), (5, 1))]


def test_the_ticks_neighbours() -> None:
    """s_r w over the 120 positive roots: 30 of them fuse the tick into a Coxeter element (Phi_30); the others keeping
    the day are Phi_5^2 (6), Phi_2^2 Phi_3^2 Phi_6 (5), Phi_1^2 Phi_2^2 Phi_3^2 (5), Phi_1^2 Phi_2^2 Phi_5 (3),
    Phi_1^2 Phi_3 Phi_5 (1). None has a fusion of two clocks with the third apart."""
    nb = T.neighbours(T.tick())
    day = {p: n for p, n in nb.items() if T.keeps_the_day(p)}
    assert day == {((DAY, 1),): 30, ((5, 2),): 6, ((2, 2), (3, 2), (6, 1)): 5, ((1, 2), (2, 2), (3, 2)): 5,
                   ((1, 2), (2, 2), (5, 1)): 3, ((1, 2), (3, 1), (5, 1)): 1}
    assert not any(T.one_pair_fused_third_apart(p) for p in nb)


def test_the_clock_of_five_and_its_commutant() -> None:
    """w^6 (the clock of five) moves a space holding the twenty ring roots (an A4) and fixes one holding the twenty
    force roots (an A4). -1 on the moving space is not in W(E8) (not whole), so the centraliser of w^6 ties signs:
    it is +-<w^6> x W(A4 of the forces), 1200 elements, all whole and commuting with w^6."""
    moving, fixed = T.clock_space_roots(5)
    assert Counter(dictionary.name(P.particle(r)) for r in moving) == {"ring": 20}
    assert len(fixed) == 20 and {dictionary.name(P.particle(r)) for r in fixed} == {"gluon", "W", "X"}
    assert not T.minus_one_on_clock_space_in_weyl(5)
    assert not T.minus_one_on_clock_space_in_weyl(3)
    cen = T.centraliser_of_the_clock_of_five()
    assert len(cen) == 1200
    a = np.linalg.matrix_power(T.tick(), FIFTH)
    assert all((g @ a == a @ g).all() for g in cen)


def test_no_fusion_of_two_clocks_beside_the_third() -> None:
    """An element with one factor Phi_5 or Phi_10 has g^6 in the class of w^6 (A4, by the classification of A4 in E8)
    and so lies, after conjugation, in the centraliser of w^6. The polynomials there with Phi_5 are Phi_5 times the
    six cycle types of S5 other than the five-cycle (the tick's Phi_1 Phi_2 Phi_3 among them; the five-cycle
    gives Phi_5^2), with Phi_10 their negatives: twelve: never Phi_5 Phi_6
    (2 and 3 fused, 5 apart) nor Phi_3 Phi_10 (2 and 5 fused, 3 apart). Phi_15 fills all eight directions (it is -c),
    so 3 and 5 fused leave no room for the clock of two. The fusions that exist are -w (Phi_1 Phi_2 Phi_6 Phi_10: the
    half turn put into the clocks of three and five apart) and -c (Phi_15)."""
    polys = T.five_clock_polynomials()
    assert len(polys) == 12
    assert ((1, 1), (2, 1), (3, 1), (5, 1)) in polys and ((1, 1), (2, 1), (6, 1), (10, 1)) in polys
    assert {T.clock_parts(g) for g in T.centraliser_of_the_clock_of_five()} >= {((5, 2),), ((10, 2),)}
    assert not any(T.one_pair_fused_third_apart(p) for p in polys)
    assert PHI(-T.tick()) == ((1, 1), (2, 1), (6, 1), (10, 1))
    assert PHI(-T.fused_in_tick_order()) == ((15, 1),)
    assert T.fusion(PHI(-T.tick())) == ((2, 3), (2, 5))


def test_the_measured_couplings_meet_pair_by_pair_and_the_clocks_part_at_once() -> None:
    """The measured couplings (PDG 2024, MS-bar at M_Z: 1/alpha_em, sin^2 theta_W, alpha_s) on the package's one-loop
    slopes (modem.translation.unification, b = (41/10, -19/6, -7), k = 3/5) meet going up as hypercharge-weak (4.05 turns,
    about 1e13 GeV), hypercharge-colour (4.55 turns, about 2.4e14 GeV), weak-colour (5.51 turns, about 1e17 GeV). The
    clocks have no stage where two are fused and the third apart: c parts into the tick by one reflection (w = s_theta
    c'). Hypercharge is the tick's steady part, not a clock (facts; the target is the expected failure below)."""
    from physics.modem.translation import unification as U
    from physics.data import pdg as M
    inv_em = M.review("inverse_alpha_msbar_mz").value
    s2 = M.review("sin2_theta_w_msbar_mz").value
    start = (float(U.hypercharge_normalisation()) * inv_em * (1 - s2), inv_em * s2, 1 / M.review("alpha_s_mz").value)
    mz = si.convert(M.mass("S044").value, "MeV", "GeV")
    meet = {(i, j): U.meeting(i, j, start=start) for i, j in ((1, 2), (1, 3), (2, 3))}
    turns = {k: float(m.turns) for k, m in meet.items()}
    assert sorted(turns, key=turns.get) == [(1, 2), (1, 3), (2, 3)]
    assert 4.0 < turns[(1, 2)] < 4.1 and 4.5 < turns[(1, 3)] < 4.6 and 5.5 < turns[(2, 3)] < 5.6
    assert 1e13 < U.mass_at(meet[(1, 2)], mz) < 1e14 < U.mass_at(meet[(1, 3)], mz) < 1e15 < U.mass_at(meet[(2, 3)], mz)
    assert PHI(T.tick()) == ((1, 1), (2, 1), (3, 1), (5, 1))
    assert not any(T.one_pair_fused_third_apart(p) for p in T.five_clock_polynomials())


@expected_failure("the clocks part all at once (no element fuses two beside the third), so they give no order (run 2599)")
def test_the_clocks_order_the_couplings_meetings() -> None:
    """Target (PDG couplings on the one-loop running): the order in which the measured couplings meet going up
    (hypercharge-weak, hypercharge-colour, weak-colour) is the order in which the clocks part, from a chain of partial
    fusions between E8's Coxeter element and the tick."""
    chain = [p for p in T.five_clock_polynomials() if T.one_pair_fused_third_apart(p)]
    assert len(chain) >= 2, "no partial fusion between the fused clock and the tick"


# ---- 4. the rings ----------------------------------------------------------------------------------------------------

def test_the_fused_rings_have_zamolodchikovs_radii() -> None:
    """c's eight rings sit in the Coxeter plane at radii in the ratios of E8's Perron-Frobenius vector (CRY-563)."""
    radii = T.coxeter_radii(T.fused_in_tick_order())
    assert np.allclose(sorted(radii), e8_mass_ratios(), atol=1e-9)


def test_the_ticks_rings_in_the_fused_rings() -> None:
    """Each w ring carries one name (the tick keeps names). In the table of shared roots (23 w rings x 8 c' rings, the
    c' rings by radius m_1 .. m_8), three w rings lie whole in one c' ring: the W pair in m_4, e and e^c (rings of
    five) in m_8, the heaviest. The X rings lie in m_7 and m_8, the gluon rings in m_2 and m_6, the Q rings spread
    over all eight. No ordering of w's rings by length: rings of five sit in m_1, m_3, m_5, m_7 and m_8. The e and e^c
    rows belong to c' (the tick's own order); the W pair's is forced (r and -r share a ring of any c)."""
    rows = T.ring_table(T.fused_in_tick_order())
    assert len(rows) == 23 and all(sum(r["counts"]) == r["length"] for r in rows)
    whole = sorted((r["name"], r["counts"].index(r["length"]) + 1) for r in rows if max(r["counts"]) == r["length"])
    assert whole == [("W", 4), ("e", 8), ("e^c", 8)]
    where = lambda name: {i + 1 for r in rows if r["name"] == name for i, n in enumerate(r["counts"]) if n}
    assert where("X") == {7, 8} and where("gluon") == {2, 6} and where("Q") == set(range(1, 9))
    fives = {i + 1 for r in rows if r["length"] == 5 for i, n in enumerate(r["counts"]) if n}
    assert fives == {1, 3, 5, 7, 8}
    # the table belongs to the order: under c = s_1 ... s_8 only the W pair lies whole (in m_4), and a pair r, -r
    # always does, since c^15 = -1 keeps every ring of c closed under negation
    rows_c = T.ring_table(T.fused_in_node_order())
    assert sorted((r["name"], r["counts"].index(r["length"]) + 1) for r in rows_c
                  if max(r["counts"]) == r["length"]) == [("W", 4)]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
