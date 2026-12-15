"""The families from the side: the two triangles of E8 (colour and family) read through the modem (run 2602).

The owner, 15 Dec: "the 3 generations are kind of the same 3 colors. But what splits them? It feels a bit like 2
triangles coinciding, but you have to see it from the side to see the difference. And what makes us see things from a
different angle? It's the modem projecting."

Run 2600 (machine.trinification): the fused hour c*^10 = w turns four orthogonal A2 at once (colour, family, right,
weak), and elements commuting with w exchange colour and family: inside E8 the three families are the same three as
the three colours. The chapter here reads the same four A2 through the modem:

  1. The modulation. The tick W splits E8 into the steady line, the carrier of two, the carrier of three and the
     carrier of five, and the carrier of five into two planes, W turning one by a fifth and the other by two fifths
     (W + W^-1 = phi - 1 and -phi there, phi^2 = phi + 1). Each A2's plane has a share tr(P_X P_A) on each.
     Under the fused clock c* all four are alike (one carrier of the whole day); the tick tells them apart: colour on
     the carrier of three alone, family on the carrier of five alone, weak and right on the steady line, the carrier
     of two and the carrier of five. The exchange colour <-> family keeps the hour and never commutes with the tick:
     it carries the carrier of three onto the family plane, orthogonal to it.
  2. From the side. A vector's day of squared bits g_t = <W^t v, theta>, split by the tick's parity, is the projection's
     two counts (momentum.seesaw): E = E_even + E_odd = DAY sum_X |P_X theta|^2 |P_X v|^2/rank_X and
     E_even - E_odd = +-2 DAY <P_1 v, theta><P_2 v, theta>. The three family weights and the three colour weights
     stand at rest (u = 0); the colours have one energy, the families two: the ends of the triangle {1, 2, 3} on the
     tick's ring of places are equal and the middle one is apart.
  3. A hierarchy against the measured masses, one round, as a target.
  4. The colours stay equal under every reading that splits the families.

Run: python -m physics.tests.modem.test_families_from_the_side
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics import particles as P
from physics.e8 import ROOTS
from physics.machine import trinification as TR
from physics.machine import two_ticks as T
from physics.machine.tick import DAY
from physics.modem import families_from_the_side as FS
from physics.modem import momentum as Mm
from physics.particles import measured as PM
from physics.tests.targets import expected_failure, run_module

PHI = FS.golden()


def _is(x, a, b) -> bool:
    """x == a + b phi, exactly."""
    return sp.simplify(sp.sympify(x) - (sp.Rational(a) + sp.Rational(b) * PHI)) == 0


# ---- 1. the modulation -----------------------------------------------------------------------------------------------

def test_the_carrier_of_five_is_two_planes() -> None:
    """P_5 = P_(5:1) + P_(5:2), two planes of rank two; W + W^-1 is phi - 1 on the first and -phi on the second, with
    phi^2 = phi + 1. The five pieces are orthogonal projectors (E8's form) adding to one."""
    assert sp.simplify(PHI ** 2 - PHI - 1) == 0 and PHI > 1
    Ps = FS.planes()
    assert tuple(Ps) == FS.PLANES
    eye = sp.eye(len(ROOTS[0]))
    assert sp.simplify(sum(Ps.values(), sp.zeros(*eye.shape)) - eye).is_zero_matrix
    for X, Pm in Ps.items():
        assert sp.simplify(Pm * Pm - Pm).is_zero_matrix, X
        assert sp.simplify((FS.GRAM * Pm).T - FS.GRAM * Pm).is_zero_matrix, X
    assert {X: FS.plane_rank(X) for X in Ps} == {"1": 1, "2": 1, "3": 2, "5:1": 2, "5:2": 2}
    S = FS.tick_sum()
    assert sp.simplify(S * Ps["5:1"] - (PHI - 1) * Ps["5:1"]).is_zero_matrix
    assert sp.simplify(S * Ps["5:2"] + PHI * Ps["5:2"]).is_zero_matrix
    assert sp.simplify(Ps["5:1"] + Ps["5:2"] - FS.carrier(5)).is_zero_matrix


def test_the_tick_cycles_the_places() -> None:
    """W carries the ring's places round one cycle of five, keeping names."""
    cyc = FS.place_cycle()
    assert sorted(cyc) == list(range(5)) and cyc[0] == 0
    assert cyc == (0, 1, 2, 3, 4)


def test_colour_lies_on_the_carrier_of_three() -> None:
    """The colour plane IS the carrier of three: share 2 there, nothing elsewhere."""
    s = FS.plane_shares(TR.quad_part("colour"))
    assert s == {"1": 0, "2": 0, "3": 2, "5:1": 0, "5:2": 0}, s


def test_family_lies_on_the_carrier_of_five() -> None:
    """The family plane lies in the carrier of five, split over its two planes as (2/15)(9 - phi^2) on the plane of a
    fifth (the screen) and (2/15)(9 - phi^-2) on the plane of two fifths (the window)."""
    s = FS.plane_shares(TR.quad_part("family"))
    assert s["1"] == s["2"] == s["3"] == 0, s
    assert sp.simplify(s["5:1"] + s["5:2"] - 2) == 0
    assert sp.simplify(s["5:1"] - sp.Rational(2, 15) * (9 - PHI ** 2)) == 0, s
    assert sp.simplify(s["5:2"] - sp.Rational(2, 15) * (9 - PHI ** -2)) == 0, s


def test_weak_and_right_share_the_steady_line() -> None:
    """weak: 1/5 of the steady line, the whole carrier of two, 4/5 on the carrier of five; right: 4/5 of the steady
    line and 6/5 on the carrier of five; neither touches the carrier of three."""
    w, r = FS.plane_shares(TR.quad_part("weak")), FS.plane_shares(TR.quad_part("right"))
    assert (w["1"], w["2"], w["3"]) == (Fraction(1, 5), 1, 0), w
    assert sp.simplify(w["5:1"] + w["5:2"] - sp.Rational(4, 5)) == 0, w
    assert (r["1"], r["2"], r["3"]) == (Fraction(4, 5), 0, 0), r
    assert sp.simplify(r["5:1"] + r["5:2"] - sp.Rational(6, 5)) == 0, r


def test_the_four_are_alike_under_the_fused_clock() -> None:
    """The fused clock c* has one carrier, the whole day (d = DAY): every A2 of the quad has its share 2 there."""
    for name in TR.NAMES:
        assert FS.fused_shares(TR.quad_part(name)) == {DAY: 2}, name


def test_the_exchange_keeps_the_hour_and_not_the_tick() -> None:
    """Every whole-number isometry swapping colour and family and commuting with w fails to commute with W; it carries
    the carrier of three onto the family plane, which is orthogonal to it (tr(P_3 g P_3 g^-1) = 0)."""
    gs = FS.exchanges()
    assert gs
    W = T.tick()
    for g in gs:
        assert not (g @ W == W @ g).all()
        assert FS.carried_overlap(g) == 0
        assert FS.carries_carrier_of_three_onto_family(g)


def test_only_the_ticks_own_powers_keep_the_quad_and_the_tick() -> None:
    """The quad's whole-number symmetries commuting with W are exactly +-W^(5k), k = 0 .. 5 (twelve): they keep each of
    the four A2; none moves one onto another."""
    perms = FS.tick_commuting_quad_permutations()
    assert perms == {(0, 1, 2, 3): 12}, perms
    W = T.tick()
    own = {(s * np.linalg.matrix_power(W, 5 * k)).tobytes() for s in (1, -1) for k in range(6)}
    assert {g.tobytes() for g in FS.tick_commuting_quad_symmetries()} == own


# ---- 2. from the side ------------------------------------------------------------------------------------------------

def test_the_day_of_squared_bits_by_the_planes() -> None:
    """For every root: E = DAY sum_X |P_X theta|^2 |P_X v|^2 / rank_X, and E_even - E_odd = +-2 DAY <P_1 v, theta>
    <P_2 v, theta> with one sign for all; the seesaw's sides (momentum.seesaw) for a root are these."""
    signs = set()
    for r in ROOTS:
        ev, od = FS.sides(r)
        h = Mm.seesaw(r)
        assert (h.Q, h.E) == (ev, od)
        assert ev + od == FS.energy_by_planes(r)
        beat = FS.beat_by_planes(r)
        if beat:
            signs.add((ev - od) / beat)
        else:
            assert ev == od
    assert signs == {1} or signs == {-1}, signs


def test_the_family_and_colour_weights_stand_at_rest() -> None:
    """The three family weights and the three colour weights: u = 0 on the projection (theta = phi = 0)."""
    for v in list(FS.family_weights().values()) + list(FS.colour_weights().values()):
        h = FS.through_the_projection(v)
        assert h.u == 0 and h.theta == 0 and h.phi == 0


def test_theta_lies_evenly_on_screen_and_window() -> None:
    """E9's node theta, along which the bits are read, has the pieces |P_X theta|^2 = 1/DAY, 1/2, 2/3 on the steady
    line, the carriers of two and three, and 2/5 on the screen and 2/5 on the window: the day weighs the two planes of
    five alike."""
    th = FS.theta_pieces()
    assert th == {"1": Fraction(1, DAY), "2": Fraction(1, 2), "3": Fraction(2, 3),
                  FS.SCREEN: Fraction(2, 5), FS.WINDOW: Fraction(2, 5)}, th


def test_the_day_does_not_split_the_families() -> None:
    """FAILED prediction (a 2 + 1 split of the day's energy): E(lambda_j) = DAY (2/5)/2 |P_5 lambda_j|^2 = 4 for all
    three families, because theta lies evenly on screen and window; the colours have E = DAY (2/3)/2 (2/3) = 20/3."""
    assert FS.family_energies() == {1: 4, 2: 4, 3: 4}
    assert {c: FS.energy_by_planes(v) for c, v in FS.colour_weights().items()} == {0: Fraction(20, 3),
                                                                                    1: Fraction(20, 3),
                                                                                    2: Fraction(20, 3)}


def test_the_planes_of_five_are_the_screen_and_the_window() -> None:
    """The plane W turns by a fifth is modem.screen's 72-degree screen plane (P5_plus), the other its window."""
    from physics.modem import screen
    Ps = FS.planes()
    for X, Q in ((FS.SCREEN, screen.P5_plus()), (FS.WINDOW, screen.P5_minus())):
        assert np.abs(np.array(Ps[X].evalf().tolist(), dtype=float) - Q).max() < 1e-12, X


def test_the_family_triangle_from_the_side_is_the_pentagons() -> None:
    """On the screen the three places 1, 2, 3 are three corners of the ring's pentagon: the sides 1-2 and 2-3 have
    squared length (2/5)(3 - phi), the side 1-3 (2/5)(2 + phi) = phi^2 times that (the golden gnomon, its obtuse
    corner at family 2); on the window the two lengths swap (the golden triangle, its sharp corner at family 2)."""
    sides = FS.side_lengths()
    assert set(sides) == {(1, 2), (2, 3), (1, 3)}
    leg, base = sp.Rational(2, 5) * (3 - PHI), sp.Rational(2, 5) * (2 + PHI)
    for ij in ((1, 2), (2, 3)):
        assert _is(sides[ij][FS.SCREEN] - leg, 0, 0) and _is(sides[ij][FS.WINDOW] - base, 0, 0), ij
    assert _is(sides[(1, 3)][FS.SCREEN] - base, 0, 0) and _is(sides[(1, 3)][FS.WINDOW] - leg, 0, 0)
    assert sp.simplify(base / leg - PHI ** 2) == 0


def test_the_families_split_two_and_one_on_the_screen() -> None:
    """|P_screen lambda_j|^2: (2/45)(6 + phi^2) for families 1 and 3, (2/9) phi^-2 for family 2; on the window
    (2/45)(6 + phi^-2) and (2/9) phi^2. Each family's two add to 2/3. Ends over middle on the screen: (9 phi + 8)/5."""
    n = {j: FS.piece_norms(v) for j, v in FS.family_weights().items()}
    ends_s, mid_s = sp.Rational(2, 45) * (6 + PHI ** 2), sp.Rational(2, 9) * PHI ** -2
    ends_w, mid_w = sp.Rational(2, 45) * (6 + PHI ** -2), sp.Rational(2, 9) * PHI ** 2
    for j in (1, 3):
        assert sp.simplify(n[j][FS.SCREEN] - ends_s) == 0 and sp.simplify(n[j][FS.WINDOW] - ends_w) == 0, j
    assert sp.simplify(n[2][FS.SCREEN] - mid_s) == 0 and sp.simplify(n[2][FS.WINDOW] - mid_w) == 0
    for j in (1, 2, 3):
        assert sp.simplify(n[j][FS.SCREEN] + n[j][FS.WINDOW] - sp.Rational(2, 3)) == 0
    assert FS.in_phi(n[1][FS.SCREEN] / n[2][FS.SCREEN]) == (Fraction(8, 5), Fraction(9, 5))


def test_family_roots_on_the_screen() -> None:
    """The left roots: Q, u^c, e^c at place j have 2/5 on screen and window for every j; d^c and L on {0, j} have
    (2/5) phi^2 on the screen when 0 and j are neighbours on the tick's cycle (j = 1) and (2/5) phi^-2 when they are two
    apart (j = 2, 3), the window the other way: the pair roots single out family 1, the weights family 2."""
    for j in (1, 2, 3):
        for p in FS.family_roots(j, ("Q", "u^c", "e^c", "d^c", "L")):
            n = FS.piece_norms(p.root)
            if p.name in ("Q", "u^c", "e^c"):
                assert n[FS.SCREEN] == n[FS.WINDOW] == Fraction(2, 5), (j, p.name)
            else:
                near = sp.Rational(2, 5) * (PHI ** 2 if j == 1 else PHI ** -2)
                assert sp.simplify(n[FS.SCREEN] - near) == 0, (j, p.name)
                assert sp.simplify(n[FS.SCREEN] + n[FS.WINDOW] - sp.Rational(6, 5)) == 0, (j, p.name)


def test_each_choice_of_the_family_a2_splits_at_most_two_and_one() -> None:
    """Which of the four A2 is the family is a choice of the labels; each choice once, through the day's energy of the
    3 and the 3bar: colour 20/3 thrice; family 4 thrice; right 4/3, 10/3, 10/3; weak 10/3, 25/3, 25/3 (the doublet
    moving, u = +-3/25). Never three different values."""
    want = {"colour": [Fraction(20, 3)] * 3, "family": [Fraction(4)] * 3,
            "right": [Fraction(4, 3), Fraction(10, 3), Fraction(10, 3)],
            "weak": [Fraction(10, 3), Fraction(25, 3), Fraction(25, 3)]}
    for name, w in want.items():
        assert FS.triangle_energies(name) == [w, w], name
    us = sorted(FS.through_the_projection(v).u for t in FS.a2_triangles("weak") for v in t)
    assert us == [Fraction(-3, 25)] * 2 + [0] * 2 + [Fraction(3, 25)] * 2


def test_the_colours_are_one_orbit() -> None:
    """The three colour weights: one energy, the same shares on every plane, and W carries them into each other
    (as vectors, the carrier of three turned by a third)."""
    cw = FS.colour_weights()
    E = {c: FS.energy_by_planes(v) for c, v in cw.items()}
    assert len(set(E.values())) == 1, E
    shares = {c: tuple(FS.piece_norms(v).values()) for c, v in cw.items()}
    assert len(set(shares.values())) == 1, shares
    assert FS.tick_permutes(list(cw.values()))


def test_family_roots_are_alike_through_the_seesaw() -> None:
    """The seesaw (E, |u|) of every left root of family j (momentum.seesaw) is the same for j = 1, 2, 3, the pair roots
    d^c, L included (FAILED prediction of a split by neighbours: the day weighs screen and window alike)."""
    names = ("Q", "u^c", "e^c", "d^c", "L")
    got = {j: FS.seesaw_multiset(j, names) for j in (1, 2, 3)}
    assert got[1] == got[2] == got[3], got


# ---- 3. a hierarchy? -------------------------------------------------------------------------------------------------

TRIPLES = {"charged leptons": ("S003", "S004", "S035"), "up type": ("Q002", "Q004", "Q007"),
           "down type": ("Q001", "Q003", "Q005")}


def test_the_modems_family_splits_are_smaller_than_every_measured_step() -> None:
    """Target, one round, no tuning; each reading as it stands (no power chosen to relate it to a mass). The modem's
    splits are two equal and one apart: the family weights on the screen (9 phi + 8)/5, the pair roots on the screen
    phi^4, the right and the weak A2 taken as the family 5/2 on the day. Every measured triple (charged leptons, up type,
    down type) has three different masses, and each of its two steps ln(m_2/m_1), ln(m_3/m_2) is larger than every
    modem split (a fact about the package's splits; the target is the expected failure below)."""
    splits = {"family weights, screen": float((9 * PHI + 8) / 5), "pair roots, screen": float(PHI ** 4),
              "right, day": float(Fraction(10, 3) / Fraction(4, 3)), "weak, day": float(Fraction(25, 3) / Fraction(10, 3))}
    n = {j: FS.piece_norms(v)[FS.SCREEN] for j, v in FS.family_weights().items()}
    assert math.isclose(float(n[1] / n[2]), splits["family weights, screen"], rel_tol=1e-12)
    top = max(math.log(x) for x in splits.values())
    steps = {}
    for name, ids in TRIPLES.items():
        m = [PM.mass(i).value for i in ids]
        assert len(set(m)) == 3
        steps[name] = [math.log(m[1] / m[0]), math.log(m[2] / m[1])]
    assert all(x > top for v in steps.values() for x in v), (top, steps)


@expected_failure("the modem splits the families two and one only, and below every measured step (run 2602)")
def test_the_family_mass_ratios_come_from_the_package() -> None:
    """Target (PDG): each measured triple's two steps ln(m_2/m_1), ln(m_3/m_2) equal two of the modem's family splits
    (as they stand, no power chosen), to one per cent."""
    logs = [math.log(float((9 * PHI + 8) / 5)), math.log(float(PHI ** 4)), math.log(float(Fraction(5, 2)))]
    for name, ids in TRIPLES.items():
        m = [PM.mass(i).value for i in ids]
        for step in (math.log(m[1] / m[0]), math.log(m[2] / m[1])):
            assert any(math.isclose(step, x, rel_tol=0.01) for x in logs), (name, step, logs)


# ---- 4. the colours stay equal ---------------------------------------------------------------------------------------

def test_what_splits_the_families_leaves_the_colours_equal() -> None:
    """Each of the five planes: the three family weights' pieces have at most two values and differ on the carrier of
    five; the three colour weights' pieces are equal on every plane."""
    fam = {j: FS.piece_norms(v) for j, v in FS.family_weights().items()}
    col = {c: FS.piece_norms(v) for c, v in FS.colour_weights().items()}
    for X in FS.PLANES:
        assert len({sp.nsimplify(c[X]) for c in col.values()}) == 1, X
    assert any(sp.simplify(fam[1][X] - fam[2][X]) != 0 for X in ("5:1", "5:2"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
