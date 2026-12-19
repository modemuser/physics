"""The X's spin with both turns, and its parts (modem.translation.x_spin, run 2578). Each passing test holds a
computed fact (including complete exclusions); a published target not reached is an expected failure
(physics/tests/targets.py)."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

from physics.math.e8 import ROOTS, Root
from physics.modem.translation import x_spin as XS
from physics.observer import dictionary
from physics.tests.targets import expected_failure, run_module

HALF = Fraction(1, 2)
FORCES = ("gluon", "W", "ring")


# ---- 1. the year's amplitude, both turns -------------------------------------------------------------------------

def test_the_amplitude_is_the_hypercharge_and_a_four_vector_for_every_mover() -> None:
    """Holds (P1). The map a -> u(a) has rank one, u = -6 Y (1, 1, 1, 1); for every root with u != 0 the span of u
    under both turns is all four links with Casimirs 3/4 and 3/4, (j_L, j_R) = (1/2, 1/2), and its stabiliser in
    so(4) is an so(3) under which u is j = 0 (time). The X and the families alike: the linear amplitude is the root's
    hypercharge, a charge, and tells no X from a family."""
    assert XS.amplitude_rank() == 1
    for b in ROOTS:
        u = XS.WS.year_amplitude(b)
        assert u == tuple([-6 * b.particle.Y] * XS.LINKS)
        if any(u):
            assert XS.amplitude_so4(u) == (XS.LINKS, Fraction(3, 4), Fraction(3, 4), XS.SPACE)


# ---- 2. the year's density, so(4) pieces by kind -----------------------------------------------------------------

def test_the_density_is_even_under_the_opposite_root() -> None:
    """Holds (P2, exact). rho(-a) = rho(a): a root and its opposite carry the same so(4) content."""
    for b in ROOTS:
        assert XS.density(-b) == XS.density(b)


def test_every_root_reads_one_half_one_half_by_its_density() -> None:
    """Holds (P2). Every one of the 240 roots carries all four pieces: N, S^L, S^R and the correlation T are all
    non-zero, so every root's year reads (j_L, j_R) = (1/2, 1/2): the year's density tells no Weyl state from a
    vector, for the X as for the families and the gauge roots."""
    full = frozenset({(0, 0), (1, 0), (0, 1), (1, 1)})
    for b in ROOTS:
        assert XS.content(b) == full, (dictionary.name(b), XS.content(b))
        assert XS.j_pair(b) == (HALF, HALF)


def test_with_drift_the_plane_test_holds_on_clocks_and_36_singlets_only() -> None:
    """Result (CRY-NEW-392, run 2578): enumerated over all 240 roots of E8 (XS.plane_table). With the drift left in
    (the loop from x_0 = 0), |S^L|^2 = |S^R|^2 (the year's area turns one plane) holds on the 28 roots of the tick's
    clocks and on 36 family roots, all weak singlets (d, d^c 10 each, u, u^c 6, e, e^c 2), and never on a Q, an L or
    an X: the with-drift plane test does not separate the X from the families."""
    table = XS.plane_table()
    for name in FORCES:
        assert set(table[name]) == {True}, name
    for name in ("Q", "Qbar", "L", "Lbar", "X"):
        assert set(table[name]) == {False}, name
    assert {k: c[True] for k, c in table.items() if k not in FORCES and c[True]} == {
        "d": 10, "d^c": 10, "u": 6, "u^c": 6, "e": 2, "e^c": 2}


def test_by_kind_the_two_halves_sizes() -> None:
    """Holds (the table of the report). (|S^L|^2, |S^R|^2, |T|^2, N) by kind as Counters over all 240 roots."""
    table = XS.halves_by_kind()
    assert sum(sum(c.values()) for c in table.values()) == len(ROOTS)
    want_sl_sr = {
        "X": {(200, 100), (500, 600), (600, 500)},
        "W": {(3600, 3600)},
        "gluon": {(3600, 3600)},
        "ring": {(144, 144), (2304, 2304)},
        "e": {(432, 432), (576, 1152), (1152, 576)},
        "u": {(64, 64), (128, 384), (320, 320), (576, 64), (576, 576), (640, 896), (896, 640)},
        "d": {(176, 816), (208, 464), (288, 288), (320, 640), (384, 704), (400, 656), (416, 416),
              (464, 208), (544, 544), (560, 560), (576, 256), (640, 320), (656, 400), (816, 176)},
        "L": {(72, 612), (216, 756), (360, 180), (504, 324), (612, 72),
              (2484, 3096), (2772, 3384), (3096, 2484), (3528, 2916)},
        "Q": {(36, 120), (40, 68), (56, 84), (68, 152), (84, 56), (104, 20), (104, 132),
              (116, 88), (120, 36), (132, 104)},
    }
    for base, conj in (("e", "e^c"), ("u", "u^c"), ("d", "d^c"), ("L", "Lbar"), ("Q", "Qbar")):
        assert table[base] == table[conj]
        want_sl_sr[conj] = want_sl_sr[base]
    assert set(table) == set(want_sl_sr)
    for kind, expected in want_sl_sr.items():
        assert {(sl, sr) for sl, sr, _, _ in table[kind]} == expected, kind


# ---- 3. the parts -------------------------------------------------------------------------------------------------

def test_every_gauge_root_joins_a_left_and_a_right_part() -> None:
    """Holds (P5, a theorem of the Z5 grading). Every sum a + b = c of two family roots with c an X, W or gluon root
    joins hand +1 with hand -1: (1/2, 0) x (0, 1/2) = (1/2, 1/2). Two family roots of one hand never sum to a gauge
    or ring root: what they sum to, when a root, is a family root."""
    for name in ("X", "W", "gluon"):
        hands = XS.part_hands(name)
        assert hands and set(hands) == {(-1, 1)}, (name, hands)
    assert set(XS.same_hand_sums()) <= XS.family_names()


def test_the_x_decompositions_are_quark_with_lepton_or_two_quarks() -> None:
    """Holds (run 2575 by name, hands added): X = Q + e, L + d, Q + u and conjugates, left part first."""
    names = XS.part_names("X")
    assert set(names) == {("Q", "e"), ("L", "d"), ("Q", "u"), ("e^c", "Qbar"), ("d^c", "Lbar"), ("u^c", "Qbar")}


def test_every_x_decomposition_has_a_nonzero_spin_cross_term() -> None:
    """Result (CRY-NEW-392, run 2578): enumerated over every unordered pair (a, b) of the 200 family roots with a + b an
    X root (XS.part_pairs('X')). The spin is quadratic, so S(a + b) = S(a) + S(b) + C(a, b) has C != 0 on every
    decomposition, and the X's year spin is neither the sum nor the difference of its parts' year spins: a root sum
    adds amplitudes (a superposition), not two spins (a product)."""
    for a, b in XS.part_pairs("X"):
        assert XS.cross_term(a, b) != ((0, 0, 0), (0, 0, 0))


# ---- 4. closing ----------------------------------------------------------------------------------------------------

def test_the_x_loop_never_closes_and_its_opposite_closes_it() -> None:
    """Holds (P6). The year's bits repeat, so after k years the loop stands at k u; it closes only where u = 0, on the
    28 clock roots. The X's loop drifts by u = -6 Y per link per year; X + Xbar is the zero vector."""
    for b in ROOTS:
        u = XS.WS.year_amplitude(b)
        assert XS.loop_end(b, years=2) == tuple(2 * x for x in u)
        closed = not any(u)
        assert closed == (dictionary.name(b) in FORCES)
    for b in ROOTS:
        if dictionary.name(b) == "X":
            assert XS.loop_end(b) == tuple(-x for x in XS.loop_end(-b))


# ---- 5. the drift's rest frame ------------------------------------------------------------------------------------

REST = {"W": {-HALF}, "gluon": {HALF}, "X": {Fraction(1, 24)}, "ring": {Fraction(-2, 5), Fraction(-1, 10)},
        "e": {Fraction(-1, 10)}, "u": {Fraction(1, 15)}, "d": {Fraction(1, 6), Fraction(-2, 15)},
        "Q": {Fraction(-7, 120)}, "L": {Fraction(-1, 8), Fraction(-17, 40)}}


def test_in_the_drifts_rest_frame_every_root_turns_one_plane_with_both_hands_on_the_screens_axis() -> None:
    """Holds (P7 for the X; its 'families stay unequal' fails: every root is alike). With the drift taken out,
    x~_t = x_t - (t / YEAR) u, every one of the 240 roots has S~L = S~R exactly, along the screen's axis: the two
    chronons' spins equal and aligned, the shape run 2573 found for the gluons and the W only. Run 2573's tilt of the
    families and the X off the axis in opposite senses is all orbital, the drift's."""
    for b in ROOTS:
        tl, tr = XS.rest_spins(b)
        assert tl == tr and tl[1:] == (0, 0), (dictionary.name(b), tl, tr)


def test_the_rest_spin_per_hand_by_kind() -> None:
    """Holds (the table): sigma~ = S~L = S~R per tick in link units, by kind (a root and its opposite alike)."""
    table = XS.rest_sigma_by_kind()
    for name, values in REST.items():
        for nm in {name, name + "bar", name + "^c"} & set(table):
            assert {v[0] for v in table[nm]} == values, (nm, table[nm])


@expected_failure("in the drift's rest frame only W (-1/2) and gluon (+1/2) carry |sigma~| = 1/2 per hand (+-1 "
                  "together); X carries 1/24 per hand (a twelfth of W) and the ring roots -2/5 and -1/10 "
                  "(CRY-NEW-392, run 2578)")
def test_every_gauge_boson_carries_the_spin_one_unit_in_the_rest_frame() -> None:
    """Target (Standard Model and SU(5) gauge bosons, spin 1): in the drift's rest frame every gauge root
    (W, gluon, X) carries |sigma~| = 1/2 in each hand (spin 1 together)."""
    full = {nm for nm, c in XS.rest_sigma_by_kind().items() if {abs(v[0]) for v in c} == {HALF}}
    assert {"W", "gluon", "X"} <= full, full


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
