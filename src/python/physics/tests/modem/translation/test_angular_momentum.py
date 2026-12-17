"""Angular momentum on the holon and through the modem (modem.translation.angular_momentum, run 2571). Experiments: each test
asserts what holds or, named 'owed', what the package lacks today; a measured or published target not reached is an
expected failure (tests/targets.py)."""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8
from physics.math.e8 import ROOTS, THETA, Root
from physics.modem.translation import angular_momentum as AM
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary

A1 = Root((1, 0, 0, 0, 0, 0, 0, 0))
TH = Root(THETA)
EXPONENTS = (1, 7, 11, 13, 17, 19, 23, 29)


def test_the_bracket_from_the_roots_is_a_lie_algebra() -> None:
    """Holds. The bracket built from the 240 roots and the eight simple coroots (a sign for each pair of roots,
    epsilon(a, b) = (-1)^B(a, b), B the upper half of the Cartan matrix) is antisymmetric and keeps Jacobi on every
    triple of the 24 generators (the simple roots, their opposites and the Cartan) and on a sample of all triples."""
    gens = [AM.root_index(Root(r)) for r in e8.I8] + [AM.root_index(-Root(r)) for r in e8.I8] + list(AM.CARTAN_INDEX)
    assert AM.dimension() == len(ROOTS) + len(e8.I8)
    for i in gens:
        for j in gens:
            assert AM.bracket({i: 1}, {j: 1}) == {k: -v for k, v in AM.bracket({j: 1}, {i: 1}).items()}
            for k in gens:
                assert AM.jacobi({i: 1}, {j: 1}, {k: 1}) == {}
    rng = np.random.default_rng(2571)
    for i, j, k in rng.integers(0, AM.dimension(), (2000, 3)):
        assert AM.jacobi({int(i): 1}, {int(j): 1}, {int(k): 1}) == {}


def test_a_pair_of_roots_as_x_wedge_p() -> None:
    """Holds. For two roots the bivector a ^ b generates the turn s_a s_b of their plane: |a ^ b|^2 = 4 - <a, b>^2 is
    3 for a pair that meets (<a, b> = +-1; a third of a turn) and 4 for an orthogonal pair (half a turn)."""
    seen = Counter()
    for b in ROOTS:
        n, t = AM.bivector_norm(A1, b), AM.pair_turn(A1, b)
        seen[(A1 @ b, n, t)] += 1
    assert seen == {(2, 0, 0): 1, (-2, 0, 0): 1, (1, 3, Fraction(1, 3)): 56, (-1, 3, Fraction(1, 3)): 56,
                    (0, 4, Fraction(1, 2)): 126}


def test_each_roots_su2_reads_a_roots_label_as_twice_its_j3() -> None:
    """Holds. The su(2) of a root c (e = E_c, f = -E_-c, h = c) has J3 = <beta, c>/2 on the root beta: the labels
    p_k = <beta, a_k> are twice the J3 of the eight simple roots' su(2)s. Its Casimir J^2 = J3^2 + (ef + fe)/2 on the
    248 has the spectrum j(j+1) with 133 j = 0, 56 doublets j = 1/2 and one triplet j = 1:
    e8 = e7 + (56, 2) + (1, 3)."""
    for k in range(len(e8.I8)):
        c = Root(e8.I8[k])
        for b in ROOTS[::7]:
            assert AM.j3(AM.root_su2(c), b) == Fraction(e8.labels_p(b)[k], 2)
    for c in (A1, TH):
        assert AM.multiplets(AM.root_su2(c)) == {0: 133, 1: 56, 2: 1}            # keys 2j
        assert AM.casimir_spectrum(AM.root_su2(c)) == {0: 133, 3: 112, 8: 3}    # 4 j(j+1) with its multiplicity


def test_the_modems_su2_is_spin_half_on_the_last_slab() -> None:
    """Holds. Under the su(2) of E9's node (the highest root theta, s_0 = s_theta) J3 = beta_8 / 2, the root's
    coefficient on the last node: j = 0 exactly on the 126 roots of the storey E7, j = 1/2 on the 112 others with
    beta_8 = +-1, j = 1 on +-theta. The last slab (240 - 126 = 114) is 56 spin-1/2 doublets and the triplet of theta."""
    s = AM.root_su2(TH)
    zero = {b for b in ROOTS if AM.j3(s, b) == 0}
    half = {b for b in ROOTS if AM.j3(s, b).denominator == 2}
    assert zero == set(e8.storey_roots(7))
    assert half == {b for b in ROOTS if abs(b[7]) == 1} and len(half) == 112
    assert set(ROOTS) - zero - half == {TH, -TH}


def test_two_orthogonal_roots_give_the_spinor_of_so16() -> None:
    """Holds. The diagonal su(2) of the chronon's root a_1 and theta (orthogonal): 4 j(j+1) spectrum {0: 78, 3: 128,
    8: 42}, e8 = so(16) + 128 restricted to so(3) x so(13): 78 + 14 x 3 + 64 x 2. Half-whole j on 128 roots."""
    s = AM.pair_su2(A1, TH)
    assert AM.multiplets(s) == {0: 78, 1: 64, 2: 14}
    assert AM.casimir_spectrum(s) == {0: 78, 3: 128, 8: 42}
    assert len(AM.half_whole_roots(s)) == 128


def test_the_principal_su2_has_the_exponents_and_turns_like_the_coxeter_element_not_the_tick() -> None:
    """Holds (Kostant). The principal su(2) (h = 2 rho, e = sum E_{a_k}) has J3 = height and splits the 248 into
    spins j = the exponents 1, 7, 11, 13, 17, 19, 23, 29: whole only. E8's Coxeter element s_1 ... s_8 turns R^8 by
    the exponents in thirtieths of a turn; the tick does not: its angles are 0, +-6, +-10, +-12 and 15 thirtieths,
    the clocks of five, three and two and the steady line."""
    s = AM.principal_su2()
    assert AM.multiplets(s) == {2 * m: 1 for m in EXPONENTS}
    assert all(AM.j3(s, b) == sum(b) for b in ROOTS)
    assert AM.casimir_spectrum(s) == {4 * m * (m + 1): 2 * m + 1 for m in EXPONENTS}
    assert AM.coxeter_angles() == sorted(m if m < 15 else m - 30 for m in EXPONENTS)
    assert AM.tick_angles() == [-12, -10, -6, 0, 6, 10, 12, 15]


def test_owed_no_su2_inside_e8_gives_the_families_half_whole_spin() -> None:
    """Owed, a miss that is a theorem. Half-whole j under an su(2) with Cartan h is (h, beta) odd, and h/2 runs over
    E8 / 2 E8: the half-whole roots are 0, 112 (120 classes, a root's su(2)) or 128 (135 classes, two orthogonal
    roots'). The families' roots (every name but gluon, W, X, ring) are 200, which is none of these: spin 1/2 of the
    families is no rotation inside E8; at best 88 roots are wrong. Spin needs the storeys above E8."""
    assert AM.half_whole_class_sizes() == {0: 1, 112: 120, 128: 135}
    assert len(AM.family_roots()) == 200
    assert AM.best_family_mismatch() == 88


def test_a_roots_screen_loop_closes_and_turns_about_one_axis() -> None:
    """Holds (computed exactly). Laid on the four null links in the default order over a year, every root comes back
    to its place in space: its screen angular momentum L = sum_t x_t x p_t has no orbital part, it is all internal;
    it points along one axis of the screen (x) for every root, and a root and its opposite carry the same L."""
    for b in ROOTS:
        net, L = AM.screen_loop(b)
        assert net == (0, 0, 0)
        assert L[1] == L[2] == 0
        assert AM.screen_loop(-b)[1] == L


def test_the_screen_spin_is_a_tick_invariant_form_on_the_clocks() -> None:
    """Holds (exact). Per tick of a year, sigma(a) = L_x(a)/YEAR is a quadratic form that commutes with the tick:
    sigma(a) = sum over the tick's clocks c of kappa_c |a_c|^2 / |a|^2 with kappa = +1/2 on the clock of three,
    -1/2 on the clock of two, 0 on the steady line and (3 phi - 4)/10, -(1 + 3 phi)/10 on the two planes of five.
    So a gluon turns at +1/2 a tick, the W at -1/2, and the holon's 240 roots together at -15 a tick (half a day)."""
    import sympy as sp
    k = AM.screen_spin_weights()
    phi = sp.GoldenRatio
    assert k["three"] == sp.Rational(1, 2) and k["two"] == -sp.Rational(1, 2) and k["steady"] == 0
    assert sorted(sp.N(v) for v in (k["five (1/5 turn)"], k["five (2/5 turn)"])) == \
        sorted(sp.N(v) for v in ((3 * phi - 4) / 10, -(1 + 3 * phi) / 10))
    by = Counter((dictionary.name(b), AM.screen_spin(b)) for b in ROOTS)
    assert {s for (n, s) in by if n == "gluon"} == {Fraction(1, 2)}
    assert {s for (n, s) in by if n == "W"} == {Fraction(-1, 2)}
    assert sum(AM.screen_spin(b) for b in ROOTS) == -15
    for b in ROOTS[::11]:
        assert abs(float(AM.screen_spin(b)) - AM.screen_spin_from_clocks(b)) < 1e-9


def test_owed_the_screen_spin_is_not_a_spin_half_ladder() -> None:
    """Owed. The screen's internal turn of a root is not j(j+1)-like: over the 240 roots it takes eleven values, a root
    and its opposite share it, and the families' roots carry values such as -7/120 (Q) and 1/24 (X is a force root
    with 1/24): no root but the clocks' gluons and W sits at +-1/2. The map from it to the walk's spin (CRY-1975, the
    16-component pair step, g = 2) needs the roots-to-components map, which the package does not have."""
    vals = sorted({AM.screen_spin(b) for b in ROOTS})
    assert len(vals) == 11
    assert {AM.screen_spin(b) for b in ROOTS if dictionary.name(b) == "Q"} == {Fraction(-7, 120)}
    assert {AM.screen_spin(b) for b in ROOTS if dictionary.name(b) == "X"} == {Fraction(1, 24)}
    assert {dictionary.name(b) for b in ROOTS if abs(AM.screen_spin(b)) == Fraction(1, 2)} == {"gluon", "W"}


def test_a_rigid_rotor_from_the_casimir_and_two_bosons_give_the_even_band() -> None:
    """Holds (the law, rep theory). E_J = J(J+1)/(2I): E(4+)/E(2+) = 10/3, E(6+)/E(2+) = 7. The symmetric square of
    j = 1 holds J = 0, 2; the symmetric fourth power J = 0, 2, 4: identical spin-1 bosons give the even band."""
    assert AM.rotor_ratio(4, 2) == Fraction(10, 3) and AM.rotor_ratio(6, 2) == 7
    assert AM.symmetric_power_spins(2, 2) == [0, 4]             # 2J
    assert AM.symmetric_power_spins(2, 4) == [0, 4, 8]


def test_the_reader_for_excited_levels_is_there() -> None:
    """Holds (owed until run 2572). data.iaea reads the IAEA levels (registry/data/iaea_levels.csv):
    levels(Z, N) and first_level(Z, N, J, parity); E(4+)/E(2+) of the even-even nuclides against the rotor's 10/3 is
    in observer.nuclei.rotor (tests/observer/nuclei/test_rotor.py)."""
    from physics.data import iaea
    assert all(hasattr(iaea, n) for n in ("levels", "first_level"))
    two, four = iaea.first_level(68, 98, 2, +1), iaea.first_level(68, 98, 4, +1)
    assert two is not None and four is not None
    assert abs(four.energy / two.energy - AM.rotor_ratio(4, 2)) < Fraction(1, 10)


def test_the_family_turn_is_a_third_of_a_turn_and_the_smallest_turn_guides_to_cabibbo() -> None:
    """Holds. The turn of three on the generations (P = s_7 s_8) is a rotation by a third of a turn in the plane of
    a_7, a_8 and fixes the other six directions; it is the Coxeter element of that A2, generated by its principal su(2)
    (the families as a j = 1 triplet). E8's smallest turn is the Coxeter element's thirtieth of a turn, 2 pi/DAY; its
    sine is the guide to where the Cabibbo angle sits. The PDG review's global fit of |V_us| is read by
    data.pdg.ckm_review (run 2580); |V_us| from the package is the target
    test_the_cabibbo_angle_comes_from_the_package."""
    assert AM.family_turn_angles() == [Fraction(-1, 3), 0, 0, 0, 0, 0, 0, Fraction(1, 3)]
    assert math.isclose(AM.smallest_coxeter_turn(), alphabet.turn() / alphabet.DALETH)
    from physics.data import pdg
    v_us = pdg.ckm_review("fit")[0][1]
    assert v_us.pdgid == "V_us_fit"


@expected_failure("no law in the package sets the Cabibbo angle: the smallest turn's sine, sin(2 pi/30), lies 7.6 "
                  "per cent below |V_us| of the PDG review's global fit (section 12.27), more than ten of the fit's "
                  "errors, and the family turn's sin(2 pi/3) is several times |V_us| (run 2580)")
def test_the_cabibbo_angle_comes_from_the_package() -> None:
    """Target (PDG review, global fit; data.pdg.ckm_review): |V_us| comes from the package within the fit's
    errors. The package's turns that stand for it are the family turn (a third of a turn) and E8's smallest turn."""
    from physics.data import pdg
    v_us = pdg.ckm_review("fit")[0][1]
    error = max(v_us.error_positive, v_us.error_negative)
    turns = (alphabet.turn() / 3, AM.smallest_coxeter_turn())
    assert any(abs(math.sin(t) - v_us.value) <= error for t in turns)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
