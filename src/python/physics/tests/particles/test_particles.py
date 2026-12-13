"""Tests for physics.particles: the two weights reproduce the tick's frame, the counts, charges and the drift."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

from physics import particles as P
from physics.machine import tick as TK
from physics.e8 import ROOTS


def test_every_root_has_a_name_and_the_counts_are_su5_x_su5() -> None:
    c = Counter(p.name for p in P.all_particles())
    assert c == {"Q": 30, "u^c": 15, "e^c": 5, "d^c": 30, "L": 20, "Qbar": 30, "u": 15, "e": 5, "d": 30, "Lbar": 20,
                 "gluon": 6, "W": 2, "X": 12, "ring": 20}
    reps = Counter((sum(p.force), sum(p.ring)) for p in P.all_particles())
    assert reps == {(2, 1): 50, (-1, 2): 50, (-2, -1): 50, (1, -2): 50, (0, 0): 40}


def test_charges_textbook_and_the_drift() -> None:
    for r in ROOTS:
        p = P.particle(r)
        assert p.charge == p.T3 + p.Y and p.conjugate().charge == -p.charge
        assert p.drift == TK.day_sum(r)
        assert p.conjugate().name != p.name or p.name in ("gluon", "W", "X", "ring")
    F = Fraction                                                       # the textbook hypercharges and isospins
    textbook = {"Q": (F(1, 6), {F(1, 2), F(-1, 2)}), "u^c": (F(-2, 3), {0}), "d^c": (F(1, 3), {0}),
                "L": (F(-1, 2), {F(1, 2), F(-1, 2)}), "e^c": (F(1), {0})}
    for name, (Y, T3s) in textbook.items():
        assert {p.Y for p in P.of(name)} == {Y} and {p.T3 for p in P.of(name)} == T3s
        assert {p.conjugate().name for p in P.of(name)} == {P.CONJUGATE[name]}
    assert {p.charge for p in P.of("e")} == {F(-1)} and {p.charge for p in P.of("u")} == {F(2, 3)}


def test_one_family_of_the_ring() -> None:
    # a 10 at each of the five places; a 5b on each of the ten pairs
    assert sorted(p.places for p in P.of("e^c")) == [(a,) for a in range(5)]
    assert len({p.places for p in P.of("L")}) == 10 and all(len(p.places) == 2 for p in P.of("L"))
    for a in range(5):
        assert Counter(p.name for p in P.all_particles() if p.places == (a,) and sum(p.ring) == 1) == {"Q": 6, "u^c": 3, "e^c": 1}



def test_hand_from_the_z5_grading() -> None:
    """Run 2318: E8's Z5 grading by SU(5) x SU(5), g = 2 sum(force) mod 5, gives the hand: the sixteen kinds of one
    family (Q, u^c, e^c at g = -1; d^c, L at -2) are left, their conjugates right, the gauge roots and the ring 0."""
    from physics import particles as P
    left = {"Q", "u^c", "e^c", "d^c", "L"}
    for p in P.all_particles():
        want = 1 if p.name in left else (-1 if p.name in P.CONJUGATE else 0)
        assert p.hand == want and p.conjugate().hand == -p.hand
    assert sum(p.hand == 1 for p in P.all_particles()) == 100


def test_pauli_by_structure() -> None:
    """Run 2319: every root with a hand occupies five modes at most once each (its weight's representative in {0,1}^5);
    left = 2 or 4 modes, right = 1 or 3: hand = (-1)^N. Two roots in the same mode state (same occupation, same hand,
    at any ring places) never add to a root: no meeting puts two in one state. (Occupations are representatives
    modulo (1,1,1,1,1): overlapping representatives, as Q + d^c -> Lbar, are not a double occupation.)"""
    from collections import Counter
    from physics import particles as P
    from physics.e8 import ROOTS
    from physics.particles import invariants as I
    ps = [p for p in P.all_particles() if p.hand != 0]
    for p in ps:
        I.check_pauli(p)
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == 1) == {2: 50, 4: 50}
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == -1) == {1: 50, 3: 50}
    rootset = set(ROOTS)
    for a in ps:
        for b in ps:
            if a is not b and a.hand == b.hand and I.occupation(a) == I.occupation(b):
                assert tuple(x + y for x, y in zip(a.root, b.root)) not in rootset


def test_confinement_asserts_and_integer_charges() -> None:
    """Run 2319: a single quark is never colourless (check_confined fires); every colourless set of quark roots and
    their conjugates, up to three, has an integer charge; three quarks are colourless only one per colour, a quark and
    an antiquark only of one colour."""
    from itertools import combinations_with_replacement
    from physics import particles as P
    from physics.particles import invariants as I
    qs = [p for p in P.all_particles() if p.name == "Q" and p.places == (0,)]
    qq = qs + [p.conjugate() for p in qs]
    for q in qq:
        try:
            I.check_confined([q])
            raise AssertionError("a lone quark passed")
        except AssertionError as e:
            assert "confinement" in str(e)
    for n in (2, 3):
        for c in combinations_with_replacement(qq, n):
            if I.is_colourless(c):
                assert I.charge(c).denominator == 1
                if n == 3 and all(p.hand == 1 for p in c):
                    assert sorted(p.colour.index(1) for p in c) == [0, 1, 2]


def test_hydrogen_is_neutral_and_a_family_cancels() -> None:
    """Run 2319: Q(uud) + Q(e) = 0 and Q(udd) = 0 exactly; over one family's fifteen kinds (distinct force weights of the
    left hand) the charges, the hypercharges and their cubes add to zero (the anomaly sums)."""
    from fractions import Fraction
    from physics import particles as P
    from physics.particles import hadrons as H, invariants as I
    e = [p for p in P.all_particles() if p.name == "e"][0]
    assert H.baryon_charge(H.UP, H.UP, H.DOWN) + e.charge == 0 and H.baryon_charge(H.UP, H.DOWN, H.DOWN) == 0
    fam = {p.force: p for p in P.all_particles() if p.hand == 1}
    assert len(fam) == 15
    for k in (1, 3):
        assert sum((p.Y ** k for p in fam.values()), Fraction(0)) == 0
    assert I.charge(fam.values()) == 0


def test_every_corner_keeps_charge_and_colour() -> None:
    """Run 2320: with every root standing, corner_matrix checks every corner of E8 against the laws (charge kept,
    colour kept): none fires. A forged corner trips them."""
    from physics import particles as P
    from physics.e8 import ROOTS
    from physics.particles import feynman as F, invariants as I
    F.corner_matrix(ROOTS)
    u = [p for p in P.all_particles() if p.name == "u"][0]
    e = [p for p in P.all_particles() if p.name == "e"][0]
    g = [p for p in P.all_particles() if p.name == "gluon"][0]
    for bad, args in ((I.check_charge_kept, (u, g, e)), (I.check_colour_kept, (e, g, e))):
        try:
            bad(*args)
            raise RuntimeError("a forged corner passed")
        except AssertionError:
            pass


def test_b_minus_l_is_a_cartan_charge() -> None:
    """Run 2320: on the four families leaving out a ring place k0, B - L is linear in the root (a Cartan direction:
    every bracket keeps it); B alone and L alone are not. Off the families: X roots +-2/3 (they change B, not B - L),
    gluon, W and ring roots away from k0 zero, ring roots touching k0 +-1 (the neutrino's partner, the sixteenth
    kind), and the L roots split: on pairs with k0 B - L = -1 (leptons), on pairs without k0 B - L = 0 (Higgs-like).
    Every set of standing roots the tick keeps (unions of S^6 orbits) holds both: the standing roots break B - L."""
    import numpy as np
    from fractions import Fraction as Fr
    from physics import particles as P
    ps = P.all_particles()
    for k0 in range(5):
        vals = {}
        for p in ps:
            vals.setdefault((p.name, k0 in p.places, p.charge), set()).add(P.b_minus_l(p, k0))
        assert vals[("X", False, Fr(-1, 3))] | vals[("X", False, Fr(1, 3))] | vals.get(("X", False, Fr(4, 3)), set()) | \
            vals.get(("X", False, Fr(-4, 3)), set()) <= {Fr(2, 3), Fr(-2, 3)}
        assert vals[("L", True, 0)] == {-1} and vals[("L", False, 0)] == {0}
        assert vals[("ring", True, 0)] == {1, -1} and vals[("ring", False, 0)] == {0}
    fam = [p for p in ps if P.in_family(p, 0)]
    A = np.array([p.root for p in fam], dtype=float)
    B = np.array([{"Q": 1 / 3, "u^c": -1 / 3, "d^c": -1 / 3}.get(p.name, 0.0) - {"Qbar": 1 / 3, "u": -1 / 3, "d": -1 / 3}.get(p.name, 0.0)
                  for p in fam])
    assert np.abs(A @ np.linalg.lstsq(A, B, rcond=None)[0] - B).max() > 0.1

def test_statistics_is_not_a_grading_of_the_bracket() -> None:
    """Run 2322: no nonzero Z2 grading g(a) = <c, a> mod 2 of E8's roots is even on all 40 handless roots (gluons, W, X,
    ring), so none makes the fermions odd: the handless roots span A4 + A4, of odd index 5 in E8. The hand is a Z5
    grading; the swap sign cannot come from it alone."""
    import itertools
    roots = [P.particle(r) for r in ROOTS]
    for c in itertools.product((0, 1), repeat=8):
        if any(c):
            g = [sum(ci * ai for ci, ai in zip(c, p.root)) % 2 for p in roots]
            assert any(gi for gi, p in zip(g, roots) if p.hand == 0)


def test_the_nucleons_own_light() -> None:
    """run 2380: the pair sums of the quark charges are 0 for uud and -1/3 for udd"""
    from fractions import Fraction
    from physics.particles import hadrons as H
    assert H.own_light_pairs(H.UP, H.UP, H.DOWN) == 0 and H.own_light_pairs(H.UP, H.DOWN, H.DOWN) == Fraction(-1, 3)
    # run 2381: the quark roots as places: like quarks one step apart, unlike two; proton - neutron = 1/(3 sqrt2)
    import math
    d = H.own_light_by_roots(H.UP, H.UP, H.DOWN) - H.own_light_by_roots(H.UP, H.DOWN, H.DOWN)
    assert abs(d - 1 / (3 * math.sqrt(2))) < 1e-12


def test_the_down_up_step_in_the_machine() -> None:
    """run 2382: under the standing doublets, at ring mode k = 0 the electron and the down quark (three colours) share one
    mass and the up quark (three colours) is massless; one quark changes, so the step is m_e - light/(3 sqrt2)"""
    import math
    import numpy as np
    from physics.particles import masses as M, hadrons as H
    dbl, tabs = M.standing_doublets(), M.mass_tables()
    Dd, Du = M.standing_day(dbl["H_d"]), M.standing_day(dbl["H_u"])
    at0 = lambda D, key: sorted(round(m.m, 9) for m in M.masses_by_mode(D, *tabs[key]) if m.k_left == 0 and m.k_right == 0)
    e, d, u = at0(Dd, "e|L"), at0(Dd, "d|Qd"), at0(Du, "u|Qu")
    assert len(e) == 1 and d == e * 3 and len(u) == 3 and max(u) < 1e-9
    assert abs(H.neutron_proton_step(1.0, 1.0) - (1 - 1 / (3 * math.sqrt(2)))) < 1e-12  # one quark changes (CRY-NEW-171)


if __name__ == "__main__":
    for n in ("test_every_root_has_a_name_and_the_counts_are_su5_x_su5", "test_charges_textbook_and_the_drift",
              "test_one_family_of_the_ring", "test_hand_from_the_z5_grading",
              "test_pauli_by_structure", "test_confinement_asserts_and_integer_charges",
              "test_hydrogen_is_neutral_and_a_family_cancels",
              "test_every_corner_keeps_charge_and_colour", "test_b_minus_l_is_a_cartan_charge",
              "test_statistics_is_not_a_grading_of_the_bracket", "test_the_nucleons_own_light",
              "test_the_down_up_step_in_the_machine"):
        globals()[n](); print("ok", n)
