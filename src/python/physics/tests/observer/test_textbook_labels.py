"""The names people gave, checked against the machine, chapter by chapter as a textbook orders them (dictionary.TEXTBOOK).

The machine never reads a name: it reads a root's day (its thirty bits), the tick's carriers and E8's grading
(dictionary.reading). A name is consistent when the textbook's row for it agrees with that reading on every root it names.
The last tests rename: any two names swapped, or one root renamed, and the machine disagrees."""
from __future__ import annotations

import itertools
from collections import Counter
from fractions import Fraction

from physics.math import e8, kind as particles
from physics.observer import dictionary


def _names() -> dict:
    return {r: dictionary.name(particles.particle(r)) for r in e8.ROOTS}


def test_every_root_has_a_textbook_name() -> None:
    """the one label set uses fourteen names: the Standard Model's five fields and their conjugates, its W and gluons,
    and beyond it SU(5)'s leptoquark X and E8's ring"""
    names = Counter(_names().values())
    assert set(names) == set(dictionary.MULTIPLET) and sum(names.values()) == 240
    assert dictionary.check() == []


# ---------------------------------------------------------------- chapter: electric charge (Gell-Mann and Nishijima)

def test_charge_is_weak_isospin_plus_hypercharge() -> None:
    """Q = T3 + Y on all 240 roots, each read off the day's bits; the quarks' charges are thirds"""
    for r in e8.ROOTS:
        x = dictionary.reading(r)
        assert x.charge == x.weak_isospin + x.hypercharge
    by_name = {}
    for r, n in _names().items():
        by_name.setdefault(n, set()).add(dictionary.reading(r).charge)
    assert by_name["u"] == {Fraction(2, 3)} and by_name["d"] == {Fraction(-1, 3)} and by_name["e"] == {Fraction(-1)}
    assert by_name["Q"] == {Fraction(2, 3), Fraction(-1, 3)} and by_name["L"] == {Fraction(0), Fraction(-1)}
    assert by_name["W"] == {Fraction(1), Fraction(-1)} and by_name["gluon"] == {Fraction(0)}


# ---------------------------------------------------------------- chapter: the electroweak multiplets

def test_hypercharge_of_every_field() -> None:
    """Y as the textbook gives it: Q 1/6, u 2/3, d -1/3, L -1/2, e -1, the conjugates the opposite; W, gluon, ring 0; X +-5/6"""
    assert not [c for c in dictionary.check() if c[0] == "hypercharge"]
    expected_y = {
        "Q": {Fraction(1, 6)}, "u": {Fraction(2, 3)}, "d": {Fraction(-1, 3)},
        "L": {Fraction(-1, 2)}, "e": {Fraction(-1)},
        "Qbar": {Fraction(-1, 6)}, "u^c": {Fraction(-2, 3)}, "d^c": {Fraction(1, 3)},
        "Lbar": {Fraction(1, 2)}, "e^c": {Fraction(1)},
        "W": {Fraction(0)}, "gluon": {Fraction(0)}, "ring": {Fraction(0)},
        "X": {Fraction(5, 6), Fraction(-5, 6)},
    }
    assert set(expected_y) == set(dictionary.MULTIPLET)
    for name, want in expected_y.items():
        ys = {dictionary.reading(r).hypercharge for r, n in _names().items() if n == name}
        assert ys == want, (name, ys, want)


def test_doublets_and_singlets_of_weak_isospin() -> None:
    """the left-handed fields are doublets (T3 = +-1/2, both present), the right-handed singlets, the W a triplet's ends"""
    for name, m in dictionary.MULTIPLET.items():
        t3 = {dictionary.reading(r).weak_isospin for r, n in _names().items() if n == name}
        assert t3 == ({m.weak_isospin, -m.weak_isospin} if m.weak_isospin else {Fraction(0)}), (name, t3)


def test_left_and_right_hands() -> None:
    """the fields of one family are left-handed (Q, u^c, d^c, L, e^c), their conjugates right-handed; forces have none"""
    assert not [c for c in dictionary.check() if c[0] == "hand"]
    left = {n for n, m in dictionary.MULTIPLET.items() if m.hand == 1}
    assert left == {"Q", "u^c", "d^c", "L", "e^c"}


# ---------------------------------------------------------------- chapter: colour

def test_quarks_are_colour_triplets_gluons_an_octet_leptons_colourless() -> None:
    """on the carrier of three a quark's colour weight has norm 2/3 (a triplet's weight), a gluon's 2 (a root of SU(3)),
    a lepton's and a W's nothing"""
    assert not [c for c in dictionary.check() if c[0] == "colour"]
    norm = {n: {dictionary.reading(r).colour for r, nn in _names().items() if nn == n} for n in dictionary.MULTIPLET}
    assert norm["u"] == norm["d"] == norm["Q"] == {Fraction(2, 3)} and norm["gluon"] == {Fraction(2)}
    assert norm["L"] == norm["e"] == norm["W"] == {Fraction(0)}


# ---------------------------------------------------------------- chapter: the nucleus's particles

def test_proton_neutron_electron_neutrino_carry_their_charges() -> None:
    """the dictionary's proton (u u d) reads charge +1, its neutron (u d d) 0 (layer 2, from its quarks), its electron
    -1 and its neutrino 0 on every root (layer 1)"""
    assert (dictionary.charge(dictionary.HADRON["proton"]), dictionary.charge(dictionary.HADRON["neutron"])) == (1, 0)
    assert {dictionary.reading(r).charge for r in dictionary.fermion_roots("e")} == {-1}
    assert {dictionary.reading(r).charge for r in dictionary.fermion_roots("nu(e)")} == {0}


# ---------------------------------------------------------------- a relabelling breaks the machine

def test_every_swap_of_two_names_breaks_the_machine() -> None:
    """swap any two of the fourteen names on all their roots (an up quark called a down quark, and so on): the machine's
    reading disagrees with the textbook somewhere; the number of disagreements is reported per pair"""
    names = _names()
    for a, b in itertools.combinations(sorted(dictionary.MULTIPLET), 2):
        swap = {a: b, b: a}
        bad = dictionary.check(lambda r: swap.get(names[r], names[r]))
        assert bad, f"swapping {a} and {b} goes unnoticed"


def test_renaming_one_root_breaks_the_machine() -> None:
    """call one root by any other name and the check finds it: the name sits on the root, not on the set"""
    names = _names()
    for r in e8.ROOTS:
        for other in dictionary.MULTIPLET:
            if other == names[r]:
                continue
            bad = dictionary.check(lambda x: other if x == r else names[x])
            assert bad and all(c[2] == r for c in bad), (r, other)


def test_swapping_proton_and_neutron_breaks_the_machine() -> None:
    """the proton's quarks called the neutron's (u u d read as u d d) and the electron's roots called the neutrino's:
    the machine's charges disagree"""
    p, n = dictionary.HADRON["proton"], dictionary.HADRON["neutron"]
    assert dictionary.charge(dictionary.HadronLabel("proton", n.quarks, p.mcid)) != dictionary.charge(p)
    assert {dictionary.reading(r).charge for r in dictionary.fermion_roots("nu(e)")} != {dictionary.reading(r).charge
                                                                                   for r in dictionary.fermion_roots("e")}


def test_every_particle_has_its_antiparticle_and_the_photon_is_its_own() -> None:
    """Antimatter. Every particle's antiparticle is its opposite root: on all 240 roots particle(-a) is a.conjugate(),
    charge, hypercharge, weak isospin and colour all flip, and the names pair as the textbook pairs them: Q with Qbar,
    L with Lbar, d with d^c, u with u^c, e with e^c; W+ with W-, the gluons, the X and the ring roots pair within their
    names. No root is its own opposite. The particles that are their own antiparticles are the eight states of weight
    zero (E8's rank: 248 = 240 + 8): the photon among them, with the Z and the two neutral gluons; the photon's charge
    is a direction there, not a root. Ten pairs of roots, the ring roots, carry no Standard-Model label at all, so a
    Standard-Model observer cannot tell them from their antiparticles; the machine can (they are different roots)."""
    names = _names()
    pairs = Counter()
    for r in e8.ROOTS:
        neg = tuple(-x for x in r)
        a, b = particles.particle(r), particles.particle(neg)
        assert neg != tuple(r) and neg in names
        assert b == a.conjugate()
        assert (b.charge, b.Y, b.T3) == (-a.charge, -a.Y, -a.T3) and b.colour == tuple(-c for c in a.colour)
        pairs[frozenset((dictionary.name(a), dictionary.name(b)))] += 1
    assert set(pairs) == {frozenset(p) for p in (("Q", "Qbar"), ("L", "Lbar"), ("d", "d^c"), ("u", "u^c"), ("e", "e^c"),
                                                 ("W",), ("X",), ("gluon",), ("ring",))}
    assert 248 - len(e8.ROOTS) == 8
    blind = Counter(dictionary.name(particles.particle(r)) for r in e8.ROOTS
                    if (particles.particle(r).charge, particles.particle(r).Y, particles.particle(r).T3) == (0, 0, 0)
                    and not any(particles.particle(r).colour))
    assert blind == Counter({"ring": 20})


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)
