"""The names people gave, checked against the machine, chapter by chapter as a textbook orders them (labels.TEXTBOOK).

The machine never reads a name: it reads a root's day (its thirty bits), the tick's carriers and E8's grading
(labels.reading). A name is consistent when the textbook's row for it agrees with that reading on every root it names.
The last tests rename: any two names swapped, or one root renamed, and the machine disagrees."""
from __future__ import annotations

import itertools
from collections import Counter
from fractions import Fraction

from physics import e8, labels, particles


def _names() -> dict:
    return {r: particles.particle(r).name for r in e8.ROOTS}


def test_every_root_has_a_textbook_name() -> None:
    """the one label set uses fourteen names: the Standard Model's five fields and their conjugates, its W and gluons,
    and beyond it SU(5)'s leptoquark X and E8's ring"""
    names = Counter(_names().values())
    assert set(names) == set(labels.MULTIPLET) and sum(names.values()) == 240
    assert labels.check() == []


# ---------------------------------------------------------------- chapter: electric charge (Gell-Mann and Nishijima)

def test_charge_is_weak_isospin_plus_hypercharge() -> None:
    """Q = T3 + Y on all 240 roots, each read off the day's bits; the quarks' charges are thirds"""
    for r in e8.ROOTS:
        x = labels.reading(r)
        assert x.charge == x.weak_isospin + x.hypercharge
    by_name = {}
    for r, n in _names().items():
        by_name.setdefault(n, set()).add(labels.reading(r).charge)
    assert by_name["u"] == {Fraction(2, 3)} and by_name["d"] == {Fraction(-1, 3)} and by_name["e"] == {Fraction(-1)}
    assert by_name["Q"] == {Fraction(2, 3), Fraction(-1, 3)} and by_name["L"] == {Fraction(0), Fraction(-1)}
    assert by_name["W"] == {Fraction(1), Fraction(-1)} and by_name["gluon"] == {Fraction(0)}


# ---------------------------------------------------------------- chapter: the electroweak multiplets

def test_hypercharge_of_every_field() -> None:
    """Y as the textbook gives it: Q 1/6, u 2/3, d -1/3, L -1/2, e -1, the conjugates the opposite"""
    assert not [c for c in labels.check() if c[0] == "hypercharge"]
    for name, m in labels.MULTIPLET.items():
        ys = {labels.reading(r).hypercharge for r, n in _names().items() if n == name}
        assert ys == set(m.hypercharge), (name, ys)


def test_doublets_and_singlets_of_weak_isospin() -> None:
    """the left-handed fields are doublets (T3 = +-1/2, both present), the right-handed singlets, the W a triplet's ends"""
    for name, m in labels.MULTIPLET.items():
        t3 = {labels.reading(r).weak_isospin for r, n in _names().items() if n == name}
        assert t3 == ({m.weak_isospin, -m.weak_isospin} if m.weak_isospin else {Fraction(0)}), (name, t3)


def test_left_and_right_hands() -> None:
    """the fields of one family are left-handed (Q, u^c, d^c, L, e^c), their conjugates right-handed; forces have none"""
    assert not [c for c in labels.check() if c[0] == "hand"]
    left = {n for n, m in labels.MULTIPLET.items() if m.hand == 1}
    assert left == {"Q", "u^c", "d^c", "L", "e^c"}


# ---------------------------------------------------------------- chapter: colour

def test_quarks_are_colour_triplets_gluons_an_octet_leptons_colourless() -> None:
    """on the carrier of three a quark's colour weight has norm 2/3 (a triplet's weight), a gluon's 2 (a root of SU(3)),
    a lepton's and a W's nothing"""
    assert not [c for c in labels.check() if c[0] == "colour"]
    norm = {n: {labels.reading(r).colour for r, nn in _names().items() if nn == n} for n in labels.MULTIPLET}
    assert norm["u"] == norm["d"] == norm["Q"] == {Fraction(2, 3)} and norm["gluon"] == {Fraction(2)}
    assert norm["L"] == norm["e"] == norm["W"] == {Fraction(0)}


# ---------------------------------------------------------------- chapter: the nucleus's particles

def test_proton_neutron_electron_neutrino_carry_their_charges() -> None:
    """on every slot the machine reads the proton's root as charge +1, the neutron's 0, the electron's -1 and the
    neutrino's 0 (nuclei.seesaws)"""
    assert labels.check_root_labels() == []


# ---------------------------------------------------------------- a relabelling breaks the machine

def test_every_swap_of_two_names_breaks_the_machine() -> None:
    """swap any two of the fourteen names on all their roots (an up quark called a down quark, and so on): the machine's
    reading disagrees with the textbook somewhere; the number of disagreements is reported per pair"""
    names = _names()
    for a, b in itertools.combinations(sorted(labels.MULTIPLET), 2):
        swap = {a: b, b: a}
        bad = labels.check(lambda r: swap.get(names[r], names[r]))
        assert bad, f"swapping {a} and {b} goes unnoticed"


def test_renaming_one_root_breaks_the_machine() -> None:
    """call one root by any other name and the check finds it: the name sits on the root, not on the set"""
    names = _names()
    for r in e8.ROOTS[::7]:
        for other in labels.MULTIPLET:
            if other == names[r]:
                continue
            bad = labels.check(lambda x: other if x == r else names[x])
            assert bad and all(c[2] == r for c in bad), (r, other)


def test_swapping_proton_and_neutron_breaks_the_machine() -> None:
    from physics.nuclei import seesaws
    swapped = (labels.RootLabel("proton", seesaws.neutron), labels.RootLabel("neutron", seesaws.proton))
    assert len(labels.check_root_labels(swapped)) == 20
    swapped = (labels.RootLabel("electron", seesaws.neutrino), labels.RootLabel("neutrino", seesaws.electron))
    assert len(labels.check_root_labels(swapped)) == 20


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)
