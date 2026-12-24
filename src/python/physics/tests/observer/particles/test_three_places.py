"""Three generations, because no other number of like places is consistent (run 2938). An EQUATION chapter, written first.

The rule of where a mass lands said "the three observed generations": the three was read off nature. E8 holds matter on a ring
of five places, a left quark doublet, a right up quark and a right electron on each place, a right down quark and a lepton
doublet on each pair. Asked here: on which places can matter stand so that charge and colour are kept in every loop, when
no place in use is told from another?

Targets, established physics: the anomalies of a chiral theory add up to nought (Adler 1969; Bell and Jackiw 1969; Bouchiat,
Iliopoulos and Meyer 1972; Gross and Jackiw 1972), with gravity (Delbourgo and Salam 1972) and an even number of doublets
(Witten 1982); three generations, the Z's invisible width gives 2.9963 +- 0.0074 light neutrinos (Particle Data Group).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.three_places")


# ---- why three ----------------------------------------------------------------------------------------------------------

def test_target_like_places_are_three() -> None:
    """of every set of places, with every choice of the five kinds of matter, taken alike on all of them: the anomalies add up
    to nought on three places only, on any three of the five, and only with all five kinds"""
    m = _m()
    found = m.consistent_and_alike()
    assert {len(places) for places, _ in found} == {3} and len(found) == 10
    assert {kinds for _, kinds in found} == {frozenset(("Q", "u", "d", "L", "e"))}
    assert m.choices_tried() == 31 * 31


def test_one_two_four_and_five_places_do_not_add_up() -> None:
    """all matter on k places: the colour sum is k (3 - k)/2 triplets"""
    m = _m()
    assert {k: m.colour_sums(k) for k in range(1, 6)} == {k: {k * (3 - k) // 2} for k in range(1, 6)}


def test_it_takes_like_places_not_consistency_alone() -> None:
    """one generation is consistent by itself, and so are five that use five of the ten pairs; but both tell their places
    apart, and an exchange of two places in use does not leave them as they are"""
    m = _m()
    for some in (m.one_generation(), m.five_generations()):
        assert m.adds_up(some) and not m.alike(some)
    assert m.adds_up(m.matter(m.places())) and m.alike(m.matter(m.places()))


def test_alike_under_a_turn_only_would_allow_four_and_five() -> None:
    """24 Dec: the choice in the ledger does the work. If the places in use need look alike only to a turn round them, d and L
    may stand on one ring of pairs, and four and five places add up as well as three"""
    from physics import config
    with config.override(nothing_told_apart="a turn round the places only"):
        assert {len(places) for places, _ in _m().consistent_and_alike()} == {3, 4, 5}


def test_target_three_neutrinos_at_the_z() -> None:
    from physics.data import pdg
    v, n = pdg.value("S007NE"), _m().neutrinos()
    assert n == 3 and abs(n - v.value) <= v.error_positive


def test_target_each_generation_is_whole() -> None:
    """fifteen states: 6 Q, 3 u, 3 d, 2 L, 1 e"""
    m = _m()
    assert m.content(m.places()) == {"Q": 18, "u": 9, "d": 9, "L": 6, "e": 3}


def test_the_tick_keeps_it_so() -> None:
    """the day walks the ring's places round; after every tick of it matter stands on three like places again"""
    assert _m().sizes_over_the_day() == {3}


# ---- the others ---------------------------------------------------------------------------------------------------------

def test_no_mass_blind_to_the_forces_could_hide_the_others() -> None:
    """a mass that leaves colour, weak force and charge alone joins two states of one hand whose charges cancel: not one of the
    hundred matter states of the five places has such a partner. Of all the states only the ring's twenty, which carry no
    charge of any force, may have one by themselves"""
    m = _m()
    assert (m.states_on_five_places(), m.with_a_partner_blind_to_the_forces()) == (100, 0)
    assert m.states_without_a_charge() == 20


def test_only_x_is_moved_by_hypercharge_alone() -> None:
    assert _m().carriers_moved_by_hypercharge() == {"X": 12}


# ---- the equation -------------------------------------------------------------------------------------------------------

def test_the_equation_lands_on_these_and_no_others() -> None:
    """the rule of where a mass lands takes its states from here; the generation step moves exactly these places"""
    from physics.observer.particles import fewer_put_ins as FP
    m = _m()
    assert FP._three_generations() == m.states() and m.places_the_step_moves() == set(m.places())


def test_the_masses_stay_as_they_were() -> None:
    """from the eight still turns: the wheel on leptons and down quarks, b_1^2, b_2^2 and nought on the up quarks"""
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import still_turns as ST
    for s, share in zip(SECTORS, ((1, 1, 1), (1, 1, 1), (0, 1, 1))):
        want = sorted(h * b * b for h, b in zip(share, F.bracket(s)))
        assert max(abs(x ** 0.5 - y) for x, y in zip(sorted(ST.masses_squared(s)), want)) < 1e-6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
