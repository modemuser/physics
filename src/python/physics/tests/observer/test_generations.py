"""The generations rebuilt from the switches (run 2879): the chapter, written first.

Reading A (CRY-1548) set aside one ring place k0 and called the other four places generations, family j holding
Q(j), u(j), e(j), L({j, k0}), d({j, k0}); its left electron L({j, k0}) never joins its own right electron e(j)
(ONE-611, ONE-612). Here a generation is defined by joining: generation g's left electron joins its own right
electron e(g) and no other generation's. A left electron on the pair p joins exactly the e(k) with k outside p, so the
generation places are a set G with L_g on G minus {g}, a pair; hence three. The set-aside is a pair, the place k0 and the
place before it in the tick's order, so no new setting.

Targets (established): three generations (PDG, data.pdg S007NE: the number of light neutrino types from the Z's
invisible width, 2.9963 +- 0.0074); each generation's charged lepton, down quark and up quark masses (a diagonal
joining in the generation basis).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _g():
    return importlib.import_module("physics.observer.dictionary.generations")


def test_the_most_places_whose_left_electrons_join_only_their_own_is_three() -> None:
    m = _g()
    assert m.most_places_joining_only_their_own() == 3


def test_at_three_places_each_left_electron_is_unique() -> None:
    m = _g()
    assert len(m.three_place_sets()) == 10
    assert all(len(v) == 1 for G in m.three_place_sets() for v in m.left_electrons_joining_only_their_own(G).values())


def test_the_generation_places_are_the_three_after_k0_and_the_pair_set_aside_holds_k0() -> None:
    from physics.observer.dictionary import numbers as N
    m = _g()
    k0 = N.ring_place_set_aside()
    assert m.places() == tuple((k0 + i) % 5 for i in (1, 2, 3)) and m.set_aside() == frozenset({k0, (k0 + 4) % 5})


def test_each_generations_left_electron_joins_its_own_right_electron_and_no_other() -> None:
    m = _g()
    assert m.joining_matrix("e", "L") == ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def test_each_generations_quark_doublet_joins_its_own_right_down_quark_and_no_other() -> None:
    m = _g()
    assert m.joining_matrix("d", "Q") == ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def test_each_generations_quark_doublet_joins_the_other_generations_right_up_quarks() -> None:
    m = _g()
    assert m.joining_matrix("u", "Q") == ((0, 1, 1), (1, 0, 1), (1, 1, 0))


def test_every_lepton_and_down_quark_joining_is_through_the_set_aside_pairs_neutral_doublet() -> None:
    """Found (run 2879): one root joins every generation's charged lepton and down quark, every colour: the neutral
    doublet on the pair the generations leave out; not a neutrino of any generation."""
    m = _g()
    for right, left in (("e", "L"), ("d", "Q")):
        assert set(m.joining_roots(right, left)) == {(g, g) for g in m.places()}
        assert set().union(*m.joining_roots(right, left).values()) == {m.down_doublet()}


def test_every_up_quark_joining_is_through_the_conjugate_of_the_third_generations_neutrino() -> None:
    """Found (run 2879): Q(i) joins u(j), i and j two generations, only through the conjugate neutral doublet on the
    pair {i, j}: the third generation's antineutrino."""
    m = _g()
    for (i, j), names in m.joining_roots("u", "Q").items():
        assert i != j and names == {("Lbar", "0", tuple(sorted((i, j))))}


def test_target_three_light_neutrinos() -> None:
    """Target (PDG S007NE, 2.9963 +- 0.0074): the invisible count over the Z-coupled neutral members of the
    generations' lepton doublets, light under the modem's projection (neutrino_table), is within the error. The other
    seven neutral L roots are not lepton doublets of a generation (named apart, as reading A named six)."""
    from physics.data import pdg as PM
    from physics.observer.particles import neutrino_table as N
    m = _g()
    v = PM.value("S007NE")
    n = N.invisible_count(m.light_neutrinos())
    assert abs(n - v.value) <= max(v.error_positive, v.error_negative), n


def _seven() -> str:
    return ("under the modem's mass law m^2 = 4 E_e E_o every neutral L root is light (4 * 216 < m_Z^2 = 900 * 64/49), "
            "the seven outside the generations too; they are named apart (the doublets between the hands that join "
            "a generation's left to its right, and the set-aside pair's), not shown heavy: a mass law that lifts them is "
            "owed, as reading A owed it for six")


@expected_failure(_seven)
def test_target_the_seven_other_neutral_doublet_roots_are_heavier_than_half_the_z() -> None:
    """Target (Z width: no light neutral doublet beyond the neutrinos): under the modem's mass law the neutral L
    roots outside the generations have PAIR m > m_Z, so the Z does not decay into them."""
    m = _g()
    assert not m.other_light_neutral_doublets(), _seven()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
