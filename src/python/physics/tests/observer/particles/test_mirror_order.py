"""What the order of the mirrors decides in the exchange (run 2925). An EQUATION chapter, written first.

The weak mirror has no place in the order of the day's seven. The ring's four mirrors in their order are a walk round the
ring's five places. The mirror that comes in leaves colour alone and joins two neighbours of that walk.

Targets, established physics: Q = T3 + Y; one photon; a law does not depend on the order in which its parts are named.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.mirror_order")


def test_only_the_weak_mirror_has_no_place_in_the_order() -> None:
    """it commutes with the six others, and no other does; in the day's nine it does not commute with the hub"""
    m = _m()
    assert m.without_a_place() == ["weak"] and m.weak_meets_the_hub()


def test_the_ring_has_five_places_and_an_order_is_a_walk_round_them() -> None:
    m = _m()
    assert m.places() == 5 and m.orders() == 8 and m.every_order_is_one_walk_of_five()


def test_what_leaves_colour_alone() -> None:
    """of the 107 mirrors: the weak one, twenty on a pair of places, five on a single one"""
    assert _m().colour_left_alone() == {"no place": 1, "a pair": 20, "one place": 5}


def test_neighbours_give_twenty_four_in_every_order() -> None:
    """two neighbours: 24 ticks, colour's turn kept; two apart: 12, not kept; one place: 6, not kept"""
    m = _m()
    assert m.by_order() == {("neighbours", 24, True): 10, ("apart", 12, False): 10, ("one place", 6, False): 5}


def test_without_colour_left_alone_neighbours_are_not_enough() -> None:
    """thirty mirrors that touch colour sit on a pair of places too, and none keeps colour's turn"""
    assert _m().on_a_pair_with_colour() == (30, 0)


def test_target_the_photon_does_not_depend_on_the_order() -> None:
    """eight orders, five neutral neighbours each: always Q still, the same mirrors, colour alone at 8 and 16 ticks"""
    assert _m().loops_alike() == (40, True)


def test_the_order_sets_one_pair_of_generations_apart() -> None:
    """the three mirrors that join the up quarks' generations are a triangle of places; a walk of five has none"""
    m = _m()
    assert m.up_mirrors_are_a_triangle() and m.up_pairs_that_are_neighbours() <= {0, 1, 2}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
