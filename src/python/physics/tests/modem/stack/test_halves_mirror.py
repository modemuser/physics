"""The mirror test: given off against taken in, and light's two states (run 2840; modem.stack.halves_mirror).

Two mirrors act on light's halves. A root to its opposite turns the order of the halves round. Reading the day
backwards while keeping what the tick keeps is another: it reflects the pentagon and leaves the order alone. The
target is established: light has two polarisations, turned into each other by a mirror, and couples to charge alone.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8
from physics.modem import kind as P
from physics.modem.readout import bits
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import halves_mirror as HM
from physics.modem.stack import ring_five as RF
from physics.modem.stack import two_fives as TF

from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def test_sixty_mirrors_turn_the_tick_into_its_reverse_four_fifteens() -> None:
    """Sixty symmetries of the roots carry the tick to its reverse, each its own inverse (CRY-1107). By what they
    do to the two directions the tick keeps and reverses (the day vector, u2): fifteen keep both, fifteen each
    reverse one, fifteen reverse both."""
    mirrors = HM.mirrors()
    assert len(mirrors) == 60 and all(HM.apply(g, HM.apply(g, r)) == r for g in mirrors for r in ROOTS[::17])
    assert Counter(HM.keeps(g) for g in mirrors) == {(True, True): 15, (True, False): 15, (False, True): 15,
                                                     (False, False): 15}


def test_the_fifteen_read_the_day_backwards_and_reflect_the_pentagon() -> None:
    """The fifteen that keep both: on every root the kind, the time part (the corners' total), the fourth link and
    the charge are kept; the day is read backwards (bit t becomes bit s - t, one s for each mirror); the five
    corners are reflected (one corner stays, two pairs change places) and two colour links change places. Five
    reflections times three swaps."""
    seen = Counter()
    for g in HM.keeping():
        assert HM.apply(g, TF.charge_vector_thrice()) == TF.charge_vector_thrice()
        shifts = set(range(30))
        for r in ROOTS:
            image = HM.apply(g, r)
            a, b = RF.address(r), RF.address(image)
            assert P.particle(image).kind == P.particle(r).kind and sum(b[4:]) == sum(a[4:]) and b[3] == a[3]
            assert sorted(b[:3]) == sorted(a[:3]) and sorted(b[4:]) == sorted(a[4:])
            x, y = bits(r), bits(image)
            shifts = {s for s in shifts if all(y[t] == x[(s - t) % 30] for t in range(30))}
        assert len(shifts) == 1
        where = tuple(RF.address(HM.apply(g, c))[4:].index(2) for c in RF.corners())
        assert sum(1 for j in range(5) if where[j] == j) == 1
        seen[where] += 1
    assert len(seen) == 5 and set(seen.values()) == {3}


def test_given_off_against_taken_in_is_the_other_mirror() -> None:
    """A root to its opposite turns the sign of every time part, so of the two orders of the halves it makes the
    opening one the closing one (run 2839): given off against taken in. The fifteen keep every time part: they
    leave the order of the halves alone. Two mirrors, and each leaves alone what the other turns."""
    for r in ROOTS:
        opposite = tuple(-x for x in r)
        assert sum(RF.address(opposite)[4:]) == -sum(RF.address(r)[4:])
        assert RF.address(opposite)[4:] == tuple(-c for c in RF.address(r)[4:])
    for g in HM.keeping():
        for r in ROOTS[::7]:
            assert sum(RF.address(HM.apply(g, r))[4:]) == sum(RF.address(r)[4:])


def test_lights_least_sets_up_to_the_ticks_own_turning() -> None:
    """Two ticks keep the direction that reads charge and turn the pentagon; they carry the hundred least sets of
    five half-lights (run 2837) into each other in twenty rings of five. The mirrors carry rings to rings: eight
    rings are their own mirror image, twelve are six mirror pairs."""
    rings = HM.rings_of_fives()
    assert len(rings) == 20 and all(len(ring) == 5 for ring in rings)
    own, paired = 0, set()
    for i, ring in enumerate(rings):
        images = {HM.ring_index(HM.mirror_set(g, ring[0])) for g in HM.keeping()}
        assert len(images) == 1
        j = images.pop()
        own += i == j
        if i != j:
            paired.add(frozenset((i, j)))
    assert own == 8 and len(paired) == 6


def test_target_light_has_two_states_exchanged_by_a_mirror_both_pushing_on_charge_alone() -> None:
    """Target (established: light has two polarisations, turned into each other by a mirror, and couples to
    electric charge and nothing else): a least set of five half-lights that is not its own mirror image. It and
    its image both add to the direction that reads charge; every one of the mirrors carries the one ring to the
    same other ring and back, so there are exactly two; and the mirror is not the one that makes given off of
    taken in, for it keeps every time part."""
    q = TF.charge_vector_thrice()
    rings = HM.rings_of_fives()
    handed = [ring for i, ring in enumerate(rings)
              if HM.ring_index(HM.mirror_set(HM.keeping()[0], ring[0])) != i]
    assert len(handed) == 12
    for ring in handed:
        for g in HM.keeping():
            image = HM.mirror_set(g, ring[0])
            assert HC.total(ring[0]) == q == HC.total(image)
            back = HM.mirror_set(g, image)
            assert HM.ring_index(back) == HM.ring_index(ring[0]) != HM.ring_index(image)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
