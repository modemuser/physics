"""Light through the modem, on the four links (run 2841; modem.stack.light_in_space).

The four links carry the form of space-time (run 2817: sum c_i d_i - (sum c)(sum d); a frame's mass squared is
minus its length there). Here light's push on charge and its polarisations are read in that form. Targets are
established: light couples to charge alone; it has exactly two polarisations, across its way, turned into each
other by a mirror.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import halves_charge as HC
from physics.modem.stack import halves_mirror as HM
from physics.modem.stack import light_in_space as LS
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def _links(r) -> tuple[int, ...]:
    return RF.address(r)[:4]


def _charge(r) -> Fraction:
    a = RF.address(r)
    return Fraction(-(a[0] + a[1] + a[2]), 3) - a[3]


def test_target_charge_is_the_product_with_one_light_like_vector() -> None:
    """Target (established: light couples to electric charge and to nothing else). On the links, in their own
    form, one vector k = (1, 1, 1, -1) has <k, k> = 0 and <k, frame> = three times the frame's charge, on every
    root. It is the landing of the neutrino (and its opposite the antineutrino's). Its partner (0, 0, 0, 1), the landing of the left-handed charged
    lepton, is light-like too and reads three times Y - T_3; the two have product -3."""
    k, partner = LS.ray(), LS.partner()
    assert S.link_form(k, k) == 0 == S.link_form(partner, partner) and S.link_form(k, partner) == -3
    for r in ROOTS:
        a = RF.address(r)
        assert S.link_form(k, a[:4]) == 3 * _charge(r)
        assert S.link_form(partner, a[:4]) == 3 * (Fraction(-sum(a[4:]), 6) + Fraction(a[3], 2))
    neutrinos = {_links(r) for r in ROOTS if P.particle(r).kind in ((1, 0, 1), (-1, 0, 1)) and _links(r)[:3] != (0, 0, 0)}
    assert neutrinos == {k, tuple(-x for x in k)}


def test_target_exactly_two_directions_lie_across_the_ray() -> None:
    """Target (established: light has exactly two polarisations, at right angles to its way). The vectors on the
    links at right angles to k are three dimensions, k among them (it is light-like); with k itself set aside two
    are left. They are the colour plane: spanned by the six gluons' landings, each of length squared 2 (space-like),
    and no other root's landing is across the ray without lying along it."""
    assert LS.across_dimension() == 3 and LS.polarisations_dimension() == 2
    across = Counter()
    for r in ROOTS:
        c = _links(r)
        if S.link_form(LS.ray(), c) == 0 and any(c) and not LS.along_the_ray(c):
            across[P.particle(r).kind] += 1
            assert S.link_form(c, c) == 2 and c[3] == 0 and sum(c) == 0
    assert across == {(0, 2, 0): 6}


def test_the_tick_swaps_the_ray_with_its_partner_and_turns_the_plane_across() -> None:
    """One tick carries k to its partner and the partner to k; it turns the plane across by a third (the three
    colour links one on). Two ticks keep the ray and turn the plane by two thirds, always the same way round."""
    k, partner = LS.ray(), LS.partner()
    assert tuple(S.turned(k)) == partner and tuple(S.turned(partner)) == k
    e = (1, -1, 0, 0)
    assert tuple(S.turned(e)) == (0, 1, -1, 0) and tuple(S.turned(S.turned(S.turned(e)))) == e
    assert tuple(S.turned(S.turned(k))) == k


def test_the_mirrors_keep_the_ray_and_reflect_the_plane_across() -> None:
    """The fifteen mirrors of run 2840 (the day read backwards) keep every frame's product with the ray and with
    its partner, and on the links they exchange two colour links: a reflection of the plane across, which turns
    its sense of turning round. They are the same mirrors that reflect the pentagon. A root to its opposite is
    the other mirror: it turns the ray round (given off against taken in)."""
    swaps = Counter()
    for g in HM.keeping():
        found = set(((0, 2, 1), (1, 0, 2), (2, 1, 0)))
        for r in ROOTS:
            c, d = _links(r), _links(HM.apply(g, r))
            assert S.link_form(LS.ray(), d) == S.link_form(LS.ray(), c) and d[3] == c[3]
            found = {p for p in found if tuple(c[i] for i in p) == d[:3]}
        assert len(found) == 1
        swaps[found.pop()] += 1
    assert swaps == {(0, 2, 1): 5, (1, 0, 2): 5, (2, 1, 0): 5}
    for r in ROOTS[::9]:
        assert S.link_form(LS.ray(), _links(tuple(-x for x in r))) == -S.link_form(LS.ray(), _links(r))


def _halves_have_nothing_across() -> str:
    return ("light's half-lights are colourless: not one of their frames has a part in the plane across the ray, "
            "so the map gives a set of halves no direction across; the two states of run 2840 are a reflection of "
            "the pentagon and are not yet joined to the plane across")


@expected_failure(_halves_have_nothing_across)
def test_target_a_set_of_lights_halves_has_a_direction_across_the_ray() -> None:
    """Target (established: a photon has one of the two polarisations): a least set of light's halves has a frame
    with a part in the plane across the ray."""
    five = HC.half_light_fives()[0]
    assert any(len(set(_links(r)[:3])) > 1 for r in five), _halves_have_nothing_across()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
