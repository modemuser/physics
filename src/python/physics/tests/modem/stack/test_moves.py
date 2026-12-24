"""The baryon count, the photon's two frames and a change of corner, on the pentagon (run 2833; modem.stack.ring_five).

The address of run 2831 says three things at once. The baryon count of run 2820 is the corners' total modulo three.
A neutral ring root is one corner less another, and it is two half-lights: a left-handed lepton and the opposite of
another. A charged lepton changes corner by one such root. Targets are established observation, without a number.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.observer.particles import hand_pairing as H
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
neg = lambda a: tuple(-x for x in a)
LEFT = [r for r in ROOTS if P.particle(r).kind in ((-1, 0, 1), (1, 0, 1))]
CHARGED = [r for r in LEFT if RF.address(r)[:3] == (0, 0, 0)]          # left-handed charged leptons, both signs
NEUTRINOS = [r for r in LEFT if RF.address(r)[:3] != (0, 0, 0)]


def test_the_baryon_count_is_the_corners_total_modulo_three() -> None:
    """On every root the count of run 2820 (the frames on colour links, 0 or +-1) is the corners' total modulo
    three; and the fourth link is odd exactly when the corners' total is odd. So the corners' total modulo six
    holds both: a third for the baryon count, a half for the left hand's link."""
    for r in ROOTS:
        a = RF.address(r)
        assert S.threes(a[:4]) == RF.corner_thirds(r)
        assert a[3] % 2 == sum(a[4:]) % 2
    assert Counter(RF.corner_thirds(r) for r in ROOTS) == {0: 78, 1: 81, -1: 81}


def test_a_neutral_ring_root_is_one_corner_less_another() -> None:
    """The twenty roots on no link are exactly the differences of two right-handed charged leptons on different
    corners, each once: a move, one corner up and one down."""
    moves = Counter(add(a, neg(b)) for a in RF.corners() for b in RF.corners() if a != b)
    assert set(moves) == {r for r in ROOTS if RF.on_no_link(r)} and set(moves.values()) == {1} and len(moves) == 20


def test_target_light_is_two_frames_two_half_lights_on_no_link() -> None:
    """Target (established: light has no charge, no colour and no mass, and no single light-like frame of the map
    is neutral in every way, CRY-1631): a left-handed charged lepton and the opposite of another, or a neutrino and
    the opposite of another. Of each kind's 400 pairs 200 are on no link: 20 add to nothing (a frame and its own
    opposite), 120 to a neutral ring root, 60 to two moves. Each ring root is such a pair in twelve ways, six of
    each kind. On the links it is nothing: no charge, no colour, no time part, mass 0; the clocks read 12, all the
    ring's. The joins are allowed by the three laws of the brackets. The W has no time part either, but it is on
    the links and space-like there."""
    ways = Counter()
    for kind in (CHARGED, NEUTRINOS):
        found = Counter()
        for a in kind:
            for b in kind:
                s = add(a, b)
                if RF.on_no_link(s):
                    found[e8.inner(s, s)] += 1
                    if e8.inner(s, s) == 2:
                        ways[s] += 1
                        assert H.join_allowed(a, b)
        assert found == {0: 20, 2: 120, 4: 60}
    assert len(ways) == 20 and set(ways.values()) == {12}
    for s in ways:
        assert RF.section(s) == ("colourless", "no time") and RF.energy_shares(s)["five"] == 12 == RF.energy_by_clocks(s)
    w = next(r for r in ROOTS if P.particle(r).kind == (0, 0, 2))
    assert S.day_frame(S.links_of(w))["mass squared"] < 0


def test_target_a_charged_lepton_changes_corner_by_a_neutrino_and_an_antineutrino() -> None:
    """Target (established: a muon decays to an electron, a neutrino and an antineutrino): a right-handed charged
    lepton on one corner is the one on another corner and one neutral ring root, which is a neutrino and the
    opposite of another in six ways. The join is allowed by the three laws; charge, colour, the corners' total and
    the baryon count are kept."""
    corners = RF.corners()
    for j in range(5):
        for k in range(5):
            if j != k:
                move = add(corners[k], neg(corners[j]))
                assert H.join_allowed(corners[j], move) and add(corners[j], move) == corners[k]
                pairs = [(a, b) for a in NEUTRINOS for b in NEUTRINOS if add(a, b) == move]
                assert len(pairs) == 6
                assert RF.corner_thirds(move) == 0 and RF.address(move)[:4] == (0, 0, 0, 0)


def _no_direction() -> str:
    energies = sorted({RF.energy_by_clocks(c) for c in RF.corners()})
    return "the five corners read alike: energy %s on each, and the move is allowed both ways" % energies


@expected_failure(_no_direction)
def test_target_the_map_tells_the_lepton_that_decays_from_the_one_that_does_not() -> None:
    """Target (established: the muon and the tau decay, the electron does not): the readings of the map tell the
    corners of the charged leptons apart, so that a move runs one way."""
    assert len({RF.energy_by_clocks(c) for c in RF.corners()}) > 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
