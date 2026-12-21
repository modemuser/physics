"""The photon (run 2843): light as a set of ordered pairs of halves, with its hand.

A half-light is a frame and its opposite at different levels of the stack: one given off, one taken in (CRY-1930,
runs 2836 to 2838). Five halves given off, four left-handed charged lepton frames and one neutrino frame, add to
the direction that reads charge (run 2837); such a set has a hand, +1 or -1, in the tick's own plane of the
pentagon (run 2842). The photon of a hand is every such set with that hand: nothing is picked.

Nothing is put in. The name of the hand +1 is a convention; that the two are mirror images is not.

Side: the modem.
"""
from __future__ import annotations

from functools import lru_cache

from physics.modem.stack import halves_charge, light_hand

Root = tuple


@lru_cache(maxsize=None)
def photon(hand: int) -> tuple[tuple[Root, ...], ...]:
    """every least set of five halves given off whose hand is the given one (+1 or -1)"""
    if hand not in (1, -1):
        raise ValueError("a photon's hand is +1 or -1")
    return tuple(sorted(s for s in {tuple(sorted(f)) for f in halves_charge.half_light_fives()}
                        if light_hand.hand(s) == hand))


def pairs(hand: int) -> tuple[tuple[Root, Root], ...]:
    """the photon's halves as ordered pairs (the frame given off, its opposite taken in), set by set"""
    return tuple((a, tuple(-x for x in a)) for s in photon(hand) for a in s)
