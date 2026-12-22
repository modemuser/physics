"""The atom on the stack: the proton, the neutron and the electron as frames (run 2846).

A nucleon is the sum of its three quark roots (observer.particles.hand_pairing.nucleon_sums: one sum for each of
the ten the dictionary builds), a root of E8; the electron a left-handed charged lepton root of charge -1. Each
is one frame of the stack, (root, level), and goes its levels a day (modem.stack.own_turn).

Nothing is put in.

Side: the observer (the nucleons are the dictionary's).
"""
from __future__ import annotations

from functools import lru_cache
from typing import Sequence

from physics.math import counts
from physics.modem.stack import halves_apart, halves_charge, photon_passed
from physics.observer.particles import hand_pairing

Root = tuple


@lru_cache(maxsize=None)
def protons() -> tuple[Root, ...]:
    return tuple(sorted(tuple(int(x) for x in v) for v in hand_pairing.nucleon_sums("proton")))


@lru_cache(maxsize=None)
def neutrons() -> tuple[Root, ...]:
    return tuple(sorted(tuple(int(x) for x in v) for v in hand_pairing.nucleon_sums("neutron")))


@lru_cache(maxsize=None)
def electrons() -> tuple[Root, ...]:
    q = halves_charge.charge_thrice()
    return tuple(r for r in halves_charge.of_sorts("left-handed charged lepton") if halves_charge.product(q, r) == -3)


def hydrogen(p: Sequence[int], e: Sequence[int]) -> Root:
    return tuple(a + b for a, b in zip(p, e))


def decay_rest(n: Sequence[int], p: Sequence[int], e: Sequence[int]) -> Root:
    """what is left when a neutron gives a proton and an electron: n - p - e"""
    return tuple(a - b - c for a, b, c in zip(n, p, e))


def gaps(p: Sequence[int], e: Sequence[int], ticks: int) -> tuple[int, ...]:
    """the proton's level less the electron's at ticks 0 .. ticks, both starting at level 0"""
    return halves_apart.gaps(tuple(e), tuple(p), 0, ticks)


def held_a_day(p: Sequence[int], e: Sequence[int]) -> tuple:
    """both frames a day on, then a photon of the proton's levels a day passed from the proton to the electron"""
    after_p = halves_apart.frame_after(tuple(p), 0, counts.DAY)
    after_e = halves_apart.frame_after(tuple(e), 0, counts.DAY)
    return photon_passed.passed(after_p, after_e, after_p[1])


def ladder(p: Sequence[int], e: Sequence[int]):
    """the gaps at which the held atom has states of its own, when the levels single some out; None: they do not"""
    return None
