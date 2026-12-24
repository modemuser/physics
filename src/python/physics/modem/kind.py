"""A root's kind under the tick in use: math.kind's functions with the tick's order handed in (18 Dec).

physics.math.kind reads a root off the two SU(5) frames of a tick, and takes that tick's order as an argument (math
reads no setting). Which tick is in use is the machine's (machine.tick.order_in_use(), the ledger's reflection_order,
read at the call). This module is the one place that puts the two together:

    particle(a) = math.kind.particle(a, order in use),   and so all_particles, with_kind, frames, b_minus_l

so a root's kind, its charges (Y, T3, Q), its colour and its ring places are those the tick in use reads off the
root's thirty bits (math.e8.orders.reading; tests/test_order_in_use.py). Every module of the modem and of the observer
reads kinds here (or names in the dictionary); math.kind itself is read only by the mathematics, by the dictionary
and by this module (tests/test_order_in_use.py, WRITTEN). An order may still be given: it is handed on as it is.

What is not read off a frame is math.kind's own and is handed on unchanged: the Particle, the kinds (s, nc, nw) and
their constants, the colour and weak slots, in_family. The frames as written (math.kind.CS5, CSB5) are not handed on:
they are the frames of one order only; frames() gives those of the tick in use.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.machine import tick
from physics.math import kind as _kind
from physics.math.e8 import Root
from physics.math.kind import (COLOUR, KIND_5_COLOUR, KIND_5_WEAK, KIND_5B_COLOUR, KIND_5B_WEAK,  # noqa: F401
                               KIND_10_COLOUR, KIND_10_MIXED, KIND_10_WEAK, KIND_10B_COLOUR, KIND_10B_MIXED,
                               KIND_10B_WEAK, KIND_GAUGE_COLOUR, KIND_GAUGE_MIXED, KIND_GAUGE_WEAK, KIND_RING, KINDS,
                               WEAK, Kind, Particle, in_family)

Frames = tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]


def _order(order: Sequence[int] | None) -> tuple[int, ...]:
    return tick.order_in_use() if order is None else tuple(int(k) for k in order)


def frames(order: Sequence[int] | None = None) -> Frames:
    """(CS5, CSB5), the forces' frame and the ring's, of the tick in use (of the given order when one is given)"""
    return _kind.frames(_order(order))


def particle(root: Root, order: Sequence[int] | None = None) -> Particle:
    """a root's two weights, read off the frames of the tick in use"""
    return _kind.particle(root, _order(order))


def all_particles(order: Sequence[int] | None = None) -> list[Particle]:
    """every root's Particle under the tick in use, in e8.ROOTS order"""
    return _kind.all_particles(_order(order))


def with_kind(kind: Kind, places: tuple[int, ...] | None = None, order: Sequence[int] | None = None) -> list[Particle]:
    """all roots of a kind, optionally on given ring places, under the tick in use"""
    return _kind.with_kind(kind, places, _order(order))


def b_minus_l_by_name(p: Particle) -> Fraction:
    """(4 Y - X)/5 read off a state's own hypercharge and X, on any place of the ring; whether it is one direction of E8
    is not asked (b_minus_l is that direction, fitted on the families)"""
    return _kind._bl_on_family(p)


def b_minus_l(p: Particle, k0: int = 0, order: Sequence[int] | None = None) -> Fraction:
    """B - L of a root by the Cartan direction that is B - L on the four families leaving out k0, the families of the
    tick in use (the order p was read in)"""
    return _kind.b_minus_l(p, k0, _order(order))
