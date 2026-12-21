"""The electron's two hands on the stack (run 2847).

The left-handed electron frames (left-handed charged lepton roots of charge -1) and the right-handed ones, their
corners on the pentagon (ring_five.address: the corners holding the frame's largest corner number), what joins
them (a root b - a) and what a switch does to the levels a day.

Nothing is put in.

Side: the modem.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

from physics.modem.stack import halves_charge, own_turn, ring_five

Root = tuple


def _electrons(sort: str) -> tuple[Root, ...]:
    q = halves_charge.charge_thrice()
    return tuple(r for r in halves_charge.of_sorts(sort) if halves_charge.product(q, r) == -3)


@lru_cache(maxsize=None)
def left() -> tuple[Root, ...]:
    return _electrons("left-handed charged lepton")


@lru_cache(maxsize=None)
def right() -> tuple[Root, ...]:
    return _electrons("right-handed charged lepton")


def corners_of(r: Sequence[int]) -> frozenset:
    """the corners that hold the frame's largest corner number"""
    c = ring_five.address(r)[4:]
    top = max(c)
    return frozenset(j for j, x in enumerate(c) if x == top)


def joining_frame(a: Sequence[int], b: Sequence[int]) -> Root:
    return tuple(y - x for x, y in zip(a, b))


@lru_cache(maxsize=None)
def joins() -> tuple[tuple[Root, Root], ...]:
    """every (left, right) whose difference is a root"""
    have = set(halves_charge.roots())
    return tuple((a, b) for a in left() for b in right() if joining_frame(a, b) in have)


def partners(a: Sequence[int]) -> tuple[Root, ...]:
    a = tuple(a)
    return tuple(b for x, b in joins() if x == a)


def quantum_a_level(r: Sequence[int]) -> int:
    """the frequency of one level given off, in turns a day: thirty over the frame's own period"""
    return 30 // own_turn.period(r)


def levels_a_day_switching(right_share: Fraction) -> Fraction:
    """an electron right-handed for that share of its days"""
    return own_turn.levels_a_day(left()[0]) * (1 - right_share) + own_turn.levels_a_day(right()[0]) * right_share
