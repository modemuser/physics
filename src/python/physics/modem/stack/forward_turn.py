"""The forward turn (run 2868).

The tick w commutes with the clock of five A = w^6 (modem.stack.fifth_rung, handed_angle), keeps its two turning
planes and turns plane k by c_k thirtieths of a full turn, measured in A's sense (cos = <u, W u>/|u|^2,
sin = <J u, W u>/|u|^2). A switch a -> b turns P_k a onto P_k b by theta_k (handed_angle.signed_angle, in units of pi);
its forward turn is the least t in 0..29 with t c_k / 15 = theta_k (mod 2) for k = 1 and 2 at once: the ticks of the
machine, forward only, until the left electron's turning parts lie on its partner's.
Put in: nothing here.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.math import alphabet
from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@tick_cache()
def tick_turn(k: int) -> int:
    """w's turn on plane k in thirtieths of a full turn, A's sense"""
    from physics.machine.tick import tick_matrix
    from physics.modem.stack import handed_angle as HA
    _, C, P, J = HA._setup()
    W = np.asarray(tick_matrix(), dtype=float)
    for e in np.eye(8):
        u = P[k] @ e
        n = u @ C @ u
        if n > 1e-9:
            c = (u @ C @ (W @ u)) / n
            s = ((J[k] @ u) @ C @ (W @ u)) / n
            x = math.atan2(s, c) / (alphabet.turn()) * counts.DAY
            assert abs(x - round(x)) < 1e-9
            return round(x) % counts.DAY
    raise AssertionError("empty plane")


def forward_ticks(a, b) -> int | None:
    from physics.modem.stack import handed_angle as HA
    th = [Fraction(HA.signed_angle(k, a, b)).limit_denominator(counts.DAY) for k in (1, 2)]
    for t in range(counts.DAY):
        if all((Fraction(t * tick_turn(k), counts.DAY // 2) - th[k - 1]) % 2 == 0 for k in (1, 2)):
            return t
    return None


@tick_cache()
def readings() -> Mapping:
    """(left, right) -> (place, forward ticks)"""
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    return {(_t(a), _t(b)): (HA.place(a, b), forward_ticks(a, b)) for a, b in BH.joins()}


def per_electron() -> dict:
    out: dict = {}
    for (a, _), (p, t) in readings().items():
        out.setdefault(a, {})[p] = t
    return out


def distinct_per_electron() -> set[int]:
    return {len(set(v.values())) for v in per_electron().values()}


def orders() -> set[tuple[str, ...]]:
    """the order of odd, ahead, behind by forward ticks, over all electrons (None sorts last)"""
    return {tuple(sorted(v, key=lambda p: (v[p] is None, v[p] if v[p] is not None else 0))) for v in per_electron().values()}


def by_shape() -> dict:
    from physics.modem.stack import axes_and_clocks as AC
    out: dict = {}
    for a, v in per_electron().items():
        out.setdefault(AC.electron_shape(a), set()).add(tuple(sorted(v.items())))
    return out


def forward_in_plane(k: int, a, b) -> int | None:
    """the least t in 0..4 with t c_k / 15 = theta_k (mod 2) on plane k alone; None if no whole number of ticks does it"""
    from physics.modem.stack import handed_angle as HA
    th = Fraction(HA.signed_angle(k, a, b)).limit_denominator(counts.DAY)
    for t in range(5):
        if (Fraction(t * tick_turn(k), counts.DAY // 2) - th) % 2 == 0:
            return t
    return None


def whole_planes(a, b) -> tuple[int, ...]:
    """the planes in which some whole number of ticks carries a's turning part onto b's"""
    return tuple(k for k in (1, 2) if forward_in_plane(k, a, b) is not None)


@tick_cache()
def in_whole_plane() -> Mapping:
    """(electron's shape, place) -> set of (plane, forward ticks) in the plane where the switch is whole"""
    from physics.modem.stack import axes_and_clocks as AC
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    out: dict = {}
    for a, b in BH.joins():
        ks = whole_planes(a, b)
        out.setdefault((AC.electron_shape(a), HA.place(a, b)), set()).add(tuple((k, forward_in_plane(k, a, b)) for k in ks))
    return out


def why_not_whole() -> str:
    return (f"the tick turns the planes by {tick_turn(1)} and {tick_turn(2)} thirtieths (order 5 there, as A); no whole "
            "number of ticks carries a left electron's turning parts onto its partner's in both planes at once: each "
            "switch is whole in one plane only, " + str(sorted(in_whole_plane().items())))
