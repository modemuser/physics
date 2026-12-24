"""Time's direction as the hand (run 2871).

The fifteen mirrors g (modem.stack.halves_mirror.keeping: g w = w^-1 g, keeping the day vector and u2) read on the
clock of five, on the pentagon of family SO(10)s (modem.stack.axes_and_clocks) and on an electron's three switches
(odd, ahead, behind: modem.stack.handed_angle.place). Then the switches read forward only: the ticks s of a day
(0..29) at which w^s carries the left electron's turning part onto its partner's in the switch's whole plane
(modem.stack.forward_turn), counted.
Put in: nothing here.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _t(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


@tick_cache()
def _mirrors() -> tuple:
    from physics.modem.stack import halves_mirror as HM
    return tuple(np.asarray(g, dtype=np.int64) for g in HM.keeping())


def mirrors_reverse_the_clock_of_five() -> bool:
    from physics.machine.tick import tick_matrix
    w = np.asarray(tick_matrix(), dtype=np.int64)
    a = np.linalg.matrix_power(w, 6)
    a_back = np.linalg.matrix_power(w, 24)  # number: six short of the day, back
    return len(_mirrors()) == counts.DAY // 2 and all(np.array_equal(g @ a, a_back @ g) for g in _mirrors())


def pentagon_permutation(g) -> tuple[int, ...]:
    """where g sends each place of the family pentagon"""
    from physics.modem.stack import axes_and_clocks as AC
    from physics.modem.stack import family_d5 as F
    a3s = [a for a, _ in F.family_d5s()]
    place = {f: i for i, f in enumerate(AC.pentagon())}
    out = [None] * 5
    for n, a3 in enumerate(a3s):
        img = frozenset(_t(g @ np.array(r)) for r in a3)
        out[place[n]] = place[a3s.index(img)]
    return tuple(out)


def mirrors_reflect_the_family_pentagon() -> bool:
    for g in _mirrors():
        p = pentagon_permutation(g)
        c = (p[0] + 0) % 5
        if any(p[i] != (c - i) % 5 for i in range(5)):
            return False
    return True


def fixing_mirror_swaps_the_pair() -> bool:
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    swap = {"odd": "odd", "ahead": "behind", "behind": "ahead"}
    seen = 0
    for a in BH.left():
        for g in BH.fixing_mirrors(a):
            g = np.asarray(g, dtype=np.int64)
            for b in BH.partners(a):
                gb = _t(g @ np.array(b))
                if gb not in {_t(x) for x in BH.partners(a)} or HA.place(a, gb) != swap[HA.place(a, b)]:
                    return False
                seen += 1
    return seen > 0


def closing_ticks(a, b) -> tuple[int, ...]:
    """the ticks s in 0..29 at which w^s carries P_k a onto P_k b, k the switch's whole plane"""
    from physics.modem.stack import forward_turn as FT
    from physics.modem.stack import handed_angle as HA
    (k,) = FT.whole_planes(a, b)
    th = Fraction(HA.signed_angle(k, a, b)).limit_denominator(counts.DAY)
    return tuple(s for s in range(counts.DAY) if (Fraction(s * FT.tick_turn(k), counts.DAY // 2) - th) % 2 == 0)


@tick_cache()
def rates() -> Mapping:
    """left electron -> {place: closings in a day}"""
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    out: dict = {}
    for a, b in BH.joins():
        out.setdefault(_t(a), {})[HA.place(a, b)] = len(closing_ticks(a, b))
    return out


def distinct_rates_per_electron() -> set[int]:
    return {len(set(v.values())) for v in rates().values()}


def rate_orders() -> set:
    return {tuple(sorted(v, key=lambda p: v[p])) for v in rates().values() if len(set(v.values())) == 3}


def why_equal() -> str:
    from physics.modem.stack import both_hands as BH
    a = BH.left()[0]
    delays = {__import__("physics.modem.stack.handed_angle", fromlist=["place"]).place(a, b): closing_ticks(a, b)
              for b in BH.partners(a)}
    return (f"closings in a day per switch {sorted({tuple(sorted(v.items())) for v in rates().values()})}: on its plane the "
            f"tick has order 5, so every switch closes six times a day; only the delay differs, e.g. {delays}")
