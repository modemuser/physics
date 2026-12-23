"""The generation step picks the second loop's mirror, and half that loop joins the up quarks (run 2936).

WHICH OF THE FIVE. The second loop is the day with its weak mirror exchanged for h (one_exchange.py), and five h do it
alike. What acts leaves the generation step still (still_turns.py); asked of h, that leaves one: the mirror that joins an
electron's own halves. It sits on the two of the ring's five places that hold no generation, e_4 + e_5, and it has to join
neighbours of the ring's walk (mirror_order.py), so those two stand side by side: four of the eight orders.

HALF THE LOOP. In the span of the mirrors a left up quark of the i-th place is +e_i, its own right half -e_i. The loop goes

    e_1 -> e_3 -> -e_5 -> -e_2 -> -e_1,    e_4 -> -e_4,

four places in a round that comes back turned over and one by itself, which holds no generation. After twelve of the
twenty-four ticks colour is home and e_i -> -e_i for all three generations: every left up quark is its own right half, with
one sign, so the still mode goes over as well. No turn that leaves the step still and moves only the generations' three
places can do that: it turns round (1, 1, 1), which is the still mode. Electron and down quark go to states of their own
charge outside the three generations.

After sixty ticks the day is home and the second loop at its half.

NOT SAID. How the equation counts a turn that comes once in a loop. Until that is said the half loop is no term of the
equation. (Since run 2939 the lightest up quark has its mass from two turns in one go, two_in_one_go.py.)
"""
from __future__ import annotations

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()          # the second put-in of one_formula.py, asked of the mirror that comes in
BORROWED_LAWS: tuple[str, ...] = ("a mass joins opposite hands (Dirac 1928, Majorana 1937)",)
Vec = tuple[int, ...]
TOL = 1e-8


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


def _mo():
    from physics.observer.particles import mirror_order as MO
    return MO


def _opp(v: Vec) -> Vec:
    return tuple(-x for x in v)


# ------------------------------------------------------------------------------------------------ which of the five

def left_still_by_the_step() -> int:
    return len(_oe().left_still_by_the_step())


def is_the_electrons_own() -> bool:
    from physics.observer.particles import higgs_mirror as HM
    h, own = _oe()._picked(), {_oe()._vec(r) for r in HM.mirrors("lepton")}
    return h in own or _opp(h) in own


def places_of_the_mirror() -> frozenset[int]:
    return _mo()._sits_on(_oe()._picked())


def places_without_a_generation() -> frozenset[int]:
    """the three mirrors between the up quarks' halves sit on pairs of the places that hold one"""
    return frozenset(range(_mo().places())) - frozenset().union(*_mo()._up_pairs())


def orders_that_allow_it() -> tuple[int, int]:
    """(orders of the ring's mirrors in which the two places are neighbours, all orders)"""
    orders = _mo()._orders()
    return sum(_mo()._how(_oe()._picked(), _mo()._walk(t)) == "neighbours" for t in orders), len(orders)


def the_packages_order_allows_it() -> bool:
    ring = _oe()._product(_mo()._of("ring"))
    return _mo()._how(_oe()._picked(), _mo()._walk(ring)) == "neighbours"


def one_loop_everywhere() -> bool:
    from physics.observer.particles import second_screw as SS
    from physics.observer.particles import tick_brackets as TB
    L = _oe().second_loop()
    return all(np.array_equal(L, x) for x in (TB.second_loop(), SS._turn_of("second")))


# ------------------------------------------------------------------------------------------------ half the loop

def _ticks() -> int:
    return _oe()._tl()._ticks(_oe().second_loop())


def _after(ticks: int) -> np.ndarray:
    return np.linalg.matrix_power(_oe().second_loop(), ticks)


def _half() -> np.ndarray:
    return _after(_ticks() // 2)


def _halves(sector: str) -> tuple[list[Vec], list[Vec]]:
    from physics.observer.particles import fewer_put_ins as FP
    left, right = ([_oe()._vec(r) for r in side] for side in FP._halves(sector))
    return left, right


def _to(turn: np.ndarray, r: Vec) -> Vec:
    return _oe()._vec(turn @ np.array(r))


def all_on_their_own_halves(sector: str) -> set[int]:
    """the loop's ticks at which each generation's left half is its own right half"""
    return {t for t in range(_ticks()) if all(_to(_after(t), a) == b for a, b in zip(*_halves(sector)))}


def colour_is_home_at_the_half() -> bool:
    return all(_to(_half(), _oe()._vec(g)) == _oe()._vec(g) for g in _oe()._tl()._named("gluon"))


def lands_in_a_generation(sector: str) -> bool:
    """is any left half, after half the loop, a state of the three generations"""
    known = {r for s in ("leptons", "down", "up") for side in _halves(s) for r in side}
    return bool({_to(_half(), a) for a in _halves(sector)[0]} & (known | set(map(_opp, known))))


def charge_is_kept(sector: str) -> bool:
    from physics.modem import kind as K
    return all(K.particle(_to(_half(), a)).charge == K.particle(a).charge for a in _halves(sector)[0])


def after_sixty() -> dict[str, int]:
    """where the two loops, lifted to the 248, stand after a day of sixty ticks"""
    ticks = _oe().lifted_ticks()
    return {name: ticks["day"] % n for name, n in ticks.items()}


# ------------------------------------------------------------------------------------------------ on the generation modes

@tick_cache()
def _lifted_half() -> np.ndarray:
    return np.linalg.matrix_power(_oe()._lifted()["second"], _ticks() // 2)


def half_leaves_the_step_still() -> bool:
    from physics.observer.particles import still_turns as ST
    return ST._still(_lifted_half())


def shares_at_the_half(sector: str) -> tuple[int, ...]:
    """how much of each generation mode, the still one first, half the loop takes to its own right mode"""
    from physics.observer.particles import still_turns as ST
    m = np.abs(ST._onto(sector, _lifted_half()))
    whole = np.round(np.diag(m)).astype(int)
    if np.abs(m - np.diag(whole)).max() > TOL:
        raise ValueError("a mode does not go over whole or not at all")
    return tuple(int(x) for x in whole)
