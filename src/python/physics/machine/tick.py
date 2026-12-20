"""The tick: w, the nine reflections of affine E8 once each, and its order, the day.

    w = s_(o_9) ... s_(o_1)    (the nine reflections s_0 .. s_8 applied in the order o, the first listed first)
    DAY = min{n > 0 : w^n = 1} = 30

A label on E8 (procedure rule 3, run 2771): this file holds the definition and nothing else; every reading of the tick
(bits, counts, day sums, levels, rings, turns) lives in a module of its own, named by what it computes.

Conventions (physics.math.e8): words apply the FIRST listed factor first. The default order is the standard one of runs
1912 and 1914, node order (4,2,3,5,1,6,7,8,0) as applied (matrix s_0 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4); the paper's
literal "s_0 s_1 ... s_8" as a matrix is the application order (8,7,...,0), LITERAL_ORDER. All 256 orders (one per
orientation of E9's diagram, physics.math.e8.coxeter.all_orders) are conjugate, CRY-258; which one is the tick is put in
(tests/machine/test_labels.py). The settings: config reflection_order (the order, a put-in) and tick_element, the nine reflections (E9's Coxeter element, the
default) or E8's own Coxeter element c' = s_theta w (node 0 taken back, run 2597).

Importing this file reads no setting (18 Dec): the order in use is order_in_use(), read at the call, and it is the
order of every function here when none is given. No name holds the order.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.math.counts import DAY  # noqa: F401  (30: w's order, counted from E8 alone; the alphabet's ℸ)
from physics.math.e8 import S, matrix_order, word

LITERAL_ORDER: tuple[int, ...] = (8, 7, 6, 5, 4, 3, 2, 1, 0)


def order_in_use() -> tuple[int, ...]:
    """The order of the nine reflections in use: config reflection_order, read at the call (run 2796: who reads names
    off the tick's frames asks the tick which order it is in)."""
    return tuple(int(x) for x in config.get("reflection_order"))


def applied(order: Sequence[int] | None = None) -> tuple[int, ...]:
    """The reflections the tick applies, read from config 'tick_element' at call time: the nine in the given order
    (the order in use when none is given; the tick w, E9's Coxeter element, the default), or with E9's node 0 taken
    back, 'eight reflections' (E8's own Coxeter element c' = s_theta w when node 0 is applied last; run 2597)."""
    order = order_in_use() if order is None else order
    assert sorted(order) == list(range(len(S)))
    element = config.get("tick_element")
    if element == "nine reflections":
        return tuple(order)
    if element == "eight reflections":
        return tuple(k for k in order if k != 0)
    raise ValueError(f"tick_element is 'nine reflections' or 'eight reflections', not {element!r}")


@lru_cache(maxsize=None)
def _word(reflections: tuple[int, ...]) -> NDArray[np.int64]:
    m = word(reflections)
    m.setflags(write=False)
    return m


def tick_matrix(order: Sequence[int] | None = None) -> NDArray[np.int64]:
    """w: the nine reflections once each, in the given application order (the order in use when none is given;
    CRY-246); E8's Coxeter element under config tick_element = 'eight reflections' (applied). A fresh matrix."""
    return _word(applied(order)).copy()


def tick_order(order: Sequence[int] | None = None) -> int:
    """Order of w on E8: 30 for every one of the 256 orders [C CRY-246]."""
    return matrix_order(tick_matrix(order))

