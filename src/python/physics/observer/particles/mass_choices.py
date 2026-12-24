"""The mass formula's choices in the ledger, and the cache of what hangs on them (24 Dec).

The five that the formula itself leans on (one_formula.py) and the two for the quarks (one_formula.counted,
day_and_height.height). Each has another value in physics.config, and tests/test_ansatze.py runs it.
"""
from __future__ import annotations

from typing import Any, Callable

from physics.cache import TICK_SETTINGS, setting_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
MASS_SETTINGS = ("nothing_told_apart", "least_moved", "stay_and_step_alike", "three_steps_plus", "ticks_gathered",
                 "down_quark_in_its_proton", "quark_stretch_by_charge")   # the mass formula's choices (one_formula.LEDGER)


def mass_cache(maxsize: int | None = None) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """tick_cache keyed on the mass formula's choices as well: for every cached function whose value hangs on them
    (24 Dec; tests/test_ansatze.py)"""
    return setting_cache(*TICK_SETTINGS, *MASS_SETTINGS, maxsize=maxsize)
