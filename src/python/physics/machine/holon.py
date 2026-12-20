"""The holon: E8 itself, ticking (procedure rule 3, run 2771: a label on E8's parts).

A holon's state is where the tick has carried E8's 240 roots, its chronons; one step carries every chronon by w
(physics.machine.chronon), and a day of DAY steps (the tick's own order, 30) brings every root home. Nothing here names,
meets or reads: holons meet on the modem's screen (physics.modem.screen)."""
from __future__ import annotations

from physics.math.e8 import ROOTS, Root
from physics.machine import chronon
from physics.machine.tick import DAY  # noqa: F401  (the holon's day is the tick's order)

State = tuple[Root, ...]


def start() -> State:
    """A holon at the start of its day: every root where it is."""
    return tuple(ROOTS)


def step(state: State) -> State:
    """One tick: every chronon carried by w."""
    return tuple(chronon.step(r) for r in state)
