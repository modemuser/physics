"""The holon: one E8, ticking. The machine is three things: the tick, the chronon, the holon.

A holon's state is where the tick has carried E8's 240 roots; one step is one tick w (physics.machine.tick), and a
day of DAY steps (the tick's own order, 30) brings every root home. Nothing here names, meets or reads: holons meet
on the modem's screen (physics.modem.screen)."""
from __future__ import annotations

from physics.math.e8 import ROOTS, Root, act
from physics.machine.tick import tick_matrix, tick_order

DAY: int = tick_order()          # 30: the tick's own order on E8
_W = tick_matrix()

State = tuple[Root, ...]


def start() -> State:
    """A holon at the start of its day: every root where it is."""
    return tuple(ROOTS)


def step(state: State) -> State:
    """One tick: every root carried by w."""
    return tuple(act(_W, r) for r in state)
