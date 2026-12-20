"""The chronon: a root alpha of E8, carried by the tick (procedure rule 3, run 2771: a label on E8's parts).

    alpha -> w alpha

What the modem keeps of the chronons (their bits, logs, meetings, births and deaths) is physics.modem.screen.chronons;
the bit a chronon shows is the modem's read-out (physics.modem.readout).
"""
from __future__ import annotations

from physics.math.e8 import Root, act
from physics.machine.tick import tick_matrix


def step(chronon: Root) -> Root:
    """One tick: alpha -> w alpha, w the tick in use (read at the call)."""
    return act(tick_matrix(), chronon)
