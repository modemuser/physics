"""The frames that cross between the universe's blocks (the bus, step 1 of the plan after run 2428).

One chronon, three views: the machine holds it as a root turned by the tick; what crosses to the modem is its bit, one
a tick; the observer sees steps on the four null links and, where several share a place, a body. A frame carries only
what its receiver may read. The bus is clocked: one frame a tick, everything at once, nothing waits and nothing queues.

    TickFrame   machine -> modem    tick t: for each living chronon (id, bit g); no root and no link cross
    MeetFrame   modem -> machine    tick t: the chronons the modem found at one place after the tick
    BondFrame   modem -> machine    tick t: units sharing a block, each its chronon ids; the machine answers which
                                    pairs are bonded (summed roots add to a root or to zero; run 2432)
    EventFrame  machine -> modem    tick t: what that meeting did (annihilate, fuse), by ids; no root crosses

Places are a projection folded from TickFrames (modem.screen.places): space is the modem's read model of the machine's log.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class TickFrame:
    t: int                                     # the tick reached: the step went from t - 1 to t
    bits: tuple[tuple[int, int], ...]          # (chronon id, bit g), for every chronon living through the step


@dataclass(frozen=True)
class MeetFrame:
    t: int
    ids: tuple[int, ...]                       # living chronons at one place after tick t


@dataclass(frozen=True)
class BondFrame:
    t: int
    units: tuple[tuple[int, ...], ...]         # each unit's living chronon ids


@dataclass(frozen=True)
class EventFrame:
    t: int
    kind: str                                  # 'annihilate', 'fuse', 'reflect', 'recoil' or 'radiate'
    ids: tuple[int, ...]
    died: tuple[int, ...]                      # the ids that ended at it
