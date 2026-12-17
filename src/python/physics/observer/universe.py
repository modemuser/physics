"""The universe: a thin thing that connects a machine, one modem and its observers, and holds the game loop (run 2413;
on E12's tick since run 2416: modem.screen.chronons).

Only the user sees the universe: the machine, the modem's inside, every chronon. An observer is inside and sees only
the modem's screen. The user prepares; the observer looks.

    u = Universe.new()                       # a chronons (modem.screen.chronons), its modem, one observer at depth 0
    u.prepare("proton", "p")                 # the user puts a body in, by its name, through the modem
    u.run(4 * YEAR)                          # the machine ticks; nobody is told
    u.observers[0].look(u.modem, 0, DAY)     # the observer's glimpse: the screen's data and dictionary, any window ticked

The loop ticks the machine through the modem's places (modem.screen.places): the machine sends its bits, the places fold
them and hand back the meetings. The machine never waits for an observer and never streams to one: a glimpse asks the modem for a window when the
experiment needs it (asynchronous). The universe holds no physics: no constant, no rule. What it was built with is
listed by `put_ins()` from config's ledger, so a universe with no put-ins is a measurable goal. The machine's own
numbers (E8, the nine reflections, thirty ticks a day) are not put-ins: `numbers()` shows them, read only, by side:
the machine's (rank, roots, reflections, tick, hour, day, year) and space-time's (its four links and the observer's
durations, observer.spacetime.durations: step, four, link share, period).
An observer stands outside the machine here; that it is itself made of the machine's chronons is not modelled.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from physics import config
from physics.math import counts
from physics.modem.modulation import loop
from physics.modem.screen import chronons as chronons
from physics.modem.modem import Modem
from physics.modem.screen.places import Places
from physics.observer import Observer

PARTS = ("modem.screen.chronons", "modem.modem", "observer.Observer")


@dataclass
class Universe:
    machine: Any
    modem: Modem
    observers: list[Observer] = field(default_factory=list)

    @classmethod
    def new(cls, depths: tuple[float, ...] = (0.0,), meeting: str = "annihilate") -> "Universe":
        w = chronons.Chronons(meeting=meeting)
        return cls(w, Modem(w, Places(w)), [Observer(y) for y in depths])

    @property
    def now(self) -> int:
        return self.machine.t

    def run(self, ticks: int) -> int:
        """The game loop: tick the machine; whole ticks only, forward or back. The machine runs both ways; the universe
        does not run back past a meeting an observer has marked (the mark is only added, run 2417): asked to, it
        refuses (ValueError) and stays where it is. Returns the tick now."""
        assert isinstance(ticks, int)
        last = self.modem.last_mark()
        if ticks < 0 and last is not None and self.now + ticks < last:
            raise ValueError(f"tick {self.now + ticks} is before a marked meeting (tick {last}): a mark is not undone")
        if ticks >= 0:
            self.modem.places.step(ticks)
        else:
            self.modem.places.unstep(-ticks)
        return self.now

    def prepare(self, label: str, tag: str, **data: int) -> int:
        """The user's hand: send a body in by its name and plain data (slot, choice, apart): the dictionary's
        properties turn the name into roots (properties.body_roots), the modem sends the roots."""
        from physics.observer import properties
        apart = data.pop("apart", 0)
        return self.modem.send(properties.body_roots(label, **data), tag, apart=apart)

    def put_ins(self) -> tuple[str, ...]:
        """The put-ins this universe is built with: config's 'put in' settings used by its parts."""
        return tuple(sorted(s.name for s in config.DEFAULTS.values()
                            if s.kind == "put in" and any(u.startswith(PARTS) for u in s.used_by)))

    @staticmethod
    def numbers() -> dict[str, dict[str, int]]:
        """The whole numbers each side counts in, for us to read (not settings): the machine's and space-time's."""
        from physics.modem.demodulation import durations
        machine = {"rank": counts.RANK, "roots": counts.ROOT_COUNT, "reflections in a tick": counts.REFLECTIONS, "tick": loop.TICK, "hour": loop.HOUR,
                   "day": loop.DAY, "year": loop.YEAR}
        return {"machine": machine, "space-time": {"links": durations.LINKS, **durations.OBSERVER}}
