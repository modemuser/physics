"""The loop: the machine steps one tick at a time, everything at once, and readers look through their windows.

A physics engine's loop, in the machine's words:

    while running:
        engine.step(1)                       # update: one tick, a fixed step; the machine never waits
        t += 1
        for reader in readers:
            reader.see(t, engine)            # each reader takes in every tick
            if t % reader.window == 0:
                reader.close(t)              # and gives one reading per window: tick, hour, day or year

The update is the engine's: `Roots` turns each root by the tick W on its own (no neighbours); `machine.plate.Plate` adds
the hop along the four links and the meetings, which is where pixels are connected. A frame is drawn once a day, as in
an engine that draws a frame every so many physics steps. A reader is a window (a whole number of ticks, `UNITS` of
physics.labels: aleph 1, gimel 10, daleth 30, beth 120) and a function of the engine's state; `Mean` averages it over
the window, exactly.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable, Iterable, Protocol, Sequence

from physics.machine import tick

Root = tuple[int, ...]
TICK, HOUR, DAY, YEAR = 1, tick.HOUR, tick.DAY, tick.YEAR


class Engine(Protocol):
    t: int

    def step(self, n: int = 1) -> None: ...


class Roots:
    """Roots that only tick: each turned by W on its own, at no place (the simplest engine)."""

    def __init__(self, roots: Iterable[Sequence[int]]) -> None:
        self.W = tick.tick_matrix()
        self.roots: list[Root] = [tuple(int(x) for x in r) for r in roots]
        self.t = 0

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.roots = [tuple(int(x) for x in tick.act(self.W, r)) for r in self.roots]
            self.t += 1


@dataclass
class Reader:
    """Sees every tick, gives one reading a window. Subclasses define see and close; readings collect in `out`."""
    name: str
    window: int
    out: list[tuple[int, Any]] = field(default_factory=list)

    def see(self, t: int, engine: Any) -> None:
        raise NotImplementedError

    def close(self, t: int) -> None:
        raise NotImplementedError


@dataclass
class Mean(Reader):
    """The mean of f(engine) over the window, exact when f returns Fractions or tuples of them."""
    f: Callable[[Any], Any] = lambda e: 0
    _sum: Any = None

    def see(self, t: int, engine: Any) -> None:
        v = self.f(engine)
        if isinstance(v, tuple):
            self._sum = v if self._sum is None else tuple(a + b for a, b in zip(self._sum, v))
        else:
            self._sum = v if self._sum is None else self._sum + v

    def close(self, t: int) -> None:
        s = self._sum
        mean = tuple(Fraction(x) / self.window for x in s) if isinstance(s, tuple) else Fraction(s) / self.window
        self.out.append((t, mean))
        self._sum = None


@dataclass
class Snapshot(Reader):
    """The value of f(engine) at the window's last tick (a frame drawn once a window)."""
    f: Callable[[Any], Any] = lambda e: None

    def see(self, t: int, engine: Any) -> None:
        self._last = self.f(engine)

    def close(self, t: int) -> None:
        self.out.append((t, self._last))


class Loop:
    """Runs an engine tick by tick and hands every tick to its readers; each closes once a window."""

    def __init__(self, engine: Engine, readers: Sequence[Reader] = ()) -> None:
        for r in readers:
            assert isinstance(r.window, int) and r.window >= 1, "a window is a whole number of ticks, at least one"
        self.engine = engine
        self.readers = list(readers)
        self.t = 0

    def run(self, ticks: int) -> "Loop":
        assert isinstance(ticks, int) and ticks >= 0, "the loop runs whole ticks"
        for _ in range(ticks):
            self.engine.step(1)
            self.t += 1
            for r in self.readers:
                r.see(self.t, self.engine)
                if self.t % r.window == 0:
                    r.close(self.t)
        return self

    def reading(self, name: str) -> list[tuple[int, Any]]:
        return next(r.out for r in self.readers if r.name == name)


def colour(engine: Roots) -> tuple[Fraction, Fraction]:
    """The engine's total colour, the hour's pair (mu, xi) summed over its roots (physics.labels.hour_pair)."""
    from physics import labels
    mu = xi = Fraction(0)
    for r in engine.roots:
        a, b = labels.hour_pair(r)
        mu, xi = mu + a, xi + b
    return mu, xi


def colour_by_window(roots: Iterable[Sequence[int]], ticks: int = YEAR) -> dict[str, list[tuple[int, Any]]]:
    """Run roots through the loop and read their total colour through each of the four windows."""
    readers = [Mean(name, w, f=colour) for name, w in (("tick", TICK), ("hour", HOUR), ("day", DAY), ("year", YEAR))]
    loop = Loop(Roots(roots), readers).run(ticks)
    return {r.name: r.out for r in loop.readers}


def plate_colour(plate: Any) -> tuple[Fraction, Fraction]:
    """The total colour (mu, xi) of the chronons on a plate (machine.plate.Plate; its roots are indices into e8.ROOTS)."""
    from physics import e8, labels
    mu = xi = Fraction(0)
    for i in plate.root:
        a, b = labels.hour_pair(e8.ROOTS[int(i)])
        mu, xi = mu + a, xi + b
    return mu, xi
