"""Places are the modem's (run 2428): a place moves by the summed bit of what is at it.

The machine (machine.world.World) ticks the roots and logs each chronon's bit; it keeps no places. The modem keeps the
places: a projection folded from the machine's log (space is the modem's read model of the machine). A place is a set
of chronons at one point c of the four links; each tick, on link j = t mod 4,

    c_j  ->  c_j + sum over the place's living chronons of g_i,      g_i = <W alpha_i, theta>,

and since bits are linear a place moves as its total root: what each chronon is inside (its T3, its Y, its colour) does
not move it apart from what shares its place. Places that land on one point after a tick merge: a meeting, handed to
the world (a MeetFrame), which applies its meeting rule if the merged place holds exactly two living chronons. A
place that merged stays where it merged, as a chronon that ended stays where it ended. A body added is one new place;
adding meets nothing. Every step is undone exactly (`unstep`).

Through the bus only (physics.bus): the places fold the world's TickFrames, hand it MeetFrames and keep who ended
from its EventFrames. Of the world they use adding roots (the modem's way in), the tick, the meeting, running back and
the clock; never a chronon, a root or a log.

Not here yet: anything that leaves a place. Once merged, chronons share a place for ever; what parts them (light sent
off, a decay) is open.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

from physics.bus import MeetFrame
from physics.machine.world import World


@dataclass
class Place:
    id: int
    c: list[int]                          # the point on the four links now
    members: list[int]                    # chronon ids, in the order they came
    tag: str                              # the tag of the body added as this place
    born: int
    path: list[tuple[int, ...]] = field(default_factory=list)   # path[k]: the point at tick born + k
    merged_into: int | None = None        # set when this place merged into another
    merged_at: int | None = None          # the tick it merged


@dataclass
class Places:
    world: World = field(default_factory=World)
    places: list[Place] = field(default_factory=list)
    history: list[tuple[list[tuple[int, int, int]], list[tuple[int, int, int]], list[int]]] = field(default_factory=list)
    ended: dict[int, int] = field(default_factory=dict)          # chronon id -> the tick an EventFrame said it ended
    home: dict[int, int] = field(default_factory=dict)           # chronon id -> the place it was added at

    @property
    def t(self) -> int:
        return self.world.t

    def add(self, roots: Sequence[Sequence[int]], at: Sequence[int] = (0, 0, 0, 0), tag: str = "") -> int:
        """A body, its roots in the frame of tick 0, as one new place at `at`; returns the place's id."""
        assert len(at) == 4
        ids = self.world.add(roots, tag=tag)
        c = [int(v) for v in at]
        p = Place(len(self.places), c, list(ids), tag, self.t, [tuple(c)])
        self.places.append(p)
        for i in ids:
            self.home[i] = p.id
        return p.id

    def alive(self, p: Place) -> list[int]:
        return [i for i in p.members if i not in self.ended]

    @property
    def live(self) -> list[Place]:
        """Places that have not merged into another and still hold a living chronon."""
        return [p for p in self.places if p.merged_into is None and self.alive(p)]

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            j = self.t % 4
            moving = [(p, self.alive(p)) for p in self.places if p.merged_into is None]
            frame = self.world.tick()
            bit = {cid: g for cid, g, jj in frame.bits}
            assert all(jj == j for _, _, jj in frame.bits)
            moves = []
            for p, ids in moving:
                g = sum(bit[i] for i in ids)
                p.c[j] += g
                p.path.append(tuple(p.c))
                moves.append((p.id, j, g))
            at: dict[tuple[int, ...], list[Place]] = {}
            for p, ids in moving:
                if ids:
                    at.setdefault(tuple(p.c), []).append(p)
            merges, died = [], []
            for ps in at.values():
                if len(ps) < 2:
                    continue
                keep = ps[0]
                for other in ps[1:]:
                    merges.append((keep.id, other.id, len(other.members)))
                    keep.members += other.members
                    other.merged_into, other.merged_at = keep.id, self.t
                ev = self.world.meet(MeetFrame(self.t, tuple(self.alive(keep))))
                if ev is not None:
                    died += ev.died
            for i in died:
                self.ended[i] = self.t
            self.history.append((moves, merges, died))

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            moves, merges, died = self.history.pop()
            for i in died:
                del self.ended[i]
            for keep, other, k in reversed(merges):
                self.places[keep].members = self.places[keep].members[:-k]
                self.places[other].merged_into = self.places[other].merged_at = None
            self.world.unstep(1)
            for pid, j, g in moves:
                p = self.places[pid]
                p.c[j] -= g
                p.path.pop()

    # ------------------------------------------------------------------ where things are
    def place_of(self, chronon: int, t: int | None = None) -> Place:
        """The place a chronon is at, at tick t (now by default): the place it was added at, followed through the
        merges that happened by tick t."""
        t = self.t if t is None else t
        p = self.places[self.home[chronon]]
        while p.merged_into is not None and p.merged_at <= t:
            p = self.places[p.merged_into]
        return p

    def where(self, chronon: int, t: int | None = None) -> tuple[int, ...]:
        """The point of a chronon at tick t (now by default); a chronon that ended stays where it ended."""
        t = self.t if t is None else t
        t = min(t, self.ended.get(chronon, t))
        p = self.place_of(chronon, t)
        return p.path[t - p.born]

    def tags(self, p: Place) -> set[str]:
        """The tags of the bodies whose living chronons are at this place."""
        return {self.places[self.home[i]].tag for i in self.alive(p)}

    def points(self, tag: str) -> list[tuple[int, ...]]:
        """The points of the live places holding a living chronon of the body with this tag."""
        return [tuple(p.c) for p in self.live if tag in self.tags(p)]
