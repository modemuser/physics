"""Places are the modem's (run 2428): a place moves by the summed bit of what is at it.

The machine (machine.world.World with own_places=False) ticks the roots and logs each chronon's bit; it keeps no places.
The modem keeps the places. A place is a set of chronons at one point c of the four links; each tick, on link j = t mod 4,

    c_j  ->  c_j + sum over the place's chronons of g_i,      g_i = <W alpha_i, theta>,

and since bits are linear a place moves as its total root: what each chronon is inside (its T3, its Y, its colour) does
not move it apart from what shares its place. Places that land on one point after a tick merge: a meeting, handed to
the world (World.meet), which applies its meeting rule if the merged place holds exactly two chronons. A body added is
one new place; adding meets nothing. Every step is undone exactly (`unstep`).

Through the bus only (physics.bus): the places fold the world's TickFrames, hand it MeetFrames and keep who ended
from its EventFrames. They never read a chronon of the world, its roots or its log.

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
    c: list[int]                          # the point on the four links
    members: list[int]                    # chronon ids, in the order they came
    tag: str
    born: int
    merged_into: int | None = None        # set when this place merged into another


@dataclass
class Places:
    world: World = field(default_factory=lambda: World(own_places=False))
    places: list[Place] = field(default_factory=list)
    history: list[tuple[list[tuple[int, int, int]], list[tuple[int, int, int]], list[int]]] = field(default_factory=list)
    ended: set[int] = field(default_factory=set)                # chronon ids an EventFrame said ended

    def __post_init__(self) -> None:
        assert not self.world.own_places, "the world keeps its own places: give it own_places=False"

    @property
    def t(self) -> int:
        return self.world.t

    def add(self, roots: Sequence[Sequence[int]], at: Sequence[int] = (0, 0, 0, 0), tag: str = "") -> int:
        """A body, its roots in the frame of tick 0, as one new place at `at`; returns the place's id."""
        ids = self.world.add(roots, tag=tag)
        self.places.append(Place(len(self.places), [int(v) for v in at], list(ids), tag, self.t))
        return self.places[-1].id

    def _alive(self, p: Place) -> list[int]:
        return [i for i in p.members if i not in self.ended]

    @property
    def live(self) -> list[Place]:
        """Places that have not merged into another and still hold a living chronon."""
        return [p for p in self.places if p.merged_into is None and self._alive(p)]

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            j = self.t % 4
            moving = [(p, self._alive(p)) for p in self.live]
            frame = self.world.tick()
            bit = {cid: g for cid, g, jj in frame.bits}
            assert all(jj == j for _, _, jj in frame.bits)
            moves = []
            for p, ids in moving:
                g = sum(bit[i] for i in ids)
                p.c[j] += g
                moves.append((p.id, j, g))
            at: dict[tuple[int, ...], list[Place]] = {}
            for p, _ in moving:
                at.setdefault(tuple(p.c), []).append(p)
            merges, died = [], []
            for ps in at.values():
                if len(ps) < 2:
                    continue
                keep = ps[0]
                for other in ps[1:]:
                    merges.append((keep.id, other.id, len(other.members)))
                    keep.members += other.members
                    other.merged_into = keep.id
                ev = self.world.meet(MeetFrame(self.t, tuple(self._alive(keep))))
                if ev is not None:
                    died += ev.died
            self.ended.update(died)
            self.history.append((moves, merges, died))

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            moves, merges, died = self.history.pop()
            self.ended.difference_update(died)
            for keep, other, k in reversed(merges):
                self.places[keep].members = self.places[keep].members[:-k]
                self.places[other].merged_into = None
            self.world.unstep(1)
            for pid, j, g in moves:
                self.places[pid].c[j] -= g

    def place_of(self, chronon: int) -> Place:
        """The live place a chronon is at."""
        p = next(p for p in self.places if chronon in p.members)
        while p.merged_into is not None:
            p = self.places[p.merged_into]
        return p
