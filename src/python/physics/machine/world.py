"""The world on E12's tick: the machine ticks, the modem passes one bit onto one link, meetings are the only way back
(run 2416).

E12 is E8 plus the four null links (CRY-1656: every vector of E12 is one of E8 plus one whole combination of the
links). A chronon is a root alpha of E8 (what it is) at a place c of the links (where it is, four whole numbers). The tick
is E12's own (CRY-1057, Lean: T_j = s_(beta_j) s8 s7 s6 s1 s5 s3 s2 s4, an isometry of E8 + L4):

    T_j (alpha, c) = (W alpha, c + g n_j),        g = <W alpha, theta>   (the bit: -2, -1, 0, 1, 2 on 1, 56, 126, 56, 1)

    machine     alpha -> W alpha                    (E8's tick; nothing of the links)
    modem       the bit g, and only it, crosses: one step along link j
    space-time  the place c (a point of the complement of E8, spanned exactly by the four links)

On an empty tick (g = 0) a chronon stays where it is. Which link a tick takes is a put-in, `link_order`: j = t mod 4.

The way back is a meeting: two chronons at one place after a tick (exactly two; more than two pass). A meeting is an
event of the tick, as on the plate: bodies sent to one place do not meet until a tick has passed. A put-in, `world_meeting`:
    'annihilate'   exact opposites, a = -b, leave the world together (both kept, with the tick, among the dead)
    'fuse'         as 'annihilate', and two whose roots add up to a root of one wave only (<a, b> = -1, the sum in one
                   of the tick's three clocks; the plate's rule, CRY-973) become one: the first takes the sum, the other
                   goes to the empty place and meets nothing more
Both are kept with what they were, so every step can be undone exactly (`unstep`): the machine runs both ways.

Shared places (run 2428; `own_places=False`): the world keeps no places at all. It ticks the roots and logs their bits;
where chronons are is the modem's (modem.places), which moves each place by the summed bit of what is at it and hands
the world the meetings (`meet`). The places kept per chronon here (`own_places=True`, the default) are the older
reading: each of E8's parts carrying its own shard of space-time.

Every tick the world writes each living chronon's bit and link into its log; `bits` hands that log to the modem.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

import numpy as np

from physics import e8
from physics.bus import EventFrame, MeetFrame, TickFrame
from physics.e8 import Root
from physics.machine import tick

LINK_ORDER = "t mod 4"     # put in (config 'link_order'): the link the tick at t takes is n_(t mod 4)
MEETINGS = ("annihilate", "fuse")


@dataclass
class Chronon:
    root: Root                     # what it is now
    c: list[int]                   # where it is: its place on the four links
    tag: str                       # the body it was added as
    born: int                      # the tick it was added
    id: int                        # its number in the world, never reused
    at: tuple[int, ...] = (0, 0, 0, 0)   # the place it was added at
    died: int | None = None        # the tick it left (annihilated, or went to the empty place in a fusion)
    log: list[tuple[int, int]] = field(default_factory=list)   # (bit, link) for each tick it lived through


@dataclass
class World:
    meeting: str = "annihilate"
    order: tuple[int, ...] = tick.STANDARD_ORDER
    t: int = 0
    chronons: list[Chronon] = field(default_factory=list)
    events: list[tuple] = field(default_factory=list)          # (tick, kind, ids, roots before): the meetings, in order
    own_places: bool = True                                    # False: places are the modem's (run 2428)

    def __post_init__(self) -> None:
        assert self.meeting in MEETINGS
        self.W = tick.tick_matrix(self.order)
        self.W_inv = np.round(np.linalg.inv(self.W)).astype(np.int64)
        assert np.array_equal(self.W @ self.W_inv, np.eye(8, dtype=np.int64))
        self._theta = np.array(e8.THETA, dtype=np.int64)
        self._G = np.array(e8.CARTAN, dtype=np.int64)

    # ------------------------------------------------------------------ adding
    def add(self, roots: Sequence[Sequence[int]], at: Sequence[int] = (0, 0, 0, 0), tag: str = "") -> list[int]:
        """Add a body now: its chronons by their roots in the frame of tick 0 (the root now is W^t of it, as in the walk
        in E8, so a proton sent at any tick is the same proton), all at the place `at` (four whole numbers on the
        links)."""
        assert len(at) == 4 and all(isinstance(v, (int, np.integer)) for v in at)
        out = []
        for r in roots:
            r0 = Root(r)
            assert r0 in e8.INDEX, f"not a root: {tuple(r0)}"
            now = Root(int(v) for v in np.linalg.matrix_power(self.W, self.t) @ np.array(r0, dtype=np.int64))
            cid = len(self.chronons)
            self.chronons.append(Chronon(now, [int(v) for v in at], tag, self.t, cid, tuple(int(v) for v in at)))
            out.append(cid)
        return out

    @property
    def alive(self) -> list[Chronon]:
        return [c for c in self.chronons if c.died is None]

    # ------------------------------------------------------------------ the tick
    def bit(self, root: Root) -> int:
        return int(self._theta @ self._G @ self.W @ np.array(root, dtype=np.int64))

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.tick()

    def tick(self) -> TickFrame:
        """One tick; returns what crosses to the modem: each living chronon's (id, bit, link). No root crosses."""
        j = self.t % 4
        bits = []
        for c in self.alive:
            g = self.bit(c.root)
            if self.own_places:
                c.c[j] += g
            c.log.append((g, j))
            bits.append((c.id, g, j))
            c.root = Root(int(v) for v in self.W @ np.array(c.root, dtype=np.int64))
        self.t += 1
        if self.own_places:
            self._meet()
        return TickFrame(self.t, tuple(bits))

    def unstep(self, n: int = 1) -> None:
        """One tick back, exactly: the meetings of this tick undone, then the hop."""
        for _ in range(n):
            assert self.t > 0 and all(c.born < self.t for c in self.chronons), "back past a chronon's birth"
            assert not any(e[0] == self.t for e in self.events) or self.events[-1][0] == self.t
            while self.events and self.events[-1][0] == self.t:
                _, kind, ids, before = self.events.pop()
                for i, r in zip(ids, before):
                    self.chronons[i].root, self.chronons[i].died = r, None
            self.t -= 1
            for c in self.alive:
                g, j = c.log.pop()
                c.root = Root(int(v) for v in self.W_inv @ np.array(c.root, dtype=np.int64))
                if self.own_places:
                    c.c[j] -= g

    def _meet(self) -> None:
        at: dict[tuple[int, ...], list[Chronon]] = {}
        for c in self.alive:
            at.setdefault(tuple(c.c), []).append(c)
        for cs in at.values():
            self._meet_two(cs)

    def meet(self, frame: MeetFrame) -> EventFrame | None:
        """A meeting handed in by the modem (shared places): the chronons at one place after this tick. Returns what
        it did, by ids (no root crosses), or None."""
        assert not self.own_places and frame.t == self.t
        return self._meet_two([self.chronons[i] for i in frame.ids if self.chronons[i].died is None])

    def _meet_two(self, cs: list[Chronon]) -> EventFrame | None:
        if len(cs) == 2:
            a, b = cs
            if a.root == -b.root:
                self.events.append((self.t, "annihilate", (a.id, b.id), (a.root, b.root)))
                a.died = b.died = self.t
                return EventFrame(self.t, "annihilate", (a.id, b.id), (a.id, b.id))
            if self.meeting == "fuse" and a.root @ b.root == -1 and _one_wave(a.root + b.root):
                self.events.append((self.t, "fuse", (a.id, b.id), (a.root, b.root)))
                a.root, b.died = a.root + b.root, self.t
                return EventFrame(self.t, "fuse", (a.id, b.id), (b.id,))
        return None

    # ------------------------------------------------------------------ what the machine hands the modem
    def bits(self, t0: int, n: int) -> dict[int, dict]:
        """The log of the window [t0, t0 + n): for every chronon its tag, birth, death, the place it was added at, the
        ticks at which a meeting changed what it is, and at each tick of the window it lived through, its bit and the
        link it went onto (None before birth and after death). Whole numbers and strings; no root. A window not yet
        ticked is refused: the machine never runs for a reader."""
        assert n >= 1 and 0 <= t0 and t0 + n <= self.t, f"window [{t0}, {t0 + n}) not yet ticked (now {self.t})"
        out = {}
        for c in self.chronons:
            row = []
            for s in range(t0, t0 + n):
                k = s - c.born
                row.append(c.log[k] if 0 <= k < len(c.log) else None)
            turned = tuple(t for t, kind, ids, _ in self.events if kind == "fuse" and ids[0] == c.id)
            out[c.id] = {"tag": c.tag, "born": c.born, "died": c.died, "at": c.at, "turned": turned, "bits": tuple(row)}
        return out

    def meetings(self, t0: int, n: int) -> tuple[tuple[int, str, tuple[str, str]], ...]:
        """The meetings of the window: (tick, kind, the two tags)."""
        return tuple((t, kind, tuple(self.chronons[i].tag for i in ids))
                     for t, kind, ids, _ in self.events if t0 <= t < t0 + n)


def _one_wave(r: Root) -> bool:
    """A root of one wave only: it lies in one of the tick's three clocks (periods 2, 3, 5; CRY-973)."""
    from physics.machine import plate
    i = e8.INDEX.get(r)
    return i is not None and int(plate.PURE[i]) > 0
