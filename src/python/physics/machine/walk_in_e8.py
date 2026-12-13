"""The walk in E8: chronons added one at a time on the holon net, the world of runs 2411 to 2414 (WalkInE8).

Since run 2416 the world is machine.world.World, on E12's tick; this engine is kept by name for the records it carries
(CRY-NEW-204, CRY-NEW-205: running back is the other hand running forward, the ladder, annihilation).

A chronon is one root of E8 (a quark, a lepton, a carrier: particles.particle names it) sitting at a holon, a point x of
E8's lattice. Each tick it crosses its own edge and turns, as on the holon net (machine.holons):

    x -> x + alpha_t,     alpha_(t+1) = W alpha_t          (crossing on every tick: a day moves it 30 P_1 alpha_0)

A body is a group of chronons added together under one tag ('p' for a proton's three quarks, 'e-' for an electron);
the world keeps no other bond between them, so whether a group holds is what the run shows. What nature adds is added:
whole protons, neutrons and electrons, never a naked quark next to an atom.

One meeting, a put-in (the plate's 'light' rule, CRY-1824): two chronons on one holon that are exact opposites,
a = -b, annihilate. Both leave the world; the event is kept in `annihilations` with the tick, the holon and the two
tags. Where the light goes is not followed. No other meeting acts.

The tick's reflections act in a fixed order (`order`, the standard one by default); each reflection is its own
inverse, so W^-1 is the same reflections in the reverse order: running back is running the other hand forward.

The step can be undone exactly (`unstep`) while no pair has annihilated: x -> x - alpha_(t-1), alpha -> W^-1 alpha.
Each chronon keeps its root at tick 0 (`root0`); its root now is W^t root0, so the screen reads a group at tick t
by modem.screen.window(sum of root0, t).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

import numpy as np

from physics import e8
from physics.e8 import Root
from physics.machine import tick


@dataclass
class Chronon:
    root0: Root           # its root at tick 0 (the world's frame)
    root: Root            # its root now, W^t root0
    x: tuple[int, ...]    # the holon it sits on
    tag: str              # the body it was added as
    born: int             # the tick it was added
    id: int = -1          # its number in the world, never reused
    died: int | None = None   # the tick it annihilated, if it did


@dataclass
class WalkInE8:
    order: tuple[int, ...] = tick.STANDARD_ORDER       # the tick's reflections, in the order they act
    t: int = 0
    chronons: list[Chronon] = field(default_factory=list)
    annihilations: list[tuple[int, tuple[int, ...], str, str]] = field(default_factory=list)
    dead: list[Chronon] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.W = tick.tick_matrix(self.order)
        self.W_inv = np.round(np.linalg.inv(self.W)).astype(np.int64)
        assert np.array_equal(self.W @ self.W_inv, np.eye(8, dtype=np.int64))

    # ------------------------------------------------------------------ adding
    def add(self, roots: Sequence[Sequence[int]], at: Sequence[int] = (0,) * 8, tag: str = "") -> list[int]:
        """Add a body: its chronons, given by their roots at tick 0, on the holon `at`, now. Returns their indices."""
        x = tuple(int(v) for v in at)
        assert len(x) == 8
        out = []
        for r in roots:
            r0 = Root(r)
            assert r0 in e8.INDEX, f"not a root: {tuple(r0)}"
            now = Root(int(v) for v in np.linalg.matrix_power(self.W, self.t) @ np.array(r0, dtype=np.int64))
            cid = len(self.chronons) + len(self.dead)
            self.chronons.append(Chronon(r0, now, x, tag, self.t, cid))
            out.append(cid)
        self._meet()
        return out

    # ------------------------------------------------------------------ the tick
    def step(self, n: int = 1) -> None:
        for _ in range(n):
            for c in self.chronons:
                c.x = tuple(a + b for a, b in zip(c.x, c.root))
                c.root = Root(int(v) for v in self.W @ np.array(c.root, dtype=np.int64))
            self.t += 1
            self._meet()

    def unstep(self, n: int = 1) -> None:
        """One tick back, exactly: possible while nothing has annihilated."""
        assert not self.annihilations, "an annihilation is not undone"
        for _ in range(n):
            assert self.t > 0 and all(c.born < self.t for c in self.chronons), "back past a chronon's birth"
            for c in self.chronons:
                c.root = Root(int(v) for v in self.W_inv @ np.array(c.root, dtype=np.int64))
                c.x = tuple(a - b for a, b in zip(c.x, c.root))
            self.t -= 1

    def _meet(self) -> None:
        by_place: dict[tuple[tuple[int, ...], Root], list[int]] = {}
        for i, c in enumerate(self.chronons):
            by_place.setdefault((c.x, c.root), []).append(i)
        gone: set[int] = set()
        for (x, r), idx in by_place.items():
            for i in idx:
                if i in gone:
                    continue
                for j in by_place.get((x, -r), []):
                    if j not in gone:
                        gone |= {i, j}
                        self.annihilations.append((self.t, x, self.chronons[i].tag, self.chronons[j].tag))
                        break
        if gone:
            for k in sorted(gone):
                self.chronons[k].died = self.t
                self.dead.append(self.chronons[k])
            self.chronons = [c for k, c in enumerate(self.chronons) if k not in gone]

    # ------------------------------------------------------------------ what the machine hands the modem
    def bits(self, t0: int, n: int) -> dict[int, dict]:
        """The machine's only output: for every chronon ever added, its tag, birth and death, and for each tick s of
        the window [t0, t0 + n) its four bits g_s(C4^i root0) = <W^s C4^i root0, theta> (one a link) and whether it was
        alive then. Plain whole numbers and strings; no root leaves. A window not yet ticked is refused: the machine
        never runs for a reader, a reader waits for the machine."""
        assert n >= 1 and 0 <= t0 and t0 + n <= self.t, f"window [{t0}, {t0 + n}) not yet ticked (now {self.t})"
        powers = [np.linalg.matrix_power(self.W, s) for s in range(t0, t0 + n)]
        c4 = tick.turn_of_four()
        theta = np.array(e8.THETA, dtype=np.int64)
        G = np.array(e8.CARTAN, dtype=np.int64)
        out: dict[int, dict] = {}
        for c in sorted(self.chronons + self.dead, key=lambda c: c.id):
            frames = []
            v = np.array(c.root0, dtype=np.int64)
            for _ in range(4):
                frames.append(v)
                v = c4 @ v
            rows = tuple(tuple(int(theta @ G @ (P @ f)) for f in frames) for P in powers)
            alive = tuple(c.born <= s and (c.died is None or s < c.died) for s in range(t0, t0 + n))
            out[c.id] = {"tag": c.tag, "born": c.born, "died": c.died, "bits": rows, "alive": alive}
        return out

    # ------------------------------------------------------------------ readings (the machine's inside view)
    def group(self, tag: str) -> list[Chronon]:
        return [c for c in self.chronons if c.tag == tag]

    def spread(self, tag: str | None = None) -> int:
        """The largest squared distance (E8's form) between two chronons of a body (of all, when tag is None)."""
        cs = self.chronons if tag is None else self.group(tag)
        d = 0
        for i in range(len(cs)):
            for j in range(i + 1, len(cs)):
                v = Root(a - b for a, b in zip(cs[i].x, cs[j].x))
                d = max(d, v @ v)
        return d

    def separation(self, tag_a: str, tag_b: str) -> int:
        """The squared distance between the two bodies' centres times their sizes (whole numbers: sum x over each)."""
        a, b = self.group(tag_a), self.group(tag_b)
        assert a and b
        ca = [sum(c.x[k] for c in a) * len(b) for k in range(8)]
        cb = [sum(c.x[k] for c in b) * len(a) for k in range(8)]
        v = Root(p - q for p, q in zip(ca, cb))
        return v @ v

    def seen(self, tag: str | None = None) -> str:
        """What the screen shows of a body at this tick: 'body', 'light', 'space' or 'nothing' (modem.screen.window
        on the four links of E12, read by spacetime.link_reading)."""
        from physics import spacetime
        from physics.modem import screen
        cs = self.chronons if tag is None else self.group(tag)
        v0 = [sum(int(c.root0[k]) for c in cs) for k in range(8)]
        links = screen.window(v0, self.t)
        if not any(links):
            return "nothing"
        return spacetime.link_reading(links)[0]
