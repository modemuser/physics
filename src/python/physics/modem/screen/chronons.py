"""The chronons as the modem keeps them: each a root the tick carries (physics.machine.chronon), with the log of its bits,
its birth and death, and what its meetings changed (run 2771: out of the chronon's label file; the machine only ticks,
alpha -> w alpha, and everything here is the modem's record of that).

E12 is E8 plus the four null links (CRY-1656: every vector of E12 is one of E8 plus one whole combination of the
links). Where a chronon is belongs to the modem's screen (modem.screen.places, run 2428): the chronons keep no places.
The tick read on E12 (CRY-1057, Lean: T_j = s_(beta_j) s8 s7 s6 s1 s5 s3 s2 s4, an isometry of E8 + L4):

    T_j (alpha, c) = (w alpha, c + g n_j),        g = <w alpha, theta>   (the bit: -2, -1, 0, 1, 2 on 1, 56, 126, 56, 1)

    machine     alpha -> w alpha                    (the chronon's label: physics.machine.chronon.step)
    modem       the bit g, and only it, crosses: one step along link j (this module reads it, modem.readout's g)
    space-time  the place c (a point of the complement of E8, spanned exactly by the four links): the modem's screen

On an empty tick (g = 0) a chronon stays where it is. Which link a tick's bit is laid on is the modem's (modem.stack.links,
run 2435): the chronons send bits only.

The way back is a meeting, and a meeting is the modem's (run 2743; modem.screen.chronon_meetings): the modem finds chronons at
one place after a tick and acts on them by its rule (the put-in `chronons_meeting`, carried here as `meeting` so that the
chronons know which way it was set). What a meeting changed is carried by the chronons that met
(run 2726): each keeps, on its own stack `undo`, its age at the meeting (ticks since its birth), the partner's id and
its root before; a step back pops, from every chronon, what was pushed at its present age, so every step can be undone
exactly (`unstep`): the record runs both ways. The chronons' `events` is the observer's log: written by the modem,
trimmed by a step back, never read to undo.

Until run 2428 the chronons kept a place for each chronon and moved it by the chronon's own bit (each of E8's parts carrying
its own shard of space-time); that reading was retired: a QQQ proton parted by its quarks' T3, which no observer sees.

Every tick the chronons write each living chronon's bit into its log (a TickFrame, physics.bus); `bits` hands
that log on.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from collections.abc import Mapping
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.bus import BondFrame, TickFrame
from physics.cache import freeze
from physics.math.e8 import Root
from physics.machine import tick
from physics.math.counts import DAY, RANK



@lru_cache(maxsize=8)
def _ring_tables(w_bytes: bytes) -> tuple[NDArray[np.int64], Mapping[Root, Root], Mapping[Root, Root], Mapping[Root, int]]:
    """(w^-1, next, prev, bit) for the tick w: the tick permutes the 240 roots (eight rings of thirty), a chronon walks its
    ring and its bit is a function on the ring (run 2445). The tables are that structure, built once per tick, not once
    per chronons; the matrix stays the rule for anything off them. Read only."""
    w = np.frombuffer(w_bytes, dtype=np.int64).reshape(RANK, RANK)
    w_inv = np.round(np.linalg.inv(w)).astype(np.int64)
    assert np.array_equal(w @ w_inv, np.eye(RANK, dtype=np.int64))
    w_inv.setflags(write=False)
    G, theta = np.array(e8.CARTAN, dtype=np.int64), np.array(e8.THETA, dtype=np.int64)
    R = np.array(e8.ROOTS, dtype=np.int64)
    wR, wiR = R @ w.T, R @ w_inv.T
    bits = wR @ G @ theta
    roots = [Root(r) for r in e8.ROOTS]
    return (w_inv, MappingProxyType({r: Root(v) for r, v in zip(roots, wR)}),
            MappingProxyType({r: Root(v) for r, v in zip(roots, wiR)}), MappingProxyType({r: int(b) for r, b in zip(roots, bits)}))


@lru_cache(maxsize=8)
def _inv_powers(w_bytes: bytes) -> tuple[NDArray[np.int64], ...]:
    """The DAY frozen powers w_inv^0 .. w_inv^(DAY-1) of the tick inverse (order DAY)."""
    w_inv, _, _, _ = _ring_tables(w_bytes)
    eye = np.eye(RANK, dtype=np.int64)
    pows = [freeze(eye.copy())]
    cur = eye.copy()
    for _ in range(DAY - 1):
        cur = cur @ w_inv
        pows.append(freeze(cur.copy()))
    assert np.array_equal(cur @ w_inv, eye)
    return tuple(pows)


@dataclass
class Chronon:
    root: Root                     # what it is now
    tag: str                       # the body it was added as
    born: int                      # the tick it was added
    id: int                        # its number in the chronons, never reused
    died: int | None = None        # the tick it left (annihilated, or went to the empty place in a fusion)
    log: list[int] = field(default_factory=list)   # its bit for each tick it lived through
    undo: list[tuple] = field(default_factory=list)   # each event it was in: (its age, partner, root before[, pol before])
    pol: Root | None = None        # under the found rule (run 2731): a light's polarisation, the pair's root in the tick-0 frame


@dataclass
class Chronons:
    meeting: str = "annihilate"   # the modem's rule for this chronons (config chronons_meeting; modem.screen.chronon_meetings)
    order: tuple[int, ...] | None = None   # the order in use when none is given (read when the chronons are made)
    t: int = 0
    chronons: list[Chronon] = field(default_factory=list)
    events: list[tuple] = field(default_factory=list)          # the observer's log: (tick, kind, ids, roots before)

    def __post_init__(self) -> None:
        self.order = tick.order_in_use() if self.order is None else tuple(self.order)
        self.w = tick.tick_matrix(self.order)
        self.w_inv, self._next, self._prev, self._bitof = _ring_tables(np.asarray(self.w, dtype=np.int64).tobytes())
        self._theta = np.array(e8.THETA, dtype=np.int64)
        self._G = np.array(e8.CARTAN, dtype=np.int64)

    # ------------------------------------------------------------------ adding
    def add(self, roots: Sequence[Sequence[int]], tag: str = "") -> list[int]:
        """Add a body now: its chronons by their roots in the frame of tick 0 (the root now is w^t of it, so a proton
        sent at any tick is the same proton). Where it is, is the modem's."""
        out = []
        for r in roots:
            r0 = Root(r)
            assert r0 in e8.INDEX, f"not a root: {tuple(r0)}"
            now = Root(int(v) for v in np.linalg.matrix_power(self.w, self.t) @ np.array(r0, dtype=np.int64))
            cid = len(self.chronons)
            self.chronons.append(Chronon(now, tag, self.t, cid))
            out.append(cid)
        return out

    @property
    def alive(self) -> list[Chronon]:
        return [c for c in self.chronons if c.died is None]

    def frame0_matrix(self, t: int | None = None) -> NDArray[np.int64]:
        """w_inv^t using the tick's period DAY (default: current tick self.t)."""
        tk = self.t if t is None else t
        return _inv_powers(np.asarray(self.w, dtype=np.int64).tobytes())[tk % DAY]

    # ------------------------------------------------------------------ the tick
    def bit(self, root: Root) -> int:
        g = self._bitof.get(root)
        return g if g is not None else int(self._theta @ self._G @ self.w @ np.array(root, dtype=np.int64))

    def _hop(self, root: Root, back: bool = False) -> Root:
        nxt = (self._prev if back else self._next).get(root)
        if nxt is not None:
            return nxt
        M = self.w_inv if back else self.w
        return Root(int(v) for v in M @ np.array(root, dtype=np.int64))

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.tick()

    def tick(self) -> TickFrame:
        """One tick; returns what crosses to the modem: each living chronon's (id, bit). No root crosses, and no link:
        which link a bit is laid on is the modem's (modem.stack.links)."""
        bits = []
        for c in self.alive:
            g = self.bit(c.root)
            c.log.append(g)
            bits.append((c.id, g))
            c.root = self._hop(c.root)
        self.t += 1
        return TickFrame(self.t, tuple(bits))

    def unstep(self, n: int = 1) -> None:
        """One tick back, exactly: what the chronons carry of this tick undone, then the hop."""
        for _ in range(n):
            assert self.t > 0 and all(c.born < self.t for c in self.chronons), "back past a chronon's birth"
            for c in self.chronons:                      # what each chronon carries of this tick
                while c.undo and c.undo[-1][0] == self.t - c.born:
                    rec = c.undo.pop()
                    c.root, c.died = rec[2], None
                    if len(rec) > 3:
                        c.pol = rec[3]
            while self.events and self.events[-1][0] >= self.t:
                self.events.pop()                        # the observer's log, kept in step
            self.t -= 1
            for c in self.alive:
                c.log.pop()
                c.root = self._hop(c.root, back=True)

    def bonds(self, frame: BondFrame) -> tuple[tuple[int, int], ...]:
        """Which pairs of the units handed in are bonded (run 2432): their summed roots add to a root of E8 or to zero,
        E8's own connection (the fuse meeting's <a, b> = -1 read as a bond). Answers by the units' indices."""
        assert frame.t == self.t
        sums = [sum((np.array(self.chronons[i].root, dtype=np.int64) for i in u), np.zeros(RANK, dtype=np.int64))
                for u in frame.units]
        out = []
        for a in range(len(sums)):
            for b in range(a + 1, len(sums)):
                if not sums[a].any() or not sums[b].any():
                    continue
                v = sums[a] + sums[b]
                if not v.any() or Root(int(x) for x in v) in e8.INDEX:
                    out.append((a, b))
        return tuple(out)

    # ------------------------------------------------------------------ what the machine hands the modem
    def bits(self, t0: int, n: int) -> dict[int, dict]:
        """The log of the window [t0, t0 + n): for every chronon its tag, birth, death, the ticks at which a meeting
        changed what it is, and at each tick of the window it lived through, its bit (None before birth and after
        death). Whole numbers and strings; no root, no link. A window not yet
        ticked is refused: the machine never runs for a reader."""
        assert n >= 1 and 0 <= t0 and t0 + n <= self.t, f"window [{t0}, {t0 + n}) not yet ticked (now {self.t})"
        out = {}
        for c in self.chronons:
            row = []
            for s in range(t0, t0 + n):
                k = s - c.born
                row.append(c.log[k] if 0 <= k < len(c.log) else None)
            turned = tuple(t for t, kind, ids, _ in self.events
                           if (kind == "fuse" and ids[0] == c.id) or (kind in ("reflect", "recoil") and c.id in ids))
            out[c.id] = {"tag": c.tag, "born": c.born, "died": c.died, "turned": turned, "bits": tuple(row)}
        return out
