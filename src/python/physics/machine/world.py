"""The world on E12's tick: the machine ticks, the modem passes one bit onto one link, meetings are the only way back
(run 2416).

E12 is E8 plus the four null links (CRY-1656: every vector of E12 is one of E8 plus one whole combination of the
links). A chronon is a root alpha of E8 (what it is). Where it is belongs to the modem (modem.places, run 2428): the
world keeps no places. The tick is E12's own (CRY-1057, Lean: T_j = s_(beta_j) s8 s7 s6 s1 s5 s3 s2 s4, an isometry of E8 + L4):

    T_j (alpha, c) = (w alpha, c + g n_j),        g = <w alpha, theta>   (the bit: -2, -1, 0, 1, 2 on 1, 56, 126, 56, 1)

    machine     alpha -> w alpha                    (E8's tick; nothing of the links)
    modem       the bit g, and only it, crosses: one step along link j
    space-time  the place c (a point of the complement of E8, spanned exactly by the four links)

On an empty tick (g = 0) a chronon stays where it is. Which link a tick's bit is laid on is the modem's (modem.links,
run 2435): the world sends bits only.

The way back is a meeting: the modem finds chronons at one place after a tick and hands them in (a MeetFrame, physics.bus);
exactly two meet, more pass. A meeting is an event of the tick, as on the plate. A put-in, `world_meeting`:
    'annihilate'   exact opposites, a = -b, leave the world together (both kept, with the tick, among the dead)
    'fuse'         as 'annihilate', and two whose roots add up to a root of one wave only (<a, b> = -1, the sum in one
                   of the tick's three clocks; the plate's rule, CRY-973) become one: the first takes the sum, the other
                   goes to the empty place and meets nothing more
Under 'reflect' and 'recoil' two opposites radiate (run 2448): nothing changes in the machine; the event lists first the
one positive now (run 2750, `_positive`), from which the modem deals the lights' headings. Annihilation and fusion are
one-way (put in, config world_meeting; their CPT breaks: tests/machine/test_cpt_sweep). Both are kept with what they
were, so every step can be undone exactly (`unstep`): the machine runs both ways. What a
meeting changed is carried by the chronons that met (run 2726): each keeps, on its own stack `undo`, its age at the
meeting (ticks since its birth), the partner's id and its root before; a step back pops, from every chronon, what was
pushed at its present age. The world's `events` is the observer's log: written by a meeting, trimmed by a step back,
never read to undo.

Until run 2428 the world kept a place for each chronon and moved it by the chronon's own bit (each of E8's parts carrying
its own shard of space-time); that reading was retired: a QQQ proton parted by its quarks' T3, which no observer sees.

Every tick the world writes each living chronon's bit into its log (a TickFrame, physics.bus); `bits` hands
that log to the modem.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

import numpy as np

from physics import config, e8
from physics.bus import BondFrame, EventFrame, MeetFrame, TickFrame
from physics.e8 import Root
from physics.machine import tick
from physics.counts import RANK

MEETINGS = ("annihilate", "fuse", "reflect", "recoil")


@dataclass
class Chronon:
    root: Root                     # what it is now
    tag: str                       # the body it was added as
    born: int                      # the tick it was added
    id: int                        # its number in the world, never reused
    died: int | None = None        # the tick it left (annihilated, or went to the empty place in a fusion)
    log: list[int] = field(default_factory=list)   # its bit for each tick it lived through
    undo: list[tuple] = field(default_factory=list)   # each meeting it was in: (its age, partner, root before[, pol before])
    pol: Root | None = None        # under the found rule (run 2731): a light's polarisation, the pair's root in the tick-0 frame


@dataclass
class World:
    meeting: str = "annihilate"
    order: tuple[int, ...] = tick.STANDARD_ORDER
    t: int = 0
    chronons: list[Chronon] = field(default_factory=list)
    events: list[tuple] = field(default_factory=list)          # the observer's log: (tick, kind, ids, roots before)

    def __post_init__(self) -> None:
        assert self.meeting in MEETINGS
        self.w = tick.tick_matrix(self.order)
        self.w_inv = np.round(np.linalg.inv(self.w)).astype(np.int64)
        assert np.array_equal(self.w @ self.w_inv, np.eye(RANK, dtype=np.int64))
        self._theta = np.array(e8.THETA, dtype=np.int64)
        self._G = np.array(e8.CARTAN, dtype=np.int64)
        # The tick permutes the 240 roots (eight rings of thirty): a chronon walks its ring, its bit is a function on
        # the ring. The tables are that structure (run 2445); the matrix stays the rule for anything off them.
        R = np.array(e8.ROOTS, dtype=np.int64)
        wR, wiR = R @ self.w.T, R @ self.w_inv.T
        bits = wR @ self._G @ self._theta
        roots = [Root(r) for r in e8.ROOTS]
        self._next = {r: Root(v) for r, v in zip(roots, wR)}
        self._prev = {r: Root(v) for r, v in zip(roots, wiR)}
        self._bitof = {r: int(b) for r, b in zip(roots, bits)}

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
        which link a bit is laid on is the modem's (modem.links)."""
        bits = []
        for c in self.alive:
            g = self.bit(c.root)
            c.log.append(g)
            bits.append((c.id, g))
            c.root = self._hop(c.root)
        self.t += 1
        return TickFrame(self.t, tuple(bits))

    def unstep(self, n: int = 1) -> None:
        """One tick back, exactly: the meetings of this tick undone, then the hop."""
        for _ in range(n):
            assert self.t > 0 and all(c.born < self.t for c in self.chronons), "back past a chronon's birth"
            for c in self.chronons:                      # what each chronon carries of its meetings at this tick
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

    def meet(self, frame: MeetFrame) -> EventFrame | None:
        """A meeting handed in by the modem: the chronons at one place after this tick. Returns what
        it did, by ids (no root crosses), or None."""
        assert frame.t == self.t
        return self._meet_two([self.chronons[i] for i in frame.ids if self.chronons[i].died is None])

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

    def _met(self, kind: str, a: Chronon, b: Chronon) -> None:
        """A meeting of a and b, before it changes them: each carries its age, the partner and its root before; the
        observer's log gets the event."""
        a.undo.append((self.t - a.born, b.id, a.root))
        b.undo.append((self.t - b.born, a.id, b.root))
        self.events.append((self.t, kind, (a.id, b.id), (a.root, b.root)))

    def _meet_found(self, cs: list[Chronon]) -> EventFrame | None:
        """The found meeting (runs 2725 to 2728, machine.photon.meet; run 2731), exactly two at one place:
            both bare, b = -a:   the two lights, roots w^t (e u2) and w^t (-e u2), polarisations a0 and -a0 (tick-0 frame),
                                 e = the plate's sign of a0 (machine.signs); event 'light', nothing ends;
            two lights shown opposite, polarisations opposite, the first's move the sign of its polarisation: the pair
                                 back, event 'pair';
            anything else passes. Each keeps on its stack its root and polarisation before, so a step back undoes it."""
        if len(cs) != 2:
            return None
        from physics.machine import plate as E
        a, b = cs
        ia, ib = e8.INDEX.get(a.root), e8.INDEX.get(b.root)
        if ia is None or ib is None or a.root != -b.root:
            return None
        a0 = int(E.at_tick_zero(int(ia), self.t))
        w = E.TICK_POW[self.t % tick.DAY]
        if a.pol is None and b.pol is None:
            e = int(E._SIGN[a0])
            up = E.U2POS if e > 0 else E.U2NEG
            self._met_found("light", a, b)
            a.pol, b.pol = Root(e8.ROOTS[a0]), Root(e8.ROOTS[int(E.NEG[a0])])
            a.root, b.root = Root(e8.ROOTS[int(w[up])]), Root(e8.ROOTS[int(w[E.NEG[up]])])
            return EventFrame(self.t, "light", (a.id, b.id), ())
        if a.pol is not None and b.pol is not None and a.pol == -b.pol and a0 in (E.U2POS, E.U2NEG):
            pa = int(e8.INDEX[a.pol])
            if (1 if a0 == E.U2POS else -1) == int(E._SIGN[pa]):
                self._met_found("pair", a, b)
                a.root, b.root = Root(e8.ROOTS[int(w[pa])]), Root(e8.ROOTS[int(w[E.NEG[pa]])])
                a.pol = b.pol = None
                return EventFrame(self.t, "pair", (a.id, b.id), ())
        return None

    def _met_found(self, kind: str, a: Chronon, b: Chronon) -> None:
        a.undo.append((self.t - a.born, b.id, a.root, a.pol))
        b.undo.append((self.t - b.born, a.id, b.root, b.pol))
        self.events.append((self.t, kind, (a.id, b.id), (a.root, b.root)))

    def _meet_two(self, cs: list[Chronon]) -> EventFrame | None:
        if config.get('meeting_rules') == 'found':
            return self._meet_found(cs)
        if len(cs) == 2:
            a, b = cs
            if a.root == -b.root and self.meeting in ("reflect", "recoil"):
                # opposites radiate (run 2448): both go on, unchanged, as two lights; the modem gives the headings.
                # The event lists first the one positive now (run 2750): which light is which is read from the roots,
                # not from the order the modem handed them in
                if not _positive(a.root):
                    a, b = b, a
                self._met("radiate", a, b)
                return EventFrame(self.t, "radiate", (a.id, b.id), ())
            if a.root == -b.root:
                self._met("annihilate", a, b)
                a.died = b.died = self.t
                return EventFrame(self.t, "annihilate", (a.id, b.id), (a.id, b.id))
            if self.meeting == "fuse" and a.root @ b.root == -1 and _one_wave(a.root + b.root):
                self._met("fuse", a, b)
                a.root, b.died = a.root + b.root, self.t
                return EventFrame(self.t, "fuse", (a.id, b.id), (b.id,))
            if self.meeting == "recoil":
                # energy and momentum kept (run 2449): the one hand-over that keeps both sides of the pair's seesaw;
                # a recoil when it moves energy between the two, a reflection when it does not
                from physics.machine import reflect
                ways = reflect.seesaw_kept(a.root, b.root)
                if len(ways) == 1:
                    _, a2, b2 = ways[0]
                    kind = "recoil" if reflect.sides(a2) != reflect.sides(a.root) else "reflect"
                    self._met(kind, a, b)
                    a.root, b.root = a2, b2
                    return EventFrame(self.t, kind, (a.id, b.id), ())
            if self.meeting == "reflect":
                from physics.machine import reflect
                ways = reflect.elastic(a.root, b.root)
                if len(ways) == 1:                 # one elastic hand-over: no choice to make (run 2446)
                    _, a2, b2 = ways[0]
                    self._met("reflect", a, b)
                    a.root, b.root = a2, b2
                    return EventFrame(self.t, "reflect", (a.id, b.id), ())
        return None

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

    def meetings(self, t0: int, n: int) -> tuple[tuple[int, str, tuple[str, str]], ...]:
        """The meetings of the window: (tick, kind, the two tags)."""
        return tuple((t, kind, tuple(self.chronons[i].tag for i in ids))
                     for t, kind, ids, _ in self.events if t0 <= t < t0 + n)


def _one_wave(r: Root) -> bool:
    """A root of one wave only: it lies in one of the tick's three clocks (periods 2, 3, 5; CRY-973)."""
    from physics.machine import plate
    i = e8.INDEX.get(r)
    return i is not None and int(plate.PURE[i]) > 0


def _positive(r: Root) -> bool:
    """r is in the positive system the tick fixes (run 2750; machine.signs): height <r, rho> = the sum of its
    coefficients on the simple roots above zero. The tick's eight reflections fix the simple roots up to one sign for
    all of them, and the hop g = <w a, theta> reads theta, the highest root of exactly one of the two systems: of a and
    -a exactly one is positive, with no label and no listing order read."""
    return sum(int(v) for v in r) > 0
