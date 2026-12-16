"""Places are the modem's (run 2428): a place moves by the summed bit of what is at it.

The machine (machine.chronon.Chronons) ticks the roots and logs each chronon's bit; it keeps no places. The modem keeps the
places: a projection folded from the machine's log (space is the modem's read model of the machine). A place is a set
of chronons at one point c of the four links; each tick, on link j = links.link(t) (the default order, modem.stack.links),

    c_j  ->  c_j + sum over the place's living chronons of g_i,      g_i = <w alpha_i, theta>,

and since bits are linear a place moves as its total root: what each chronon is inside (its T3, its Y, its colour) does
not move it apart from what shares its place. Places that land on one point after a tick merge: a meeting, handed to
the chronons (a MeetFrame), which applies its meeting rule if the merged place holds exactly two living chronons. A
place that merged stays where it merged, as a chronon that ended stays where it ended. A body added is one new place;
adding meets nothing. Every step is undone exactly (`unstep`).

Through the bus only (physics.bus): the places fold the chronons' TickFrames, hand it MeetFrames and keep who ended
from its EventFrames. Of the chronons they use adding roots (the modem's way in), the tick, the meeting, running back and
the clock; never a chronon, a root or a log.

Blocks (run 2431; `blocks='overlap'` or `'tiling'`, `level` K; off by default): a block of side 2^K on each of the four
links is a place. Everything in one block moves together that tick by the summed bit of all its living chronons,
keeping its offsets; level 0 is the point. The levels nest: a level-K block holds 2 x 2 blocks of level K - 1 on each
pair of links (`blocks_at`).
    overlap   places within 2^K - 1 steps on every link are one body, chained; bodies never leave
    tiling    the level-K tiling at tick t is offset by o_K(t) = 2^(K-1) ((t >> (K-1)) mod 2) on every link (Margolus
              at K = 1; a binary counter above, so zooming out 2 in space is zooming out 2 in time); what shares a tile
              this tick moves together
Put in: the side 2 and the alternation. Meetings stay at points.

A reflection parts (run 2446): when the chronons' meeting is a reflection (modem.screen.reflect, meeting 'reflect') the two
exchange a root and do not merge; they stay two places at the point where they met and each goes on by its own bits.
Otherwise the merge is config `place_merge` (run 2750): 'for ever' (the package's put-in: once merged, chronons share a
place for ever; one-way, it breaks T and CPT, CRY-NEW-514) or 'splits' (forced by the reversal, symmetric in the two):
two places alone at a point become one place (`join`) that moves by the summed bit, each of the two keeping its own
track out of sight; the merged place splits back into the two when it is alone at its point and both tracks are there
with it (each one's own move since the merge back to zero); three or more at a point pass. Splits and merges are read
from one state after the tick's moves, so the meeting at the boundary is its own inverse and Theta carries it to itself.

Light (run 2448). A place may carry a heading d, a null direction of the links: it is light and steps along d, not on
the tick's link. A reflection reverses a light's heading, d -> P d (links.parity: time kept, momentum negated). Under
the 'reflect' meeting two opposites (a, -a) radiate: they go on as two lights at the point where they met, headings e_j
and P e_j (j the link of the tick), back to back: e_j to the one the chronons lists first, the one positive now (run 2750;
until then the place added first took e_j, a label of bookkeeping). Radiation into two distinct headings tells a from
-a, so it breaks CP: the CP image of the meeting is the same pair with its members' roles exchanged.

Two moves on the same steps: the charge move c (sum of g u, signed, C-odd: what places where a place is and so who
meets whom) and the energy move `energy` (sum of g^2 u, C-even). Over a day sum g^2 = |P_30 a|^2 + 15 |P_2 a|^2 +
10 |P_3 a|^2 + 6 |P_5 a|^2: each clock weighted by its turns a day. A body (u = e_j) moves along the links' time; a light
along its heading, null.
"""
from __future__ import annotations

from fractions import Fraction

from dataclasses import dataclass, field
from typing import Sequence

from physics import config
from physics.bus import BondFrame, MeetFrame
from physics.modem.screen.chronons import Chronons
from physics.modem.stack import links as L
from physics.modem.screen import chronon_meetings as WM
from physics.modem.stack import bit_readings as BR


_E = tuple(tuple(int(k == j) for k in range(4)) for j in range(4))     # link j as a step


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
    heading: tuple | None = None          # a light's null direction on the links (run 2448); None for a body
    energy: list = field(default_factory=lambda: [0, 0, 0, 0])   # the energy move: sum of g^2 u (run 2448)
    held: tuple[int, ...] = ()            # a place made by a merge that splits: the two places it holds (run 2750)
    split_at: int | None = None           # the tick a merged place split back into the two it held
    spans: list = field(default_factory=list)   # [from, to or None, the place holding it] for each merge that splits


@dataclass
class Places:
    """The modem's places (module docstring). Each tick a place moves by its summed bit read as a step by `reading`,
    by default the ledger's reading of the bit (setting: bit_reading, run 2770: "whole", v = g; "cosine", h = g/2, a
    candidate ansatz; modem.stack.bit_readings)."""
    chronons: Chronons = field(default_factory=Chronons)
    places: list[Place] = field(default_factory=list)
    history: list[tuple[list[tuple[int, int, int]], list[tuple[int, int, int]], list[int]]] = field(default_factory=list)
    ended: dict[int, int] = field(default_factory=dict)          # chronon id -> the tick an EventFrame said it ended
    home: dict[int, int] = field(default_factory=dict)           # chronon id -> the place it was added at
    links: str = L.DEFAULT                                       # the link order (modem.stack.links; put in, run 2435)
    blocks: str | None = None                                    # None, 'overlap' or 'tiling' (run 2431)
    level: int = 1                                               # K: blocks of side 2^K
    reading: str = field(default_factory=lambda: config.get("bit_reading"))   # the bit as a step (setting, run 2770)

    @property
    def t(self) -> int:
        return self.chronons.t

    def add(self, roots: Sequence[Sequence[int]], at: Sequence[int] = (0, 0, 0, 0), tag: str = "",
            heading: int | Sequence | None = None) -> int:
        """A body, its roots in the frame of tick 0, as one new place at `at`; returns the place's id. With a heading
        (a link j, or a null direction on the links) the place is light: it moves along that direction (run 2448)."""
        assert len(at) == 4
        ids = self.chronons.add(roots, tag=tag)
        c = [v if isinstance(v, Fraction) else int(v) for v in at]
        if heading is not None and not isinstance(heading, (tuple, list)):
            heading = L.heading(int(heading))
        p = Place(len(self.places), c, list(ids), tag, self.t, [tuple(c)],
                  heading=None if heading is None else tuple(Fraction(x) for x in heading))
        self.places.append(p)
        for i in ids:
            self.home[i] = p.id
        return p.id

    def separation(self, i: int, j: int) -> tuple:
        """The separation of two places on the four links, c_i - c_j."""
        return tuple(x - y for x, y in zip(self.places[i].c, self.places[j].c))

    def alive(self, p: Place) -> list[int]:
        return [i for i in p.members if i not in self.ended]

    @property
    def live(self) -> list[Place]:
        """Places that have not merged into another, have not split, and still hold a living chronon."""
        return [p for p in self.places if p.merged_into is None and p.split_at is None and self.alive(p)]

    def join(self, a: int, b: int, at: Sequence[int] | None = None) -> int:
        """Two places become one (the merge that splits, run 2750): a new place at `at` (a's point by default) holding
        both chronon sets; a and b stay as its two tracks, each moving by its own bits out of sight. Returns its id."""
        pa, pb = self.places[a], self.places[b]
        c = list(pa.c if at is None else at)
        m = Place(len(self.places), c, pa.members + pb.members, "", self.t, [tuple(c)], held=(a, b))
        self.places.append(m)
        for q in (pa, pb):
            q.merged_into, q.merged_at = m.id, self.t
            q.spans.append([self.t, None, m.id])
        return m.id

    def _part(self, m: Place) -> None:
        """A merged place splits back into the two it held, at its point (run 2750)."""
        m.split_at = self.t
        for k in m.held:
            q = self.places[k]
            q.merged_into = q.merged_at = None
            q.spans[-1][1] = self.t

    def _unpart(self, m: Place) -> None:
        for k in m.held:
            q = self.places[k]
            q.spans[-1][1] = None
            q.merged_into, q.merged_at = m.id, q.spans[-1][0]
        m.split_at = None

    def _unjoin(self, mid: int) -> None:
        m = self.places.pop()
        assert m.id == mid
        for k in m.held:
            q = self.places[k]
            q.spans.pop()
            q.merged_into = q.merged_at = None

    def _moves(self, p: Place, splits: bool) -> bool:
        """Whether a place moves this tick: a shown place; under the merge that splits also each held track."""
        if p.split_at is not None:
            return False
        return p.merged_into is None or splits

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            j = L.link(self.t, self.links)
            splits = config.get('place_merge') == 'splits'
            moving = [(p, self.alive(p)) for p in self.places if self._moves(p, splits)]
            together = [u for u, _ in self.bodies()] if self.blocks else [[p] for p, _ in moving]
            frame = self.chronons.tick()
            bit = dict(frame.bits)
            group_bit = {}
            for grp in together:
                gsum = sum(bit[i] for q in grp for i in self.alive(q))
                for q in grp:
                    group_bit[q.id] = gsum
            moves = []
            for p, ids in moving:
                g = group_bit[p.id] if p.id in group_bit else sum(bit[i] for i in ids)
                d = p.heading if p.heading is not None else _E[j]        # a light along its heading, a body on link j
                if self.reading == "whole":
                    e = sum(bit[i] * bit[i] for i in ids)                 # the place's squared bits: C-even
                else:                                                     # the bit read as a step (run 2768)
                    g = BR.velocity(g, self.reading)
                    e = sum(BR.velocity(bit[i], self.reading) ** 2 for i in ids)
                step = tuple(g * x for x in d)
                estep = tuple(e * x for x in d)
                for k in range(4):
                    if step[k]:
                        p.c[k] += step[k]
                    if estep[k]:
                        p.energy[k] += estep[k]
                p.path.append(tuple(p.c))
                moves.append((p.id, step, estep))
            at: dict[tuple[int, ...], list[Place]] = {}
            for p, ids in moving:
                if ids and p.merged_into is None:
                    at.setdefault(tuple(p.c), []).append(p)
            merges, died, turned, joins = [], [], [], []
            found = config.get('meeting_rules') == 'found'
            for ps in at.values():
                if splits and not found:
                    self._meet_splitting(ps, j, joins, died, turned)
                    continue
                if len(ps) < 2:
                    continue
                if found:
                    # the found rule (run 2731): a meeting is read, not merged; the places go on by their own bits.
                    # A fusion by the bracket (run 2743) ends the one the sum leaves behind
                    ev = WM.meet(self.chronons, MeetFrame(self.t, tuple(i for q in ps for i in self.alive(q))))
                    if ev is not None:
                        died += ev.died
                    continue
                keep, mine = ps[0], []
                for other in ps[1:]:
                    mine.append((keep.id, other.id, len(other.members)))
                    keep.members += other.members
                    other.merged_into, other.merged_at = keep.id, self.t
                ev = WM.meet(self.chronons, MeetFrame(self.t, tuple(self.alive(keep))))
                if ev is not None and ev.kind in ("reflect", "recoil", "radiate"):
                    # the two go on as two places at the point where they met (run 2446). A reflection reverses a
                    # light's heading; two opposites radiate as two lights back to back, e_j and P e_j (run 2448)
                    for keep_id, other_id, k in reversed(mine):
                        self.places[keep_id].members = self.places[keep_id].members[:-k]
                        self.places[other_id].merged_into = self.places[other_id].merged_at = None
                    two = [keep] + [self.places[o] for _, o, _ in mine]
                    self._turn(ev, two, j, turned)
                    continue
                merges += mine
                if ev is not None:
                    died += ev.died
            for i in died:
                self.ended[i] = self.t
            self.history.append((moves, merges, died, turned, joins))

    def _meet_splitting(self, ps: list[Place], j: int, joins: list, died: list, turned: list) -> None:
        """The meeting at one point under the merge that splits (run 2750). One merged place alone at its point with
        both its tracks there: it splits. Exactly two places: the chronons' meeting, and if that leaves them as they are
        (or ends them), they merge, each keeping its track. Three or more pass. Splits and merges are read from the
        same state after the tick's moves, so the step at the boundary is its own inverse."""
        if len(ps) == 1:
            m = ps[0]
            if m.held and all(self.places[k].c == m.c for k in m.held):
                self._part(m)
                joins.append(("split", m.id))
            return
        if len(ps) != 2:
            return
        ev = WM.meet(self.chronons, MeetFrame(self.t, tuple(i for q in ps for i in self.alive(q))))
        if ev is not None and ev.kind in ("reflect", "recoil", "radiate"):
            self._turn(ev, ps, j, turned)
            return
        joins.append(("merge", self.join(ps[0].id, ps[1].id)))
        if ev is not None:
            died += ev.died

    def _turn(self, ev, two: list[Place], j: int, turned: list) -> None:
        for q, new in zip(two, self._headings_after(ev.kind, two, j, ev.ids)):
            if new != q.heading:
                turned.append((q.id, q.heading))
                q.heading = new

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            moves, merges, died, turned, joins = self.history.pop()
            for kind, mid in reversed(joins):
                if kind == "split":
                    self._unpart(self.places[mid])
                else:
                    self._unjoin(mid)
            for pid, old in reversed(turned):
                self.places[pid].heading = old
            for i in died:
                del self.ended[i]
            for keep, other, k in reversed(merges):
                self.places[keep].members = self.places[keep].members[:-k]
                self.places[other].merged_into = self.places[other].merged_at = None
            self.chronons.unstep(1)
            for pid, step, estep in moves:
                p = self.places[pid]
                for k in range(4):
                    if step[k]:
                        p.c[k] -= step[k]
                    if estep[k]:
                        p.energy[k] -= estep[k]
                p.path.pop()

    @staticmethod
    def _headings_after(kind: str, two: list, j: int, ids: tuple[int, ...] = ()) -> list:
        """A reflection reverses each light's heading (parity); bodies keep none. Radiation: e_j to the place of the
        chronon the chronons lists first (the one positive now, machine.chronon), P e_j to the other: read from the roots,
        never from the order the places were added (run 2750; it was, CRY-NEW-514)."""
        if kind == "radiate":
            first = ids[0]
            return [L.heading(j) if first in q.members else L.parity(L.heading(j)) for q in two]
        return [None if q.heading is None else L.parity(q.heading) for q in two]

    def offset(self, k: int, t: int | None = None) -> int:
        """The offset of the level-k tiling at tick t (now by default): 2^(k-1) ((t >> (k-1)) mod 2); 0 at level 0."""
        t = self.t if t is None else t
        return 0 if k == 0 else (1 << (k - 1)) * ((t >> (k - 1)) & 1)

    def blocks_at(self, k: int, how: str | None = None) -> list[list[Place]]:
        """The live places grouped into the bodies of level k now ('overlap': chained within 2^k - 1 steps on every
        link; 'tiling': one tile of the level-k tiling of this tick). Level 0: each point."""
        how = how or self.blocks or "tiling"
        live = sorted(self.live, key=lambda p: p.id)
        side = 1 << k
        if how == "tiling" or k == 0:
            o = self.offset(k)
            tiles: dict[tuple[int, ...], list[Place]] = {}
            for p in live:
                tiles.setdefault(tuple((v - o) // side for v in p.c), []).append(p)
            return list(tiles.values())
        parent = {p.id: p.id for p in live}

        def root(i: int) -> int:
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        for a in range(len(live)):
            for b in range(a + 1, len(live)):
                if max(abs(x - y) for x, y in zip(live[a].c, live[b].c)) <= side - 1:
                    parent[root(live[a].id)] = root(live[b].id)
        groups: dict[int, list[Place]] = {}
        for p in live:
            groups.setdefault(root(p.id), []).append(p)
        return list(groups.values())

    def bodies(self) -> list[tuple[list[Place], list]]:
        """The bodies now (run 2432): units start as the live places; at each level k = 1 .. K the units sharing a
        level-k block are handed to the machine (a BondFrame), and the bonded ones, chained, become one unit. Returns
        each top unit's places and its tree (a place id at the bottom, a list of the units it joined above)."""
        units: list[tuple[list[Place], object]] = [([p], p.id) for p in sorted(self.live, key=lambda p: p.id)]
        for k in range(1, self.level + 1):
            side = 1 << k
            if self.blocks == "tiling":
                o = self.offset(k)
                cand: dict[tuple[int, ...], list[int]] = {}
                for i, (ps, _) in enumerate(units):
                    cand.setdefault(tuple((v - o) // side for v in ps[0].c), []).append(i)
                groups = list(cand.values())
            else:
                parent = list(range(len(units)))

                def root(i: int) -> int:
                    while parent[i] != i:
                        parent[i] = parent[parent[i]]
                        i = parent[i]
                    return i
                lim = side - 1
                for a in range(len(units)):
                    ua = units[a][0]
                    ra = root(a)
                    for b in range(a + 1, len(units)):
                        rb = root(b)
                        if ra == rb:
                            continue
                        hit = False
                        for p in ua:
                            pc = p.c
                            for q in units[b][0]:
                                qc = q.c
                                if (abs(pc[0] - qc[0]) <= lim and abs(pc[1] - qc[1]) <= lim
                                        and abs(pc[2] - qc[2]) <= lim and abs(pc[3] - qc[3]) <= lim):
                                    hit = True
                                    break
                            if hit:
                                break
                        if hit:
                            parent[ra] = rb
                            ra = rb
                byroot: dict[int, list[int]] = {}
                for i in range(len(units)):
                    byroot.setdefault(root(i), []).append(i)
                groups = list(byroot.values())
            link = list(range(len(units)))

            def top(i: int) -> int:
                while link[i] != i:
                    link[i] = link[link[i]]
                    i = link[i]
                return i
            for g in groups:
                if len(g) < 2:
                    continue
                frame = BondFrame(self.t, tuple(tuple(i for q in units[u][0] for i in self.alive(q)) for u in g))
                for a, b in self.chronons.bonds(frame):
                    link[top(g[a])] = top(g[b])
            merged: dict[int, list[int]] = {}
            for i in range(len(units)):
                merged.setdefault(top(i), []).append(i)
            units = [([p for i in m for p in units[i][0]], units[m[0]][1] if len(m) == 1 else [units[i][1] for i in m])
                     for m in merged.values()]
        return units

    def nesting(self, top: int | None = None) -> list:
        """The bodies now as a tree, from the top level down to points: each body a list of its level-(k - 1) bodies,
        a point a place id."""
        top = self.level if top is None else top

        def build(k: int, places: list[Place]):
            if k == 0:
                return [p.id for p in places]
            ids = {p.id for p in places}
            return [build(k - 1, [q for q in g if q.id in ids]) for g in self.blocks_at(k - 1)
                    if any(q.id in ids for q in g)]
        return [build(top, g) for g in self.blocks_at(top)]

    # ------------------------------------------------------------------ where things are
    def place_of(self, chronon: int, t: int | None = None) -> Place:
        """The place a chronon is at, at tick t (now by default): the place it was added at, followed through the
        merges that happened by tick t."""
        t = self.t if t is None else t
        p = self.places[self.home[chronon]]
        while True:
            nxt = next((m for t0, t1, m in p.spans if t0 <= t and (t1 is None or t < t1)), None)
            if nxt is None and not p.spans and p.merged_into is not None and p.merged_at <= t:
                nxt = p.merged_into
            if nxt is None:
                return p
            p = self.places[nxt]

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
