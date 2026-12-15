"""The modem as one object, both ways: the only passage between the machine and an observer (run 2413; on E12's
tick since run 2416).

    machine -> modem      one bit a tick: each chronon's bit g = <w alpha, theta> and the link it went onto, its tag,
                          birth, death, starting place and the ticks a meeting changed it (machine.world.World.bits)
    modem   -> observer   the screen: 3 + 1 reals, the C4 that turns them, and labels (`read`); no whole vector of the
                          machine crosses
    observer -> modem     a mark: a look that reaches a meeting writes one, by the meeting's label (`mark`); kept in
                          `marks`, which only grows (run 2417). Nothing else: the user prepares, through `send`
    user    -> modem      labels and data: 'a proton, slot 2, the third triple, 5 steps apart' (`send`)
    modem   -> machine    roots (machine.world.World.add); where they are is the modem's places (modem.places)
    modem   -> machine    a meeting: the chronons at one place after a tick (a MeetFrame, physics.bus; the only way back)

Inside (`inside`, for us; an observer never calls it), the stages a window passes:
    demodulation   a chronon's bits -> its root: the rows theta^T G w^(s+1), one a tick, have rank 8 over any eight
                   ticks and tell all 240 roots apart over a day, so eight bits fix the root (between two meetings)
    dictionary     root -> its name (particles); a body's names are its labels
    modulation     a body's sum -> its steady part and the carriers of period 2, 3, 5 (modem.modulation)
    screen         a chronon's step g n_j laid on the four null links of the screen: n_i = (sqrt3/2; s_i/2) in
                   R^(3,1), s_i the tetrahedron's corners (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1); <n_i, n_j> = -1
                   (i != j), 0 (i = j): E12's link Gram. Its place is its place's point (modem.places, run 2428). The screen's
                   C4 is L, L n_j = n_(j-1): the next tick's link is L^-1 of this tick's. L is a Lorentz transformation
                   of order 4 that fixes time, is -1 on one axis of space and i on the plane across it (det -1 on
                   space: it has a hand).
The modem does not read the points as body, light or space: that is space-time's form, on the observer's side.
Which corner is which link fixes the axes of space and the sense of the hand: a frame, not physics.

Put in (config, switches): how `send` places a body (`modem_placement`: `apart` steps along the first link n_0).
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np

from physics import e8, particles
from physics.e8 import Root
from physics.machine import tick
from physics.modem import links as L
from physics.nuclei import seesaws as S
from physics.counts import RANK

_CORNERS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
SCREEN_LINKS = np.array([[math.sqrt(3) / 2, *(c / 2 for c in s)] for s in _CORNERS]).T   # columns n_i, rows (t, x, y, z)
_SHIFT = np.zeros((4, 4))
for _j in range(4):
    _SHIFT[(_j - 1) % 4, _j] = 1.0
SCREEN_TURN = SCREEN_LINKS @ _SHIFT @ np.linalg.inv(SCREEN_LINKS)   # the screen's C4: L n_j = n_(j-1)


def point(bits: tuple[int, ...]) -> np.ndarray:
    """Four bits on the four links -> a point of R^(3,1)."""
    return SCREEN_LINKS @ np.asarray(bits, dtype=float)


def _reals(v: Any) -> tuple:
    return tuple(_reals(x) for x in v) if np.ndim(v) > 1 else tuple(float(x) for x in v)


LABELS = ("electron", "positron", "neutrino", "antineutrino", "proton", "antiproton", "neutron", "antineutron")


class Modem:
    def __init__(self, machine: Any, places: Any = None) -> None:
        """The modem of a machine; its places (modem.places.Places over that machine) are where things are. Without
        places the modem can demodulate and name, but not send or read the screen."""
        self.machine = machine
        self.places = places
        assert places is None or places.world is machine
        self.marks: list[tuple[int, int, float]] = []      # (tick of the meeting, its number, the depth that read it)

    # ------------------------------------------------------------------ in from an observer: a mark
    def mark(self, label: str, depth: float) -> bool:
        """An observer that read a meeting writes a mark: the meeting's label as the screen gave it ('meeting k') and
        the observer's depth. The record only grows; a meeting already marked by that depth is not marked twice.
        Returns whether a mark was written."""
        k = int(label.removeprefix("meeting "))
        t = self.machine.events[k][0]
        if any(m[1] == k and m[2] == depth for m in self.marks):
            return False
        self.marks.append((t, k, float(depth)))
        return True

    def last_mark(self) -> int | None:
        """The tick of the latest meeting marked, or None."""
        return max((m[0] for m in self.marks), default=None)

    # ------------------------------------------------------------------ in: labels and data -> roots at places
    def send(self, label: str, tag: str, slot: int = 0, choice: int = 0, apart: int = 0) -> int:
        """Put a body into the machine by its name. `slot` picks one of the ten slots, `choice` one of the quark triples
        of a nucleon (nuclei.seesaws.quark_triples), `apart` how many steps along the first link it starts.
        Returns how many chronons went in. Only whole bodies: no naked quark is sent."""
        assert label in LABELS, f"the dictionary has no {label!r}; it sends {LABELS}"
        assert isinstance(slot, int) and isinstance(choice, int) and isinstance(apart, int)
        k = S.all_slots()[slot]
        base = label.removeprefix("anti")
        if base in ("proton", "neutron"):
            roots = list(S.quark_triples(k, base[0])[choice])
        else:
            roots = [{"electron": S.electron, "positron": lambda s: -Root(S.electron(s)), "neutrino": S.neutrino}[base](k)]
        if label.startswith("anti"):
            roots = [-Root(r) for r in roots]
        self.places.add(roots, at=(apart, 0, 0, 0), tag=tag)
        return len(roots)

    # ------------------------------------------------------------------ out: bits -> data and labels
    def read(self, t0: int, n: int) -> dict[str, Any]:
        """The screen over the window [t0, t0 + n): the screen's C4 (a 4 x 4 real table, 'turn'); for each body its
        labels (the names of its living chronons at the window's end), its step at each tick of the window (the sum
        of its living chronons' g n_j) and its place at the window's end (the mean place of its living chronons; ()
        when none lives); and each meeting in the window as its kind, the two bodies, the place and its label
        ('meeting k'). Reals and labels. Where a chronon is, is its place's point (modem.places)."""
        assert self.places is not None, "a modem without places has no screen"
        end = t0 + n
        hist = self.machine.bits(0, end)
        bodies: dict[str, dict[str, Any]] = {}
        for cid, c in hist.items():
            b = bodies.setdefault(c["tag"], {"labels": [], "points": np.zeros((n, 4)), "places": []})
            for s, g in enumerate(c["bits"]):
                if g is not None and s >= t0:
                    b["points"][s - t0] += g * SCREEN_LINKS[:, L.link(s, self.places.links)]
            if c["died"] is None or c["died"] >= end:
                if c["born"] < end:
                    b["labels"].append(self.name(cid, end))
                    b["places"].append(point(self.places.where(cid, end)))
        out = {tag: {"labels": tuple(sorted(b["labels"])), "points": _reals(b["points"]),
                     "place": _reals(np.mean(b["places"], axis=0)) if b["places"] else ()}
               for tag, b in sorted(bodies.items())}
        meets = []
        for k, (t, kind, ids, _) in enumerate(self.machine.events):
            if t0 < t <= end:                       # a meeting at tick t ends the step from t - 1: in the window
                meets.append((kind, self.machine.chronons[ids[0]].tag, self.machine.chronons[ids[1]].tag,
                              _reals(point(self.places.where(ids[0], t))), f"meeting {k}"))
        return {"turn": _reals(SCREEN_TURN), "bodies": out, "meetings": tuple(meets)}

    # ------------------------------------------------------------------ inside, for us
    def name(self, cid: int, t: int | None = None) -> str:
        """The dictionary's name of a chronon at tick t (now by default), from its demodulated root; '?' while fewer
        than eight of its bits since its last change are known."""
        r = self.demodulate(cid, t)
        return "?" if r is None else particles.particle(r).name

    def demodulate(self, cid: int, t: int | None = None) -> Root | None:
        """A chronon's root (in the frame of tick 0) at tick t, from its bits: solve theta^T G w^(s+1) a = g over the
        ticks since it was born or a meeting last changed it, up to a day of them. None while too few are known."""
        T = self.machine.t
        t = T if t is None else t
        c = self.machine.bits(0, T)[cid]
        s0 = max([c["born"]] + [u for u in c["turned"] if u <= t])
        last = T if c["died"] is None else c["died"]
        later = [u for u in c["turned"] if u > s0]
        s1 = min(s0 + tick.DAY, last, *(later or [T]))
        ticks = [s for s in range(s0, s1) if c["bits"][s] is not None]
        if not ticks:
            return None
        return _solve(ticks, [c["bits"][s] for s in ticks])

    def inside(self, t0: int, n: int) -> dict[str, Any]:
        """Every stage of the window, for us: each chronon's bits, its demodulated root and name at the window's end;
        each body's sum and that sum's steady part and carriers (modulation); and what `read` hands on."""
        from physics.modem import modulation
        end = t0 + n
        hist = self.machine.bits(0, end)
        chronons = {cid: {"tag": c["tag"], "bits": c["bits"][t0:], "root": self.demodulate(cid, end),
                          "name": self.name(cid, end)} for cid, c in hist.items()}
        sums: dict[str, list[int]] = {}
        for cid, c in hist.items():
            if (c["died"] is None or c["died"] >= end) and chronons[cid]["root"] is not None:
                acc = sums.setdefault(c["tag"], [0] * RANK)
                sums[c["tag"]] = [a + int(v) for a, v in zip(acc, chronons[cid]["root"])]
        carriers = {tag: {d: modulation.piece(tuple(v), d) for d in (1, 2, 3, 5)} for tag, v in sums.items()}
        return {"chronons": chronons, "sums": sums, "carriers": carriers, "read": self.read(t0, n),
                "links": SCREEN_LINKS, "turn": SCREEN_TURN}


def _row(s: int) -> np.ndarray:
    """The row of tick s: the bit of a root a (frame of tick 0) at tick s is theta^T G w^(s+1) a."""
    w = tick.tick_matrix()
    return np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64) @ np.linalg.matrix_power(w, s + 1)


def _solve(ticks: Any, bits: list[int]) -> Root | None:
    A = np.array([_row(s) for s in ticks], dtype=np.int64)
    g = np.array(bits, dtype=np.int64)
    if np.linalg.matrix_rank(A) < RANK:
        return None
    a = np.rint(np.linalg.lstsq(A.astype(float), g.astype(float), rcond=None)[0]).astype(np.int64)
    assert np.array_equal(A @ a, g), "the bits are not those of one lattice vector"
    return Root(int(v) for v in a)
