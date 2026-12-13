"""The modem as one object, both ways: the only passage between the machine and an observer (run 2413).

    machine -> modem      bits only: each chronon's four bits a tick, g_s(C4^i a) = <W^s C4^i a, theta>, its tag, its
                          birth and death (machine.world.World.bits)
    modem   -> observer   the screen: 3 + 1 reals and the C4 that turns them, and labels (`read`); no whole vector of
                          the machine crosses
    observer -> modem     labels and data: 'a proton, slot 2, the third triple, 5 edges apart' (`send`)
    modem   -> machine    roots on holons (machine.world.World.add)

Inside (`inside`, for us; an observer never calls it), the stages a window passes:
    demodulation   a chronon's bits -> its root: the rows theta^T G W^s C4^i over its first ticks have rank 8, so the
                   bits fix the root exactly (checked on every root in the tests)
    dictionary     root -> its name (particles); a body's names are its labels
    modulation     a body's sum -> its steady part and the carriers of period 2, 3, 5 (modem.modulation)
    screen         a body's four bits a tick summed over its living chronons, g_i, laid on the four null links of the
                   screen: x = sum_i g_i n_i in R^(3,1), n_i = (sqrt3/2; s_i/2), s_i the tetrahedron's corners
                   (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1); <n_i, n_j> = -1 (i != j), 0 (i = j): E12's link Gram.
                   Summed over ticks since tick 0, its place. The screen's C4 is the turn of four seen there: turning
                   a chronon by C4 shifts its four bits by one, so x -> L x with L n_j = n_(j-1). L is a Lorentz
                   transformation of order 4 that fixes time, is -1 on one axis of space and i on the plane across it
                   (det -1 on space: it has a hand). Turned four of the machine (eigenvalues 1, i, -1, -i) -> the screen;
                   the four the turn fixes never reaches it (theta is orthogonal to it).
The modem does not read the points as body, light or space: that is space-time's form, on the observer's side.
Which corner is which link fixes the axes of space and the sense of the hand: a frame, not physics.

Put in (config, switches): how `send` places a body (`modem_placement`: `apart` edges along theta from the origin).
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np

from physics import e8, particles
from physics.e8 import Root
from physics.machine import tick
from physics.nuclei import seesaws as S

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
    def __init__(self, machine: Any) -> None:
        self.machine = machine
        self._names: dict[int, str] = {}

    # ------------------------------------------------------------------ in: labels and data -> roots on holons
    def send(self, label: str, tag: str, slot: int = 0, choice: int = 0, apart: int = 0) -> int:
        """Put a body into the machine by its name. `slot` picks one of the ten slots, `choice` one of the quark triples
        of a nucleon (nuclei.seesaws.quark_triples), `apart` how many edges from the origin it starts (along theta).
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
        at = tuple(apart * v for v in e8.THETA)
        self.machine.add(roots, at=at, tag=tag)
        return len(roots)

    # ------------------------------------------------------------------ out: bits -> data and labels
    def read(self, t0: int, n: int) -> dict[str, Any]:
        """The screen over the window [t0, t0 + n): the screen's C4 (a 4 x 4 real table, 'turn'); for each body its
        labels (the names of its living chronons at the window's end), its point in R^(3,1) at each tick of the window
        and its place (the sum of its points since tick 0); and each annihilation in the window as the two bodies and
        the place where it happened. Reals and labels only."""
        end = t0 + n
        hist = self.machine.bits(0, end)
        bodies: dict[str, dict[str, Any]] = {}
        deaths: dict[tuple[int, str], np.ndarray] = {}
        for cid, c in hist.items():
            b = bodies.setdefault(c["tag"], {"labels": [], "points": np.zeros((n, 4)), "place": np.zeros(4)})
            if c["alive"][end - 1]:
                b["labels"].append(self.name(cid))
            here = np.zeros(4)
            for s, (row, alive) in enumerate(zip(c["bits"], c["alive"])):
                if alive:
                    x = point(row)
                    here += x
                    if s >= t0:
                        b["points"][s - t0] += x
            b["place"] += here
            if c["died"] is not None and t0 <= c["died"] < end:
                deaths.setdefault((c["died"], c["tag"]), here)
        out = {tag: {"labels": tuple(sorted(b["labels"])), "points": _reals(b["points"]), "place": _reals(b["place"])}
               for tag, b in sorted(bodies.items())}
        ann = tuple((a, b, _reals(deaths[(t, a)])) for (t, _, a, b) in self.machine.annihilations if t0 <= t < end)
        return {"turn": _reals(SCREEN_TURN), "bodies": out, "annihilations": ann}

    # ------------------------------------------------------------------ inside, for us
    def name(self, cid: int) -> str:
        """The dictionary's name of a chronon, from its demodulated root."""
        if cid not in self._names:
            r = self.demodulate(cid)
            self._names[cid] = "?" if r is None else particles.particle(r).name
        return self._names[cid]

    def demodulate(self, cid: int) -> Root | None:
        """A chronon's root from its bits: solve rows theta^T G W^s C4^i . a = g over its first ticks (up to a day).
        None while too few ticks are known to fix it."""
        c = self.machine.bits(0, self.machine.t)[cid]
        s0 = c["born"]
        s1 = min(s0 + tick.DAY, self.machine.t)
        if s1 <= s0:
            return None
        return _solve(range(s0, s1), [c["bits"][s] for s in range(s0, s1)])

    def inside(self, t0: int, n: int) -> dict[str, Any]:
        """Every stage of the window, for us: each chronon's bits, its demodulated root, its name; each body's sum and
        that sum's steady part and carriers (modulation); and what `read` hands on."""
        from physics.modem import modulation
        hist = self.machine.bits(0, t0 + n)
        chronons = {cid: {"tag": c["tag"], "bits": c["bits"][t0:], "root": self.demodulate(cid), "name": self.name(cid)}
                    for cid, c in hist.items()}
        sums: dict[str, list[int]] = {}
        for cid, c in hist.items():
            if c["alive"][-1] and chronons[cid]["root"] is not None:
                acc = sums.setdefault(c["tag"], [0] * 8)
                sums[c["tag"]] = [a + int(v) for a, v in zip(acc, chronons[cid]["root"])]
        carriers = {tag: {d: modulation.piece(tuple(v), d) for d in (1, 2, 3, 5)} for tag, v in sums.items()}
        return {"chronons": chronons, "sums": sums, "carriers": carriers, "read": self.read(t0, n),
                "links": SCREEN_LINKS, "turn": SCREEN_TURN}


def _rows(s: int) -> list[np.ndarray]:
    W = tick.tick_matrix()
    P = np.linalg.matrix_power(W, s)
    c4 = tick.turn_of_four()
    theta = np.array(e8.THETA, dtype=np.int64)
    G = np.array(e8.CARTAN, dtype=np.int64)
    out, M = [], np.eye(8, dtype=np.int64)
    for _ in range(4):
        out.append(theta @ G @ P @ M)
        M = c4 @ M
    return out


def _solve(ticks: Any, bits: list[tuple[int, ...]]) -> Root | None:
    A = np.array([row for s in ticks for row in _rows(s)], dtype=np.int64)
    g = np.array([b for row in bits for b in row], dtype=np.int64)
    if np.linalg.matrix_rank(A) < 8:
        return None
    a = np.rint(np.linalg.lstsq(A.astype(float), g.astype(float), rcond=None)[0]).astype(np.int64)
    assert np.array_equal(A @ a, g), "the bits are not those of one lattice vector"
    return Root(int(v) for v in a)
