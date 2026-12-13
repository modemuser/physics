"""The modem as one object, both ways: the only passage between the machine and an observer (run 2413).

    machine -> modem      bits only: each chronon's four bits a tick, g_s(C4^i a) = <W^s C4^i a, theta>, its tag, its
                          birth and death (machine.world.World.bits)
    modem   -> observer   data and labels only: whole numbers, fractions, tuples of them, strings (`read`)
    observer -> modem     labels and data: 'a proton, slot 2, the third triple, 5 edges apart' (`send`)
    modem   -> machine    roots on holons (machine.world.World.add)

Inside (`inside`, for us; an observer never calls it), the stages a window passes:
    demodulation   a chronon's bits -> its root: the rows theta^T G W^s C4^i over its first ticks have rank 8, so the
                   bits fix the root exactly (checked on every root in the tests)
    dictionary     root -> its name (particles); a body's names are its labels
    modulation     a body's sum -> its steady part and the carriers of period 2, 3, 5 (modem.modulation)
    screen         a body's four bits a tick summed over its living chronons: its link vector at that tick; summed
                   over ticks since tick 0, its place on the four links
The modem does not read the link vectors as body, light or space: that is space-time's form, on the observer's side.

Put in (config, switches): how `send` places a body (`modem_placement`: `apart` edges along theta from the origin).
"""
from __future__ import annotations

from collections import Counter
from typing import Any

import numpy as np

from physics import e8, particles
from physics.e8 import Root
from physics.machine import tick
from physics.nuclei import seesaws as S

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
        """What an observer may know of the window [t0, t0 + n): for each body its labels, how many of its chronons live
        at the window's end, its link vector at each tick and its place on the four links at the window's end; and the
        annihilations in the window. Plain data and strings only."""
        end = t0 + n
        history = self.machine.bits(0, end)
        bodies: dict[str, dict[str, Any]] = {}
        for cid, c in history.items():
            b = bodies.setdefault(c["tag"], {"labels": Counter(), "alive": 0, "links": [(0, 0, 0, 0)] * n,
                                            "place": (0, 0, 0, 0)})
            if c["alive"][end - 1]:
                b["alive"] += 1
                b["labels"][self.name(cid)] += 1
            live = [row if a else (0, 0, 0, 0) for row, a in zip(c["bits"], c["alive"])]
            b["place"] = tuple(p + sum(r[i] for r in live) for i, p in enumerate(b["place"]))
            b["links"] = [tuple(x + y for x, y in zip(acc, row)) for acc, row in zip(b["links"], live[t0:end])]
        out_bodies = {tag: {"labels": tuple(sorted(b["labels"].elements())), "alive": b["alive"],
                            "links": tuple(b["links"]), "place": b["place"]} for tag, b in sorted(bodies.items())}
        ann = tuple((t, a, b) for (t, _, a, b) in self.machine.annihilations if t0 <= t < end)
        return {"window": (t0, n), "now": self.machine.t, "bodies": out_bodies, "annihilations": ann}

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
        return {"chronons": chronons, "sums": sums, "carriers": carriers, "read": self.read(t0, n)}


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
