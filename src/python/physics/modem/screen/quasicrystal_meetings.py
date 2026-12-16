"""Meetings on the screen, the modem's (run 2410; moved out of the machine by run 2743).

The machine's screen (modem.screen.quasicrystal.Holons) only ticks: a chronon at holon x crosses its edge and turns. Finding
two chronons on one holon (or on two holons one edge apart) is the modem's, and so is what they do (the raster's rules,
put-ins): pairs with exactly one partner each meet,
    'reflect'   <a, b> = -1: (a, b) -> (-b, -a);  +1: (a, b) -> (b, a)
    'pass'      opposite bits <a, theta> = -<b, theta> = +-1: both reflected in theta.
The meeting sits on the tick's boundary, after the hop; the reversal of a step is Theta0 M (run 2720).
"""
from __future__ import annotations

from typing import Any, Sequence

from physics.modem.screen import quasicrystal as H

MEETS = (None, "reflect", "pass")
WHERE = ("holon", "edge")


class Holons(H.Holons):
    """The machine's screen with the modem's meetings after each tick (meet None: the machine's net exactly)."""

    MEETS = MEETS
    WHERE = WHERE

    def __init__(self, roots: Sequence[Sequence[int]], places: Sequence[Sequence[int]] | None = None,
                 rule: str = "bit", meet: str | None = None, where: str = "holon") -> None:
        super().__init__(roots, places, rule)
        assert meet in MEETS and where in WHERE, (meet, where)
        self.meet, self.where, self.met = meet, where, 0

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.advance()
            if self.meet:
                self._meetings()
            self.t += 1

    def _partners(self) -> list[list[int]]:
        """for each chronon, the others it can meet: on its holon, or on a holon one edge (a root) away"""
        from physics.math import e8
        n = len(self.x)
        out: list[list[int]] = [[] for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                d = tuple(a - b for a, b in zip(self.x[i], self.x[j]))
                hit = all(v == 0 for v in d) if self.where == "holon" else (d in e8.INDEX)
                if hit:
                    out[i].append(j)
                    out[j].append(i)
        return out

    def _meetings(self) -> None:
        """Pairs with exactly one partner each meet (the raster's rules, put-ins): reflect, <a,b> = -1: (a, b) ->
        (-b, -a), +1: (a, b) -> (b, a); pass, opposite bits <a,theta> = -<b,theta> = +-1: both reflected in theta."""
        from physics.math import e8
        part = self._partners()
        for i, ps in enumerate(part):
            if len(ps) != 1 or ps[0] < i or len(part[ps[0]]) != 1:
                continue
            j = ps[0]
            a, b = self.roots[i], self.roots[j]
            if self.meet == "reflect":
                p = e8.inner(a, b)
                if p == -1:
                    a, b = tuple(-v for v in b), tuple(-v for v in a)
                elif p == 1:
                    a, b = b, a
                else:
                    continue
            else:
                ga, gb = e8.inner(a, self.theta), e8.inner(b, self.theta)
                if not (ga == -gb and abs(ga) == 1):
                    continue
                a = tuple(v - ga * th for v, th in zip(a, self.theta))
                b = tuple(v - gb * th for v, th in zip(b, self.theta))
            self.roots[i], self.roots[j] = a, b
            self.met += 1


def meet_state(s: H.HolonState, meet: str | None, rule: str = "bit") -> H.HolonState:
    """The meetings alone (Holons's rule), applied to the state as it stands."""
    if meet is None:
        return s
    net = Holons(s[1], s[0], rule=rule, meet=meet)
    net._meetings()
    return tuple(net.x), tuple(net.roots)


def reverse_state(s: H.HolonState, c: Any, sign: int, rule: str = "bit", meet: str | None = None) -> H.HolonState:
    """The reversal: the boundary meeting, then x -> sign c w x and alpha -> c alpha (modem.screen.quasicrystal.reverse_state)."""
    return H.reverse_state(meet_state(s, meet, rule), c, sign, rule)
