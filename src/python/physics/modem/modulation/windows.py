"""The windows of resolution: what an observer sees through a window of the machine's own units (run 2407).

A measurement reads the machine through a window of ticks. The natural windows are the machine's units:

    year (beth, four days, 120 ticks)  >  day (daleth, one frame, 30)  >  hour (gimel = daleth/3, 10)  >  tick (aleph, 1)

The labels of the 240 roots ride on the tick's rings of 3 and 5 (CRY-NEW-195), so what a window shows is decided by
which rings it averages away: a window that 3 divides averages the ring of three (colour's clock in the tick's own
frame), one that 5 divides the ring of five. Hence the layers (CRY-NEW-196):

    year, day     colourless: every single quark's colour averages to zero; hadrons, the nucleon colourless
    hour          colour shows: 10 is not a multiple of 3; the ring of five is averaged away
    tick          everything shows; no window is shorter: the tick is the machine's smallest step

Energies: a window of k ticks is read at an energy proportional to 1/k (modem.modulation.tick_laws.window_energy). The day's
window is set at the rest energy given by the caller (the nucleon's: the walk's scale kappa = m_N c^2/daleth,
observer.nuclei.few_body.walk_scale), one put-in scale; then E_k = m c^2 daleth/k: at the day E = m c^2, at the hour 3 m c^2, at
a tick daleth m c^2, at a year m c^2/4. The shape E_k proportional to 1/k is what the tests check.

    RUNGS                     the four rungs, largest window first
    window_shows(k)           which rings a window of k ticks leaves unaveraged
    energy_gev(k)             the energy of a window of k ticks on that scale
    colour_seen(root, k)      does a root's colour (tick's frame) survive a window of k ticks, from every start
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from physics.math import counts
from physics.math.alphabet import ALEPH
from physics.machine import tick
from physics.math import e8
from physics.modem.modulation import tick_laws

DAY = counts.DAY


@dataclass(frozen=True)
class Rung:
    name: str
    symbol: str
    ticks: int
    layer: str


RUNGS: tuple[Rung, ...] = (
    Rung("year", "beth", counts.YEAR, "bodies: four days, one frame on each link; colourless"),
    Rung("day", "daleth", DAY, "hadrons: one frame; colourless"),
    Rung("hour", "gimel", counts.HOUR, "colour: the ring of three shows"),
    Rung("tick", "aleph", ALEPH, "everything: both rings; nothing finer"),
)


def window_shows(k: int) -> dict[str, bool]:
    """Which of the tick's rings a window of k ticks leaves unaveraged (the labels ride on the rings of 3 and 5)."""
    if k < 1:
        raise ValueError("no window is shorter than one tick")
    return {"ring of three": k % 3 != 0, "ring of five": k % 5 != 0}


def energy_gev(k: int, rest_energy_gev: float) -> float:
    """The energy of a window of k ticks, E_k = m c^2 daleth/k, with the day's window set at the caller's rest energy
    (modem.modulation.tick_laws.window_energy)."""
    return tick_laws.window_energy(k, rest_energy_gev)


def colour_seen(root: tuple[int, ...], k: int) -> bool:
    """Does a root's colour, in the tick's own frame (physics.math.kind), survive the mean over k ticks from some
    start of the day?"""
    from physics.modem import kind as P
    w = tick.tick_matrix()
    seq = [tuple(int(x) for x in root)]
    for _ in range(DAY + k):
        seq.append(tuple(int(x) for x in e8.act(w, seq[-1])))

    def colour(r: tuple[int, ...]) -> tuple[Fraction, ...]:
        f = P.particle(r).force[:3]
        m = Fraction(sum(f), 3)
        return tuple(Fraction(x) - m for x in f)

    cols = [colour(r) for r in seq]
    return any(tuple(sum((c[i] for c in cols[s:s + k]), Fraction(0)) for i in range(3)) != (0, 0, 0)
               for s in range(DAY))


def hour_colours(root: tuple[int, ...]) -> list[tuple[Fraction, ...]]:
    """The colour a root shows in each of the day's three hours (ticks 0-9, 10-19, 20-29), tick's frame. Since
    gimel = 10 = 1 mod 3, each hour starts one step further round the ring of three: for every quark root the three
    hours show its three colours in turn, and they add to zero over the day (run 2407)."""
    from physics.modem import kind as P
    w = tick.tick_matrix()
    seq = [tuple(int(x) for x in root)]
    for _ in range(DAY - 1):
        seq.append(tuple(int(x) for x in e8.act(w, seq[-1])))

    def colour(r: tuple[int, ...]) -> tuple[Fraction, ...]:
        f = P.particle(r).force[:3]
        m = Fraction(sum(f), 3)
        return tuple(Fraction(x) - m for x in f)

    cols = [colour(r) for r in seq]
    h = counts.HOUR
    return [tuple(sum((c[i] for c in cols[k * h:(k + 1) * h]), Fraction(0)) for i in range(3)) for k in range(DAY // h)]


def colour_share(root: tuple[int, ...]) -> Fraction:
    """The share of a root's length squared that lies on the tick's carrier of three, |P_3 a|^2 / |a|^2 (run 2408). The
    carrier of three is a plane (modulation.rank(3) = 2), and a root's part on it is its colour: |P_3 a|^2 equals the
    squared colour weight for all 240 roots, it is zero exactly for the colourless, and the tick turns it by a third of a
    turn. The share is 0 for leptons and the colourless, 1/3 for quarks (and the X), 1 for gluons. The plane's two
    coordinates are the hour's pair, mu and xi, as alpha and omega are the tick's: `labels.hour_pair`."""
    from physics.modem import modulation as Mo
    return Mo.norm(Mo.piece(tuple(int(x) for x in root), 3)) / 2
