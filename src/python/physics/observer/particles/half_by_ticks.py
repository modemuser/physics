"""Half a mirror counted by its ticks: a proposal, not in the equation (run 2932).

With half the mirror turning a state by b, sqrt2 C = 2 cos b + 2 cos(delta + 2 pi k/3), so the step's size against it is

    size^2 = 1/(2 cos^2 b) = 1/(1 + cos 2b).

In the equation b is an eighth of a turn for all. Here 2 cos^2 b goes down as the ticks' squares in the own mirror go up
(tetrahedron.py), the lepton's an eighth of a turn as before:

    leptons 8/3: cos 2b = 0,   down quarks 4: size^2 = 3/2, cos 2b = -1/3, the tetrahedron's,   up quarks 8/3: 0.

The angle: a whole body's day turns by alpha omega |v|^2/2, shared over the three steps once round the generations. For a
lepton that is delta as before. A quark's two halves are taken in unlike colours, where |v|^2 is 4 and 2.

The up quarks' masses are not read here: each of their three mirrors joins two other generations.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("the squares of a body's two halves in its own mirror add, and half the mirror counts, squared, "
                           "as their inverse, a lepton's an eighth of a turn",
                           "a whole body goes once round the generations in its day, a quark's halves in unlike colours")
BORROWED_LAWS: tuple[str, ...] = ()
SECTORS = ("leptons", "down", "up")


def size_squared() -> dict[str, Fraction]:
    from physics.observer.particles import tetrahedron as TT
    sums = {s: sum(pair) for s, pair in TT.squares().items()}
    return {s: sums[s] / sums["leptons"] for s in SECTORS}


def cosine_of_the_turn() -> dict[str, Fraction]:
    """of the whole mirror's"""
    return {s: 1 / x - 1 for s, x in size_squared().items()}


@mass_cache()
def _angle(sector: str) -> Fraction:
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import tetrahedron as TT
    left, right = (TT._halves(n) for n in TT._names(sector))
    found = set()
    for ls, rs in zip(left, right):
        for a in ls:
            for b in rs:
                like = all(TT._ip(a, g) == TT._ip(b, g) for g in TT._gluons())
                if like != (sector == "leptons"):
                    continue
                v = tuple(x + y for x, y in zip(a, b))
                E, p = F.energy(v), F.momentum(v)
                found.add(Fraction(E * E - p * p, 4 * E * E) * Fraction(TT._ip(v, v), 2) / len(left))
    (out,) = found
    return out


def angles() -> dict[str, Fraction]:
    return {s: _angle(s) for s in SECTORS}


def ratios(sector: str) -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import quark_angle as QA
    roots = QA.koide_sqrt(1, math.sqrt(size_squared()[sector]), float(_angle(sector)))
    return EK._ratios(sorted(x * x for x in roots))


def miss(sector: str) -> float:
    from physics.observer.particles import extended_koide as EK
    return max(abs(x / y - 1) for x, y in zip(ratios(sector), EK._ratios(EK.measured(sector))))


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(sector), PP.window(sector)))


def report() -> str:
    from physics.observer.particles import phase_power as PP
    a, b = ratios("down")
    return (f"down quarks: {a:.1f} and {b:.1f}, measured " + " and ".join(f"{lo:.1f}-{hi:.1f}" for lo, hi in PP.window("down")))
