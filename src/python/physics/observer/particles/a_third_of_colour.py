"""Colour's ones at a third in the area: a switch beside the central equation (run 2951).

A body's ones, on the even and on the odd ticks, are those without colour and colour's own, and colour adds the same to both:

    electron 18, 9 and 0;    down quark 38/3, 35/3 and 40/3;    up quark 20/3, 5/3 and 40/3.

Two sides made alike draw delta = (even)(odd)/E^2 towards a quarter. Let colour's ones count k in the area and whole in E,

    delta(k) = (even_0 + k c)(odd_0 + k c)/E^2.

k = 1 is the equation. The electron has no colour and keeps 2/9 at every k. Chosen in this probe, not in the equation: k = 1/3, one over the number of
colours. It was seen after the measured angles were, so what it meets is no prediction.

WHAT THE MASSES ASK FOR (asked): the angle, and the staying part over the equation's own, that give a triple's measured
ratios with the equation's own mirrors, two for the top. The down quarks ask for 0.103 at one scale and 0.110 quoted, and
k = 1/3 gives 0.1060. The up quarks ask for 0.224 and 0.276, about the equation's own 0.245, with a staying part within two
per cent of its own; k = 1/3 gives 0.0554. No one share serves both. The up quarks were first read with one mirror each,
0.057 to 0.075, and the third seemed to serve them too: that was wrong.

THE REASON is asked of the ticks. A rule for colour lets so much count of the pairs with one tick of colour and so much of
those with two; a third needs 1/3 and 1/9. Of the rules tried, colour's ones on the ticks of the two other colours are a third
of all, but which ticks those are hangs on the way the tick goes through the colours, and nothing in the equation sees that
way (what_it_sees.py). No reason is found.
"""
from __future__ import annotations

import math
from fractions import Fraction

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("colour's ones count one over the number of colours in the area, and whole in the energy",)
BORROWED_LAWS: tuple[str, ...] = ()
COLOURS = 3                                                                 # number: the clock of three
SHARE = Fraction(1, COLOURS)
SCALES = ("quoted", "common")                                               # quark_angle's two ways to give a triple
STARTS = tuple(0.02 * i for i in range(1, 16))                              # number: where the search for an angle begins
TOL = 1e-9
Values = tuple[Fraction, ...]


def _f():
    from physics.observer.particles import one_formula as F
    return F


def _split(v) -> tuple[Values, Values]:
    """a body's values on a frame's ticks, without colour and colour's own: ten ticks on only the clock of three has moved"""
    from physics.observer.particles import body_matrix as BM
    g = [Fraction(x) for x in BM._ht().values(v)]
    n, on = len(g), len(g) // COLOURS
    plain = tuple(sum(g[(t + j * on) % n] for j in range(COLOURS)) / COLOURS for t in range(n))
    return plain, tuple(a - b for a, b in zip(g, plain))


def _squares(x: Values, odd: int) -> Fraction:
    return sum((y * y for y in x[odd::2]), Fraction(0))


@mass_cache()
def ones(sector: str) -> tuple[Fraction, Fraction, Fraction]:
    """(the more, the fewer) without colour, on the even and the odd ticks, and what colour adds to each"""
    from physics.observer.particles import pairs_of_ticks as PT
    out = set()
    for v in PT.own_bodies(sector):
        plain, own = _split(v)
        (colour,) = {_squares(own, 0), _squares(own, 1)}
        assert all(sum(a * b for a, b in zip(plain[i::2], own[i::2])) == 0 for i in (0, 1))
        a, b = _squares(plain, 0), _squares(plain, 1)
        out.add((max(a, b), min(a, b), colour))
    (one,) = out
    return one


def angle(sector: str, share: Fraction = SHARE) -> Fraction:
    a, b, c = ones(sector)
    return (a + share * c) * (b + share * c) / (a + b + 2 * c) ** 2


# ------------------------------------------------------------------------------------------------ against the measured

@mass_cache()
def masses(sector: str, share: Fraction = SHARE) -> tuple[float, ...]:
    """the central equation's three masses at A = 1, with this angle in place of its own; with all of colour counted,
    share one, it is the quark's own body's, the equation's until run 2963"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import fewest_turns as FT
    from physics.observer.particles import mode_apart as M
    return tuple(math.sqrt(x) for x in FT.table(sector, M._modes(FP._halves(sector)[0]), angle(sector, share)))


def ratios(sector: str, share: Fraction = SHARE) -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    return EK._ratios(masses(sector, share))


def miss(sector: str, share: Fraction = SHARE) -> float:
    from physics.observer.particles import extended_koide as EK
    return max(abs(x / y - 1) for x, y in zip(ratios(sector, share), EK._ratios(EK.measured(sector))))


def measured_ratios(sector: str, scale: str) -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import quark_angle as QA
    return EK._ratios(EK.measured(sector) if sector == "leptons" else QA.triple(sector, scale).masses)


@mass_cache()
def _mirrors(sector: str) -> tuple[tuple[int, int, float, float, float], ...]:
    """(mirrors n, place on the wheel, their turn in units of delta, their strength, the staying part) of the three"""
    from physics.observer.particles import flipping_step as FS
    from physics.observer.particles import keeps_hand as KH
    from physics.observer.particles import mass_in_ticks as MT
    turns = FS.mass_step_in_delta(sector)
    return tuple((n, k, float(turns[n]), math.sqrt(n * (1 if n == 1 else MT._empty_places())), KH.stays(n))
                 for n, k in MT._ways(sector))


def ratios_with(sector: str, delta: float, staying: float) -> tuple[float, float]:
    """the equation's ratios with this angle, and staying times its own staying part at every mirror (mass_in_ticks)"""
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import mass_in_ticks as MT
    turn = MT._turn()
    return EK._ratios(sorted(strong * abs(math.cos(n * turn / 4 + by * delta))              # number: a mirror's quarter
                             * (stay * staying ** n + 2 * math.cos(delta + turn * k / COLOURS)) ** 2
                             for n, k, by, strong, stay in _mirrors(sector)))


@mass_cache()
def asked(sector: str, scale: str) -> tuple[float, float]:
    """(angle, staying) that give the measured ratios; of several the one whose staying is nearest the equation's own"""
    from scipy.optimize import root
    want, found = measured_ratios(sector, scale), []

    def off(x):
        return [math.log(a / b) for a, b in zip(ratios_with(sector, *x), want)]

    for d in STARTS:
        x = root(off, (d, 1.0), tol=TOL)
        if max(map(abs, off(x.x))) < TOL and 0 < x.x[0] < max(STARTS):
            found.append((float(x.x[0]), float(x.x[1])))
    return min(found, key=lambda x: abs(x[1] - 1))


def _measured_angles(sector: str) -> tuple[float, float]:
    a, b = (asked(sector, k)[0] for k in SCALES)
    return min(a, b), max(a, b)


def share_asked(sector: str) -> tuple[float, float]:
    """the shares k that give the angles the measured masses ask for"""
    a, b, c = map(float, ones(sector))
    whole = a + b + 2 * c
    out = [(-(a + b) + math.sqrt((a - b) ** 2 + 4 * d * whole ** 2)) / (2 * c) for d in _measured_angles(sector)]
    return min(out), max(out)


def report_share() -> str:
    out = []
    for s in ("down", "up"):
        (lo, hi), stay = share_asked(s), [round(asked(s, k)[1], 3) for k in SCALES]
        out.append(f"{s}: colour's weight asked {lo:.3f}-{hi:.3f}, staying over the equation's own {stay}")
    return "; ".join(out)


def angle_hits(sector: str) -> bool:
    lo, hi = _measured_angles(sector)
    return lo <= angle(sector) <= hi


def _window(sector: str):
    from physics.observer.particles import phase_power as PP
    return PP.window(sector)


def hits(sector: str) -> bool:
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(sector), _window(sector)))


def report() -> str:
    out = [f"leptons: delta {float(angle('leptons')):.4f}, ratios off by {miss('leptons'):.1e}"]
    for s in ("down", "up"):
        (a, b), (lo, hi), w = ratios(s), _measured_angles(s), _window(s)
        c, d = ratios(s, Fraction(1))
        out.append(f"{s}: delta {float(angle(s)):.4f} (measured {lo:.4f}-{hi:.4f}; "
                   f"its own body's {float(_f().body_phase(s)):.4f}), "
                   f"ratios {a:.4g}, {b:.4g} (measured {w[0][0]:.4g}-{w[0][1]:.4g}, {w[1][0]:.4g}-{w[1][1]:.4g}; "
                   f"the equation {c:.4g}, {d:.4g})")
    return "; ".join(out)


# ------------------------------------------------------------------------------------------------ a reason

def _colour_states() -> list[Values]:
    """colour's own values on the ticks for the three colours of one quark"""
    from physics.observer.particles import pairs_of_ticks as PT
    return sorted({_split(v)[1] for v in PT.own_bodies("up")})


def _alike(i: int, j: int, turned_back: bool) -> bool:
    return turned_back or (i - j) % COLOURS == 0


@mass_cache()
def rules(turned_back: bool = False) -> Mapping[str, tuple[Fraction, Fraction]]:
    """name -> what counts (of the pairs with one tick of colour, of those with two), the mean over the three colours; turned
    back, every tick is on the colour the body has"""
    states = _colour_states()
    n = len(states[0])
    pairs = [(i, j) for i in range(0, n, 2) for j in range(1, n, 2)]
    square = [[x * x for x in c] for c in states]
    one = sum(q[j] for q in square for _, j in pairs)
    two = sum(q[i] * q[j] for q in square for i, j in pairs)

    half = lambda i, j: Fraction(1) if _alike(i, j, turned_back) else Fraction(1, 2)
    first = (Fraction(0), sum((sum(q[i] for q in square) / len(states) if _alike(i, j, turned_back) else
                               sum(c[i] * c[j] for c in states) / len(states)) ** 2 for i, j in pairs) * len(states) / two)
    other = lambda q, i: Fraction(0) if turned_back or q[i] == max(q) else q[i]
    others = [[other(q, i) for i in range(n)] for q in square]
    return {"all alike": (Fraction(1), Fraction(1)),
            "the colours' mean first": first,
            "whole on one colour, half on two": (sum(half(i, j) * q[j] for q in square for i, j in pairs) / one,
                                                 sum(half(i, j) * q[i] * q[j] for q in square for i, j in pairs) / two),
            "ticks on the two other colours": (sum(q[j] for q in others for _, j in pairs) / one,
                                               sum(q[i] * q[j] for q in others for i, j in pairs) / two)}


def reasons() -> list[str]:
    """the rules that give the third and do not see the way through the colours"""
    want, back = (SHARE, SHARE ** 2), rules(turned_back=True)
    return [name for name, x in rules().items() if x == want == back[name]]


def report_reason() -> str:
    back = rules(turned_back=True)
    return "wanted 1/3, 1/9; " + "; ".join(f"{n}: {a}, {b} (turned back {back[n][0]}, {back[n][1]})"
                                           for n, (a, b) in rules().items())
