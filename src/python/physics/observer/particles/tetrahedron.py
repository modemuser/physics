"""The tetrahedron no mirror sees, and the own mirror's three ticks (run 2932).

E8's roots whose bracket commutes with all twenty mirrors and with the step of the generations are twelve, the gluons and
the six X of charge 4/3: an SU(4), its fourth colour the lepton (Pati and Salam 1974). An X takes the halves of a
generation's electron to those of its down quark, or their opposites. So nothing in C S C tells the two apart but delta.
What does see the X is the ticks: neither the day's loop nor the second loop commutes with it.

Laid along this SU(4) a generation's positron and its three down quarks are the corners of a regular tetrahedron, cosine
-1/3 between any two, and they add up to nought. On the positron's axis the heights are the charges, 1 and -1/3; an up
quark is the middle of the edge between the positron and a down quark, 1 - 1/3 = 2/3, an opposite one the middle of an
edge between two down quarks.

Fifteen ticks, half of the equation's loop of thirty, are the weak mirror. They leave the positron and take the three down
quarks to the three up quarks: a tetrahedron along another SU(4), whose carriers have charge 1/3. This one the mirrors see.

A fermion's own mirror is filled by three of the day's ticks, and three ticks are the three colours once (tick_brackets).
The ticks' squares in it, on average over colours and generations, are 5/3 and 1 for the two halves of a lepton, 7/3 and
5/3 for a down quark's, 5/3 and 1 for an up quark's. The down quark's excess over the lepton is 4/3, as much as colour's
own part, 2/3 on each half.

Another tetrahedron than ONE-598's, whose four corners are four copies of a family.
"""
from __future__ import annotations

import functools
import itertools
from collections import Counter
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9                                                                 # number: a tolerance
SECTORS = ("leptons", "down", "up")


def _tb():
    from physics.observer.particles import tick_brackets as TB
    return TB


def _ip(a, b) -> int:
    return _tb()._inner(a, b)


def _plain(r) -> Vec:
    return tuple(int(x) for x in r)


def _opp(r) -> Vec:
    return tuple(-x for x in r)


def _minus(a: Vec, b: Vec) -> Vec:
    return tuple(x - y for x, y in zip(a, b))


def _charge(r: Vec) -> Fraction:
    from physics.observer.particles import one_formula as F
    Y, T3 = F.charges(r)[:2]
    return Y + T3


@functools.lru_cache(maxsize=None)
def _gluons() -> tuple[Vec, ...]:
    from physics.observer.particles import massless as ML
    return tuple(_plain(r) for r in ML._named("gluon"))


# ------------------------------------------------------------------------------------------------ what no mirror sees

def _ad(r: Vec) -> np.ndarray:
    from physics.math.e8 import bracket as B
    from physics.observer.particles import lifted_wheel as LW
    return B.ad_matrices()[LW._idx(r)].astype(float)


def _commute(a: np.ndarray, b: np.ndarray) -> bool:
    return bool(np.abs(a @ b - b @ a).max() < TOL)


@functools.lru_cache(maxsize=None)
def _seen_by_mirrors(r: Vec) -> bool:
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import mode_apart as M
    e = _ad(r)
    return not (all(_commute(HM._lift(h).astype(float), e) for h in AM.allowed()) and _commute(M._cycle()[0], e))


@functools.lru_cache(maxsize=None)
def _unseen() -> tuple[Vec, ...]:
    return tuple(r for r in sorted(_tb()._roots()) if not _seen_by_mirrors(r))


def unseen() -> dict[str, object]:
    roots = _unseen()
    return {"roots": len(roots), "rank": int(np.linalg.matrix_rank(np.array(roots))),
            "charges": dict(Counter(abs(_charge(r)) for r in roots))}


@functools.lru_cache(maxsize=None)
def _x() -> tuple[Vec, ...]:
    return tuple(r for r in _unseen() if _charge(r))


def _halves(name: str) -> list[list[Vec]]:
    from physics.observer.particles import lifted_wheel as LW
    return [[_plain(r) for r in rs] for rs in LW.generation_roots(name)]


def x_joins_electron_and_down() -> bool:
    """each of an electron's halves, by three X, to the three colours of one half of its own generation's down quark"""
    where = {r: (half, g) for half in ("Q_down", "d") for g, rs in enumerate(_halves(half)) for r in rs}
    for name in ("L", "e"):
        for g, (r,) in enumerate(_halves(name)):
            onto = [where[t] for x in _x() for t in (tuple(a + b for a, b in zip(_opp(r), x)),) if t in where]
            if len(onto) != 3 or len(set(onto)) != 1 or onto[0][1] != g:    # number: colours
                return False
    return True


def loops_that_see_the_x() -> set[str]:
    from physics.observer.particles import one_exchange as OE
    return {n for n, loop in OE._lifted().items() if any(not _commute(np.asarray(loop, dtype=float), _ad(x)) for x in _x())}


# ------------------------------------------------------------------------------------------------ the tetrahedron

def _along(roots: tuple[Vec, ...], a: Vec, b: Vec) -> Fraction:
    """the product of a's and b's parts along the span of these roots; for a root system of one length and one kind the sum
    over its roots of <a, r><b, r> is twice its Coxeter number, the roots over the rank, times that"""
    rank = int(np.linalg.matrix_rank(np.array(roots)))
    return Fraction(sum(_ip(a, r) * _ip(b, r) for r in roots) * rank, 2 * len(roots))


def _cosines(corners, along: tuple[Vec, ...]) -> set[Fraction]:
    lengths = {_along(along, c, c) for c in corners}
    (length,) = lengths
    return {_along(along, a, b) / length for a, b in itertools.combinations(corners, 2)}


@functools.lru_cache(maxsize=None)
def _corners() -> tuple[tuple[Vec, ...], ...]:
    """for each generation and hand: the positron, and the three down quarks an X takes it to"""
    out = []
    for lepton, quark in (("e", "Q_down"), ("L", "d")):
        for (r,), qs in zip(_halves(lepton), _halves(quark)):
            out.append((_opp(r), *qs))
    return tuple(out)


def cosines_between_corners() -> set[Fraction]:
    return set().union(*(_cosines(c, _unseen()) for c in _corners()))


def corners_add_to_nought() -> bool:
    """their parts along the SU(4): no root of it has a product with the sum"""
    return all(_ip(tuple(sum(x) for x in zip(*c)), r) == 0 for c in _corners() for r in _unseen())


def heights() -> dict[str, set[Fraction]]:
    """products with the positron's corner, over its own; an up quark's likewise"""
    out: dict[str, set[Fraction]] = {"positron": set(), "down": set(), "up": set()}
    for (top, *downs) in _corners():
        unit = _along(_unseen(), top, top)
        out["positron"].add(_along(_unseen(), top, top) / unit)
        out["down"] |= {_along(_unseen(), top, d) / unit for d in downs}
        out["up"] |= {_along(_unseen(), top, u) / unit for n in ("Q_up", "u") for us in _halves(n) for u in us}
    return out


def ups_on_the_edges() -> int:
    """the edges of a generation's tetrahedron whose two corners add up, along the SU(4), to an up quark or its opposite"""
    ups = [r for us in _halves("Q_up") for u in us for r in (u, _opp(u))]
    found = set()
    for corners in _corners():
        edges = 0
        for a, b in itertools.combinations(corners, 2):
            middle = tuple(x + y for x, y in zip(a, b))
            edges += any(all(_ip(middle, r) == _ip(u, r) for r in _unseen()) for u in ups)
        found.add(edges)
    (out,) = found
    return out


# ------------------------------------------------------------------------------------------------ turned

def _span_of(corners) -> tuple[Vec, ...]:
    """the differences of the corners, when all of them are roots"""
    return tuple(_minus(a, b) for a, b in itertools.permutations(corners, 2) if _minus(a, b) in _tb()._roots())


def _regular(corners) -> bool:
    """every two of the four differ by a root: along those roots, an SU(4)'s, a regular tetrahedron"""
    n = len(corners)
    return len(_span_of(corners)) == n * (n - 1)


def is_a_tetrahedron(lepton: str, quark: str) -> bool:
    """for some half of the lepton and of the quark, one generation, three colours"""
    turn = {"positron": _opp, "electron": _plain}[lepton]
    quarks = {"up": ("Q_up", "u"), "down": ("Q_down", "d")}[quark]
    return any(_regular((turn(r), *qs)) for n in ("L", "e") for q in quarks for (r,), qs in zip(_halves(n), _halves(q)))


def _ticks_of_the_weak_mirror() -> int:
    """the first number of the loop's ticks that turn the weak root over and leave what stands at right angles to it"""
    from physics.observer.particles import one_exchange as OE
    from physics.observer.particles import massless as ML
    from physics.observer.particles import two_loops as TL
    w = np.array(_plain(ML._named("W")[0]))
    loop, now = OE._day(), np.eye(len(w), dtype=int)
    for t in range(1, TL._ticks(loop) + 1):
        now = now @ loop
        if np.array_equal(now, TL._mirror(w)):
            return t
    raise AssertionError("the weak mirror is no power of the loop")


def turned() -> dict[str, object]:
    from physics.observer.particles import one_exchange as OE
    ticks = _ticks_of_the_weak_mirror()
    by = np.linalg.matrix_power(OE._day(), ticks)
    names = {r: n for n, half, sign in (("positron", "e", _opp), ("up", "Q_up", _plain)) for rs in _halves(half)
             for r in (sign(x) for x in rs)}
    found = []
    for corners in _corners()[:3]:                                          # number: generations; the e half, no doublet
        new = tuple(_plain(by @ np.array(c)) for c in corners)
        span = _span_of(new)
        carriers = [r for r in span if _charge(r)]
        found.append({"ticks": ticks, "corners": dict(Counter(names[c] for c in new)),
                      "cosines": _cosines(new, span) if _regular(new) else set(),
                      "carriers": {abs(_charge(r)) for r in carriers},
                      "seen by the mirrors": all(_seen_by_mirrors(r) for r in carriers)})
    assert all(f == found[0] for f in found)
    return found[0]


# ------------------------------------------------------------------------------------------------ the own mirror's ticks

def _names(sector: str) -> tuple[str, str]:
    return {"leptons": ("L", "e"), "down": ("Q_down", "d"), "up": ("Q_up", "u")}[sector]


@functools.lru_cache(maxsize=None)
def _own_mirrors(sector: str) -> tuple[Vec, ...]:
    from physics.observer.particles import higgs_mirror as HM
    return tuple(_plain(h) for h in HM.mirrors("up" if sector == "up" else "lepton"))


@functools.lru_cache(maxsize=None)
def _ways(h: Vec) -> tuple[tuple[int, ...], ...]:
    """the ticks that fill the mirror, one to six of them, in every way (tick_brackets)"""
    TB = _tb()
    out = []
    for ticks in range(1, 7):                                               # number: tick_brackets' longest filled one
        for s in TB._steps():
            for t in range(len(TB._round())):
                if TB._filled(t, ticks, s) in (h, _opp(h)):
                    out.append(tuple(t + s * j for j in range(ticks)))
    return tuple(out)


def ticks_in_the_own_mirror() -> dict[str, set[int]]:
    return {s: {len(w) for h in _own_mirrors(s) for w in _ways(h)} for s in SECTORS}


def one_for_each_colour() -> bool:
    """the hub's root at the three ticks has three different products with the gluons, and they add up to nought"""
    for s in SECTORS:
        for h in _own_mirrors(s):
            for w in _ways(h):
                colours = [tuple(_ip(_tb()._at(t), g) for g in _gluons()) for t in w]
                if len(set(colours)) != len(w) or any(sum(x) for x in zip(*colours)):
                    return False
    return True


def _mean(sector: str, half: str, value) -> Fraction:
    """over the generations the mirror moves and the colours; one number for all ways and all own mirrors"""
    found = set()
    for h in _own_mirrors(sector):
        moved = [r for rs in _halves(half) for r in rs if _ip(r, h)]
        found |= {Fraction(sum(value(r, t) for r in moved for t in w)) / len(moved) for w in _ways(h)}
    (out,) = found
    return out


@functools.lru_cache(maxsize=None)
def _squares(sector: str) -> tuple[Fraction, Fraction]:
    left, right = (_mean(sector, n, lambda r, t: _ip(r, _tb()._at(t)) ** 2) for n in _names(sector))
    return left, right


def squares() -> dict[str, tuple[Fraction, Fraction]]:
    return {s: _squares(s) for s in SECTORS}


def colours_part() -> dict[str, tuple[Fraction, Fraction]]:
    """the same with the state's and the tick's parts along the gluons alone"""
    def value(r: Vec, t: int) -> Fraction:
        return _along(_gluons(), r, _tb()._at(t)) ** 2
    return {s: tuple(_mean(s, n, value) for n in _names(s)) for s in SECTORS}
