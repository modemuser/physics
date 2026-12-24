"""The day's four clocks, lepton number and baryon number (run 2934).

Of the day's thirty ticks g_t = <v, a(t)> add up every one, every second, every third or every fifth. With S = -6 Y the sum
of all, the n sums of 30/n ticks each are

    n = 2: S/2 -+ 15 T3,    n = 3: S/3 + 10 c,    n = 5: S/5 + 6 x,

c the state's colour (a quark 1/3, 1/3, -2/3 in some order), x its place on the ring of five, where the generations are.
1 + 1 + 2 + 4 = 8 numbers: all of E8's directions. 15, 10 and 6 are the spans of the forces' brackets (tick_brackets).

The equation's fourth charge is asked for and not named: a direction blind to colour and to the weak force, one value for
the three generations, nought on the own mirror of the electron and the down quark. On matter there is one,

    l = -Y + the mean of g over the twelve ticks at the two places no generation holds,

1 on both halves of the electron and on the neutrino, nought on the left quarks, the right down quark, W, gluons and that
mirror: lepton number, but for the right up quark, which has -1. E8 joins an up quark's halves by a neutrino,
Q_i - u_j = nu_k, i, j, k all different; those three roots are the up quarks' mirrors, and they carry l = 1.

B - L of the families (math.kind.b_minus_l) sets one of the ring's places aside; it is -1/6 of the sum of the 24 other
ticks, and it is not one value on the equation's generations (ONE-614).

Baryon number is no direction of E8. The colour clock reads it up to whole numbers, c = 1/3 on every quark. More cannot be:
a proton's body is a positron's (whole_body.py), one vector with baryon number and without. It counts the parts (ONE-553).
"""
from __future__ import annotations

import collections
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
PERIODS = (1, 2, 3, 5)                                                      # number: the day's loop on the ring, colour, weak
MATTER = ("L", "e", "Q_down", "d", "Q_up", "u")


def _wb():
    from physics.observer.particles import whole_body as W
    return W


def _tt():
    from physics.observer.particles import tetrahedron as TT
    return TT


def _roots() -> tuple[Vec, ...]:
    return tuple(_tt()._plain(r) for r in sorted(_tt()._tb()._roots()))


def _weak() -> Vec:
    from physics.observer.particles import massless as ML
    return _tt()._plain(ML._named("W")[0])


def _hypercharge(v: Vec) -> Fraction:
    from physics.observer.particles import one_formula as F
    return F.charges(v)[0]


# ------------------------------------------------------------------------------------------------ the clocks

def sums(v: Vec, period: int) -> tuple[int, ...]:
    """the ticks with one remainder by the period, added up"""
    g = _wb()._values("day", v)
    return tuple(sum(g[r::period]) for r in range(period))


def leftover(v: Vec, period: int) -> tuple[Fraction, ...]:
    """what the sums have beyond their share of all, over the number of ticks in each"""
    s, ticks = sums(v, period), len(_wb()._loop("day")) // period
    return tuple(Fraction(x - Fraction(sum(s), period), ticks) for x in s)


def numbers_read() -> dict[int, int]:
    return {n: int(np.linalg.matrix_rank(np.array([[float(x) for x in (sums(r, 1) if n == 1 else leftover(r, n))]
                                                   for r in _roots()]))) for n in PERIODS}


def numbers_read_together() -> int:
    return int(np.linalg.matrix_rank(np.array([sum((sums(r, n) for n in PERIODS), ()) for r in _roots()])))


def leftover_is_the_forces_own(period: int) -> bool:
    """nought, on all 240 roots, for the roots of the other forces, and its square summed is the root's squared part along
    this force's own roots"""
    TT = _tt()
    if period == 3:                                                         # number: colour
        own = TT._gluons()
    else:
        others = [*TT._gluons(), _weak()]
        own = tuple(r for r in _roots() if _hypercharge(r) == 0 and not any(TT._ip(r, o) for o in others))
    return all(sum(x * x for x in leftover(r, period)) == TT._along(own, r, r) for r in _roots())


def colour_of(name: str) -> set[tuple[Fraction, ...]]:
    return {tuple(sorted(leftover(r, 3), reverse=True)) for rs in _tt()._halves(name) for r in rs}   # number: colour


def places_held() -> tuple[int, ...]:
    """the ring's places of the right electrons, one a generation"""
    out = []
    for (r,) in _tt()._halves("e"):
        x = leftover(r, 5)                                                  # number: the ring
        out.append(x.index(max(x)))
    return tuple(out)


def places_free() -> tuple[int, ...]:
    return tuple(p for p in range(PERIODS[-1]) if p not in places_held())


# ------------------------------------------------------------------------------------------------ the fourth charge

def _row(v: Vec) -> list[int]:
    """<x, v> as a row in x's coordinates"""
    n = len(v)
    return [_tt()._ip(tuple(int(i == j) for i in range(n)), v) for j in range(n)]


@mass_cache()
def _conditions() -> tuple[sp.ImmutableMatrix, ...]:
    """blind to colour and weak; one value for the generations as well; nought on the own mirror as well"""
    TT = _tt()
    blind = [_row(g) for g in (*TT._gluons(), _weak())]
    alike = [[a - b for a, b in zip(_row(gs[0][0]), _row(g[0]))] for gs in map(TT._halves, MATTER) for g in gs[1:]]
    own = [_row(h) for h in TT._own_mirrors("leptons")]
    return tuple(sp.Matrix(m) for m in (blind, blind + alike, blind + alike + own))


def directions_left() -> tuple[int, ...]:
    return tuple(m.cols - m.rank() for m in _conditions())


def charges_on_matter() -> int:
    """how many of those left differ on matter"""
    left = sp.Matrix.hstack(*_conditions()[-1].nullspace())
    return (sp.Matrix([_row(r) for n in MATTER for g in _tt()._halves(n) for r in g]) * left).rank()


def lepton_number(v: Vec) -> Fraction:
    g = _wb()._values("day", v)
    at = [x for t, x in enumerate(g) if t % PERIODS[-1] in places_free()]
    return -_hypercharge(v) + Fraction(sum(at), len(at))


@mass_cache()
def neutrinos() -> tuple[Vec, ...]:
    """the left electrons' weak partners"""
    TT, w = _tt(), _weak()
    return tuple(tuple(x - TT._ip(r, w) * y for x, y in zip(r, w)) for (r,) in TT._halves("L"))


def _all_of(name: str) -> tuple[Vec, ...]:
    TT = _tt()
    if name in MATTER:
        return tuple(r for g in TT._halves(name) for r in g)
    return {"neutrino": neutrinos, "W": lambda: (_weak(),), "gluon": TT._gluons,
            "own mirror": lambda: TT._own_mirrors("leptons")}[name]()


def lepton_number_of(name: str) -> set[Fraction]:
    return {lepton_number(v) for v in _all_of(name)}


def mirrors_by_lepton_number() -> dict[Fraction, int]:
    from physics.observer.particles import all_mirrors as AM
    return dict(collections.Counter(abs(lepton_number(_tt()._plain(h))) for h in AM.allowed()))


def up_joins() -> dict[tuple[int, int], int]:
    """(generation of the left half, of the right) -> the generation of the neutrino that is their difference"""
    TT, W = _tt(), _wb()
    found: dict[tuple[int, int], set[int]] = collections.defaultdict(set)
    for i, qs in enumerate(TT._halves("Q_up")):
        for j, us in enumerate(TT._halves("u")):
            for q in qs:
                d = next(TT._minus(q, u) for u in us if W._colour(u) == W._colour(q))
                if d in neutrinos():
                    found[i, j].add(neutrinos().index(d))
    return {k: s.pop() for k, s in found.items() if len(s) == 1}


def ups_mirrors_are_the_neutrinos() -> bool:
    either = {v for nu in neutrinos() for v in (nu, _tt()._opp(nu))}
    ups = _tt()._own_mirrors("up")
    return len(ups) == len(neutrinos()) and set(ups) <= either


# ------------------------------------------------------------------------------------------------ baryon number

def baryon_thirds() -> dict[str, Fraction]:
    """colour's three weights, which differ by whole numbers, less those"""
    out = {}
    for n in (*MATTER, "W", "gluon"):
        (out[n],) = {x % 1 for v in _all_of(n) for x in leftover(v, 3)}     # number: colour
    return out


def baryon_number_is_a_charge() -> bool:
    """is there a direction with 1/3 on every quark and nought on every lepton"""
    rows = [(r, sp.Rational(int("L" != n != "e"), 3)) for n in MATTER for r in _all_of(n)]       # number: quarks' third
    m, b = sp.Matrix([_row(r) for r, _ in rows]), sp.Matrix([x for _, x in rows])
    return m.rank() == m.row_join(b).rank()


def a_baryon_and_an_antilepton_are_one_vector() -> set[str]:
    W = _wb()
    return {n for n, same in (("proton", W.proton_is_the_electron_turned_over),
                              ("neutron", W.neutron_is_the_neutrino_of_its_up_quark)) if same()}


def report() -> str:
    by = ", ".join(f"{n} with {x}" for x, n in sorted(mirrors_by_lepton_number().items()))
    return f"the right up quark has l = {', '.join(map(str, lepton_number_of('u')))}; of the twenty mirrors {by}"
