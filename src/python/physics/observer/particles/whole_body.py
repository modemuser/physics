"""First count, second count, and the whole body (run 2933).

A tick reads a body by g_t = <v, a(t)>. Added up, a loop's ticks read the one direction the loop leaves still:

    sum g = -6 Y over the day,   even less odd = -30 T3,   sum g = -12 Q over the second loop.

That is the first count, and it changes sign with the opposite. The second, the squares, does not: it is how far the ticks'
mirrors move the body, E and p (hub_ticks.py, run 2927). The day's two sums are CRY-1637's.

A quark is not found alone. Up, up and down in three colours, both halves of each, add up to minus the electron's body, so the
proton has the electron's E = 27, |p| = 9 and delta = 2/9, which its quarks do not. By hand, with SU(5)'s ten carrying a
generation's part g_i and its five-bar G_k: the left halves give g_i + g_j + g_k, the right ones -g_i - g_j - G_k, together
g_k - G_k, the lepton body of the down quark's generation turned over. That the quark roots of a proton add up to a positron's
is ONE-553; here both halves do.

An up quark's halves are joined by E8 across two generations only, Q_i - u_j = nu_k (four_clocks.py, run 2934); the proton's
two up quarks cross, Q_i u_j and Q_j u_i, and the sum is the same. A neutron of Q_i u_j and the down quarks of the two
generations other than i is minus that neutrino: E = 15, |p| = 3. Its other forty-two in fifty-four are longer or shorter sums
with no such name. Run 2933 paired the up quark within one generation, which E8 does not join.
"""
from __future__ import annotations

import functools
import itertools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
QUARKS = {"up": ("Q_up", "u"), "down": ("Q_down", "d")}
PROTON = ("up", "up", "down")


def _tt():
    from physics.observer.particles import tetrahedron as TT
    return TT


def _add(*vs: Vec) -> Vec:
    return tuple(sum(x) for x in zip(*vs))


# ------------------------------------------------------------------------------------------------ the two counts

@functools.lru_cache(maxsize=None)
def _loop(name: str) -> tuple[Vec, ...]:
    """the hub's root carried round the loop"""
    from physics.observer.particles import one_exchange as OE
    from physics.observer.particles import two_loops as TL
    step = np.asarray({"day": OE._day, "second loop": OE.second_loop}[name](), dtype=int)
    out = [np.array(_tt()._tb()._at(0), dtype=int)]
    for _ in range(TL._ticks(step) - 1):
        out.append(step @ out[-1])
    return tuple(_tt()._plain(a) for a in out)


@functools.lru_cache(maxsize=None)
def _values(name: str, v: Vec) -> tuple[int, ...]:
    return tuple(_tt()._ip(v, a) for a in _loop(name))


def _reads(count) -> tuple[str, Fraction] | None:
    """the charge a count is on all 240 roots, and how many times it"""
    from physics.observer.particles import one_formula as F
    rows = [(count(r), F.charges(r)[:2]) for r in _tt()._tb()._roots()]
    found = []
    for name, of in (("Y", lambda y, t: y), ("T3", lambda y, t: t), ("Q", lambda y, t: y + t)):
        times = {Fraction(c) / of(*q) for c, q in rows if of(*q)}
        if len(times) == 1 and all(c == 0 for c, q in rows if not of(*q)):
            found.append((name, times.pop()))
    return found[0] if len(found) == 1 else None


def first_counts() -> dict[str, tuple[str, Fraction] | None]:
    def less(r: Vec) -> int:
        g = _values("day", r)
        return sum(g[0::2]) - sum(g[1::2])
    return {"day": _reads(lambda r: sum(_values("day", r))), "day, even less odd": _reads(less),
            "second loop": _reads(lambda r: sum(_values("second loop", r)))}


# ------------------------------------------------------------------------------------------------ the whole body

@functools.lru_cache(maxsize=None)
def _leptons() -> tuple[Vec, ...]:
    """the electron's body in each generation: both halves"""
    return tuple(_add(a[0], b[0]) for a, b in zip(_tt()._halves("L"), _tt()._halves("e")))


def _colour(r: Vec) -> Vec:
    return tuple(_tt()._ip(r, g) for g in _tt()._gluons())


@functools.lru_cache(maxsize=None)
def _quarks(flavour: str) -> tuple[dict[Vec, Vec], ...]:
    """for each generation, colour -> the quark's body, both halves of that colour"""
    left, right = (_tt()._halves(n) for n in QUARKS[flavour])
    return tuple({_colour(a): _add(a, b) for a in ls for b in rs if _colour(a) == _colour(b)} for ls, rs in zip(left, right))


@functools.lru_cache(maxsize=None)
def _protons() -> tuple[tuple[tuple[int, ...], Vec], ...]:
    """(generations, body) for three quarks in three colours; the two alike in one order only"""
    colours = sorted(_quarks("up")[0])
    out = {}
    for order in itertools.permutations(colours):
        for gens in itertools.product(range(3), repeat=3):                  # number: generations, colours
            key = frozenset(zip(PROTON, gens, order))
            out[key] = (gens, _add(*(_quarks(f)[g][c] for f, g, c in zip(PROTON, gens, order))))
    return tuple(out.values())


def protons() -> int:
    return len(_protons())


def proton_is_the_electron_turned_over() -> bool:
    turned = {_tt()._opp(v) for v in _leptons()}
    return all(v in turned for _, v in _protons())


def generation_of_a_proton_is_its_downs() -> bool:
    return all(v == _tt()._opp(_leptons()[gens[-1]]) for gens, v in _protons())


@functools.lru_cache(maxsize=None)
def read(name: str) -> tuple[Fraction, Fraction, Fraction]:
    """E, |p| and delta = (E^2 - p^2)/(4 E^2), one value for all of the name's bodies"""
    from physics.observer.particles import one_formula as F
    bodies = {"electron": _leptons, "proton": lambda: [v for _, v in _protons()], "neutron": _neutrons}[name]()
    ((E, p),) = {(F.energy(v), abs(F.momentum(v))) for v in bodies}
    return E, p, Fraction(E * E - p * p, 4 * E * E)


def three_downs_are_an_electron_unseen() -> bool:
    """three left ones against the right electron, three right ones against the left: one part along the SU(4)"""
    TT = _tt()
    pairs = (("Q_down", "e"), ("d", "L"))
    return all(TT._ip(_add(*qs), r) == TT._ip(e, r) for quark, lepton in pairs
               for qs, (e,) in zip(TT._halves(quark), TT._halves(lepton)) for r in TT._unseen())


# ------------------------------------------------------------------------------------------------ the neutron

@functools.lru_cache(maxsize=None)
def _joined() -> tuple[tuple[tuple[int, ...], tuple[int, int], Vec], ...]:
    """(which colour the up quark has and which the downs, (i, j), the body) for every neutron whose quarks E8 joins: the up
    quark's halves of generations i and j, each down quark's of one"""
    TT = _tt()
    left, right = ([{_colour(r): r for r in g} for g in TT._halves(n)] for n in QUARKS["up"])
    out = []
    for c, first, second in itertools.permutations(sorted(left[0])):
        if first > second:
            continue
        for (i, q), (j, u) in itertools.product(enumerate(left), enumerate(right)):
            if TT._minus(q[c], u[c]) in TT._tb()._roots():
                for a, b in itertools.product(range(len(left)), repeat=2):
                    out.append(((*c, a, b), (i, j), _add(q[c], u[c], _quarks("down")[a][first], _quarks("down")[b][second])))
    return tuple(out)


def _neutrons() -> tuple[Vec, ...]:
    """those with the down quarks of the two generations other than the up quark's left half's"""
    return tuple(v for (*_, a, b), (i, _j), v in _joined() if len({a, b, i}) == 3)                # number: generations


def neutron_is_the_neutrino_of_its_up_quark() -> bool:
    from physics.observer.particles import four_clocks as FC
    joins, nus = FC.up_joins(), FC.neutrinos()
    return all(v == _tt()._opp(nus[joins[ij]]) for (*_, a, b), ij, v in _joined() if len({a, b, ij[0]}) == 3)   # number: same


def neutrons_joined() -> dict[str, int]:
    """for one laying of the colours, the same for all"""
    from physics.observer.particles import four_clocks as FC
    turned = {_tt()._opp(v) for v in FC.neutrinos()}
    colours = len(_quarks("up")[0])
    every, some = len(_joined()), sum(v in turned for *_, v in _joined())
    assert every % colours == some % colours == 0
    return {"all": every // colours, "a neutrino turned over": some // colours}


def neutron_over_proton() -> float:
    def m2(name: str) -> Fraction:
        E, p, _ = read(name)
        return E * E - p * p
    return math.sqrt(m2("neutron") / m2("proton"))


def measured_neutron_over_proton() -> float:
    from physics.data import pdg
    return pdg.mass("S017").value / pdg.mass("S016").value


def report() -> str:
    return (f"m = sqrt(E^2 - p^2), neutron over proton: {neutron_over_proton():.3f}, measured {measured_neutron_over_proton():.5f}; "
            f"the neutron's (E, |p|, delta) {', '.join(map(str, read('neutron')))}, the proton's {', '.join(map(str, read('proton')))}")
