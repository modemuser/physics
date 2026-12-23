"""The mirror in the middle goes there and back, like every other part (run 2940).

In the central equation half a mirror and one step of the generations went there and back, each way with its own turn; the
mirror S that takes a left half to its right half went one way. Now it goes both,

    M = (S_d + S_d^-1)/2,    S_d = S with its own turn for every quarter,    m^2 = A^2 sum |C M C x|^2.

WHAT TELLS THERE FROM BACK. Not the momentum p, even less odd ticks: backwards an even tick is even. The turn delta is what
changes sign. E9's rule for it (shift_order.py) speaks of any step r of a state. A mirror's step was given delta here, being as
long as a step of the generations; but its part on the clock of two turns over half a frame on, and that leaves delta/2, and
delta for a mirror without such a part (flipping_step.py, run 2944). Turns add step by step.

WHAT IS LEFT. A quarter turn is odd: S and S^-1 take a left half to the right one with opposite signs, so in equal parts
there and back a single mirror joins nothing. With the turn sin(delta/2) is left, on every mode alike: leptons 0.111, down
quarks 0.125, the up quarks' two smaller ones 0.122, and the ratios inside a kind stay. The up quarks' double step
(two_in_one_go.py) is two quarter turns, half a turn, and that is even: it keeps cos(3 delta/2) = 0.933. A carrier's m^2 is a
quarter turn squared, even too, and stays whole. So what stands there and back is W, Z and the heaviest up quark; the eight
others have what the turn leaves.

ITS OWN CONJUGATE. C was that already; M is now, S was not. What is measured has to be (Dirac 1930).

Put in: no new number and no new sentence; the first of the equation's list, there and back, holds for the whole mirror as
for the half. The mean of the two ways is taken, so what is the same both ways counts once.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("a mass joins opposite hands (Dirac 1928, Majorana 1937)",)
TOL = 1e-7


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def _tg():
    from physics.observer.particles import two_in_one_go as TG
    return TG


# ------------------------------------------------------------------------------------------------ what tells there from back

def day_backwards_has_the_same_ticks() -> bool:
    """the sums over even and over odd ticks of g^2, for every root, the day from its hub's root on and run backwards"""
    from physics.math import e8
    from physics.observer.particles import one_exchange as OE
    there = np.rint(OE._day()).astype(int)
    back = np.rint(np.linalg.inv(there)).astype(int)
    roots, form = np.array([tuple(r) for r in e8.ROOTS]), np.array(e8.CARTAN)

    def sides(day: np.ndarray, a: np.ndarray) -> tuple[list[int], list[int]]:
        out = np.zeros((2, len(roots)), dtype=int)
        for t in range(OE._tl()._ticks(day)):
            out[t % 2] += (roots @ form @ a) ** 2
            a = day @ a
        return out[0].tolist(), out[1].tolist()
    return all(sides(there, a) == sides(back, a) for a in roots)


def _mirror_steps(sector: str) -> set[tuple[int, ...]]:
    """right half less left half, for the mirrors that join them"""
    from physics.observer.particles import fewer_put_ins as FP
    return {tuple(x - y for x, y in zip(b, a)) for to in _st()._by_mirrors(sector).values()
            for a, b in to.items() if a in FP._halves(sector)[0]}


def turns_of_a_mirrors_step(sector: str) -> set[Fraction]:
    from physics.observer.particles import shift_order as SO
    return {SO.step(r, sector)[2] for r in _mirror_steps(sector)}


def turns_of_a_double_step(sector: str) -> set[Fraction]:
    """one step to an empty place and one weak one, any two of a pair, one after the other"""
    from physics.observer.particles import shift_order as SO
    out = set()
    for i, j in _tg()._joining("up"):
        for g in _st().turns()[i].mirrors:
            for h in _st().turns()[j].mirrors:
                out.add(SO.then(SO.step(h, sector), SO.step(g, sector))[2])
    return out


# ------------------------------------------------------------------------------------------------ there and back

def _one_way(i: int, delta: Fraction, way: int, moved_only: bool = False) -> np.ndarray:
    """the i-th still turn there (1) or back (-1), with its own turn or the reverse for each quarter; on what it moves, or on
    all"""
    from physics.math import alphabet
    from physics.observer.particles import flipping_step as FS
    t = _st().turns()[i]
    kept, moved, over = _st()._parts(t)
    z = np.exp(alphabet.i() * way * float(delta * FS.of_a_mirror(i)))
    out = way * z * (moved @ t.k) - z * z * over
    return out if moved_only else kept + out


def _one(i: int, delta: Fraction) -> np.ndarray:
    return sum(_one_way(i, delta, way) for way in (1, -1)) / 2


def _two(i: int, j: int, delta: Fraction) -> np.ndarray:
    return sum(_one_way(i, delta, way, True) @ _one_way(j, delta, way, True) for way in (1, -1)) / 2


@tick_cache()
def _acts(delta: Fraction) -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """for the eight and the pairs in one go: the mirror there and back, counted by its quarter turns as a carrier is
    (swap_count.py, run 2947), and the half mirror there and back"""
    from physics.observer.particles import swap_count as SC
    one = [(_one(i, delta) @ SC.root_of_quarter_turns(i), half) for i, (_, half) in enumerate(_st()._acts())]
    return tuple(one + [(_two(i, j, delta) @ SC.root_of_quarter_turns(i, j), half) for (i, j), _, half in _tg()._acts()])


def back_undoes_there() -> bool:
    d = Fraction(1, 5)                                                      # number: any turn
    one = np.eye(len(_st().turns()[0].k))
    return all(np.abs(_one_way(i, d, -1) @ _one_way(i, d, 1) - one).max() < TOL for i in range(len(_st().turns())))


def _is_own_conjugate(x: np.ndarray) -> bool:
    """in E8's own form, whose still directions are not at right angles in the bracket's basis"""
    from physics.observer.particles import neutral_mass as NM
    y = NM._forms()[1] @ x
    return bool(np.abs(y - y.conj().T).max() < TOL)


def left_without_the_turn() -> dict[str, tuple[int, ...]]:
    """the joins there and back in equal parts, squared, on the modes (kept, omega, conj omega)"""
    from physics.observer.particles import one_formula as F
    out = {}
    for s in F.SECTORS:
        total = sum(m.conj().T @ m for M, _ in _acts(Fraction(0)) for m in (_st()._onto(s, M),))
        out[s] = tuple(round(float(x)) for x in np.diag(total).real)
        assert np.abs(total - np.diag(out[s])).max() < TOL
    return out


def own_conjugate(sector: str) -> bool:
    from physics.observer.particles import shift_order as SO
    d = SO.step_angle(sector)
    both = [half + SO._generation_step(d) for _, half in _acts(d)] + [M for M, _ in _acts(d)]
    return all(map(_is_own_conjugate, both))


def one_way_is_its_own_conjugate() -> bool:
    return any(_is_own_conjugate(S) for S, _ in _st()._acts())


# ------------------------------------------------------------------------------------------------ the equation

@tick_cache()
def masses_squared(sector: str, half: int = 0) -> tuple[float, ...]:
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    roots, d = FP._halves(sector)[half], SO.step_angle(sector)
    return _st()._table(roots, M._modes(roots), d, _acts(d))


@tick_cache()
def neutrinos_squared(delta: Fraction) -> tuple[float, ...]:
    from physics.observer.particles import neutrino_mirror as N
    return _st()._table(list(N.neutrinos()), N._columns(N.neutrinos()), delta, _acts(delta))


def quarter_turns_squared_are_even() -> bool:
    """k^2 is what a carrier counts, and (-k)^2 is the same"""
    ST = _st()
    return all(ST._carriers_under(-t.k) == ST._carriers_under(t.k) for t in ST.turns())
