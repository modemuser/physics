"""Proton and neutron as a join of three arms, the three colours (run 2969).

ON THREE TICKS, the generations' part left out (steady_and_turning.py), an electron is 1 1 1, an up quark one MARK of 2,
turned over, at the tick of its colour, and a down quark the same mark and an electron. A proton is three marks, one in
each colour, and one electron, -1 -1 -1; a neutron three marks and two electrons, 0 0 0. So a neutron is a proton and an
electron, but for the generations' part.

THE PROTON'S TABLE. A row for each colour the down quark can have, a column for each colour, the charge there: 2/3 J -
1, J all ones. It is the net's scattering rule 2/k J - 1 (observer.quantum.net) for k = 3 arms: over to another arm 2/3,
back into its own -1/3. The mean of a mark is 2/3, and the electron takes 1 off where the down quark is. Done twice it
is nothing done, so the squares of a row, 4/9, 4/9 and 1/9, add up to one: they are shares of one whole. Of the four
kinds of three quarks only the proton's do.

THE NEUTRON'S TABLE, a row for each colour the up quark can have: 1 - J/3, what is left when the mean is taken away.
Done twice it is done once. The proton's rule is the mirror made of it, S = 1 - 2 N.

NO SYMMETRY OF E8 is meant: the rule keeps the steady part and turns colour over, and 162 of the 240 would go where no
root is. That something goes round the three colours by this rule, step by step, is not shown.

THE JOIN takes, in squares over the second loop, 64 of colour from both and from the proton nothing of the steady part.
The neutron's whole has no steady part, so the modem's rule for two counts (one_rule_two_loops.py) gives no height
against it: a quark's whole can be the proton, or the one electron's charge that both nucleons are counted in, and not
the nucleon it happens to be in.
"""
from __future__ import annotations

import collections
from fractions import Fraction

import numpy as np

from physics.observer.particles import part_of_a_whole as PW
from physics.observer.particles import quark_and_its_gluon as QG
from physics.observer.particles import steady_and_turning as SAT

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
ARMS, MARK = 3, -2                                                      # number: the three colours; an up quark's one tick
ELECTRON = (1, 1, 1)
Vec = tuple[int, ...]
Three = tuple[int, ...]
Table = tuple[tuple[Fraction, ...], ...]


def _add(vectors) -> Vec:
    return tuple(int(x) for x in np.sum(list(vectors), axis=0))


def _three(body: Vec) -> Three:
    """steady part and colour on the three ticks"""
    steady, colour, _ = SAT._parts(SAT._loop(body))
    out = [steady[i] + colour[i] for i in range(ARMS)]
    assert all(x.denominator == 1 for x in map(Fraction, out))
    return tuple(int(x) for x in out)


def _less_electrons(three: Three) -> tuple[int, int]:
    """(the colour of the mark, how many electrons beside it) of one quark"""
    for electrons in (0, 1):
        rest = [x - electrons * e for x, e in zip(three, ELECTRON)]
        if sorted(rest) == [MARK, 0, 0]:
            return rest.index(MARK), electrons
    raise ValueError(three)


# ------------------------------------------------------------------------------------------------ marks and electrons

def on_three_ticks(sector: str) -> set[Three]:
    return {_three(_add(halves)) for halves in PW._halves(sector)}


def made_of(name: str) -> set[tuple[int, int]]:
    """(marks in colours all different, electrons) of three quarks"""
    out = set()
    for quarks in QG._baryons(name):
        read = [_less_electrons(_three(q)) for q in quarks]
        out.add((len({colour for colour, _ in read}), sum(e for _, e in read)))
    return out


def whole_on_three_ticks(name: str) -> set[Three]:
    return {_three(_add(quarks)) for quarks in QG._baryons(name)}


def left_of_the_decay() -> set[Three]:
    """a neutron less a proton less an electron"""
    return {tuple(n - p - e for n, p, e in zip(a, b, c)) for a in whole_on_three_ticks("neutron")
            for b in whole_on_three_ticks("proton") for c in on_three_ticks("leptons")}


# ------------------------------------------------------------------------------------------------ the tables

def scattering(arms: int, size: int | None = None) -> Table:
    """2/k J - 1; for one arm nothing happens, written on `size` places"""
    if size is not None and arms == 1:
        return tuple(tuple(Fraction(int(i == j)) for j in range(size)) for i in range(size))
    return tuple(tuple(Fraction(2, arms) - int(i == j) for j in range(arms)) for i in range(arms))


def mean() -> Table:
    return tuple(tuple(Fraction(1, ARMS) for _ in range(ARMS)) for _ in range(ARMS))


def table(name: str) -> Table:
    """the charge at each colour, the electron's being -1; a row for each colour of the quark that is alone of its kind"""
    kinds = QG.BARYONS[name]
    alone = next(i for i, k in enumerate(kinds) if kinds.count(k) == 1)
    rows: dict[int, set[tuple[Fraction, ...]]] = collections.defaultdict(set)
    for quarks in QG._baryons(name):
        read = {_less_electrons(_three(q))[0]: -Fraction(sum(_three(q)), ARMS) for q in quarks}
        rows[_less_electrons(_three(quarks[alone]))[0]].add(tuple(read[c] for c in range(ARMS)))
    assert sorted(rows) == list(range(ARMS)) and all(len(r) == 1 for r in rows.values())
    return tuple(next(iter(rows[c])) for c in range(ARMS))


def roots_without_an_image() -> int:
    """of the 240, how many have no partner of the same charge and the opposite colour"""
    from physics.observer.particles import least_moved as LM
    from physics.observer.particles import one_dictionary as OD
    from physics.observer.particles import ticks_and_charges as TC
    kinds = OD._by_name()
    gluons = np.array(kinds["gluon"], dtype=int) @ np.array(LM._tl()._form(), dtype=int)
    read = [(tuple(int(x) for x in gluons @ np.array(r, dtype=int)), TC.from_the_ticks(tuple(int(x) for x in r))["Q"])
            for roots in kinds.values() for r in roots]
    there = set(read)
    return sum((tuple(-x for x in colour), charge) not in there for colour, charge in read)


# ------------------------------------------------------------------------------------------------ the join

def _squares(body: Vec) -> tuple[Fraction, Fraction]:
    steady, colour, _ = SAT._parts(SAT._loop(body))
    return Fraction(sum(x * x for x in steady)), Fraction(sum(x * x for x in colour))


def join_takes(name: str) -> set[tuple[Fraction, Fraction]]:
    """(steady, colour): the three quarks' squares less the whole's"""
    out = set()
    for quarks in QG._baryons(name):
        parts = [_squares(q) for q in quarks]
        whole = _squares(_add(quarks))
        out.add((sum(p[0] for p in parts) - whole[0], sum(p[1] for p in parts) - whole[1]))
    return out


def shares_add_up() -> tuple[str, ...]:
    """the kinds of three quarks whose steady squares add up to the whole's"""
    return tuple(name for name in QG.BARYONS if {steady for steady, _ in join_takes(name)} == {0})
