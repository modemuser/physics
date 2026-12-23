"""The electron is what every body is compared with (run 2970).

THE ELECTRON stands on its own, has no colour, and its three ticks are alike, 1 1 1: the generations' part left out, all
of its second loop is steady. Of electron, down and up quark it is the only one.

A PROTON'S BODY IS AN ELECTRON'S TURNED OVER, the whole vector, in all 81 protons, of the generation of the down quark
in it. So up, up, down and an electron, a hydrogen atom, add up to nothing. What the day counts for a down quark, the
least whole without colour (quark_and_its_gluon.py), is that vector: the angle 2/9 is the electron's own, and the word
proton is not needed. A neutron's body is none of the electrons'.

WHY A DOWN QUARK AND NOT AN UP QUARK. In E9's form a down quark has -2 with the electron of its own generation and 2
with the other two; an up quark has -2 with all three. It does not tell them apart, and it is counted by its own body,
12/49.

THE YARDSTICK of the second loop is the electron's steady part, 24, for all three (one_rule_two_loops.py), itself
included: its own height is nought because it is compared with itself. It was the proton's for the quarks before, the
same number, and a neutron showed that it cannot be the nucleon a quark is in (three_arms.py). That the comparison is
made is still put in (day_and_height.py).

A NEUTRAL body has no steady part. Against the electron the modem's rule gives it no finite height: neutron, neutrino
and Higgs are not measured by this yardstick.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.observer.particles import part_of_a_whole as PW
from physics.observer.particles import quark_and_its_gluon as QG
from physics.observer.particles import steady_and_turning as SAT

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
ELECTRON, SECTORS = "leptons", ("leptons", "down", "up")
Vec = tuple[int, ...]


def _add(vectors) -> Vec:
    return tuple(int(x) for x in np.sum(list(vectors), axis=0))


def _opposite(v: Vec) -> Vec:
    return tuple(-x for x in v)


def _bodies(sector: str) -> list[Vec]:
    return [_add(halves) for halves in PW._halves(sector)]


def turned_over_electrons(name: str) -> tuple[int, int]:
    """(how many of these three quarks have an electron's body turned over, of how many)"""
    electrons = {_opposite(e) for e in _bodies(ELECTRON)}
    all_of_them = QG._baryons(name)
    return sum(_add(quarks) in electrons for quarks in all_of_them), len(all_of_them)


def atoms_that_add_up_to_nothing() -> int:
    """protons for which one electron makes the sum nought"""
    electrons = _bodies(ELECTRON)
    return sum(sum(not any(_add((*quarks, e))) for e in electrons) == 1 for quarks in QG._baryons("proton"))


def counted_is_the_electron(sector: str) -> bool:
    """is what the day counts for the equation an electron's body, either way round"""
    electrons = set(_bodies(ELECTRON))
    return all(tuple(map(int, v)) in electrons or _opposite(v) in electrons for v in QG.counted_bodies(sector))


def form_with_the_electrons(quark: str) -> set[tuple[int, ...]]:
    """a quark's body in E9's form with the three electrons', the values in order"""
    from physics.observer.particles import least_moved as LM
    form = np.array(LM._tl()._form(), dtype=int)
    electrons = np.array(_bodies(ELECTRON), dtype=int)
    return {tuple(sorted(int(x) for x in electrons @ form @ np.array(b, dtype=int))) for b in _bodies(quark)}


def tells_the_electron_of_its_proton() -> bool:
    """the electron that a down quark has -2 with is the one that its proton is, turned over"""
    from physics.observer.particles import least_moved as LM
    form = np.array(LM._tl()._form(), dtype=int)
    down = QG.BARYONS["proton"].index("down")
    for quarks in QG._baryons("proton"):
        own = [e for e in _bodies(ELECTRON) if int(np.array(e) @ form @ np.array(quarks[down], dtype=int)) == -2]
        if own != [_opposite(_add(quarks))]:
            return False
    return True


def steady_only() -> tuple[str, ...]:
    """the sectors with no part but the steady one, the generations' left out"""
    return tuple(s for s in SECTORS if SAT.split(s)[1] == 0)


# ------------------------------------------------------------------------------------------------ the yardstick

def yardstick() -> Fraction:
    """squares of the electron's steady part over the second loop"""
    return SAT.split(ELECTRON)[0]


def height_of(steady: Fraction) -> float:
    """phi of a body with these steady squares, by the modem's rule for two counts, e^(2 phi) = a/b"""
    from physics.modem import projection
    whole = math.lcm(yardstick().denominator, steady.denominator)
    return projection.from_counts(int(steady * whole), int(yardstick() * whole)).phi


def steady_of_neutral_roots() -> set[Fraction]:
    """squares of the steady part of every root without electric charge, the neutrinos and the Higgs-like among them"""
    from physics.observer.particles import one_dictionary as OD
    from physics.observer.particles import ticks_and_charges as TC
    out = set()
    for roots in OD._by_name().values():
        for r in (tuple(int(x) for x in r) for r in roots):
            if TC.from_the_ticks(r)["Q"] == 0:
                out.add(Fraction(sum(x * x for x in SAT._parts(SAT._loop(r))[0])))
    return out
