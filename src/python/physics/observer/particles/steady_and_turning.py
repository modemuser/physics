"""What tells a down quark from an electron: one tick of three (run 2966).

THREE PARTS. Over the second loop's 24 ticks every one of E8's 240 is a steady part, a part that comes back after three
ticks and a part that is turned over after four, and nothing else. A gluon has the second only, it is colour's; a
generation swap the third only, it is the generations'. The steady part is the electric charge: squared and added over
the loop six times the charge squared.

THE TABLE. A body's squares over the loop:

                    steady   colour   generations
    electron          24        0         18
    down quark       8/3     64/3         18
    up quark        32/3     64/3          0
    proton            24        0         18

A down quark is an electron of whose steady part eight ninths have gone to colour.

THREE NUMBERS. Without the generations' part a body repeats three numbers, tick after tick:

    electron 1 1 1,   down quark 1 1 -1,   up quark 0 0 -2,   proton -1 -1 -1.

One tick of three turned over makes an electron a down quark; which one is its colour. A generation is told the same
way: its part is -1 -1 1 0 and then the same turned over, and which of the three is the odd one is the generation. A
down quark has the electron's turned over, which is the proton's; an up quark has none. Up, up, down in three colours
add up tick by tick, (-2 0 0) + (0 -2 0) + (1 1 -1), and are the electron turned over.

THE BOOST. Its size (boost_of_the_wheel.py, day_and_height.py) is a body's steady amplitude over its whole's: 1, 1/3,
2/3, the means of the three numbers. The steady part is one for all generations, so it gives the size and cannot tell
the light two apart. The stretch is one over it by the modem's rule for two counts, the whole's steady squares and the
body's (one_rule_two_loops.py, run 2967).
"""
from __future__ import annotations

import functools
from fractions import Fraction

from physics.cache import tick_cache
from physics.observer.particles import part_of_a_whole as PW

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
THREE, FOUR = 3, 4                                                         # number: colour's ticks, the generations' wheel's
Vec = tuple[int, ...]
Ticks = tuple[Fraction, ...]


def _loop(v: Vec) -> tuple[int, ...]:
    from physics.observer.particles import whole_body as WB
    return WB._values("second loop", tuple(int(x) for x in v))


def _kinds() -> dict[str, tuple[Vec, ...]]:
    from physics.observer.particles import one_dictionary as OD
    return {k: tuple(tuple(int(x) for x in r) for r in rs) for k, rs in OD._by_name().items()}


# ------------------------------------------------------------------------------------------------ the three parts

@functools.lru_cache(maxsize=None)
def _parts(ticks: tuple[int, ...]) -> tuple[Ticks, Ticks, Ticks]:
    """(steady, what comes back after three ticks and adds up to nought, the rest)"""
    n = len(ticks)
    mean = Fraction(sum(ticks), n)
    beat = [Fraction(sum(ticks[i::THREE]) * THREE, n) - mean for i in range(THREE)]
    rest = tuple(x - mean - beat[i % THREE] for i, x in enumerate(ticks))
    return (mean,) * n, tuple(beat[i % THREE] for i in range(n)), rest


def three_parts_are_all() -> bool:
    """the rest is turned over after four ticks, for every root"""
    def turned_over(rest: Ticks) -> bool:
        return all(rest[(i + FOUR) % len(rest)] == -x for i, x in enumerate(rest))
    return all(turned_over(_parts(_loop(r))[2]) for roots in _kinds().values() for r in roots)


def parts_in_use(kind: str) -> set[tuple[bool, bool, bool]]:
    return {tuple(any(p) for p in _parts(_loop(r))) for r in _kinds()[kind]}


def steady_is_the_charge_squared() -> bool:
    from physics.observer.particles import ticks_and_charges as TC
    return all(sum(x * x for x in _parts(_loop(r))[0]) == 6 * TC.from_the_ticks(r)["Q"] ** 2   # number: 24 / 2^2
               for roots in _kinds().values() for r in roots)


# ------------------------------------------------------------------------------------------------ the bodies

@tick_cache()
def _bodies(name: str) -> tuple[tuple[int, ...], ...]:
    """tick by tick: a kind's bodies in all generations and colours, or the protons"""
    wholes = PW._protons() if name == "proton" else PW._halves(name)
    return tuple(tuple(sum(xs) for xs in zip(*map(_loop, parts))) for parts in wholes)


def split(name: str) -> tuple[Fraction, Fraction, Fraction]:
    """a body's squares over the loop: (steady, colour, generations), one for all"""
    (one,) = {tuple(sum((x * x for x in p), Fraction(0)) for p in _parts(b)) for b in _bodies(name)}
    return one


def beats(name: str) -> set[tuple[int, ...]]:
    """the three numbers a body repeats, without the generations' part"""
    out = set()
    for b in _bodies(name):
        steady, colour, _ = _parts(b)
        three = [steady[i] + colour[i] for i in range(THREE)]
        assert all(x.denominator == 1 for x in three)
        out.add(tuple(int(x) for x in three))
    return out


def generation_beats(name: str) -> set[tuple[int, ...]]:
    """the generations' part over its first four ticks; the next four are the same turned over"""
    rests = {_parts(b)[2][:FOUR] for b in _bodies(name)}
    assert all(x.denominator == 1 for r in rests for x in r)
    return {tuple(int(x) for x in r) for r in rests}


def down_turns_the_electrons_generation_over() -> bool:
    """each down quark's against the electron's of its own generation"""
    electrons, downs = _bodies("leptons"), _bodies("down")
    each = len(downs) // len(electrons)
    return all(_parts(d)[2] == tuple(-x for x in _parts(electrons[i // each])[2]) for i, d in enumerate(downs))


def quarks_add_up_to_the_proton() -> bool:
    """tick by tick the three numbers of the three quarks are the proton's"""
    def three(ticks: tuple[int, ...]) -> tuple[Fraction, ...]:
        steady, colour, _ = _parts(ticks)
        return tuple(steady[i] + colour[i] for i in range(THREE))
    from physics.observer.particles import quark_and_its_gluon as QG
    return all(tuple(map(sum, zip(*(three(_loop(q)) for q in quarks)))) == three(whole)
               and {three(_loop(q)) for q in quarks} <= {tuple(map(Fraction, b)) for k in QG.QUARKS for b in beats(k)}
               for quarks, whole in zip(PW._protons(), _bodies("proton")))


def steady_over_the_wholes(sector: str) -> Fraction:
    """by size: a quark's steady amplitude over the proton's; an electron is its own whole"""
    def steady(name: str) -> Fraction:
        (one,) = {abs(_parts(b)[0][0]) for b in _bodies(name)}
        return one
    return steady(sector) / steady(sector if sector == "leptons" else "proton")
