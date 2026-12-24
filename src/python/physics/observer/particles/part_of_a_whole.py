"""What part of its whole a quark is, and which way round the generations' boost goes (run 2965).

THE SHARE. A share adds up over the parts, so it is a charge; a mass's two halves have one, and so have the three
colours. Two directions of E8's eight pass. The second is nought on electron, down and up, so every one that passes
reads 1, 1/3 and 2/3 in size, and the same in all generations, which was not asked for. The number of quarks is no
charge of E8. So once the boost's size is a share, boost_of_the_wheel.py has no other it could take.

NOT THE FACTOR. The proton has the light-like parts 18 and 9, as the electron has. Of the larger an up quark carries 4/9
and a down quark 1/9, along the whole, the share squared; of the smaller 1/9 and 7/9, which is what is left when each
quark has a third of the energy. That looked like the boost's factor, since m^2 is four times one part times the other.
It is not (corrected the same day): it holds for a down quark in the proton of its own generation, and the light masses
belong to ways round all three. There the proton has 12 and 12, the down quark all of it and the up quark none. Why a
share h acts as the factor h is open.

WHICH WAY ROUND. Five ticks swap even and odd ticks and bring the wheel back as it was, so it is the larger part and not
the even one that is meant, and a tick does not tell the middle generation from the lightest. An exchange of two
generations turns the wheel over, and with it the angle and the boost: (delta, k) and (-delta, 1/k) have the same
masses. So that the middle one has the share says only that the boost goes one way against the angle, and that is ONE
SIGN. The sign in use makes the three masses add up to less than without the boost, the other to more.

STILL A CHOICE (ledger: quark_stretch_by_charge), in day_and_height.py: that the size is a share, and with it a size 2 to 7 per cent above the measured. The
sign is that of the nearer way (nearer_way.py, run 2972).
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.observer.particles import boost_of_the_wheel as BW

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7
DAY = 60                                                                    # number: ticks until the lifted day is back
Vec = tuple[int, ...]


# ------------------------------------------------------------------------------------------------ the share

def _halves(sector: str) -> list[tuple[Vec, Vec]]:
    from physics.observer.particles import own_halves as OH
    return [(tuple(int(x) for x in a), tuple(int(x) for x in b)) for a, b in OH.halves(sector)]


@mass_cache()
def _passing() -> tuple[tuple[float, ...], ...]:
    """the charges, as rows to multiply a root with, that are nought on every gluon and alike on a mass's two halves"""
    from physics.observer.particles import least_moved as LM
    from physics.observer.particles import one_dictionary as OD
    form = np.array(LM._tl()._form(), dtype=float)
    rows = [np.array(g) @ form for g in OD._by_name()["gluon"]]
    rows += [(np.array(a) - np.array(b)) @ form for s in BW.SECTORS for a, b in _halves(s)]
    _, sizes, ways = np.linalg.svd(np.array(rows, dtype=float))
    return tuple(tuple(float(x) for x in w @ form) for w in ways[int((sizes > TOL).sum()):])


def charges_that_may_be_a_share() -> int:
    return len(_passing())


def _read(sector: str) -> np.ndarray:
    """a row for each passing charge, a column for each half of the sector"""
    return np.array(_passing()) @ np.array([x for pair in _halves(sector) for x in pair], dtype=float).T


def shares_by_charge() -> dict[str, set[Fraction]]:
    """size against the electron's, over every passing charge that sees the electron, every generation, colour and half"""
    electron = _read("leptons")
    seen = [i for i, row in enumerate(electron) if np.abs(row).max() > TOL]
    out: dict[str, set[Fraction]] = {}
    for s in BW.SECTORS:
        ratios = [abs(x / electron[i][0]) for i in seen for x in _read(s)[i]]
        out[s] = {Fraction(r).limit_denominator(100) for r in ratios}
        assert all(min(abs(r - float(f)) for f in out[s]) < TOL for r in ratios)
    return out


def is_a_charge(values: Mapping[str, Fraction]) -> bool:
    """is there a passing charge with these values on the kinds"""
    table = np.hstack([_read(s) for s in BW.SECTORS]).T
    wanted = np.concatenate([np.full(_read(s).shape[1], float(values[s])) for s in BW.SECTORS])
    found = np.linalg.lstsq(table, wanted, rcond=None)[0]
    return bool(np.abs(table @ found - wanted).max() < TOL)


# ------------------------------------------------------------------------------------------------ the light-like parts

def _day(v: Vec) -> np.ndarray:
    from physics.observer.particles import whole_body as WB
    return np.array(WB._values("day", v))


def _protons() -> tuple[tuple[Vec, ...], ...]:
    from physics.observer.particles import quark_and_its_gluon as QG
    return QG._baryons("proton")


def _whole(parts) -> np.ndarray:
    return _day(tuple(int(x) for x in np.sum(parts, axis=0)))


def _in_two(day: np.ndarray) -> tuple[int, int]:
    """(even ticks, odd ticks), each tick counted by its square"""
    return int(day[::2] @ day[::2]), int(day[1::2] @ day[1::2])


def light_like_parts(name: str) -> tuple[int, int]:
    """the larger and the smaller, of a lepton's body or of the proton's, one for all"""
    wholes = _protons() if name == "proton" else _halves(name)
    (one,) = {tuple(sorted(_in_two(_whole(parts)), reverse=True)) for parts in wholes}
    return one[0], one[1]


def parts_of_the_larger() -> dict[str, set[Fraction]]:
    """what a quark carries along the proton in the larger of its light-like parts, over all protons"""
    from physics.observer.particles import quark_and_its_gluon as QG
    out: dict[str, set[Fraction]] = {q: set() for q in QG.QUARKS}
    for parts in _protons():
        whole = _whole(parts)
        from_tick = int(np.argmax(_in_two(whole)))
        larger = whole[from_tick::2]
        for quark, v in zip(QG.BARYONS["proton"], parts):
            out[quark].add(Fraction(int(_day(v)[from_tick::2] @ larger), int(larger @ larger)))
    return out


def parts_round_the_generations() -> dict[str, tuple[tuple[int, int], tuple[int, int]]]:
    """(larger, smaller) part along the proton: for the heaviest way round the three generations, the one part in its own
    generation's proton and twice the part in another's; for each light one the first less the second"""
    from physics.observer.particles import quark_and_its_gluon as QG
    days = {tuple(int(x) for x in _whole(parts)): parts[QG.BARYONS["proton"].index("down")] for parts in _protons()}
    wholes = [np.array(d) for d in days]
    bodies = {"proton": wholes, "down": [_day(v) for v in days.values()], "up": [_day(_protons()[0][0])] * len(wholes)}
    start, out = int(np.argmax(_in_two(wholes[0]))), {}
    for name, rows in bodies.items():
        both = []
        for first in (start, 1 - start):
            table = np.array([[int(b[first::2] @ w[first::2]) for w in wholes] for b in rows])
            (own,), (other,) = set(table.diagonal()), {table[i, j] for i, j in np.argwhere(~np.eye(len(table), dtype=bool))}
            both.append((int(own + 2 * other), int(own - other)))
        out[name] = ((both[0][0], both[1][0]), (both[0][1], both[1][1]))
    return out


# ------------------------------------------------------------------------------------------------ which way round

@mass_cache()
def _wheel_over_the_ticks() -> tuple[int, ...]:
    """after each tick of the lifted day: 1 if the wheel's direction is as it was, -1 if turned over, 0 if elsewhere"""
    from physics.observer.particles import one_exchange as OE
    tick, wheel = np.asarray(OE._lifted()["day"]), BW._numbers()
    moved, out = np.eye(len(tick)), []
    for _ in range(DAY + 1):
        now = moved @ wheel @ np.linalg.inv(moved)
        out.append(next((s for s in (1, -1) if np.abs(now - s * wheel).max() < TOL), 0))
        moved = tick @ moved
    assert np.abs(moved - tick).max() < TOL
    return tuple(out)


def ticks_that_bring_the_wheel_back() -> tuple[int, ...]:
    return tuple(n for n, s in enumerate(_wheel_over_the_ticks()) if s == 1)


def ticks_that_turn_the_wheel_over() -> tuple[int, ...]:
    return tuple(n for n, s in enumerate(_wheel_over_the_ticks()) if s == -1)


def exchange_turns_the_wheel_over(i: int) -> bool:
    """the exchange of generation i and the next, a symmetry of the equation (beside_the_mirror.py)"""
    from physics.observer.particles import beside_the_mirror as BM
    U = BM._exchange(i)
    return bool(np.abs(U @ BW._numbers() @ np.linalg.inv(U) + BW._numbers()).max() < TOL)


def _boosted(sector: str, angle_way: int, boost_way: int) -> tuple[float, ...]:
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import row_of_brackets as RB
    k = 1 / float(BW.share(sector))
    return tuple(m * k ** (boost_way * g) for m, g in
                 zip(RB.masses(sector, angle_way * float(F.phase(sector))), BW.on_the_wheel(sector)))


def off_when_both_are_turned_over(sector: str) -> float:
    return max(abs(a / b - 1) for a, b in zip(sorted(_boosted(sector, 1, 1)), sorted(_boosted(sector, -1, -1))))


def sums(sector: str) -> tuple[float, float, float]:
    """the three masses added at A = 1: without the boost, with it, with it the other way round"""
    return math.fsum(_boosted(sector, 1, 0)), math.fsum(_boosted(sector, 1, 1)), math.fsum(_boosted(sector, 1, -1))
