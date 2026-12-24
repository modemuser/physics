"""The day gives a mass its angle, the second loop its height: two rules beside the central equation (run 2952).

THE SET, for a charged particle with n mirrors between its halves, on the k-th place of the generations' wheel:

    energy   E = 15 w^2 + 10 c^2 + 6 r^2 + s^2, the squares of the day's ticks; by the charges 6|v|^2 - 6 Y^2 + 18 T3^2 + 4 b_3,
    angle    delta = (even)(odd)/E^2, the same squares on the even and on the odd ticks,
    height   h = |sum of the second loop's ticks|, the electron's as one,
    mass     m = A n sqrt(b(n half turns + (2n - 1) delta)) b(theta + sigma) b(theta - sigma) h^(-J),

b(x) = cos^2(x/2) a turn there and back, theta = delta + k/3 of a turn, sigma half the mirrors (row_of_brackets.py).

J is the wheel's own direction, 0, 1, -1 on k = 0, 1, 2. All but h^(-J) and the corner below is the central equation,
which has the corner since run 2963 and has no height.

THE CORNER. Gluons and X, an SU(4), commute with every part of the equation but delta (tetrahedron.py). Turn the day by
them and an electron and a down quark have the very same counts, 18 : 9 at one place and 26 : 25 at three; an up quark
has 20 : 15 at all six. The equation's 26 : 25 for a down quark says that the day stands where the positron does. Put
in until run 2963: the day stands at the body's own corner, where it counts least; so 2/9 for both.

THE HEIGHT is what tells them apart. The second loop's ticks add up to -12 Q (whole_body.py): 1, 2/3, 1/3 for electron,
up and down. PUT IN: a mass has the factor h^(-J). J adds up to nought over the generations, so the three factors 1,
1/h, h multiply to one, and the electron's are one each.

KOIDE'S RELATION, EXTENDED. The wheel's T_k = 2 cos(delta + k/3 turn) add up to nought and their squares to 6. With x_k
the root of a mass without its height and its mirrors' factor, x_k = a (stay_k + T_k), so

    sum over k of (x_k/a - stay_k)^2 = 6,    a = sum x_k / sum stay_k.

With one mirror each and height one stay_k is sqrt2 and this is Koide's 2/3. For the down quarks it is Koide's relation
on m_d/3, 3 m_s, m_b; for the up quarks the top stays by 1, with two mirrors.

Since run 2962 (quark_and_its_gluon.py) both are said by the whole a quark is in: the corner is where the proton of the down
quark's generation stands, and h is the quark's share of the proton's sum, its charge.

The power -J is no choice (boost_of_the_wheel.py, run 2964): E8 has one direction that nothing in the equation sees, on
matter it is J, and a stretch along it, a boost, can do nothing else. Put in is its size: that it is a share. Which share
is no choice either, and that the middle generation has it is one sign (part_of_a_whole.py, run 2965). The share is
that of the second loop's steady part, the mean of three ticks: 1 1 1 and 1 1 -1 (steady_and_turning.py, run 2966). The rule
that makes a stretch of it is the angle's own (one_rule_two_loops.py, run 2967). The whole is the electron for all
three, since a proton's body is an electron's turned over (electron_as_yardstick.py, run 2970). The sign is that of the nearer way
(nearer_way.py, run 2972). That the two are read by the modem's rule is the first sentence of the equation: after one boost
and no other they read alike (two_boosts.py, run 2973). Put in is which two.

Both rules were found after the measured masses had been seen (diary, 23 Dec). What in E8 makes them is not known.
"""
from __future__ import annotations

import collections
import math
from fractions import Fraction

import numpy as np

from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("the part of a body along the charge's direction is compared with the electron's",)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9
PLACES = 3                                                                  # number: the generations' wheel
SQUARES = 6                                                                 # number: the sum of T_k^2, 4 times 3/2


def _tt():
    from physics.observer.particles import tetrahedron as TT
    return TT


def _third():
    from physics.observer.particles import a_third_of_colour as TC
    return TC


# ------------------------------------------------------------------------------------------------ the angle

def _bodies(sector: str) -> tuple[Vec, ...]:
    from physics.observer.particles import own_halves as OH
    return OH.fused(sector)


@mass_cache()
def _places(v: Vec) -> tuple[Vec, ...]:
    """where the mirrors of the gluons and the X take a body"""
    T, seen, todo = _tt(), {v}, [v]
    while todo:
        x = todo.pop()
        for a in T._unseen():
            c = T._ip(x, a)
            y = tuple(p - c * q for p, q in zip(x, a))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return tuple(sorted(seen))


def _count(v: Vec) -> tuple[int, int]:
    """the ticks' squares, on the even ticks and on the odd ones"""
    from physics.observer.particles import hub_ticks as HT
    return tuple(int(x) for x in HT._even_odd(v))


def _turned(v: Vec) -> dict[tuple[int, int], int]:
    return dict(collections.Counter(tuple(sorted(_count(x), reverse=True)) for x in _places(v)))


def counts_of_a_turned_day(sector: str) -> dict[tuple[int, int], int]:
    """(even, odd), the more first -> at how many places; one answer for all bodies of the kind"""
    found = [_turned(v) for v in _bodies(sector)]
    assert all(x == found[0] for x in found)
    return found[0]


def down_meets_its_own_positron() -> bool:
    T = _tt()
    left, right = T._halves("L"), T._halves("e")
    positrons = [T._opp(tuple(x + y for x, y in zip(a[0], b[0]))) for a, b in zip(left, right)]
    met = [[g for g, p in enumerate(positrons) if p in _places(v)] for v in _bodies("down")]
    own = collections.Counter(g for (g,) in met)
    return all(len(x) == 1 for x in met) and set(own.values()) == {len(met) // len(positrons)} and len(own) == PLACES


@mass_cache()
def angle(sector: str) -> Fraction:
    """(ansatz: ticks_gathered)"""
    if config.get("ticks_gathered") == "in their own order":
        from physics.observer.particles import day_of_sixty as DS
        return DS.own_order_angle(sector)
    a, b = min(counts_of_a_turned_day(sector), key=sum)
    return Fraction(a * b, (a + b) ** 2)


# ------------------------------------------------------------------------------------------------ the height

@mass_cache()
def _sum_of_the_second_loop(sector: str) -> int:
    from physics.observer.particles import own_halves as OH
    from physics.observer.particles import whole_body as WB
    (one,) = {abs(sum(WB._values("second loop", r))) for pair in OH.halves(sector) for r in pair}
    return one


def height(sector: str) -> Fraction:
    """a quark's part of the electron's charge, 1/3 and 2/3 (ansatz: quark_stretch_by_charge; 'none': no stretch)"""
    if config.get("quark_stretch_by_charge") == "none":
        return Fraction(1)
    return Fraction(_sum_of_the_second_loop(sector), _sum_of_the_second_loop("leptons"))


@mass_cache()
def _direction() -> np.ndarray:
    """J = (P - P^-1)/(i sqrt3) on the 248"""
    from physics.math import alphabet
    from physics.observer.particles import still_turns as ST
    P = np.asarray(ST._step())
    return (P - np.linalg.inv(P)) / (alphabet.i() * math.sqrt(PLACES))


def along_the_wheel(sector: str) -> tuple[int, ...]:
    """J on the wheel's places k = 0, 1, 2, P's value there the k-th third of a turn, for both halves"""
    from physics.math import alphabet
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import still_turns as ST
    P, third, out = np.asarray(ST._step()), float(alphabet.turn()) / PLACES, set()
    for half in FP._halves(sector):
        V = M._modes(half)
        at = {round(float(np.angle(v.conj() @ P @ v)) / third) % PLACES: v for v in V.T}
        out.add(tuple(round(float((at[k].conj() @ _direction() @ at[k]).real)) for k in range(PLACES)))
    (one,) = out
    return one


def wheel_is_unseen() -> bool:
    """J commutes with the step, the equation's eight turns, the gluons and the X"""
    from physics.observer.particles import still_turns as ST
    J, T = _direction(), _tt()
    others = [np.asarray(ST._step()), *(t.k for t in ST.turns()), *(T._ad(r) for r in T._unseen())]
    return all(np.abs(J @ x - x @ J).max() < TOL for x in others)


def factors(sector: str) -> tuple[Fraction, ...]:
    """h^(-J) on the places k = 0, 1, 2; J = 1 is the lightest, so one over h there"""
    return tuple(height(sector) ** -j for j in along_the_wheel(sector))


# ------------------------------------------------------------------------------------------------ the masses

def _mirrors_factor(sector: str) -> tuple[tuple[float, float], ...]:
    """(what the mirrors leave there and back, by how much a state stays) on each place"""
    from physics.math import alphabet
    d, quarter = float(angle(sector)), float(alphabet.turn()) / 4           # number: a mirror's quarter
    return tuple((strong * abs(math.cos(n * quarter + by * d)), stay)
                 for n, _, by, strong, stay in _third()._mirrors(sector))


@mass_cache()
def masses(sector: str) -> tuple[float, ...]:
    """at A = 1, on the places k = 0, 1, 2: the heaviest, the lightest, the middle one"""
    from physics.observer.particles import row_of_brackets as RB
    return tuple(m * float(f) for m, f in zip(RB.masses(sector, float(angle(sector))), factors(sector)))


def masses_by_matrix(sector: str) -> tuple[float, ...]:
    """sorted: the central equation's matrices at this angle, with h^(-J) as an element beside them"""
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import fewest_turns as FT
    from physics.observer.particles import mode_apart as M
    J, h = _direction(), float(height(sector))
    D = np.eye(len(J)) + (1 / h - 1) * (J @ J + J) / 2 + (h - 1) * (J @ J - J) / 2
    return tuple(math.sqrt(x) for x in FT.table(sector, D @ M._modes(FP._halves(sector)[0]), angle(sector)))


# ------------------------------------------------------------------------------------------------ Koide's relation, extended

def extended(sector: str, by_place) -> float:
    """sum of (x/a - stay)^2 of three masses on the places k = 0, 1, 2: 6 if they stand on the wheel"""
    parts = _mirrors_factor(sector)
    x = [math.sqrt(m / there / float(f)) for m, (there, _), f in zip(by_place, parts, factors(sector))]
    a = sum(x) / sum(stay for _, stay in parts)
    return sum((y / a - stay) ** 2 for y, (_, stay) in zip(x, parts))


# ------------------------------------------------------------------------------------------------ against the measured

RATIOS = {"s/d": ("down", 2, 1), "b/s": ("down", 0, 2), "c/u": ("up", 2, 1), "t/c": ("up", 0, 2)}   # number: places over places


def ratio(name: str) -> float:
    sector, over, under = RATIOS[name]
    m = masses(sector)
    return m[over] / m[under]


def _measured(name: str) -> tuple[float, float]:
    from physics.data import quark_masses as QM
    return QM.ratio(name)


def hits(name: str, errors: int = 2) -> bool:
    value, error = _measured(name)
    return abs(ratio(name) - value) <= errors * error


def _before(name: str) -> float:
    from physics.observer.particles import one_formula as F
    sector, over, _ = RATIOS[name]
    return F.ratios(sector)[1 if over == 0 else 0]


def report(name: str) -> str:
    value, error = _measured(name)
    return (f"{name}: {ratio(name):.4g} against {value:.4g} +- {error:.2g} ({100 * (ratio(name) / value - 1):+.1f} per cent; "
            f"the central equation alone {_before(name):.4g})")


def leptons_off() -> float:
    from physics.observer.particles import extended_koide as EK
    return max(abs(a / b - 1) for a, b in zip(EK._ratios(sorted(masses("leptons"))), EK._ratios(EK.measured("leptons"))))


def _product(by_place) -> float:
    heavy, light, middle = by_place
    return light * middle / heavy ** 2


def balance(sector: str) -> float:
    """the light mass times the middle one over the heaviest squared, against the leptons', in the equation"""
    return _product(masses(sector)) / _product(masses("leptons"))


def _measured_places(sector: str, shift: dict[str, float] | None = None) -> tuple[float, ...]:
    """measured masses on the places k = 0, 1, 2, the middle one as unit; shift: a ratio's change in its errors"""
    from physics.observer.particles import extended_koide as EK
    if sector == "leptons":
        light, middle, heavy = EK.measured(sector)
        return heavy / middle, light / middle, 1.0
    at = {}
    for name, (s, over, _) in RATIOS.items():
        if s == sector:
            value, error = _measured(name)
            at[over] = value + (shift or {}).get(name, 0.0) * error
    return at[0], 1 / at[2], 1.0


def balance_measured(sector: str) -> tuple[float, float]:
    value = _product(_measured_places(sector)) / _product(_measured_places("leptons"))
    rel = {over: _measured(n)[1] / _measured(n)[0] for n, (s, over, _) in RATIOS.items() if s == sector}
    return value, value * math.hypot(2 * rel[0], rel[2])


def report_balance() -> str:
    v, e = balance_measured("down")
    return f"m_d m_s/m_b^2 over m_e m_mu/m_tau^2 measured {v:.3f} +- {e:.3f}"


def extended_measured(sector: str) -> tuple[float, float]:
    """the extended relation's sum on the measured masses, and its error"""
    mid = extended(sector, _measured_places(sector))
    return mid, math.hypot(*(extended(sector, _measured_places(sector, {n: 1.0})) - mid
                             for n, (s, _, _) in RATIOS.items() if s == sector))


def extended_hits(sector: str) -> bool:
    value, error = extended_measured(sector)
    return abs(value - SQUARES) <= 2 * error


def report_extended() -> str:
    return "the sum is 6 on the wheel; measured " + ", ".join(
        f"{s} {v:.3f} +- {e:.3f}" for s in ("down", "up") for v, e in (extended_measured(s),))
