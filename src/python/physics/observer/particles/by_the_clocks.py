"""Energy and mass by the machine's own clocks (run 2941).

A state of E8 has four parts under the day: w on the clock of two, c on the clock of three, r on the clock of five (the
ring) and s, the steady part. Energy and mass are one count, the state's product g with a tick's mirror, squared and added:

    over the day, one round of thirty:              E = 15 w^2 + 10 c^2 + 6 r^2 + s^2
                                                      = 30 (w^2/2 + c^2/3 + r^2/5 + s^2/30),
    over the second loop, five rounds of eight:     N = 8 r^2 + (sqrt5 w + sqrt3 s)^2.

E is every clock's turns in a frame times the length on it (ONE-560). The clock of two turns over from tick to tick, the
steady part does not, so each kind of tick is one square, E +- p = 10 c^2 + 6 r^2 + (sqrt15 w +- s)^2, and p = 2 sqrt15 w s.

N is what the twenty mirrors of the central equation turn; they are the second loop's ticks. It has nothing of the clock of
three, so gluons have no mass, and nothing where sqrt5 w = -sqrt3 s, which is the photon: 3 parts of 8 on the clock of two.
The electric charge is not in it; an observer finds it as what N leaves out. Of the twenty eight are still under the
generations' step, and a carrier's m^2 was 8/20 of N, W 4, Z 32/5; without the
quarter turns that lead onto matter (one_spin.py, run 2948) it is 6/20, W 3, Z 24/5, their quotient 5/8.

So the ticks of the day give energy and those of the second loop mass. A gluon has E = 20 and no mass: energy is no part of
a mass, nor a factor in it, being the same in every generation.

A state in a tick's own mirror is turned right over, two quarter turns, four squared. The mean over the mirror's turn would
give two, on sixty roots, and is no sum over clocks. So a tick counts by how far it moves the state, as put in.

Not said: what part of N matter keeps. A left electron has N = 10, as a W has; one of the still turns takes it to its own
right half, the others to other states.
"""
from __future__ import annotations

import collections
import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
TOL = 1e-9
CLOCKS = {"two": ("weak", 2), "three": ("colour", 3), "five": ("ring", 5)}  # number: the day's three clocks


def _oe():
    from physics.observer.particles import one_exchange as OE
    return OE


@mass_cache()
def _roots() -> np.ndarray:
    from physics.math import e8
    return np.array([tuple(int(x) for x in r) for r in e8.ROOTS])


def _form() -> np.ndarray:
    from physics.math import e8
    return np.array(e8.CARTAN)


# ------------------------------------------------------------------------------------------------ the parts

@mass_cache()
def _frame() -> Mapping[str, np.ndarray]:
    """for each clock an orthonormal set of directions as rows, a state's amplitudes being row . form . state; the steady one's
    sign so that even less odd ticks is + 2 sqrt15 w s"""
    from physics.observer.particles import one_formula as F
    form, out = _form().astype(float), {}
    root = np.linalg.cholesky(form)                                         # |v|^2 = |root^T v|^2
    for name, (force, _) in CLOCKS.items():
        q, _ = np.linalg.qr((np.array([r for k, r in _oe()._seven() if k == force]) @ root).T)
        out[name] = np.linalg.solve(root.T, q).T
    rest = np.eye(len(form)) - sum(b.T @ b @ form for b in out.values())
    v = rest[:, int(np.argmax(np.abs(rest).sum(axis=0)))]
    out["steady"] = (v / math.sqrt(v @ form @ v))[None, :]
    a = {k: (_roots() @ form @ out[k].T)[:, 0] for k in ("two", "steady")}
    i = int(np.argmax(a["two"] * a["steady"]))
    if F.momentum(tuple(_roots()[i])) < 0:
        out["steady"] = -out["steady"]
    return out


def parts(vs: np.ndarray) -> dict[str, np.ndarray]:
    """w and s with their signs, c^2 and r^2, for rows of vectors"""
    a = {k: np.atleast_2d(vs) @ _form() @ b.T for k, b in _frame().items()}
    c2, r2 = ((a[k] ** 2).sum(axis=1) for k in ("three", "five"))
    return {"w": a["two"][:, 0], "s": a["steady"][:, 0], "c2": c2, "r2": r2}


def weights_of_energy() -> dict[str, int]:
    """a clock's turns in a frame of thirty ticks; the steady part once"""
    from physics.math import counts
    return {**{k: counts.DAY // n for k, (_, n) in CLOCKS.items()}, "steady": 1}


def energy_by_clocks(vs: np.ndarray) -> np.ndarray:
    p, k = parts(vs), weights_of_energy()
    return k["two"] * p["w"] ** 2 + k["three"] * p["c2"] + k["five"] * p["r2"] + p["s"] ** 2


def mass_by_clocks(vs: np.ndarray) -> np.ndarray:
    p, two, three, five = parts(vs), *(n for _, n in CLOCKS.values())
    return (three + five) * p["r2"] + (math.sqrt(five) * p["w"] + math.sqrt(three) * p["s"]) ** 2


# ------------------------------------------------------------------------------------------------ the counts

@mass_cache()
def _day_round() -> tuple[Vec, ...]:
    """the hub's root after every tick of a frame"""
    from physics.observer.particles import hub_ticks as HT
    return tuple(tuple(int(x) for x in r) for r in HT._going_round())


@mass_cache()
def _second_rounds() -> tuple[tuple[Vec, ...], ...]:
    """the forty roots of the twenty mirrors, by the second loop's rounds"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import lifted_wheel as LW
    loop, roots = _oe()._lifted()["second"], [tuple(int(x) for x in r) for r in _roots()]
    name = {LW._idx(r): r for r in roots}
    left, out = {tuple(k * x for x in h) for h in AM.allowed() for k in (1, -1)}, []
    while left:
        r = first = min(left)
        going = []
        while not going or r != first:
            going.append(r)
            r = name[int(np.argmax(np.abs(loop[:, LW._idx(r)])))]
        assert set(going) <= left
        left -= set(going)
        out.append(tuple(going))
    return tuple(out)


def rounds_of_the_day() -> tuple[int, ...]:
    return (len(set(_day_round())),)


def rounds_of_the_twenty() -> tuple[int, ...]:
    return tuple(len(r) for r in _second_rounds())


def _count(mirrors) -> np.ndarray:
    return ((_roots() @ _form() @ np.array(mirrors).T) ** 2).sum(axis=1)


def _energy() -> np.ndarray:
    from physics.observer.particles import one_formula as F
    return np.array([F.energy(tuple(r)) for r in _roots()])


@mass_cache()
def _twenty() -> np.ndarray:
    from physics.observer.particles import all_mirrors as AM
    return _count(list(AM.allowed()))


def energy_is_the_count_over_the_day() -> bool:
    return bool((_count(_day_round()) == _energy()).all())


def mass_is_the_count_over_the_second_loop() -> bool:
    """a round meets every mirror from both its ends"""
    return bool((_count([r for o in _second_rounds() for r in o]) == 2 * _twenty()).all())


def energy_error() -> float:
    return float(np.abs(energy_by_clocks(_roots()) - _energy()).max())


def _momentum() -> np.ndarray:
    from physics.observer.particles import one_formula as F
    return np.array([F.momentum(tuple(r)) for r in _roots()])


def momentum_error() -> float:
    p, k = parts(_roots()), weights_of_energy()
    return float(np.abs(2 * math.sqrt(k["two"]) * p["w"] * p["s"] - _momentum()).max())


def sides_error() -> float:
    p, k = parts(_roots()), weights_of_energy()
    return max(float(np.abs(k["three"] * p["c2"] + k["five"] * p["r2"] + (math.sqrt(k["two"]) * p["w"] + way * p["s"]) ** 2
                            - (_energy() + way * _momentum())).max()) for way in (1, -1))


def mass_error() -> float:
    return float(np.abs(mass_by_clocks(_roots()) - _twenty()).max())


# ------------------------------------------------------------------------------------------------ the carriers

def _named(name: str) -> np.ndarray:
    from physics.observer.particles import massless as ML
    return np.array([tuple(int(x) for x in r) for r in ML._named(name)])


def _whole(xs) -> set[int]:
    assert all(abs(x - round(float(x))) < TOL for x in xs)
    return {round(float(x)) for x in xs}


def count_of_name(name: str) -> set[int]:
    return _whole(mass_by_clocks(_named(name)))


def energies(name: str) -> set[int]:
    return _whole(energy_by_clocks(_named(name)))


def _still_directions() -> dict[str, np.ndarray]:
    """in the plane of two and steady: where N is nought, and the one across it"""
    f, (_, three), (_, five) = _frame(), CLOCKS["three"], CLOCKS["five"]
    a, b = math.sqrt(three), math.sqrt(five)
    return {"photon": a * f["two"][0] - b * f["steady"][0], "Z": b * f["two"][0] + a * f["steady"][0]}


def _still_share() -> Fraction:
    """how many of the twenty the generations' step leaves still"""
    from physics.observer.particles import still_turns as ST
    return Fraction(len(ST.turns()), sum(rounds_of_the_twenty()) // 2)


def carriers_by_the_clocks() -> dict[str, Fraction]:
    """m^2 at A = 1; a direction that stays still is moved by both ends of a mirror, 2 N/|q|^2"""
    from physics.observer.particles import one_spin as OS
    share, out = _still_share() * OS.kept_share(), {}
    for n in ("W", "gluon"):
        (x,) = count_of_name(n)
        out[n] = share * x
    for n, q in _still_directions().items():
        out[n] = share * Fraction(float(2 * mass_by_clocks(q)[0] / (q @ _form() @ q))).limit_denominator(1000)
    return out


def photon_on_the_clock_of_two() -> Fraction:
    q = _still_directions()["photon"]
    return Fraction(float(parts(q)["w"][0] ** 2 / (q @ _form() @ q))).limit_denominator(1000)


# ------------------------------------------------------------------------------------------------ on a tick's own mirror

@mass_cache()
def _turns_mean() -> np.ndarray:
    """E's count with the quarter turns squared as the mirror's turn has them, on every root"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import neutral_mass as NM
    ads, form = M._ads(), NM._forms()[1]
    at = [LW._idx(tuple(int(x) for x in r)) for r in _roots()]
    out = np.zeros(len(at))
    for h in _day_round():
        k = (ads[LW._idx(h)] + ads[LW._idx(tuple(-x for x in h))])[:, at]
        out += np.einsum("ij,ik,kj->j", k, form, k) / form[at, at]
    return out


def where_the_turn_disagrees() -> tuple[int, set[int]]:
    """(on how many roots, by how much); they are the ticks' own mirrors"""
    d = _energy() - _turns_mean()
    off = [i for i, x in enumerate(d) if abs(x) > TOL]
    ends = {tuple(k * x for x in h) for h in _day_round() for k in (1, -1)}
    assert {tuple(int(x) for x in _roots()[i]) for i in off} == ends
    return len(off), _whole(d[off])


def the_turns_mean_is_a_sum_over_clocks() -> bool:
    p = parts(_roots())
    table = np.column_stack([p["w"] ** 2, p["c2"], p["r2"], p["s"] ** 2, p["w"] * p["s"]])
    k = np.linalg.lstsq(table, _turns_mean(), rcond=None)[0]
    return bool(np.abs(table @ k - _turns_mean()).max() < TOL)


def report() -> str:
    rows = collections.OrderedDict((n, (sorted(energies(n)), sorted(count_of_name(n)))) for n in ("W", "gluon", "X", "ring"))
    return "; ".join(f"{n}: E {e}, N {m}" for n, (e, m) in rows.items())
