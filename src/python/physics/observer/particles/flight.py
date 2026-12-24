"""Between two swaps a body is light: the wait is a flight along the stack (run 2937).

THE WAIT. Light is two chronons far apart that meet only where it starts and where it ends (BOT-092). A body is the same with
the meetings repeated: its left half flies, one link a step, swaps for its right half, and that flies back. n steps along
a link are n frames of that link's stack. On E9 the mirror in h + n delta takes a state x in frame a to

    x - <x, h> h    in frame    a - <x, h> n,

so for the electron and the down quark there is one mirror from the left half to its own right half for every wait n, and for
the up quark none: its halves stand at ninety degrees, two mirrors apart, those of the others at sixty.

ALL WAITS ALIKE. A frame up commutes with every mirror and with the tick, so nothing tells a chronon how far it has flown:
the same part swaps at every step. If nothing is lost, a flight of n steps that ends in a swap has the amplitude

    i sin(mu) cos(mu)^(n - 1),

and the sum over all flights is Dirac's walk, cos w = cos(mu) cos(k). A wait that is always the same stands still, since each
flight is undone by the next: that is what run 1744 had dealt. The corners that weigh most in t steps are about mu t, so a
flight is about 1/mu links, the Compton length.

NOT SAID. mu itself. All frames being alike, the stack prefers no wait, so mu is no count of frames.

THE UP QUARK. The twenty mirrors join five left and five right up quarks of a colour, two of each on the ring's places without
a generation. Two turns in one step join the still mode's halves by sin^2; one of them alone takes it to an empty place, and
if it may fly on from there its mass is the angle itself. So the lightest up quark is light only if the two others are not
there to fly, or are heavy, and nothing here makes them so.
"""
from __future__ import annotations

import cmath
import itertools
import math
from fractions import Fraction
from typing import Sequence

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()        # the walk is unitary: that is the package's own
Vec = tuple[int, ...]
TOL = 1e-8


def _am():
    from physics.observer.particles import all_mirrors as AM
    return AM


def _halves(sector: str) -> tuple[list[Vec], list[Vec]]:
    from physics.observer.particles import half_loop as HL
    return HL._halves(sector)


def _product(a: Vec, b: Vec) -> int:
    from physics.math import e8
    return int(e8.inner(e8.Root(a), e8.Root(b)))


# ------------------------------------------------------------------------------------------------ the wait, on E9

def _swap(state: tuple[Vec, int], h: Vec, n: int) -> tuple[Vec, int]:
    """the mirror in h + n delta on a state in a frame"""
    x, frame = state
    c = _product(x, h)
    return tuple(a - c * b for a, b in zip(x, h)), frame - c * n


def mirrors_to_the_right_half(sector: str, frames: int) -> set[int]:
    """how many mirrors h + n delta, h of the twenty and n any whole number, take a left half to its own right half so many
    frames on; a mirror that moves the state moves it by n frames one way or the other, so n = +-frames is all to try"""
    waits = {frames, -frames}
    return {sum(_swap((x, 0), h, n) == (y, frames) for h in _am().allowed() for n in waits)
            for x, y in zip(*_halves(sector))}


def angle_between_the_halves(sector: str) -> set[int]:
    """in degrees; every root has the length squared 2"""
    return {round(math.degrees(math.acos(Fraction(_product(x, y), 2)))) for x, y in zip(*_halves(sector))}


def _reached(start: Vec, mirrors: Sequence[Vec]) -> dict[Vec, int]:
    """state -> how many mirrors it is away"""
    out, front, n = {start: 0}, [start], 0
    while front:
        n += 1
        front = [r for r in {tuple(_am()._reflect(x, h)) for x in front for h in mirrors} if r not in out]
        out.update(dict.fromkeys(front, n))
    return out


def mirrors_needed(sector: str, all_of_them: bool = False) -> set[int]:
    """from a left half to its own right half, with the equation's twenty or with all 120"""
    mirrors = _am().every() if all_of_them else _am().allowed()
    return {_reached(x, mirrors)[y] for x, y in zip(*_halves(sector))}


def a_frame_up_commutes_with_the_mirrors() -> bool:
    return all(_swap((x, 1), h, n) == (y, frame + 1) for x in _am()._roots() for h in _am().every() for n in (0, 1)
               for y, frame in (_swap((x, 0), h, n),))


def a_frame_up_commutes_with_the_tick() -> bool:
    from physics.math.counts import DAY
    from physics.modem.stack import halves_apart as HA
    return all(HA.frame_after(x, 1, t) == (y, frame + 1) for x in _am()._roots() for t in range(DAY + 1)
               for y, frame in (HA.frame_after(x, 0, t),))


def links_a_mirror_may_use() -> set[int]:
    """h + (n_1, n_2, n_3, n_4) along the four links is a mirror when its length is a root's, so when the part on the links
    has none: on how many links it then stands"""
    from physics.modem.stack import boosts as B
    few = range(-1, 2)
    return {sum(map(bool, d)) for d in itertools.product(few, repeat=4) if min(d) >= 0 and B.form(d) == 0}


# ------------------------------------------------------------------------------------------------ all waits, added up

def flights(mu: float, longest: int) -> list[float]:
    """the size of the amplitude of a flight of 1, 2, .. steps that ends in a swap"""
    return [math.sin(mu) * math.cos(mu) ** (n - 1) for n in range(1, longest + 1)]


def total(sizes: Sequence[float]) -> float:
    return math.fsum(x * x for x in sizes)


def spread_of_the_chance(sizes: Sequence[float]) -> float:
    """the chance to swap at step n of a flight not yet ended, its largest less its smallest over the first steps"""
    left, chances = total(sizes), []
    for x in sizes[:len(sizes) // 8 + 5]:                       # number: enough steps to see it move, few enough to divide
        chances.append(x * x / left)
        left -= x * x
    return max(chances) - min(chances)


def _sum_over_flights(mu: float, k: float, steps: int) -> np.ndarray:
    """(forward, back) after so many steps, sent out forward: every way to cut the steps into flights, each way's flights
    alternately forward and back, all but the last ended by a swap"""
    sizes, out = flights(mu, steps), np.zeros(2, dtype=complex)
    for corners in range(steps + 1):
        for ends in itertools.combinations(range(1, steps + 1), corners):
            lengths = [b - a for a, b in zip((0, *ends), ends)]
            last = steps - (ends[-1] if ends else 0)
            way = math.prod(sizes[n - 1] for n in lengths) * math.cos(mu) ** last * alphabet.i() ** corners
            place = sum(n * (-1) ** j for j, n in enumerate((*lengths, last)))
            out[corners % 2] += way * _wave(k * place)
    return out


def _wave(x: float) -> complex:
    return cmath.exp(alphabet.i() * x)


def _shift(k: float) -> np.ndarray:
    return np.diag([_wave(k), _wave(-k)])


def _coin(mu: float) -> np.ndarray:
    return math.cos(mu) * np.eye(2) + alphabet.i() * math.sin(mu) * np.eye(2)[::-1]


def _walk(mu: float, k: float) -> np.ndarray:
    """one step: fly a link, then stay or swap"""
    return _coin(mu) @ _shift(k)


def flights_against_the_walk(mu: float, k: float, steps: int) -> float:
    walked = np.linalg.matrix_power(_walk(mu, k), steps)[:, 0]
    return float(np.abs(_sum_over_flights(mu, k, steps) - walked).max())


def phase(mu: float, k: float) -> float:
    return float(np.angle(np.linalg.eigvals(_walk(mu, k))).max())


def walk_against_dirac(mu: float, k: float) -> float:
    from physics.observer.quantum import walk as W
    return abs(phase(mu, k) - W.dirac1d_omega(k, math.sin(mu)))


def four_links_against_dirac(mu: float, k: Sequence[float]) -> float:
    from physics.observer.quantum import walk as W
    return W.mass_shell_residual(k, mu)


def miss_of_the_mass_shell(m: float, p: float, step: float) -> float:
    """|E^2 - m^2 - p^2| for a walk of so small a step"""
    return abs((phase(m * step, p * step) / step) ** 2 - m * m - p * p)


# ------------------------------------------------------------------------------------------------ the same wait always

def _turned(step: np.ndarray) -> np.ndarray:
    return np.sort(np.abs(np.angle(np.linalg.eigvals(step))))


def _moves(phases: list[np.ndarray]) -> float:
    return float(max(np.abs(p - phases[0]).max() for p in phases))


def fixed_wait_moves(wait: int) -> float:
    """how far the phase of (fly so many links, then swap whole) goes over the momenta"""
    swap = _coin(alphabet.half_turn() / 2)
    return _moves([_turned(swap @ np.linalg.matrix_power(_shift(k), wait)) for k in np.linspace(0, 1, 9)])


def fixed_wait_moves_on_four_links(wait: int) -> float:
    from physics.observer.quantum import walk as W
    ks = [(a, b, a - b) for a in (0.0, 0.3, 0.8) for b in (0.1, 0.6)]        # number: a few momenta, any would do
    return _moves([_turned(W.K_swap() @ np.linalg.matrix_power(W.pair_tick(k), wait)) for k in ks])


# ------------------------------------------------------------------------------------------------ how far

def corners_that_weigh_most(mu: float, steps: int) -> int:
    """the number of corners whose ways, added up at rest, are largest"""
    logs = [math.log(math.comb(steps, j)) + j * math.log(math.sin(mu)) + (steps - j) * math.log(math.cos(mu))
            for j in range(min(steps, 60))]                    # number: far beyond the largest term at mu * steps = 10
    return int(np.argmax(logs))


def _speed(sector: str) -> Fraction:
    from physics.observer.particles import one_formula as F
    E, p = F.energy_momentum(sector)
    return Fraction(abs(p)) / Fraction(E)


def out_over_back_by_the_day(sector: str) -> Fraction:
    """the body's even ticks over its odd ones, the larger first: (E + p)/(E - p)"""
    from physics.observer.particles import one_formula as F
    E, p = F.energy_momentum(sector)
    return Fraction(E + abs(p)) / Fraction(E - abs(p))


def out_over_back_misses(sector: str, mu: float = 0.2) -> float:      # number: any turn a step would do
    """a walker with the body's speed: the part of it on its way out over the part on its way back, against the day's ticks;
    there are as many flights out as back, so this is their mean length's ratio"""
    v, c = float(_speed(sector)), math.cos(mu)
    k = math.asin(v * math.sin(mu) / (c * math.sqrt(1 - v * v)))              # the momentum at which dw/dk = v
    phases, states = np.linalg.eig(_walk(mu, k))
    out, back = np.abs(states[:, int(np.argmax(np.angle(phases)))]) ** 2
    return abs(float(out / back) - float(out_over_back_by_the_day(sector)))


# ------------------------------------------------------------------------------------------------ the up quark

@mass_cache()
def _ups() -> tuple[tuple[Vec, ...], tuple[Vec, ...]]:
    """(left, right) up quarks of one colour, all the twenty mirrors make of the three generations'"""
    all_ups = sorted(_reached(_halves("up")[0][0], _am().allowed()))
    doublet = [r for r in all_ups if _am()._particle(r).T3 != 0]
    return tuple(doublet), tuple(r for r in all_ups if r not in doublet)


def ups_of_a_colour() -> tuple[int, int]:
    left, right = _ups()
    known = _halves("up")
    if not (set(known[0]) <= set(left) and set(known[1]) <= set(right)):
        raise ValueError("a generation's up quark is missing")
    return len(left), len(right)


def _on_the_ups(k: np.ndarray) -> np.ndarray:
    from physics.observer.particles import lifted_wheel as LW
    idx = [LW._idx(r) for side in _ups() for r in side]
    return k[np.ix_(idx, idx)]


def _still_mode(half: int) -> np.ndarray:
    """on the ten ups, the even mix of the three generations that the generation step keeps"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import still_turns as ST
    return ST._modes("up")[half][[LW._idx(r) for side in _ups() for r in side], 0]


@mass_cache()
def _pairs() -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """the pairs of the eight still turns that commute and, one after the other, join the still mode's halves; first the one
    that changes hands"""
    from physics.observer.particles import still_turns as ST
    ks = [_on_the_ups(t.k) for t in ST.turns()]
    x, own, five = _still_mode(0), _still_mode(1), len(_ups()[0])
    found = [(a, b) for a, b in itertools.combinations(ks, 2)
             if np.abs(a @ b - b @ a).max() < TOL and abs(own.conj() @ a @ b @ x) > TOL]
    return tuple((a, b) if np.abs((a @ x)[five:]).max() > TOL else (b, a) for a, b in found)


def pairs_that_join_the_still_mode() -> int:
    return len(_pairs())


def squared_sine(angle: float) -> float:
    return math.sin(angle) ** 2


def joined_in_one_step(angle: float) -> list[float]:
    """how much of the still mode is on its own right half after both turns by the angle"""
    from scipy.linalg import expm
    return [float(abs(_still_mode(1).conj() @ expm(angle * (a + b)) @ _still_mode(0))) for a, b in _pairs()]


def mass_if_it_flies_on(angle: float) -> list[float]:
    """the phase a step at rest of the state that starts in the still mode, when every step makes the turn that changes hands
    and the chronon may fly on wherever it stands"""
    from scipy.linalg import expm
    out = []
    for a, _ in _pairs():
        x = _still_mode(0)
        moved = expm(angle * a) @ x
        out.append(math.atan2(float(np.linalg.norm(moved - x * (x.conj() @ moved))), float((x.conj() @ moved).real)))
    return out
