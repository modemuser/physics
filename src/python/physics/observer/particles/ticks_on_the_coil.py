"""Each tick at its own place on the coil: the ticks' squares add by E9's own form (run 2955).

E9 is E8's roots on a stack of frames, e_v t^n, and states on different frames are at right angles in its own form. A
place z on the coil is all frames at once, z^n on the n-th. Tick by tick the hub's direction a(t) stands at the place
z^t, so a day of the hub is one element of E9,

    X = sum over the ticks of a(t) at z^t,    [X, e_v] = sum of g(t) e_v at z^t,    g(t) = <v, a(t)>,

and what it makes of a state goes n frames on with G_n = sum of g(t) z^(-tn)/sqrt(ticks in a round). The size of that
state is

    sum over the frames of |G_n|^2 = sum over the ticks of g(t)^2 = E

(Parseval), if all places are different. So that a tick counts by its square is E9's own size of a state; it was put in
before.

THE FOUR CLOCKS ARE FRAMES. Over the sixty ticks of a day a state is reached on eight frames of the sixty: where it was,
the steady part; 30 on, weak; 20 and 40, colour; 12, 24, 36, 48, the ring. Their sizes are s^2, 15 w^2, 10 c^2 and 6
r^2. The momentum is every frame against the one half a coil on, and among the eight only the steady part and the weak
clock stand so: p = 2 sqrt15 w s.

THE RATE. A tick might go j sixtieths of a round. A right angle from tick to tick (right_angles.py) asks for an odd j,
all places different for one without a common part with 60. These sixteen are E8's exponents 1, 7, 11, 13, 17, 19, 23,
29 and the same 30 on. Which of them does not matter here.

The other way a tick might have a frame of its own, the frame the state has reached by then, does not do it: the values
of a frame's ticks add up to little, and states come back to frames they have been on.

Summed over the places the state leaves the body's matrix on the plane, M = sum of g^2 (J^t e)(J^t e)^T, whose share of
the unit square is delta (body_matrix.py). So energy, momentum and the generations' angle are read off one state of E9.

STILL A CHOICE (ledger: ticks_gathered): that a body counts by the size of what the day's hub makes of it, that the places are all different, and
that the generations' step is made through this state's matrix.
"""
from __future__ import annotations

import math

import numpy as np

from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9


def _pt():
    from physics.observer.particles import pairs_of_ticks as PT
    return PT


def _round() -> int:
    """the ticks of a day, sixty, when every state is back"""
    return _pt()._day()


@mass_cache()
def _values() -> np.ndarray:
    """g(t) over a frame's thirty ticks, on all roots and every body"""
    return np.array([_pt()._bm()._ht().values(v) for v in _pt().tried()], dtype=float)


def _of(which: str) -> np.ndarray:
    from physics.observer.particles import one_formula as F
    return np.array([getattr(F, which)(v) for v in _pt().tried()], dtype=float)


def _at_the_places(ticks: int, rate: int = 1) -> np.ndarray:
    """what the hub makes of each state, place by place: ticks at one place add before they count"""
    g, out = _values(), np.zeros((len(_values()), _round()))
    for t in range(ticks):
        out[:, rate * t % _round()] += g[:, t % g.shape[1]]
    return out


def _on_the_frames(ticks: int) -> np.ndarray:
    """the same frame by frame"""
    return np.fft.fft(_at_the_places(ticks), axis=1) / math.sqrt(_round())


def _frame() -> int:
    return _values().shape[1]


def size_off_the_energy() -> float:
    size = (np.abs(_on_the_frames(_frame())) ** 2).sum(axis=1)
    return float(np.abs(size - _of("energy")).max())


# ------------------------------------------------------------------------------------------------ the clocks

def _clock(frames_on: int) -> str:
    """by the ticks after which going so many frames on is no turn"""
    from physics.math import counts
    names = {1: "steady", 2: "weak", counts.COLOURS: "colour", 5: "ring"}   # number: the four clocks' turns
    return names[_round() // math.gcd(frames_on, _round())]


def frames_reached() -> dict[str, tuple[int, ...]]:
    G, out = np.abs(_on_the_frames(_round())).max(axis=0), {}
    for n in np.flatnonzero(G > TOL):
        out.setdefault(_clock(int(n)), []).append(int(n))
    return {name: tuple(ns) for name, ns in out.items()}


def sizes_off_the_clocks() -> float:
    """a day is two frames' ticks, so twice the energy"""
    from physics.observer.particles import by_the_clocks as BC
    G = np.abs(_on_the_frames(_round())) ** 2 / (_round() // _frame())
    p, k = BC.parts(np.array(_pt().tried(), dtype=float)), BC.weights_of_energy()
    told = {"steady": p["s"] ** 2, "weak": k["two"] * p["w"] ** 2, "colour": k["three"] * p["c2"],
            "ring": k["five"] * p["r2"]}
    return max(float(np.abs(G[:, list(ns)].sum(axis=1) - told[name]).max()) for name, ns in frames_reached().items())


def overlap_off_the_momentum() -> float:
    G, p = _on_the_frames(_frame()), _of("momentum")
    half = (G.conj() * np.roll(G, -_round() // 2, axis=1)).sum(axis=1)
    return float(min(np.abs(half - sign * p).max() for sign in (1, -1)))


# ------------------------------------------------------------------------------------------------ the rate

def rates_with_all_apart_and_a_right_angle() -> tuple[int, ...]:
    from physics.observer.particles import one_plane as OP
    E = _of("energy")
    return tuple(j for j in sorted(OP.rates_that_return())
                 if np.abs((_at_the_places(_frame(), j) ** 2).sum(axis=1) - E).max() < TOL)


def rates_prime_to_the_day() -> tuple[int, ...]:
    return tuple(j for j in range(_round()) if math.gcd(j, _round()) == 1)


def exponents_of_e8() -> tuple[int, ...]:
    """the thirtieths of a round by which its Coxeter element turns"""
    from physics.math import e8
    C = np.array(e8.CARTAN, dtype=float)
    w = np.eye(len(C))
    for i in range(len(C)):
        s = np.eye(len(C))
        s[i] -= C[i]
        w = w @ s
    turns = np.angle(np.linalg.eigvals(w)) / (alphabet.turn()) * _frame()
    return tuple(sorted(round(float(x)) % _frame() for x in turns))


# ------------------------------------------------------------------------------------------ the other way, and the matrix

def vectors_that_fail_by_the_frame_reached() -> int:
    """each tick on the frame the state is on by then, a tick moving it by g(t) frames (one_frame.py)"""
    failed = 0
    for g, E in zip(_values(), _of("energy")):
        on: dict[tuple[int, int], float] = {}
        for t, frame in enumerate(np.cumsum(g)):
            key = (int(frame), t % 2)
            on[key] = on.get(key, 0.0) + float(g[t])
        failed += abs(sum(x * x for x in on.values()) - E) > TOL
    return failed


def matrix_is_the_states_own() -> bool:
    """the state as an array, places by the plane's two directions, times itself, the places summed over"""
    bm, n = _pt()._bm(), _frame()
    ends = np.array(bm._ends_at(n), dtype=float)
    for v, g in zip(_pt().tried(), _values()):
        state = g[:, None] * ends
        if np.abs(state.T @ state - np.array(bm.matrix(v), dtype=float)).max() > TOL:
            return False
    return True
