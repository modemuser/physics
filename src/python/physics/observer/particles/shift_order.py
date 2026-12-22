"""The generations' angle as the order of two shifts at E9 (run 2919).

No product or sum of E8's mirrors turns by a fraction in radians: they make algebraic numbers, and e^(i delta) for a
fraction delta is none (Lindemann 1882). E9's bracket has a centre, [x t^m, y t^n] = [x, y] t^(m+n) + m (x, y) c, and for
the still directions of E8 one frame up and one frame down that is Heisenberg's relation, [q_a, p_b] = i <a, b>.

A state of root a stands shifted by a: by alpha a in q and by omega a in p, alpha and omega the even and the odd side's
shares of its body's energy. A step of the generations takes a to P a, so it shifts by r = P a - a, first the one way,
then the other, and the order leaves the turn

    alpha omega <r, r>/2 = (m^2/4E^2) <r, r>/2.

For matter <r, r> = 2 and the turn is delta; the step back turns by -delta; the neutrinos' partners have <r, r> = 6 and
turn by three delta; what the three generations share does not step. The right half steps with the left in the leptons and the down quarks,
against it in the up quarks; the turn is the same. The centre is seen by a state (a root and the frames' shifts), not by
the bracket of two of E8's elements. Every mirror carries a shifted state to a shifted
state, and once round the generations the shifts add to nought. Put in: that a state stands shifted by its own root, by
the shares of its body; one frame, not several.
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("a state stands shifted by its own root, one way by the squares its body meets on the one kind "
                           "of tick, then the other way by those on the other",)
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]
Shift = tuple[tuple[Fraction, ...], tuple[Fraction, ...], Fraction]        # in q, in p, and the turn in radians


# ------------------------------------------------------------------------------------------------ E9's centre


def centre_between(m: int, n: int) -> int:
    """the coefficient of c in [h t^m, h t^n] for h a root's own still direction"""
    from physics.math import e8
    h = e8.Root(e8.ROOTS[0])
    return abs(m) * e8.inner(h, h) if m + n == 0 else 0


def _signed_form() -> np.ndarray:
    """E8's invariant form in the bracket's own basis: [E_a, E_-a] = -H_a, so (E_a, E_-a) = -1, and (H_i, H_j) = <i, j>"""
    from physics.math import counts
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    K = np.zeros((counts.DIMENSION,) * 2)
    for r in e8.ROOTS:
        K[LW._idx(r), LW._idx(tuple(-x for x in r))] = -1
    still = sorted(set(range(counts.DIMENSION)) - {LW._idx(r) for r in e8.ROOTS})
    for (i, j), g in _gram().items():
        K[still[i], still[j]] = g
    return K


@functools.lru_cache(maxsize=None)
def jacobi_error(trials: int = 6) -> float:
    """Jacobi for the bracket with the centre, on random x t^a, y t^b, z t^c with a + b + c = 0"""
    from physics.math.e8 import bracket as B
    K, rng, worst = _signed_form(), np.random.default_rng(0), 0.0
    for _ in range(trials):
        x, y, z = (rng.integers(-2, 3, B.DIM).astype(float) for _ in range(3))
        a, b = (int(k) for k in rng.integers(-3, 4, 2))
        c = -a - b
        parts = ((x, y, z, c), (y, z, x, a), (z, x, y, b))
        worst = max(worst, abs(sum(-k * (B.bracket(u, v) @ K @ w) for u, v, w, k in parts)))
    return worst


# ------------------------------------------------------------------------------------------------ shifts

@functools.lru_cache(maxsize=None)
def _gram() -> dict[tuple[int, int], int]:
    """the simple roots' inner products that are not nought"""
    from physics.math import counts
    from physics.math import e8
    unit = [e8.Root(tuple(int(i == j) for j in range(counts.RANK))) for i in range(counts.RANK)]
    return {(i, j): g for i, a in enumerate(unit) for j, b in enumerate(unit) if (g := e8.inner(a, b))}


def _inner(a, b) -> Fraction:
    return sum((a[i] * b[j] * g for (i, j), g in _gram().items() if a[i] and b[j]), Fraction(0))


def _scaled(k: Fraction, r) -> tuple[Fraction, ...]:
    return tuple(k * x for x in r)


def then(second: Shift, first: Shift) -> Shift:
    """Weyl: W(a, b) W(a', b') = e^(-i(<a, b'> - <b, a'>)/2) W(a + a', b + b')"""
    (a, b, s), (c, d, t) = second, first
    turn = s + t - (_inner(a, d) - _inner(b, c)) / 2
    return tuple(x + y for x, y in zip(a, c)), tuple(x + y for x, y in zip(b, d)), turn


def _nought(r) -> tuple[Fraction, ...]:
    return tuple(Fraction(0) for _ in r)


def _shares(sector: str) -> tuple[Fraction, Fraction]:
    """the two kinds of tick's shares of the body's energy, counted from the ticks' values (hub_ticks.py, run 2927)"""
    from physics.observer.particles import hub_ticks as HT
    return HT.shares(sector)


def step(r, shares: tuple[Fraction, Fraction]) -> Shift:
    """the shift by r: in q by the one share, then in p by the other"""
    one, other = shares
    return then((_nought(r), _scaled(other, r), Fraction(0)), (_scaled(one, r), _nought(r), Fraction(0)))


def undone(s: Shift) -> Shift:
    return _scaled(Fraction(-1), s[0]), _scaled(Fraction(-1), s[1]), -s[2]


def weyl_error(levels: int = 40) -> float:                                  # number: the cut
    """the same as matrices: e^(i a q) e^(i b p) against e^(i b p) e^(i a q) on an oscillator cut at some level, read
    on its lowest states"""
    from physics.math import alphabet
    low, i = np.diag(np.sqrt(np.arange(1, levels)), 1), alphabet.i()
    q, p = (low + low.T) / math.sqrt(2), (low - low.T) / (i * math.sqrt(2))

    def shift(M, size):
        w, v = np.linalg.eigh(M)
        return v @ np.diag(np.exp(i * size * w)) @ v.conj().T
    worst = 0.0
    for a, b in ((1 / 3, 2 / 3), (0.2, 0.5)):                               # number: sizes tried
        A, B = shift(q, a), shift(p, b)
        both = (A @ B @ A.conj().T @ B.conj().T)[:3, :3]                    # number: lowest states
        worst = max(worst, np.abs(both - np.exp(-i * a * b) * np.eye(3)).max())
    r = (Fraction(1), *(Fraction(0),) * 7)                                  # number: a simple root
    one, other = Fraction(1, 3), Fraction(2, 3)                             # number: sizes tried
    x, y = (_scaled(one, r), _nought(r), Fraction(0)), (_nought(r), _scaled(other, r), Fraction(0))
    loop = then(x, then(y, then(undone(x), undone(y))))
    assert loop[2] == -one * other * 2 and not any(loop[0]) and not any(loop[1])
    return float(worst)


# ------------------------------------------------------------------------------------------------ the generations

def _cycle(r) -> Vec:
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import lifted_wheel as LW
    return HM._root(LW.cycle(r))


def _step_root(a) -> Vec:
    return tuple(x - y for x, y in zip(_cycle(a), a))


def _halves(sector: str) -> tuple[list[Vec], list[Vec]]:
    from physics.observer.particles import higgs_mirror as HM
    return HM._generations(sector)


def steps(sector: str, half: int) -> set[Vec]:
    return {_step_root(a) for a in _halves(sector)[half]}


def right_half_steps(sector: str) -> str:
    """with the left half, shift for shift, or against it"""
    left, right = steps(sector, 0), steps(sector, 1)
    return "with" if right == left else "against" if {tuple(-x for x in r) for r in right} == left else "neither"


def step_angle(sector: str, back: bool = False) -> Fraction:
    """the turn of one step, one value for the three generations and both halves"""
    ss = [step(r, _shares(sector)) for h in (0, 1) for r in steps(sector, h)]
    (turn,) = {(undone(s) if back else s)[2] for s in ss}
    return turn


def once_round(sector: str) -> tuple[bool, Fraction]:
    """(do the shifts close, the turn) after the three steps from the first generation"""
    a, total = _halves(sector)[0][0], None
    for _ in range(3):                                                      # number: generations
        s = step(_step_root(a), _shares(sector))
        total, a = s if total is None else then(s, total), _cycle(a)
    return not any(total[0]) and not any(total[1]), total[2]


def mirrors_carry_the_shift() -> bool:
    """S takes the state of root a, shifted by a, to the state of root S a, shifted by S a, and a step to a step as long"""
    from physics.math import e8
    from physics.observer.particles import all_mirrors as AM
    k = Fraction(1, 3)                                                      # number: any share

    def carried(v, h):                                                      # S on the still directions, on any vector
        c = _inner(v, h)
        return tuple(x - c * y for x, y in zip(v, h))
    sample = [r for s in ("leptons", "down", "up") for half in _halves(s) for r in half]
    return all(carried(_scaled(k, a), h) == _scaled(k, AM._reflect(a, h)) and
               e8.inner(e8.Root(h), e8.Root(h)) == 2 for h in AM.allowed() for a in sample)


def _length(a) -> int:
    r = _step_root(a)
    return int(_inner(r, r))


def step_lengths() -> dict[str, set[int]]:
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    from physics.observer.particles import neutrino_mirror as N
    names = {n: [r for g in LW.generation_roots(n) for r in g] for n in ("L", "e", "Q_up", "Q_down", "u", "d")}
    names |= {"neutrino": N.neutrinos(), "partner": N.partners(), "W": ML._named("W"), "gluon": ML._named("gluon")}
    return {n: {_length(tuple(r)) for r in rs} for n, rs in names.items()}


# ------------------------------------------------------------------------------------------------ the equation

@functools.lru_cache(maxsize=None)
def _all_lengths() -> np.ndarray:
    from physics.math import counts
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    out = np.zeros(counts.DIMENSION)
    for r in e8.ROOTS:
        out[LW._idx(r)] = _length(tuple(int(x) for x in r))
    return out


@functools.lru_cache(maxsize=None)
def _generation_step(delta: Fraction) -> np.ndarray:
    """T + T^-1, T the step with its turn, on the 248"""
    from physics.math import alphabet
    from physics.observer.particles import mode_apart as M
    T = M._cycle()[0] * np.exp(alphabet.i() * float(delta) * _all_lengths() / 2)[None, :]
    return T + np.linalg.inv(T)


def generations(h: Vec, delta: Fraction) -> np.ndarray:
    """C_S: half the mirror and one step, each there and back, over sqrt2 (half_mirror)"""
    from physics.observer.particles import half_mirror as H
    return (H._both_ways(h) + _generation_step(delta)) / math.sqrt(2)


def _table(V: np.ndarray, onto, delta: Fraction) -> tuple[float, ...]:
    from physics.observer.particles import higgs_mirror as HM
    out = np.zeros((V.shape[1],) * 2, dtype=complex)
    for h in HM.mirrors("all"):
        C = generations(h, delta)
        one = onto(C @ (HM._lift(h) @ (C @ V)))
        out += one.conj().T @ one
    return tuple(np.sort(np.linalg.eigvalsh(out)))


@functools.lru_cache(maxsize=None)
def masses_squared(sector: str, opposite: bool = False) -> tuple[float, ...]:
    """the central equation's m^2 at A = 1, its angle from the shifts"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import one_vacuum as OV
    from physics.observer.particles import there_and_back as TB
    V, R = (M._modes(rs) for rs in _halves(sector))
    if opposite:
        V, R = OV._opposite(V), OV._opposite(R)
    return _table(V, lambda Y: TB._onto(R, Y), step_angle(sector))


def against_the_equation(sector: str) -> float:
    from physics.observer.particles import half_mirror as H
    before = H.masses_squared(sector, float(step_angle(sector)))
    return float(np.abs(np.array(masses_squared(sector)) - before).max())


def neutrinos_squared(delta: Fraction, opposite: bool = False) -> tuple[float, ...]:
    from physics.observer.particles import neutrino_mirror as N
    n = [N._opp(r) for r in N.neutrinos()] if opposite else list(N.neutrinos())
    own = N._columns([N._opp(r) for r in n] + sorted(N.partners()))
    return _table(N._columns(n), lambda Y: own.T @ Y, delta)
