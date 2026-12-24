"""What the central equation can see (run 2950).

THE CLOCKS, one by one. The lifted tick comes back after sixty. Forty-five ticks turn the clock of two alone, forty the clock
of three, thirty-six the clock of five. The equation's parts are the generations' step P and the eight still turns. The clock of
three commutes with all of them and leaves every state without colour alone: it is one of colour's own rotations, and no
mass may hang on it. The clock of two is seen by four of the eight, the clock of five by P and all eight.

Thirty ticks bring every other clock back. What is left is the steady part: a state's sign after a frame is minus one to the
power of its steady sum, -6 Y, odd on the weak doublets, and even on all else.

So a count of ticks may not follow a state from colour to colour. If two ticks at right angles counted whole on one colour and
half on two, a down quark's angle were 412/2601; with colour turned back at every tick, which nothing sees, 650/2601.
Colour may stand in the angle as an amount, as 10 c^2 in E.

A PAIR OF TICKS lives on the coil's plane taken twice: four directions, three symmetric, one not, the area. A rule that no
choice of axes changes is a number and the projector P_1 on that one, so delta = tr (rho x rho) P_1, rho the body's matrix
over its trace (body_matrix.py, pairs_of_ticks.py).

THE COLOURED MIRRORS are not in the equation, since each changes colour. There and back, added over the three colours and over the
generations as P has them, they leave colour, P and the eight turns alone, one charge at a time. Those of charge 1/3 are
more on the heaviest mode of electron and down quark, 6 and 4, and alike on the up quarks; those of 2/3 only on the up
quarks, 4; those of 4/3 on none. For each charge it is the only sum the eight turns leave alone, whatever the weights: all
alike. So none tells the down quarks' generations apart and leaves the electron's alone.

NOT SHOWN: whether they belong in the equation. As they are they would move the electron's sqrt2 and 2/9.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7


def _bm():
    from physics.observer.particles import body_matrix as BM
    return BM


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def _idx(r) -> int:
    from physics.observer.particles import lifted_wheel as LW
    return LW._idx(tuple(int(x) for x in r))


def _same(a: np.ndarray, b: np.ndarray) -> bool:
    return bool(np.abs(a - b).max() < TOL)


# ------------------------------------------------------------------------------------------------ the clocks

def _frame() -> int:
    return _bm()._day_ticks()


def _steady_sum(r) -> int:
    return sum(_bm()._ht().values(r))


def _signs() -> dict:
    full = _bm()._lifted(_frame())
    return {r: int(full[_idx(r), _idx(r)]) for r in _bm()._roots()}


def back_after_a_frame() -> bool:
    return all(abs(s) == 1 for s in _signs().values())


def sign_is_the_steady_sums() -> bool:
    return all(s == (-1 if _steady_sum(r) % 2 else 1) for r, s in _signs().items())


def minus_after_a_frame() -> set[str]:
    return {"weak doublets" if _bm()._is_a_doublets(r) else "others" for r, s in _signs().items() if s < 0}


@mass_cache()
def ticks_of_one_clock() -> Mapping[str, int]:
    """the lifted clocks come back after 4, 3 and 5 ticks: the first number that is one tick for one, none for the others"""
    lifted = {"two": 4, "three": 3, "five": 5}
    day = math.prod(lifted.values())
    return {n: next(t for t in range(1, day) if all(t % k == (m == n) for m, k in lifted.items())) for n in lifted}


def _clock(name: str) -> np.ndarray:
    return _bm()._lifted(ticks_of_one_clock()[name]).astype(float)


def seen_by(name: str) -> tuple[bool, int]:
    X, P = _clock(name), _st()._step()
    return not _same(X @ P, P @ X), sum(not _same(X @ t.k, t.k @ X) for t in _st().turns())


@mass_cache()
def _gluons() -> tuple[np.ndarray, ...]:
    from physics.observer.particles import there_and_back as TB
    return tuple(_ad(x) for x in TB.carriers()["gluon"].T)


def leaves_what_has_no_colour() -> bool:
    w, v = np.linalg.eigh(sum(g.T @ g for g in _gluons()))
    none = v[:, w < TOL]
    return _same(_clock("three") @ none, none)


def following_colour(sector: str, turned_back: bool) -> Fraction:
    """two ticks at right angles count whole on one colour, half on two"""
    from physics.observer.particles import pairs_of_ticks as PT
    out = set()
    for v in PT.own_bodies(sector):
        ss = PT.steps(v)
        two = sum(PT._area(a, b) ** 2 * (2 if turned_back or (i - j) % 3 == 0 else 1)   # number: colours
                  for i, a in enumerate(ss) for j, b in enumerate(ss[:i]))
        out.add(Fraction(two, 2 * PT.ones(v) ** 2))
    (one,) = out
    return one


# ------------------------------------------------------------------------------------------------ a pair of ticks

def _exchange() -> np.ndarray:
    """on the plane taken twice"""
    e = np.eye(2, dtype=int)
    return sum(np.kron(np.outer(a, b), np.outer(b, a)) for a in e for b in e)


def rules_for_a_pair() -> int:
    """how many there are that every turn of the axes, complex ones too, leaves as they are"""
    up, one = np.array([[0, 1], [0, 0]]), np.eye(2)
    rows = []
    for g in (up, up.T, up @ up.T - up.T @ up):
        both = np.kron(g, one) + np.kron(one, g)
        rows.append(np.kron(both, np.eye(len(both))) - np.kron(np.eye(len(both)), both.T))
    table = np.vstack(rows)
    return table.shape[1] - int(np.linalg.matrix_rank(table))


def symmetric_and_not() -> tuple[int, int]:
    w = np.linalg.eigvalsh(_exchange())
    return int((w > 0).sum()), int((w < 0).sum())


def share_in_the_one(sector: str) -> Fraction:
    """tr (rho x rho) (1 - exchange)/2"""
    r, S = _bm().rho(sector), _exchange()
    n = range(2)
    both = [[r[a][c] * r[b][d] for c in n for d in n] for a in n for b in n]
    m = range(len(both))
    return sum(both[i][j] * (int(i == j) - int(S[j, i])) for i in m for j in m) / 2


# ------------------------------------------------------------------------------------------------ the coloured mirrors

def _ad(x: np.ndarray) -> np.ndarray:
    from physics.math.e8 import bracket as B
    return np.tensordot(x, np.array(B.ad_matrices(), dtype=float), axes=(0, 0))


def _unit(r) -> np.ndarray:
    from physics.math import counts
    x = np.zeros(counts.DIMENSION)
    x[_idx(r)] = 1
    return x


def _charge(r) -> Fraction:
    from physics.modem import kind as K
    return abs(Fraction(K.particle(r).charge))


@mass_cache()
def _families() -> tuple[tuple[Fraction, np.ndarray], ...]:
    """(charge, there and back over the three colours) for coloured roots that colour and the generations' step join, with
    their opposites; three generations taken together as the step has them"""
    from physics.observer.particles import neutral_mass as NM
    form = np.array(NM._forms()[1], dtype=float)
    P, X, roots = _st()._step(), _clock("three"), _bm()._roots()
    at, back = {_idx(r): r for r in roots}, np.linalg.inv(form)
    done, out = set(), []
    for r in roots:
        x = _unit(r)
        if r in done or _same(X @ x, x):
            continue
        three = [x, P @ x, P @ P @ x]
        many = len({int(np.abs(y).argmax()) for y in three})
        O = np.zeros_like(P)
        for c in (np.eye(len(X)), X, X @ X):
            for y in three:
                z = at[int(np.abs(c @ y).argmax())]
                done |= {z, tuple(-k for k in z)}
            a = _ad(c @ (sum(three) if many > 1 else x)) / math.sqrt(many)
            b = back @ a.T @ form
            O += a @ b + b @ a
        out.append((_charge(r), O))
    return tuple(out)


def _there_and_back() -> dict[Fraction, np.ndarray]:
    return {q: sum(O for p, O in _families() if p == q) for q in {q for q, _ in _families()} if q}


def sums_left_alone(q: Fraction) -> tuple[int, bool]:
    """(how many weighted sums of this charge's families the eight turns leave alone, is it all alike)"""
    each = [np.concatenate([(O @ t.k - t.k @ O).ravel() for t in _st().turns()]) for p, O in _families() if p == q]
    w, v = np.linalg.eigh(np.array(each) @ np.array(each).T)
    left = v[:, w < TOL]
    return left.shape[1], bool(np.ptp(left[:, 0]) < TOL)


def charges() -> tuple[Fraction, ...]:
    return tuple(sorted(_there_and_back()))


def left_alone(q: Fraction) -> set[str]:
    O, P = _there_and_back()[q], _st()._step()
    parts = {"colour": _gluons(), "step": (P,), "turns": tuple(t.k for t in _st().turns())}
    return {n for n, xs in parts.items() if all(_same(O @ x, x @ O) for x in xs)}


def more_on_the_heaviest(q: Fraction, sector: str) -> int:
    from physics.observer.particles import neutral_mass as NM
    form, found = NM._forms()[1], set()
    for V in _st()._modes(sector):
        t = V.conj().T @ form @ _there_and_back()[q] @ V
        d = np.real(np.diag(t))
        if not _same(t, np.diag(np.diag(t))) or abs(d[1] - d[2]) > TOL:
            raise ValueError("not one number a mode")
        found.add(round(float(d[0] - d[1])))
        assert abs(d[0] - d[1] - round(float(d[0] - d[1]))) < TOL
    (one,) = found
    return one
