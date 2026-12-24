"""The down quarks' second Higgs join (run 2897).

Of the 17 one-way joins outside E6 that the generation cycle keeps and that give zero on L and e (ONE-632), one is
colourless and electrically neutral: S, taken at unit length. The mass join is E_h + tan(beta) S, E_h the Higgs of the
down quarks and the leptons; M^dagger M on the left states' cycle modes gives the mode apart's f^2 against the two
alike. E8 holds five left d-type states of a colour and ten right ones, and ten left L-type and five right e: the full tables
are read too. Put in: nothing; tan(beta) = 1, one strength for each of two conjugate unit joins, is a choice and is stated.
"""
from __future__ import annotations

from collections import Counter, defaultdict

import numpy as np

from collections.abc import Mapping
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


def _ad_of(x: np.ndarray) -> np.ndarray:
    from physics.observer.particles import mode_apart as M
    a = M._ads()
    return (x @ a.reshape(len(a), -1)).reshape(a.shape[1:])


def _grade(i: int) -> tuple:
    from physics.math import e8
    from physics.modem import kind as P
    if i >= len(e8.ROOTS):
        return (0, 0, 0), 0
    p = P.particle(e8.ROOTS[i])
    return tuple(p.colour), p.charge


@tick_cache()
def joins() -> Mapping:
    """(colour, charge) -> the one-way joins outside E6 that give zero on L and e in all three modes (columns)"""
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    ads = M._ads()
    V = np.concatenate([M._modes(rs) for f in ("L", "e") for rs in M._by_colour(f).values()], axis=1)
    W = np.concatenate([np.tensordot(ads, v, axes=([2], [0])).reshape(len(ads), -1) for v in (V.real, V.imag)], axis=1)
    fam = np.concatenate([LW._ad(s) for a in LW.cycle_roots() for s in (a, M._neg(a))])
    P, _ = M._cycle()
    grades = defaultdict(list)
    for i in range(counts.DIMENSION):
        grades[_grade(i)].append(i)
    out = {}
    for g, ix in grades.items():
        N = M._null(np.concatenate([(P - np.eye(len(P)))[:, ix], W[ix].T])).real
        if not N.shape[1]:
            continue
        X = np.zeros((counts.DIMENSION, N.shape[1]))
        X[ix] = np.linalg.qr(N)[0]
        _, s, vh = np.linalg.svd(fam @ X, full_matrices=False)
        r = int(np.sum(s > 1e-6))
        if r:
            out[g] = X @ vh[:r].T
    return out


def sorted_joins() -> dict[str, int]:
    n: Counter = Counter()
    for (colour, charge), X in joins().items():
        n["neutral and colourless" if not any(colour) and charge == 0 else "coloured or charged"] += X.shape[1]
    return dict(n)


@tick_cache()
def join(which: str) -> np.ndarray:
    """"higgs": E_h of the down quarks and leptons; "second": the neutral colourless one-way join; unit length"""
    from physics.observer.particles import lifted_wheel as LW
    if which == "second":
        (X,) = [x for (colour, charge), x in joins().items() if not any(colour) and charge == 0]
        return X[:, 0] / np.linalg.norm(X[:, 0])
    return _higgs("leptons")


def _higgs(sector: str, sign: int = 1) -> np.ndarray:
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    v = np.zeros(counts.DIMENSION)
    hs, w = LW.higgs(sector)
    for h, x in zip(hs, w):
        v[LW._idx(tuple(sign * int(q) for q in h))] = x
    return v / np.linalg.norm(v)


def is_the_up_higgs_reversed() -> bool:
    """S is the vector of the up quarks' Higgs (ONE-623) with every root reversed, up to an overall sign"""
    return bool(abs(abs(join("second") @ _higgs("up", -1)) - 1) < TOL)


def _reversed(x: np.ndarray) -> np.ndarray:
    from physics.observer.particles import lifted_wheel as LW
    from physics.math import e8
    from physics.observer.particles import mode_apart as M
    out = np.zeros_like(x)
    for i in np.nonzero(np.abs(x) > TOL)[0]:
        out[LW._idx(M._neg(e8.ROOTS[i]))] = x[i]
    return out


def turn_spectrum(which: str) -> dict[int, int]:
    x = join(which)
    ev = np.linalg.eigvals(_ad_of(x + _reversed(x)))
    assert np.abs(ev.real).max() < 1e-6 and np.allclose(np.abs(ev.imag), np.round(np.abs(ev.imag)), atol=1e-6)
    return dict(sorted(Counter(int(round(abs(q))) for q in ev.imag).items()))


def _columns(x: np.ndarray, name: str) -> list[np.ndarray]:
    """[x, .] on the family's cycle modes, one 248 x 3 table a colour"""
    from physics.observer.particles import mode_apart as M
    A = _ad_of(x)
    return [A @ M._modes(rs) for rs in M._by_colour(name).values()]


def strengths(which: str, name: str) -> tuple[int, ...]:
    """|[x, mode]| on (the mode apart, the two alike), the same for every colour"""
    got = {tuple(round(float(np.linalg.norm(C[:, k])), 9) for k in range(3)) for C in _columns(join(which), name)}
    (r,) = got
    assert all(abs(q - round(q)) < 1e-6 for q in r)
    return tuple(int(round(q)) for q in r)


def strengths_reversed(name: str) -> tuple[int, ...]:
    """the same for both joins reversed and taken together, which the up quarks feel"""
    got = {tuple(int(round(float(np.linalg.norm(C[:, k])) ** 2)) for k in range(3))
           for C in _columns(_reversed(join("higgs") + join("second")), name)}
    (r,) = got
    return r


def _mass_squared(name: str, tan_beta: float = 1.0) -> np.ndarray:
    C = _columns(join("higgs") + tan_beta * join("second"), name)
    G = [c.conj().T @ c for c in C]
    assert all(np.allclose(g, G[0]) for g in G) and np.allclose(G[0], np.diag(np.diag(G[0])))
    return np.diag(G[0]).real


def f_squared(name: str, tan_beta: float = 1.0) -> float:
    a, b, c = _mass_squared(name, tan_beta)
    assert abs(b - c) < TOL
    return float(a / b)


def landing_overlap() -> float:
    """|<E_h's landing, S's landing>| on the down quarks' mode apart: 1 the same right state, 0 another one"""
    a, b = (_columns(join(w), "Q_down")[0][:, 0] for w in ("higgs", "second"))
    return float(abs(np.vdot(a, b)))


def right_states_reached(name: str) -> int:
    """how many right-handed states of one colour the two joins reach from the three left ones, taken apart"""
    C = np.concatenate([_columns(join(w), name)[0] for w in ("higgs", "second")], axis=1)
    return int(np.linalg.matrix_rank(C, tol=1e-6))


RIGHT = {"Q_down": "d", "L": "e", "Q_up": "u"}


def _kind(name: str, colour: tuple) -> list[int]:
    """every root of E8 with the family's name, charge and this colour, the three generations' and the others"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import mode_apart as M
    p = P.particle(M._by_colour(name)[colour][0])
    want = (D.name(p), p.charge, tuple(p.colour))
    return [i for i, r in enumerate(e8.ROOTS) for q in (P.particle(r),) if (D.name(q), q.charge, tuple(q.colour)) == want]


def _both(left: str) -> np.ndarray:
    """ad of the two joins together, one strength each; the up quarks take them reversed"""
    x = join("higgs") + join("second")
    return _ad_of(_reversed(x) if left == "Q_up" else x)


def full_table(left: str) -> tuple[int, ...]:
    """the squared strengths (singular values) from every left state of the kind to every state the joins reach"""
    from physics.observer.particles import mode_apart as M
    A = _both(left)[:, _kind(left, min(M._by_colour(left)))]
    s = np.sort(np.linalg.eigvalsh(A.T @ A))[::-1]
    assert np.allclose(s, np.round(s), atol=1e-6)
    return tuple(int(round(abs(q))) for q in s)[:len(_kind("Q_down", min(M._by_colour("Q_down"))))]


def f_squared_right(right: str) -> float:
    """f^2 of the mode apart read from the right-handed state: every left state that reaches it, squares added"""
    from physics.observer.particles import mode_apart as M
    (left,) = [k for k, v in RIGHT.items() if v == right]
    V = M._modes(M._by_colour(right)[min(M._by_colour(right))])
    lefts = [i for c in M._by_colour(left) for i in _kind(left, c)]
    B = V.conj().T @ _both(left)[:, lefts]
    a, b, c = np.sum(np.abs(B) ** 2, axis=1)
    assert abs(b - c) < TOL
    return float(a / b)


def window() -> tuple[float, float]:
    from physics.observer.particles import group_lift as GL
    return GL.down_needs()["f2"]


def report() -> str:
    lo, hi = window()
    return (f"E_h + S, one strength each: f^2 = {f_squared('Q_down'):.4f} for the down quarks (window {lo:.3f}-{hi:.3f}), "
            f"for the charged leptons {f_squared('L'):.4f} on the three left ones and {f_squared_right('e'):.4f} on the "
            f"right-handed mode apart, which a fourth L reaches through S; the two landings overlap by {landing_overlap():.3f}; "
            f"{right_states_reached('Q_down')} right-handed d states of one colour are reached from 3 left ones")
