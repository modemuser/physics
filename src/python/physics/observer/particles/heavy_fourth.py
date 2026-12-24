"""A heavy fourth state in the central equation (run 2908).

The other Higgs joins the down quarks' kept left mode to a right-handed d outside the three generations, and the
leptons' kept right mode to an L outside them (ONE-643). Make one mixture of the generations' state and the fourth heavy;
the light one, at angle t, takes from both Higgses

    H^2 = (cos t + sin t)^2 on the kept mode, one on the other two.

What can make it heavy is a direction of E8 that colour, the weak force and charge leave alone: 24 of them and
hypercharge Y. The ten d of a colour, reversed, and the ten L of one weak side are two members of one family of five: a
root X takes the one ten to the other, commutes with the 24 and with both Higgses, and so carries every angle over.
delta does not move: charge and colour fix it (ONE-639). Put in: the heavy mass is one direction of E8, to first order.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("a heavy mass is one direction of E8, to first order",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


def _particles():
    from physics.math import e8
    from physics.modem import kind as P
    return [P.particle(r) for r in e8.ROOTS]


@mass_cache()
def _hypercharge() -> np.ndarray:
    """Y as an operator on the 248"""
    from physics.math import counts
    y = [float(p.Y) for p in _particles()]
    return np.diag(y + [0.0] * (counts.DIMENSION - len(y)))


@mass_cache()
def _neutral() -> tuple[np.ndarray, np.ndarray]:
    """(basis of the directions that commute with colour, the weak force and charge and carry no hypercharge, the unit
    direction of hypercharge itself)"""
    from physics.observer.particles import charge_on_the_wheel as W
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mode_apart as M
    A = M._ads()
    forces = [A[LW._idx(r)] for n in ("gluon", "W") for r in ML._named(n)]
    K = M._null(np.concatenate([*forces, W._charge()])).real
    y = np.einsum("ka,kij,ji->a", K, A, _hypercharge(), optimize=True)[None]
    F = K @ M._null(y).real
    (one,) = (K @ M._null((K.T @ F).T).real).T
    return F, one


def neutral_directions() -> tuple[int, int]:
    F, y = _neutral()
    return F.shape[1], y.ndim


@mass_cache()
def _crossing() -> tuple[np.ndarray, tuple[int, ...], tuple[int, ...]]:
    """(ad X, the ten reversed d of one colour, the ten L): X the root that takes the one to the other and leaves both
    Higgses alone"""
    from physics.math import e8
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    A = M._ads()
    index = {tuple(int(x) for x in r): i for i, r in enumerate(e8.ROOTS)}
    back = lambda i: index[tuple(-int(x) for x in e8.ROOTS[i])]
    L = S._kind("L", min(M._by_colour("L")))
    lifts = [S._reversed(S.join(w)) for w in ("higgs", "second")]
    found = []
    for colour in M._by_colour("d"):
        d = [back(i) for i in S._kind("d", colour)]
        for x in range(len(e8.ROOTS)):
            hit = A[x][np.ix_(L, d)]
            if np.linalg.matrix_rank(hit) == len(d) and all(np.abs(A[x] @ h).max() < TOL for h in lifts):
                found.append((A[x], d, L))
    assert found
    return found[0]


def states() -> tuple[int, int]:
    _, d, L = _crossing()
    return len(d), len(L)


def crossing_error() -> float:
    """how far X is from commuting with the 24, on the ten d"""
    from physics.observer.particles import mode_apart as M
    X, d, _ = _crossing()
    acts = np.einsum("ka,kij->aij", _neutral()[0], M._ads())
    return max(float(np.abs((X @ a - a @ X)[:, d]).max()) for a in acts)


def hypercharge_gap() -> Fraction:
    """Y on L less Y on the reversed d"""
    _, d, L = _crossing()
    y = [p.Y for p in _particles()]
    (a,), (b,) = {y[i] for i in L}, {y[i] for i in d}
    return b - a


@mass_cache()
def _tables() -> tuple[np.ndarray, np.ndarray]:
    """(248, Higgs, mode): what the two reversed Higgses make of the reversed left down modes X can take to e, and of the
    right-handed e modes those become"""
    from physics.math import e8
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    X, d, _ = _crossing()
    index = {tuple(int(x) for x in r): i for i, r in enumerate(e8.ROOTS)}
    H = [S._ad_of(S._reversed(S.join(w))) for w in ("higgs", "second")]
    for roots in M._by_colour("Q_down").values():
        V = M._modes(roots)
        R = np.zeros_like(V)
        for r in roots:
            R[index[tuple(-int(x) for x in r)]] = V[index[tuple(int(x) for x in r)]].conj()
        T = np.stack([h @ R for h in H], axis=1)
        off = np.delete(T, d, axis=0)
        if np.abs(T).max() > TOL and np.abs(off).max() < TOL and np.abs(X @ R).max() > TOL:
            return T, np.stack([h @ (X @ R) for h in H], axis=1), X @ R
    raise AssertionError("X joins no left down colour to e")


def join_error() -> float:
    """X times the down quarks' table against the leptons' table, and X times the left down modes against the three
    generations' own right-handed e"""
    from physics.observer.particles import mode_apart as M
    X, _, _ = _crossing()
    T, U, E = _tables()
    own = M._modes(next(iter(M._by_colour("e").values())))
    stray = E - own @ (own.conj().T @ E)
    return max(float(np.abs(np.einsum("ij,jhk->ihk", X, T) - U).max()), float(np.abs(stray).max()))


def fourth_phases() -> set[Fraction]:
    from physics.observer.particles import borrowed_phase as B
    return B.phases_through("second", "Q_down")


def down_phase() -> Fraction:
    from physics.observer.particles import one_formula as F
    return F.body_phase("down")


def heavy_generations() -> tuple[float, ...]:
    """of all directions that are nought on the leptons' three L, the one with the most hypercharge: its size on the
    three generations' right-handed d"""
    from physics.observer.particles import mode_apart as M
    F, y = _neutral()
    K = np.column_stack([F, y])
    L = M._modes(next(iter(M._by_colour("L").values())))
    acts = np.einsum("ka,kij->aij", K, M._ads())
    on = np.concatenate([(acts @ v).T for v in L.T])
    N = M._null(np.concatenate([on.real, on.imag])).real
    c = N @ N[-1]
    c /= np.linalg.norm(c)
    d = M._modes(next(iter(M._by_colour("d").values())))
    act = np.einsum("a,aij->ij", c, acts)
    return tuple(float(np.linalg.norm(act @ v)) for v in d.T)


def angles() -> np.ndarray:
    return np.linspace(0, alphabet.half_turn(), 1801)                # number: a grid


def lepton_angles() -> tuple[float, float]:
    """the angles that leave H at one: the generations' own state light, or the fourth alone"""
    return 0.0, alphabet.half_turn() / 2


def _ratios(sector: str, t: float) -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import one_formula as F
    b = [x * x for x in F.bracket(sector)]
    return EK._ratios(sorted([b[0] * (math.cos(t) + math.sin(t)) ** 2, *b[1:]]))


def down_ratios(t: float) -> tuple[float, float]:
    return _ratios("down", t)


def lepton_miss(t: float) -> float:
    from physics.observer.particles import extended_koide as EK
    return max(abs(x / y - 1) for x, y in zip(_ratios("leptons", t), EK._ratios(EK.measured("leptons"))))


def in_window(which: int, x: float) -> bool:
    from physics.observer.particles import phase_power as PP
    lo, hi = PP.window("down")[which]
    return lo <= x <= hi


def report() -> str:
    a, b = down_ratios(0.0), down_ratios(alphabet.half_turn() / 4)
    return (f"leptons kept (H = 1): {a[0]:.1f}, {a[1]:.2f}; the most a fourth state can give (H^2 = 2, which puts "
            f"m_tau/m_mu at {_ratios('leptons', alphabet.half_turn() / 4)[1]:.1f}): {b[0]:.1f}, {b[1]:.2f}; "
            "asked 19.1-20.4, 44.4-49.7")


def angles_that_serve() -> int:
    return sum(in_window(0, a) and in_window(1, b) for a, b in map(down_ratios, angles()))


def report_any() -> str:
    first = [down_ratios(t) for t in angles() if in_window(0, down_ratios(t)[0])]
    second = [down_ratios(t) for t in angles() if in_window(1, down_ratios(t)[1])]
    low = lambda pairs, k: ", ".join(sorted({f"{p[k]:.0f}" for p in pairs})) or "none"
    return (f"where m_s/m_d is in its window m_b/m_s is {low(first, 1)}; where m_b/m_s is in its window m_s/m_d is "
            f"{low(second, 0)}")
