"""Colour between the generations' circle and the leptons (run 2906).

Two ways colour can stand in a mass beside J, the circle the generation cycle leaves beside E7 (ONE-632). First order: a
direction of E8 that is the same for the three colours. Second order: colour's own strength, the sum over its eight
directions squared, 4/3 on a colour triplet and nought on a lepton, times J. The second leaves the charged leptons'
wheel as it is and turns the down quarks' masses, read from the leptons' wheel, into

    m_k (1 + y J_k),    y = (4/3) c / a

with (a, c) the whole numbers of ONE-641. Put in: that the product stands in the down's mass.
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ("colour's strength times the circle J stands in the mass",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-7
FORMS = {"on the mass, 1 + y J": lambda x: 1 + x, "on each half, (1 + y J)^2": lambda x: (1 + x) ** 2,
         "to all orders, exp(y J)": np.exp}


@functools.lru_cache(maxsize=None)
def _colour() -> tuple[np.ndarray, ...]:
    """ad of the six gluon roots"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mode_apart as M
    return tuple(M._ads()[LW._idx(r)] for r in ML._named("gluon"))


@functools.lru_cache(maxsize=None)
def _kept() -> np.ndarray:
    """a basis of what the cycle fixes and colour and the electric charge commute with"""
    from physics.observer.particles import charge_on_the_wheel as W
    from physics.observer.particles import mode_apart as M
    F = M._fixed()
    return F @ M._null(np.concatenate([X @ F for X in (*_colour(), W._charge())])).real


def _readings(name: str) -> np.ndarray:
    """(direction, mode): what each kept direction reads on the three modes of one colour"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    V = M._modes(next(iter(M._by_colour(name).values())))
    return np.array([np.diag(V.conj().T @ S._ad_of(x) @ V) for x in _kept().T])


def kept_directions() -> int:
    return _kept().shape[1]


def _steps(name: str) -> np.ndarray:
    A = _readings(name)
    return A[:, 1:] - A[:, :1]


def blind_directions() -> tuple[int, float]:
    """(how many kept directions read one number on the leptons' three modes, the largest step any of them makes on the
    down quarks)"""
    from physics.observer.particles import mode_apart as M
    a, b = _steps("L"), _steps("Q_down")
    N = M._null(np.concatenate([a.real, a.imag], axis=1).T).real
    return N.shape[1], float(np.abs(N.T @ b).max())


def wheel_direction() -> dict[str, tuple[int, ...]]:
    """the one kept direction besides J that steps: its readings on (kept, omega, conj omega), the least one in size 1"""
    names = ("L", "e", "Q_down", "d", "Q_up", "u")
    u, s, _ = np.linalg.svd(np.concatenate([_steps(n).real for n in names], axis=1), full_matrices=False)
    assert s[0] > TOL and np.all(s[1:] < TOL)
    read = {n: (u[:, 0] @ _readings(n)).real for n in names}
    unit = np.abs(read["L"]).min() * np.sign(read["L"][0])
    out = {n: v / unit for n, v in read.items()}
    assert all(np.allclose(v, np.round(v), atol=1e-6) for v in out.values())
    return {n: tuple(int(round(x)) for x in v) for n, v in out.items()}


def strength(name: str) -> Fraction:
    """the sum over colour's eight directions squared, on the name's modes; one number or an error"""
    from physics.math import counts
    from physics.observer.particles import mode_apart as M
    A = np.array(_colour())
    H = [A[i] @ A[j] - A[j] @ A[i] for i in range(len(A)) for j in range(i)]
    span = np.array([x.ravel() for x in (*A, *H)])
    q = np.linalg.qr(span[np.linalg.norm(span, axis=1) > TOL].T, mode="reduced")
    u, s, _ = np.linalg.svd(q[1], full_matrices=False)
    basis = (q[0] @ u[:, s > TOL]).T.reshape(-1, *A.shape[1:])
    g = np.einsum("aij,bji->ab", basis, basis) / (2 * counts.DAY)
    C = np.einsum("ab,aij,bjk->ik", np.linalg.inv(g), basis, basis, optimize=True)
    out = set()
    for rs in M._by_colour(name).values():
        V = M._modes(rs)
        G = V.conj().T @ C @ V / 2                      # number: a root's length^2 is 2, the textbook's generators half
        assert np.allclose(C @ V / 2, V * np.diag(G), atol=TOL)
        out |= {Fraction(float(x.real)).limit_denominator(counts.DAY) for x in np.diag(G)}
    (one,) = out
    return one


def _tau_mu_e() -> np.ndarray:
    from physics.observer.particles import three_on_the_middle as T
    return np.array(T._leptons())


def _circle() -> np.ndarray:
    from physics.observer.particles import charge_on_the_wheel as W
    t, e, m = W._tau_e_mu()
    return np.array([t, m, e])


def _ratios(m) -> tuple[float, float]:
    a, b, c = sorted(abs(float(x)) for x in m)
    return b / a, c / b


def lepton_miss() -> float:
    from physics.observer.particles import extended_koide as EK
    m = _tau_mu_e() * (1 + float(strength("L")) * _circle())
    return max(abs(x / y - 1) for x, y in zip(_ratios(m), EK._ratios(EK.measured("leptons"))))


def machine_values() -> tuple[Fraction, ...]:
    from physics.observer.particles import three_on_the_middle as T
    return tuple(strength("Q_down") * Fraction(c, a) for a, c in T.CHOICES)


def down_ratios(y, form: str = "on the mass, 1 + y J") -> tuple[float, float]:
    return _ratios(_tau_mu_e() * FORMS[form](float(y) * _circle()))


def hits(r: tuple[float, float]) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(r, PP.window("down")))


@functools.lru_cache(maxsize=None)
def _windows(form: str) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """a grid of y, and where m_s/m_d and where m_b/m_s is in its window, the generations in their order"""
    from physics.observer.particles import phase_power as PP
    ys = np.linspace(-3, 3, 60001)                      # number: a grid
    m = _tau_mu_e()[None] * FORMS[form](ys[:, None] * _circle()[None])
    ordered = (m[:, 0] > m[:, 1]) & (m[:, 1] > m[:, 2]) & (m[:, 2] > 0)
    with np.errstate(all="ignore"):
        r = (m[:, 1] / m[:, 2], m[:, 0] / m[:, 1])
    return ys, *(ordered & (x >= lo) & (x <= hi) for x, (lo, hi) in zip(r, PP.window("down")))


def _ranges(ys: np.ndarray, ok: np.ndarray) -> str:
    k = np.flatnonzero(ok)
    parts = np.split(k, np.flatnonzero(np.diff(k) > 1) + 1) if len(k) else []
    return " or ".join(f"{ys[q[0]]:.3f} to {ys[q[-1]]:.3f}" for q in parts) or "none"


def common(form: str) -> bool:
    _, a, b = _windows(form)
    return bool(np.any(a & b))


def needed_factors() -> tuple[tuple[float, float], tuple[float, float]]:
    """a reading: the down family over the electron family, with b over tau one: (s over mu, d over e)"""
    from physics.observer.particles import phase_power as PP
    from physics.observer.particles import three_on_the_middle as T
    (a0, a1), (b0, b1) = PP.window("down")
    r, q = T._ratios(T._leptons())
    s = (q / b1, q / b0)
    return s, (s[0] * r / a1, s[1] * r / a0)


def report() -> str:
    return "; ".join(f"y = {y}: {down_ratios(y)[0]:.2f}, {down_ratios(y)[1]:.2f}" for y in machine_values()) + \
        " against 19.1-20.4, 44.4-49.7"


def report_any() -> str:
    out = []
    for f in FORMS:
        ys, a, b = _windows(f)
        out.append(f"{f}: m_s/m_d asks y {_ranges(ys, a)}, m_b/m_s {_ranges(ys, b)}")
    return "; ".join(out)
