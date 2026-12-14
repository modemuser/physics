"""The lens: how an observer at depth y combines the modem's carriers (runs 2298, 2299, 2310).

The carriers d = 2, 3, 5 (physics.modem.modulation) each reach the observer with a weight; the steady part is the
backlight (weight 1) and a beat d | 30 sees the product of its waves' weights:

    focus:     w_d(y) = sech(y)^(m_d),  m_d = 2d (the carrier's lowest harmonic),
               D_obs(y) = sum_{d | 30} prod_{p | d} w_p(y) D_d                           (focused_day)
    fish-eye:  a root seen with 4 / (1 + r^2/R_d^2)^2, r^2 its brightness, R_d^2 = rank_d / 4   (fisheye, observed_day)

The observer's depth y is a given setting (config.observer_depth; physics.observer). What the lens does with the
day's zero modes is zero_modes: a state is light when a carrier lifts it, and then at first order
m = c (1 - u^2) = 4 c alpha omega = c N psi^2 (light_mass*, with c given). In the one label set no carrier lifts a
zero mode (run 2310).

Put in: the fish-eye on every sub-screen, R_d, the backlight's weight 1, the product rule for beats, m_d = 2d.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Callable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.e8 import ROOTS, Root

from physics.modem.modulation import DIVISORS_30, norm, brightness, carrier_day_float, lowest_harmonic, piece, primes_of, rank


def fisheye(root: Root, d: int) -> Fraction:
    """w_d = 4/(1 + r^2/R_d^2)^2 with r^2 = |P_d a|^2 and R_d^2 = rank_d/4 (exact)."""
    x = brightness(root)[d] / Fraction(rank(d), 4)
    return 4 / (1 + x) ** 2


def fisheye_at(root: Root, d: int, aim: Sequence[Fraction | int] | None = None) -> Fraction:
    """The fish-eye centred on the observer's nexus (run 2312): w_d = 4 / (1 + |P_d (a - n)|^2 / R_d^2)^2, n the aim
    (a point of E8 in simple-root coordinates; None: the origin, fisheye). Only the aim's piece on carrier d counts."""
    v = tuple(Fraction(x) for x in root) if aim is None else tuple(Fraction(a) - Fraction(n) for a, n in zip(root, aim))
    x = norm(piece(v, d)) / Fraction(rank(d), 4)
    return 4 / (1 + x) ** 2


def aimed(aim: Sequence[Fraction | int] | None, carriers: Sequence[int] = (2, 3, 5)) -> Callable[[Root, int], float]:
    """A weight for observed_day: the fish-eye centred on the aim on the given carriers, at the origin on the others."""
    def w(h: Root, d: int) -> float:
        return float(fisheye_at(h, d, aim if d in carriers else None))
    return w


def observed_day(corners: dict[Root, NDArray[np.int64]], perm: NDArray[np.int64],
                 weight: Callable[[Root, int], float]) -> NDArray[np.float64]:
    """D_obs = sum over d | 30 of D_d[ sum_h prod_{p | d} weight(h, p) M_h ] (amplitudes added).
    corners maps each standing root h to its corner matrix M_h (feynman.corner_matrix([h]))."""
    n = len(ROOTS)
    out = np.zeros((n, n))
    for d in DIVISORS_30:
        Md = np.zeros((n, n))
        for h, Mh in corners.items():
            w = 1.0
            for p in primes_of(d):
                w *= float(weight(h, p))
            Md += w * Mh
        out += carrier_day_float(Md, perm, d)
    return out


def focus_weight(d: int, y: float, m: dict[int, int] | None = None) -> float:
    """The amplitude with which an observer at Mercator row y sees carrier d | 30: prod over its carriers p of
    sech(y)^(m_p); 1 for the steady backlight (d = 1)."""
    mm = m if m is not None else {p: lowest_harmonic(p) for p in (2, 3, 5)}
    w = 1.0
    for p in primes_of(d):
        w *= (1 / np.cosh(y)) ** mm[p]
    return w


def focused_day(carrier_days: dict[int, NDArray[np.int64]], y: float, m: dict[int, int] | None = None) -> NDArray[np.float64]:
    """D_obs(y) = sum_{d | 30} focus_weight(d, y) D_d, given the carrier days D_d (carrier_day)."""
    return sum((focus_weight(d, y, m) * carrier_days[d].astype(float) for d in DIVISORS_30), np.zeros_like(carrier_days[1], dtype=float))


def observer_masses(carrier_days: dict[int, NDArray[np.int64]], y: float | None = None) -> NDArray[np.float64]:
    """The masses an observer at depth y sees (singular values of the focused day, heaviest first); y defaults to
    config's observer_depth (kind 'given': swept like a probe's scale, run 2300)."""
    from physics import config
    depth = float(config.get("observer_depth")) if y is None else y
    return np.linalg.svd(focused_day(carrier_days, depth, {2: 2, 3: 6, 5: 10}), compute_uv=False)


# ---------------------------------------------------------------------------------------------------------------
# The light state (run 2299, made a tool in run 2301). The day D_1 has one zero mode on the electron's copies (old
# labels): left (e_4 - e_2)/sqrt2, right (-1, -1, 3, 3)/sqrt20 on -e^c. Seen through the focus it is lifted first by
# the two-carrier, whose weight is sech^2 y = 1 - u^2, so to first order
#     m_light = c (1 - u^2) = 4 c alpha omega = c N psi^2,    c^2 = (u^T D_2 v)^2 / (|u|^2 |v|^2) = 242/5,
# i.e. c times the modem's interval (hinge.Hinge.interval), and alpha omega is the two streams' meeting share
# (EIN-122): the light state's mass is a rate of meetings, linear in the rarer stream (BOD-012, CRY-1185).
# Exact: c^2 (Fractions). First order only: the full lightest singular value differs by O(sech^4 y).

def _null_vector(A: list[list[Fraction]]) -> list[Fraction]:
    """One rational vector spanning the kernel of A (rank n - 1 assumed), by Gauss-Jordan elimination."""
    m = [row[:] for row in A]; n = len(m[0]); piv: list[int] = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]; m[r] = [x / m[r][c] for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                m[i] = [a - m[i][c] * b for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    if len(free) != 1:
        raise ValueError(f"kernel has dimension {len(free)}, expected 1")
    v = [Fraction(0)] * n; v[free[0]] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -m[i][free[0]]
    return v


def light_state(D1: NDArray[np.int64], D2: NDArray[np.int64]) -> tuple[list[Fraction], list[Fraction], Fraction]:
    """Exact: the day's zero modes (right v: D1 v = 0; left w: w^T D1 = 0) and c^2 = (w^T D2 v)^2 / (|w|^2 |v|^2)."""
    A = [[Fraction(int(x)) for x in row] for row in D1]
    v = _null_vector(A); w = _null_vector([list(col) for col in zip(*A)])
    num = sum(w[i] * int(D2[i][j]) * v[j] for i in range(len(w)) for j in range(len(v)))
    return v, w, num * num / (sum(x * x for x in w) * sum(x * x for x in v))


# c^2 = 242/5 was the electron's copies in the old labels (runs 2299-2301). Retired 12 Dec with the old labels: in the one
# label set (particles) no table has a zero mode of the day that the two-carrier lifts; the day's zero modes stay zero
# under every carrier (run 2310, test_zero_modes_in_the_one_label_set). The interval law below takes c explicitly.


def light_mass(u: float | Fraction, c2: Fraction) -> float:
    """m_light = c (1 - u^2), u = tanh y the observer's depth on the lens (first order in sech^2 y)."""
    return float(c2) ** 0.5 * float(1 - Fraction(u) * Fraction(u)) if isinstance(u, Fraction) else float(c2) ** 0.5 * (1 - u * u)


def light_mass_squared_from_shares(alpha: Fraction, omega: Fraction, c2: Fraction) -> Fraction:
    """Exact: m_light^2 = c^2 (4 alpha omega)^2, the observer's shares (alpha + omega = 1)."""
    if alpha + omega != 1:
        raise ValueError("shares must add to one")
    return c2 * (4 * alpha * omega) ** 2


def light_mass_from_counts(E: int, Q: int, c2: Fraction) -> float:
    """m_light from the modem's two counts: c times hinge.from_counts(E, Q).interval."""
    from physics.modem.projection import from_counts
    return float(c2) ** 0.5 * float(from_counts(E, Q).interval)


def light_mass_in_field(M: Fraction, rho: Fraction, c2: Fraction) -> float:
    """m_light at isotropic radius rho of a mass M, the observer's shares there (gravity.shares, u = M/(2 rho))."""
    from physics.spacetime.gravity import shares
    a, w = shares(Fraction(M), Fraction(rho))
    return float(light_mass_squared_from_shares(a, w, c2)) ** 0.5



def zero_modes(days: dict[int, NDArray], tol: float = 1e-9) -> dict[str, object]:
    """The day's zero modes of a table and what each carrier does on them: {'rank', 'left', 'right', 'lift': {d: s}}.
    A light state of the focus needs a zero mode on both sides that some carrier lifts (singular values s > 0)."""
    D1 = np.asarray(days[1], dtype=float)
    U, s, Vt = np.linalg.svd(D1)
    r = int(np.sum(s > tol))
    kR, kL = Vt[r:].T, U[:, r:]
    lift = {}
    if kR.shape[1] and kL.shape[1]:
        for d, D in days.items():
            if d != 1:
                lift[d] = np.linalg.svd(kL.T @ np.asarray(D, dtype=float) @ kR, compute_uv=False)
    return {"rank": r, "left": kR.shape[1], "right": kL.shape[1], "lift": lift}



def level_speed(n: int, j: float, alpha: float) -> float:
    """The speed u = sin theta = tanh y at which the lens reads a bound level (run 2458): with kappa = j + 1/2,
    gamma = sqrt(kappa^2 - alpha^2) and n_r = n - kappa,

        u = alpha / sqrt(n_r^2 + 2 n_r gamma + kappa^2),

    so that the level's energy is the mass through the projection, m sqrt(1 - u^2) = m sech y (equal to Dirac's
    Coulomb level, tested). On the circular levels (n_r = 0) u = alpha / n, Bohr's speed. Alpha is given."""
    kappa = j + 0.5
    if n < kappa or alpha >= kappa:
        raise ValueError(f"no bound level n={n}, j={j} at alpha={alpha}")
    nr = n - kappa
    gamma = math.sqrt(kappa * kappa - alpha * alpha)
    return alpha / math.sqrt(nr * nr + 2 * nr * gamma + kappa * kappa)


def seen_binding(m: float, y: float) -> float:
    """B = m (1 - sech y): what a mass m loses when the lens reads it at depth y (run 2458)."""
    return m * (1 - 1 / math.cosh(y))
# ---------------------------------------------------------------------------------------------------------------
# What an observer at depth y reads of energy and distance (run 2510). The lens is the screen boost of rapidity y
# (observer.screen_boost) on E12's (1,1) boost plane, with orthonormal axes (t_hat, x_hat) (observer.boost_frame).

def ruler_at_depth(y: float) -> float:
    """psi^2 = (e^y sech y)^2 = (1 + tanh y)^2: the ruler at depth y (the projection's (2 omega)^2 with u = tanh y)."""
    import math
    return (math.exp(y) / math.cosh(y)) ** 2


def seen_displacement(c, y: float) -> NDArray[np.float64]:
    """The screen displacement of a link move c (a root's move over a window, modem.durations.link_map) as an observer
    at depth y sees it: the lens boost of modem.modem.point(c)."""
    from physics import observer
    from physics.modem import modem
    return observer.screen_boost(y) @ modem.point(tuple(int(x) for x in c))


def seen_four_momentum(root: Root, y: float) -> NDArray[np.float64]:
    """A chronon's four-momentum E t_hat + p x_hat on the screen (E = E_e + E_o, p = E_e - E_o, its squared bits on even
    and odd ticks), boosted by the lens of depth y."""
    from physics import observer
    from physics.machine import reflect
    ev, od = reflect.sides(root)
    t_hat, x_hat = observer.boost_frame()
    return np.asarray(observer.boost_four_momentum((ev + od) * t_hat + (ev - od) * x_hat, y), dtype=float)


def energy_seen(root: Root, y: float) -> float:
    """E' = -<p', t_hat>: the energy at depth y; E' = m cosh(phi + y) for a chronon of rapidity phi."""
    from physics import observer
    t_hat, _ = observer.boost_frame()
    return -float(seen_four_momentum(root, y) @ np.diag([-1.0, 1.0, 1.0, 1.0]) @ t_hat)


def mass_seen(root: Root, y: float) -> float:
    """sqrt(-<p', p'>): the mass an observer at depth y reads; the lens keeps it."""
    p4 = seen_four_momentum(root, y)
    return float(np.sqrt(max(0.0, -(p4 @ np.diag([-1.0, 1.0, 1.0, 1.0]) @ p4))))
