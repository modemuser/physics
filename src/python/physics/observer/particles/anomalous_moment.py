"""The anomalous magnetic moment on the signed histories (run 2591): g = 2 from the walk, the loop from the histories.

A line is a charged lepton root a (the five right singlets e, the ten L of charge -1). It ticks with the lifted tick S
(order 30, physics.modem.screen.feynman) and may take one corner a tick, g_c eps(a, h) with a standing root h,
<a, h> = -1, a -> a + h. An external field acts at one tick by a diagonal insertion X on the line's root then:

    the charge   Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>    (physics.observer.light: the photon's Cartan element)
    the turn     J(a) = sigma(a), the screen's turn of the root  (physics.modem.translation.angular_momentum.screen_spin)
                 J_theta(a) = <a, theta>/2, E9's theta su(2)     (physics.modem.translation.walk_spin, item 4)

    A_X^(k)(N) = sum over histories a -> a in N ticks with k corners of amp x sum_(t<N) X(line at t)
               = sum_t sum_(k1 + k2 = k) row_(N-t)^(k2) X col_t^(k1)

with col_t the matrix power ((1 + g_c C) S)^t applied to E_a and row_s the same power read back to a, cut by order:
no history is listed. The g-factor is the walk's Dirac value times the loop's change of the turn's coupling over the
charge's,

    g(g_c) = g_Dirac [A_J(g_c)/A_J^(0)] / [A_Q(g_c)/A_Q^(0)],     a = g/2 - 1 = sum_k a_k g_c^k,

so the return amplitude (the self-energy) cancels in the ratio, as Ward's identity cancels it in QED.

The photon, two ways: its Cartan element (cartan_corners: keeps the root, multiplies it by its charge) or its twelve
roots +-chi_1..+-chi_5 (the e^c roots, the day's five chronons) and +-u2 (the W root), standing as corners of amplitude
one (photon_corners); the set is closed under the tick.

Choices of this construction, for the ledger: the photon's twelve roots at amplitude one, the screen's turn as the
spin, the corner's amplitude squared read as the fine-structure constant (alpha = g_c^2), the day as the loop's window.

Run 2592 (below the line in the code): the window is no choice (a_2 is the same at every whole period of the line, 5
ticks on e); alpha = g_c^2 is one of three conventions the package does not decide between (coupling_readings); the
modem's read-out, the insertion at a continuous phase of the tick (insertion_modem), gives on every e with theta's turn

    a_2 = (1/(2 pi)) (2/3)(11 phi - 7) sqrt(3 - phi) = 8.4628/(2 pi),     phi = 2 cos(pi/5),

the 1/(2 pi) from the read-out and the steady part of the turn contributing nothing. Its choices: the principal angle
of the tick's eigenvalues and, on the L lines only, the reading of the eigenvalue -1.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from math import lcm
from typing import Callable, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.modem import kind as P
from physics.cache import disk_cache, freeze, tick_cache
from physics.math.e8 import INDEX, ROOTS, THETA, Root, inner
from physics.observer.light import CHRONON_WEIGHT, W_WEIGHT, light_charge
from physics.machine.tick import DAY
from physics.modem.translation import walk_spin
from physics.modem.translation.angular_momentum import screen_spin
from physics.modem.screen import U2, five_chi
from physics.modem.screen import feynman
from physics.observer import dictionary
from physics.observer.spacetime import higher

N_ROOTS = len(ROOTS)
CARTAN_SCALE = 6          # 6 Q is whole on every root (the photon's weights 1/6 and 1/2)


# ---- the objects --------------------------------------------------------------------------------------------------

def dirac_g(m: float) -> float:
    """g at zero corners: the walk's Gordon split sum x x j = 2 S / tan m (modem.translation.walk_spin.gordon_ratio) is g = 2."""
    return 2 * walk_spin.gordon_ratio(m)


def lines() -> dict[str, list[Root]]:
    """The charged leptons: the right singlets e and the L of charge -1."""
    return {"e": [p.root for p in P.all_particles() if dictionary.name(p) == "e"],
            "L": [p.root for p in P.all_particles() if dictionary.name(p) == "L" and p.charge == -1]}


def photon_weights() -> dict[Root, Fraction]:
    """The photon's twelve roots with their Cartan weights: +-chi_i at +-1/6 x 1/2 each way, +-u2 at +-1/2 x 1/2, so
    sum_b w_b <b, a> = Q(a) (the pair (b, -b) counted from both ends)."""
    out: dict[Root, Fraction] = {}
    for b, w in [(Root(c), CHRONON_WEIGHT) for c in five_chi()] + [(Root(U2), W_WEIGHT)]:
        out[b] = w / 2
        out[Root(tuple(-x for x in b))] = -w / 2
    return out


def photon_roots() -> list[Root]:
    return list(photon_weights())


def inner_frac(a: Root, b: Root) -> Fraction:
    return Fraction(inner(a, b))


def photon_corners(signed: bool = True) -> NDArray[np.int64]:
    """(P2) the photon's twelve roots standing, each corner g_c eps(a, h) (feynman.corner_matrix)."""
    return feynman.corner_matrix(photon_roots(), signed)


def cartan_corners() -> NDArray[np.int64]:
    """(P1) the photon as its Cartan element: [h_q, E_a] = Q(a) E_a, the root kept; stored as 6 Q (whole)."""
    return np.diag([int(CARTAN_SCALE * light_charge(r)) for r in ROOTS]).astype(np.int64)


@disk_cache
def turn(a: Root) -> Fraction:
    """The screen's turn of a root (run 2571)."""
    return screen_spin(tuple(a))


def theta_turn(a: Root) -> Fraction:
    """J_3 of E9's theta su(2): <a, theta>/2."""
    return Fraction(inner(a, THETA), 2)


def charge(a: Root) -> Fraction:
    return light_charge(a)


# ---- the insertion, by matrix powers ----------------------------------------------------------------------------

@disk_cache
def _graded_powers_cached(start: tuple[int, ...], m_shape: tuple[int, int], m_bytes: bytes, n_ticks: int, k_max: int
                          ) -> tuple[tuple[NDArray[np.int64], ...], tuple[NDArray[np.int64], ...]]:
    M = np.frombuffer(m_bytes, dtype=np.int64).reshape(m_shape)
    S = feynman.signed_tick(DAY)
    MS = M @ S
    col = np.zeros((k_max + 1, N_ROOTS), dtype=np.int64)
    col[0, INDEX[start]] = 1
    row = col.copy()
    cols, rows = [col], [row]
    for _ in range(n_ticks):
        w = (S @ col.T).T
        new = w.copy()
        new[1:] += (M @ w[:-1].T).T
        col = new
        r = row @ S
        r[1:] += row[:-1] @ MS
        row = r
        cols.append(col)
        rows.append(row)
    return freeze((tuple(cols), tuple(rows)))


def _graded_powers(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int
                   ) -> tuple[tuple[NDArray[np.int64], ...], tuple[NDArray[np.int64], ...]]:
    """cols[t][k] = (step^t E_a) cut at k corners; rows[s][k] = (E_a^T step^s) cut at k corners; step = (1 + C) S."""
    return _graded_powers_cached(tuple(start), (int(M.shape[0]), int(M.shape[1])),
                                 np.ascontiguousarray(M, dtype=np.int64).tobytes(), n_ticks, k_max)


def insertion(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
              X: Mapping[Root, Fraction] | Callable[[Root], Fraction]) -> list[Fraction]:
    """A_X^(k)(N), k = 0..k_max, exact: the insertion of X at each tick t < N on every history a -> a."""
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    d = lcm(*(v.denominator for v in vals))
    x = np.array([int(v * d) for v in vals], dtype=np.int64)
    cols, rows = _graded_powers(start, M, n_ticks, k_max)
    out = [0] * (k_max + 1)
    for t in range(n_ticks):
        c, r = cols[t] * x[None, :], rows[n_ticks - t]
        for k1 in range(k_max + 1):
            for k2 in range(k_max + 1 - k1):
                out[k1 + k2] += int(r[k2] @ c[k1])
    return [Fraction(v, d) for v in out]


def _divide(num: Sequence[Fraction], den: Sequence[Fraction]) -> list[Fraction]:
    """Power series num/den, as many terms as num has."""
    q: list[Fraction] = []
    for k in range(len(num)):
        q.append((num[k] - sum((q[j] * den[k - j] for j in range(k)), Fraction(0))) / den[0])
    return q


def anomaly_series(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                   turn_of: Callable[[Root], Fraction] = turn) -> list[Fraction] | None:
    """a_k with a = g/2 - 1 = sum_k a_k g_c^k, g = 2 [A_J/A_J^(0)]/[A_Q/A_Q^(0)]; None if an insertion has no tree."""
    AJ = insertion(start, M, n_ticks, k_max, turn_of)
    AQ = insertion(start, M, n_ticks, k_max, charge)
    if AJ[0] == 0 or AQ[0] == 0:
        return None
    ratio = _divide([v / AJ[0] for v in AJ], [v / AQ[0] for v in AQ])
    return [ratio[0] - 1] + ratio[1:]


def anomaly_by_line(M: NDArray[np.int64], n_ticks: int, k_max: int,
                    turn_of: Callable[[Root], Fraction] = turn) -> dict[str, list[list[Fraction] | None]]:
    return {name: [anomaly_series(a, M, n_ticks, k_max, turn_of) for a in roots] for name, roots in lines().items()}


def anomaly(alpha: float, series: Sequence[Fraction]) -> float:
    """a = sum_k a_k g_c^k with g_c^2 = alpha."""
    return sum(float(c) * alpha ** (k / 2) for k, c in enumerate(series))


# ---- the cost: what the matrix power collapses ------------------------------------------------------------------

def history_counts(start: Root, n_ticks: int, k_max: int) -> tuple[list[int], list[int]]:
    """(returning, all): the number of single histories with k corners of the photon's roots in n ticks that come back
    to the start, and that end anywhere (unsigned tick and corners, every history counted once)."""
    h = feynman.histories(start, photon_corners(signed=False), n_ticks, k_max, lifted=False)[n_ticks]
    return [int(h[k, INDEX[tuple(start)]]) for k in range(k_max + 1)], [int(h[k].sum()) for k in range(k_max + 1)]


def matrix_products(n_ticks: int, k_max: int) -> int:
    """Products of a 240-vector with the step's two tables, forward and back, for every order up to k_max."""
    return 2 * n_ticks * (k_max + 1)


# ---- run 2592: the window, the coupling's normalisation, the modem's read-out ------------------------------------
#
# (1) The window. A line comes back to itself after its own period p (5 ticks on e, sign -1; 10 on L(-1), sign +1);
#     the tree is non-zero only on whole periods, and there a_2 does not move with the window: a_2(N)/N -> 0.
# (2) The coupling. Nothing in the package joins a corner of the photon's roots to the Coulomb law, so g_c^2/alpha is
#     not fixed: coupling_readings() lists the three conventions on offer and one_loop_per_alpha() prices each.
# (3) The read-out. The tick S has order 30, S = sum_j P_j zeta^j (zeta = e^(2 pi i/30), P_j its projectors), and the
#     modem reads a tick as the angle 2 pi j/30 with j the principal angle, -15 < j < 15 (the eigenvalue -1, j = +-15,
#     has two readings: nyquist = +1 or -1). A phase u of a tick is S^u = sum_j P_j e^(2 pi i j u/30); the insertion read
#     over one tick at a continuous phase is
#
#         X_bar = int_0^1 S^-u X S^u du = D + (30/(2 pi)) Y,
#         D = sum_j P_j X P_j                  (X averaged over the tick's orbit: the steady part),
#         Y = sum_(j != j') P_j X P_j' (zeta^(j'-j) - 1)/(i (j' - j))      (the turning part, in Q(zeta_60)),
#
#     and A_modem = sum_(t<N) row_(N-t-1) (1 + C) S X_bar col_t replaces sum_t row_(N-t) X col_t. Linear in X_bar:
#     A_modem^(k) = A_D^(k) + (30/(2 pi)) A_Y^(k), A_D the discrete insertion of the steady part, A_Y exact in
#     Q(zeta_60) (cyclo_*: tuples of rationals in the power basis of zeta_60 = e^(2 pi i/60) modulo its cyclotomic
#     polynomial). The choices: the principal angle and the reading of the eigenvalue -1.

ORDER = 2 * DAY           # zeta_60: the tick's 30th roots of one and i = zeta_60^(ORDER/4)


def return_period(a: Root) -> tuple[int, int]:
    """(p, s): the least p with w^p a = a, and the sign s with S^p E_a = s E_a."""
    perm, eta = feynman.tick_perm(), feynman.tick_signs(DAY)
    i = INDEX[tuple(a)]
    k, p, sign = i, 0, 1
    while True:
        sign *= eta[k]
        k = int(perm[k])
        p += 1
        if k == i:
            return p, sign


def window_sweep(start: Root, windows: Sequence[int] | range, turn_of: Callable[[Root], Fraction] = theta_turn
                 ) -> dict[int, Fraction | None]:
    """a_2 for each window N (ticks), None where the line does not come back (no tree)."""
    M = photon_corners()
    out: dict[int, Fraction | None] = {}
    for n in windows:
        s = anomaly_series(start, M, n, 2, turn_of)
        out[n] = None if s is None else s[2]
    return out


def coupling_readings() -> dict[str, tuple[Fraction, int]]:
    """g_c^2/alpha = q pi^k, (q, k), for the three readings of the corner amplitude:
    gaussian           e^2 = alpha: the charge squared is alpha, as observer.light.kernel writes Coulomb's V -> alpha/r;
    walk kernel        g_c^2 = pi alpha: observer.light.kernel's V = q q (pi alpha) K_walk with K_walk -> 1/(pi r), the vertex of
                       the walk's own Green function summed over its four poles;
    heaviside-lorentz  e^2 = 4 pi alpha: the vertex of 1/q^2 at one pole, QED's convention.
    None is forced: no computation passes a corner of the photon's roots (root space, E8) into K_walk (space, E12)."""
    return {"gaussian": (Fraction(1), 0), "walk kernel": (Fraction(1), 1),
            "heaviside-lorentz": higher.sphere_area_coeff(higher.space_dim(12))}


def one_loop_per_alpha(a2: Fraction | float, reading: str) -> float:
    """The coefficient of alpha in a = a_2 g_c^2 under one convention for g_c^2/alpha."""
    q, k = coupling_readings()[reading]
    return float(a2) * float(q) * alphabet.half_turn() ** k     # pi, the half turn


def _orbit(i: int) -> list[int]:
    perm = feynman.tick_perm()
    orb, k = [i], int(perm[i])
    while k != i:
        orb.append(k)
        k = int(perm[k])
    return orb


@tick_cache(maxsize=1)
def _tick_orbits() -> tuple[tuple[int, ...], ...]:
    """Disjoint cycles of the tick permutation partitioning all 240 roots."""
    perm = feynman.tick_perm()
    seen = [False] * N_ROOTS
    orbits: list[tuple[int, ...]] = []
    for i in range(N_ROOTS):
        if seen[i]:
            continue
        orb: list[int] = []
        k = i
        while not seen[k]:
            seen[k] = True
            orb.append(k)
            k = int(perm[k])
        orbits.append(tuple(orb))
    return tuple(orbits)


@tick_cache(maxsize=1)
def _tick_perm_powers() -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    """Signed-permutation tables for S^s (s = 0..DAY):
    (S^s @ v)[i] = col_sgn[s, i] * v[col_src[s, i]],
    (u @ S^s)[i] = row_sgn[s, i] * u[row_src[s, i]]."""
    S = feynman.signed_tick(DAY)
    idx = np.arange(N_ROOTS, dtype=np.int64)
    p1 = np.argmax(np.abs(S), axis=1).astype(np.int64)
    s1 = S[idx, p1].astype(np.int64)
    col_src = np.empty((DAY + 1, N_ROOTS), dtype=np.int64)
    col_sgn = np.empty((DAY + 1, N_ROOTS), dtype=np.int64)
    col_src[0] = idx
    col_sgn[0] = 1
    for s in range(DAY):
        col_src[s + 1] = col_src[s][p1]
        col_sgn[s + 1] = col_sgn[s][p1] * s1
    # Transpose (row) action: (u @ S^s)[col_src[s, j]] = col_sgn[s, j] * u[j]
    row_src = np.empty((DAY + 1, N_ROOTS), dtype=np.int64)
    row_sgn = np.empty((DAY + 1, N_ROOTS), dtype=np.int64)
    for s in range(DAY + 1):
        row_src[s, col_src[s]] = idx
        row_sgn[s, col_src[s]] = col_sgn[s]
    return col_src, col_sgn, row_src, row_sgn


def _steady_vals(vals: Sequence[Fraction]) -> dict[Root, Fraction]:
    out: dict[Root, Fraction] = {}
    for orb in _tick_orbits():
        avg = sum((vals[k] for k in orb), Fraction(0)) / len(orb)
        for k in orb:
            out[ROOTS[k]] = avg
    return out


def steady_part(X: Mapping[Root, Fraction] | Callable[[Root], Fraction]) -> dict[Root, Fraction]:
    """D = sum_j P_j X P_j for a diagonal X: X averaged over the tick's orbit of each root."""
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    return _steady_vals(vals)


# -- Q(zeta_60), exactly ---------------------------------------------------------------------------------------------

Cyclo = tuple[Fraction, ...]


@lru_cache(maxsize=None)
def _cyclotomic() -> tuple[int, ...]:
    """The coefficients of the cyclotomic polynomial of zeta_60, lowest first (monic, degree phi(60) = 16)."""
    import sympy
    x = sympy.Symbol("x")
    return tuple(int(c) for c in reversed(sympy.Poly(sympy.cyclotomic_poly(ORDER, x), x).all_coeffs()))


def cyclo_reduce(coeffs: Sequence[Fraction | int]) -> Cyclo:
    phi = _cyclotomic()
    deg = len(phi) - 1
    c = [Fraction(v) for v in coeffs] + [Fraction(0)] * max(0, deg - len(coeffs))
    for d in range(len(c) - 1, deg - 1, -1):
        lead = c[d]
        if lead:
            for i, p in enumerate(phi):
                c[d - deg + i] -= lead * p
    return tuple(c[:deg])


def cyclo_zeta_power(e: int) -> Cyclo:
    v = [Fraction(0)] * ORDER
    v[e % ORDER] = Fraction(1)
    return cyclo_reduce(v)


def cyclo_add(a: Cyclo, b: Cyclo) -> Cyclo:
    return tuple(x + y for x, y in zip(a, b))


def cyclo_scale(a: Cyclo, q: Fraction | int) -> Cyclo:
    return tuple(x * q for x in a)


def cyclo_mul(a: Cyclo, b: Cyclo) -> Cyclo:
    prod = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                prod[i + j] += x * y
    return cyclo_reduce(prod)


def cyclo_is_zero(a: Cyclo) -> bool:
    return all(x == 0 for x in a)


def cyclo_value(a: Cyclo) -> complex:
    w = alphabet.spiral(np.arange(len(a)) / ORDER)                  # e^(i turn k/ORDER), the 60th roots read once
    return complex(sum(float(x) * w[k] for k, x in enumerate(a)))


# -- the turning part -------------------------------------------------------------------------------------------------

def _principal(j: int, nyquist: int) -> int:
    half = DAY // 2
    return j if j < half else (j - DAY if j > half else nyquist * half)


@disk_cache
def _phase_weights(nyquist: int) -> tuple[NDArray[np.int64], int]:
    """(W, den): Y = (1/(30^2 den)) sum_(s, s') W[s, s'] . zeta_60^e  S^s X S^s', with
    W(s, s') = sum_(j != j') zeta_30^(-j s - j' s') (zeta_30^m - 1)/(i m), m = j' - j in principal angles;
    (zeta_30^m - 1)/i = zeta_60^(2m + 45) - zeta_60^45 (1/i = zeta_60^(3 ORDER/4))."""
    if nyquist not in (1, -1):
        raise ValueError("the eigenvalue -1 is read as +15 or -15")
    den = lcm(*range(1, DAY))
    minus_i = 3 * ORDER // 4
    s = np.arange(DAY)
    W = np.zeros((DAY, DAY, ORDER), dtype=np.int64)
    ss, ss2 = np.meshgrid(s, s, indexing="ij")
    for j in range(DAY):
        for jj in range(DAY):
            if j == jj:
                continue
            m = _principal(jj, nyquist) - _principal(j, nyquist)
            q = den // abs(m) * (1 if m > 0 else -1)
            base = -2 * (j * ss + jj * ss2)
            np.add.at(W, (ss, ss2, (base + 2 * m + minus_i) % ORDER), q)
            np.add.at(W, (ss, ss2, (base + minus_i) % ORDER), -q)
    return freeze((W, den))


@disk_cache
def _tick_powers() -> tuple[NDArray[np.int64], ...]:
    S = feynman.signed_tick(DAY)
    out = [np.eye(N_ROOTS, dtype=np.int64)]
    for _ in range(DAY):
        out.append(out[-1] @ S)
    return freeze(tuple(out))


def tick_projectors() -> list[NDArray[np.complex128]]:
    """P_j = (1/DAY) sum_(s < DAY) e^(-i TURN j s/DAY) S^s, j = 0 .. DAY - 1: the lifted tick's spectral projectors
    (S^DAY = 1, counted), S P_j = e^(i TURN j/DAY) P_j, sum_j P_j = 1. TURN = alphabet.turn(), read now."""
    Sp = np.array(_tick_powers()[:DAY], dtype=float)
    s = np.arange(DAY)
    phases = alphabet.spiral(-np.outer(np.arange(DAY), s) / DAY) / DAY
    return list(np.tensordot(phases, Sp, axes=([1], [0])))


def continuous_power(u: float, nyquist: int = 1) -> NDArray[np.complex128]:
    """S^u = sum_j P_j e^(i TURN j' u/DAY), j' the principal angle of j (the eigenvalue -1 read as +15 or -15 by
    nyquist): the modem reads the tick's power continuously, each tick an angle TURN/DAY. At whole u it is the
    counted power; at u = DAY it is e^(i TURN j') = 1 on every j, the counted day S^DAY = 1."""
    P = tick_projectors()
    w = alphabet.spiral(np.array([_principal(j, nyquist) for j in range(DAY)]) * u / DAY)
    return sum(P[j] * w[j] for j in range(DAY))


def _insertion_modem_direct(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                            X: Mapping[Root, Fraction] | Callable[[Root], Fraction], nyquist: int = 1
                            ) -> tuple[list[Fraction], list[Cyclo]]:
    """Direct dense matrix-power reference for insertion_modem."""
    steady = insertion(start, M, n_ticks, k_max, steady_part(X))
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    d = lcm(*(v.denominator for v in vals))
    x = np.array([int(v * d) for v in vals], dtype=np.int64)
    Sp = _tick_powers()
    cols, rows = _graded_powers(start, M, n_ticks, k_max)
    B = np.zeros((k_max + 1, DAY, DAY), dtype=object)
    for t in range(n_ticks):
        r0 = rows[n_ticks - t - 1]
        r = r0.copy()
        r[1:] += r0[:-1] @ M                         # the corner on the insertion's own tick
        for k1 in range(k_max + 1):
            V = np.stack([x * (Sp[s] @ cols[t][k1]) for s in range(DAY)])
            for k2 in range(k_max + 1 - k1):
                U = np.stack([r[k2] @ Sp[s + 1] for s in range(DAY)])
                B[k1 + k2] += (U @ V.T).astype(object)
    W, den = _phase_weights(nyquist)
    Wo = W.astype(object)
    turning = []
    for k in range(k_max + 1):
        tot = np.tensordot(B[k], Wo, axes=([0, 1], [0, 1]))
        turning.append(cyclo_reduce([Fraction(int(c), DAY * DAY * den * d) for c in tot]))
    return steady, turning


def insertion_modem(start: Root, M: NDArray[np.int64], n_ticks: int, k_max: int,
                    X: Mapping[Root, Fraction] | Callable[[Root], Fraction], nyquist: int = 1
                    ) -> tuple[list[Fraction], list[Cyclo]]:
    """(steady, turning): the insertion read at the modem's continuous phase, order by order,
    A_modem^(k) = steady[k] + (30/(2 pi)) turning[k], steady the discrete insertion of the steady part D, turning the
    insertion of Y, exact in Q(zeta_60). Uses the signed-permutation powers of S and restricts to orbits on which
    X is not constant (constant orbits commute with S and contribute zero to Y)."""
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    steady = insertion(start, M, n_ticks, k_max, _steady_vals(vals))
    nc_list = [i for orb in _tick_orbits() if len({vals[k] for k in orb}) > 1 for i in orb]
    if not nc_list:
        zero = (Fraction(0),) * (len(_cyclotomic()) - 1)
        return steady, [zero] * (k_max + 1)
    nc = np.array(nc_list, dtype=np.int64)
    d = lcm(*(vals[i].denominator for i in nc_list))
    x = np.array([int(vals[i] * d) for i in nc_list], dtype=np.int64)
    col_src, col_sgn, row_src, row_sgn = _tick_perm_powers()
    cs = col_src[:DAY, nc]
    cg = col_sgn[:DAY, nc]
    rs = row_src[1:DAY + 1, nc]
    rg = row_sgn[1:DAY + 1, nc]
    cols, rows = _graded_powers(start, M, n_ticks, k_max)
    B = np.zeros((k_max + 1, DAY, DAY), dtype=object)
    for t in range(n_ticks):
        r0 = rows[n_ticks - t - 1]
        r = r0.copy()
        r[1:] += r0[:-1] @ M                         # the corner on the insertion's own tick
        Vs = [x * cg * cols[t][k1][cs] for k1 in range(k_max + 1)]
        Us = [rg * r[k2][rs] for k2 in range(k_max + 1)]
        max_v = [int(np.max(np.abs(V))) for V in Vs]
        max_u = [int(np.max(np.abs(U))) for U in Us]
        for k1 in range(k_max + 1):
            V = Vs[k1]
            mv = max_v[k1]
            for k2 in range(k_max + 1 - k1):
                U = Us[k2]
                if mv * max_u[k2] * max(1, len(nc_list)) < (1 << 62):  # number: numerics: the bound below which a product stays inside a 64-bit integer
                    B[k1 + k2] += (U @ V.T).astype(object)
                else:
                    B[k1 + k2] += U.astype(object) @ V.T.astype(object)
    W, den = _phase_weights(nyquist)
    Wo = W.astype(object)
    turning = []
    for k in range(k_max + 1):
        tot = np.tensordot(B[k], Wo, axes=([0, 1], [0, 1]))
        turning.append(cyclo_reduce([Fraction(int(c), DAY * DAY * den * d) for c in tot]))
    return steady, turning


@disk_cache
def _one_loop_modem_cached(start: tuple[int, ...], n_ticks: int, turn_name: str, nyquist: int
                           ) -> tuple[Fraction, Cyclo]:
    turn_of = {"turn": turn, "theta_turn": theta_turn, "charge": charge}[turn_name]
    M = photon_corners()
    sJ, yJ = insertion_modem(start, M, n_ticks, 2, turn_of, nyquist)
    sQ, yQ = insertion_modem(start, M, n_ticks, 2, charge, nyquist)
    if sJ[0] == 0 or sQ[0] == 0:
        raise ValueError("no tree: the window is not a whole period of the line")
    if sJ[1] or sQ[1] or not all(cyclo_is_zero(c) for c in (yJ[0], yQ[0], yJ[1], yQ[1])):
        raise ValueError("the order g_c or the tree's turning part is not zero")
    r = sJ[2] / sJ[0] - sQ[2] / sQ[0]
    y = cyclo_add(cyclo_scale(yJ[2], 1 / sJ[0]), cyclo_scale(yQ[2], -1 / sQ[0]))
    return r, y


def one_loop_modem(start: Root, n_ticks: int, turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                   ) -> tuple[Fraction, Cyclo]:
    """(r, y) with a_2 = r + (30/(2 pi)) y through the modem's read-out, the photon's twelve roots as corners:
    a_2 = A_J^(2)/A_J^(0) - A_Q^(2)/A_Q^(0) (the order g_c and the tree's turning part checked zero)."""
    names = {turn: "turn", theta_turn: "theta_turn", charge: "charge"}
    if turn_of in names:
        return _one_loop_modem_cached(tuple(start), n_ticks, names[turn_of], nyquist)
    M = photon_corners()
    sJ, yJ = insertion_modem(start, M, n_ticks, 2, turn_of, nyquist)
    sQ, yQ = insertion_modem(start, M, n_ticks, 2, charge, nyquist)
    if sJ[0] == 0 or sQ[0] == 0:
        raise ValueError("no tree: the window is not a whole period of the line")
    if sJ[1] or sQ[1] or not all(cyclo_is_zero(c) for c in (yJ[0], yQ[0], yJ[1], yQ[1])):
        raise ValueError("the order g_c or the tree's turning part is not zero")
    r = sJ[2] / sJ[0] - sQ[2] / sQ[0]
    y = cyclo_add(cyclo_scale(yJ[2], 1 / sJ[0]), cyclo_scale(yQ[2], -1 / sQ[0]))
    return r, y


def one_loop_modem_value(start: Root, n_ticks: int, turn_of: Callable[[Root], Fraction] = theta_turn,
                         nyquist: int = 1) -> complex:
    """a_2 = r + (DAY/TURN) y as a number, TURN = alphabet.turn() the shared full turn (y's zeta_60 = e^(i TURN/60))."""
    r, y = one_loop_modem(start, n_ticks, turn_of, nyquist)
    return float(r) + DAY / alphabet.turn() * cyclo_value(y)


# ---- run 2763: the electron's anomaly through gravity's screening ---------------------------------------------------
#
# Run 2760 read gravity's coupling through one more pair of unit charge screening over one full turn of the Mercator,
# 1/alpha(0) -> 1/alpha(0) - S, S = (1/3 pi) 2 pi = 2/3 (config ansatz gravity_full_turn). The same screening on the
# electron's line moves only the coupling the loop is read with, never the coefficients a_k: with
# alpha' = alpha/(1 - S alpha) = alpha sum_n (S alpha)^n,
#
#     a = sum_j a_(2j) alpha'^j = sum_m c_m alpha^m,    c_m = sum_(j=1..m) a_(2j) C(m - 1, m - j) S^(m - j),
#
# so c_1 = a_2 and c_2 = a_4 + S a_2: the turn's one precision-free trace on the electron is S a_2 in the coefficient
# of alpha^2 (Petermann's place).

def screened_series(series: Sequence[Fraction], shift: Fraction) -> list[Fraction]:
    """The anomaly's series in g_c (a = sum_k a_k g_c^k, g_c^2 = alpha') rewritten in g_c^2 = alpha when the loop reads
    alpha' = 1/(1/alpha - shift): even orders c_m = sum_j a_(2j) C(m - 1, m - j) shift^(m - j), odd orders kept."""
    out = [Fraction(v) for v in series]
    for m in range(1, (len(series) - 1) // 2 + 1):
        out[2 * m] = sum((Fraction(series[2 * j]) * math.comb(m - 1, m - j) * Fraction(shift) ** (m - j)
                          for j in range(1, m + 1)), Fraction(0))
    return out


def full_turn_shift() -> float:
    """S = modem_screening over one full turn of one pair of unit charge: 2/3 (run 2760), read on the electron's line
    (run 2763). ansatz: gravity_full_turn (a config Setting of kind 'ansatz')."""
    from physics import config
    from physics.modem.translation.screening import modem_screening
    unit = 1.0                                           # number: the electron's charge squared, one colourless pair
    return modem_screening(math.exp(config.get("gravity_full_turn") / 2), [(unit, unit)])


def electron_anomaly_read_through_the_screening(u, mu: float, pairs, w_mass: float, full_turn: bool = True) -> float:
    """a_e at one loop from the package alone: the modem's read-out a_2 (theta's turn, the electron's first line, a day)
    times the package's coupling, 1/alpha(0) the hinge's 1/alpha(u) read at mu the modem's way, and with full_turn the
    same screening gravity reads (1/alpha(0) - S, run 2760's ansatz gravity_full_turn); masses from the caller."""
    from physics.modem.modulation import tick_laws
    from physics.modem.translation.screening import inverse_alpha_at_zero_read_by_the_modem
    inv0 = inverse_alpha_at_zero_read_by_the_modem(1 / float(tick_laws.fine_structure(u)), mu, pairs, w_mass)
    inv = inv0 - full_turn_shift() if full_turn else inv0
    return one_loop_modem_value(lines()["e"][0], DAY, theta_turn).real / inv


# ---- run 2764: exact Q(zeta_60) decomposition of the 8.4628 one-loop coefficient --------------------------------

def _one_loop_modem_with(start: Root, M: NDArray[np.int64], n_ticks: int,
                         turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                         ) -> tuple[Fraction, Cyclo]:
    """(r, y) for an arbitrary corner matrix M."""
    sJ, yJ = insertion_modem(start, M, n_ticks, 2, turn_of, nyquist)
    sQ, yQ = insertion_modem(start, M, n_ticks, 2, charge, nyquist)
    if sJ[0] == 0 or sQ[0] == 0:
        raise ValueError("no tree: the window is not a whole period of the line")
    if sJ[1] or sQ[1] or not all(cyclo_is_zero(c) for c in (yJ[0], yQ[0], yJ[1], yQ[1])):
        raise ValueError("the order g_c or the tree's turning part is not zero")
    r = sJ[2] / sJ[0] - sQ[2] / sQ[0]
    y = cyclo_add(cyclo_scale(yJ[2], 1 / sJ[0]), cyclo_scale(yQ[2], -1 / sQ[0]))
    return r, y


def _photon_vector_norm_sq() -> Fraction:
    """|h_Q|^2 in E8's Cartan form, exact Fraction (4/3)."""
    from physics.math.e8 import CARTAN
    from physics.observer.light import photon_vector
    hv = photon_vector()
    return sum((hv[i] * int(CARTAN[i, j]) * hv[j] for i in range(len(hv)) for j in range(len(hv))), Fraction(0))


def one_loop_photon_split(start: Root, n_ticks: int = DAY,
                          turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                          ) -> dict[str, tuple[Fraction, Cyclo] | None]:
    """Decompose the photon's 12 corners at one loop: 10 +-chi_i vs 2 +-u2, and Cartan-weighted corners (photon_weights).
    cartan_signed is None when the signed weights break the order-g_c turning cancellation (as on L(-1))."""
    pw = photon_weights()
    u2_pair = {Root(U2), Root(tuple(-x for x in U2))}
    chi_roots = [b for b in photon_roots() if b not in u2_pair]
    u2_roots = [b for b in photon_roots() if b in u2_pair]

    r_all, y_all = one_loop_modem(start, n_ticks, turn_of, nyquist)
    r_chi, y_chi = _one_loop_modem_with(start, feynman.corner_matrix(chi_roots), n_ticks, turn_of, nyquist)
    r_u2, y_u2 = _one_loop_modem_with(start, feynman.corner_matrix(u2_roots), n_ticks, turn_of, nyquist)

    scale = lcm(*(w.denominator for w in pw.values()))
    inv_s2 = Fraction(1, scale * scale)
    w_signed = {b: int(w * scale) for b, w in pw.items()}
    w_mag = {b: abs(int(w * scale)) for b, w in pw.items()}
    try:
        r_cs, y_cs = _one_loop_modem_with(start, feynman.corner_matrix_with(w_signed), n_ticks, turn_of, nyquist)
        cartan_signed: tuple[Fraction, Cyclo] | None = (r_cs * inv_s2, cyclo_scale(y_cs, inv_s2))
    except ValueError:
        cartan_signed = None
    r_cm, y_cm = _one_loop_modem_with(start, feynman.corner_matrix_with(w_mag), n_ticks, turn_of, nyquist)

    r_cm_frac, y_cm_frac = r_cm * inv_s2, cyclo_scale(y_cm, inv_s2)
    hQ2 = _photon_vector_norm_sq()
    sum_w2 = sum((w * w for w in pw.values()), Fraction(0))

    return {
        "unit_12": (r_all, y_all),
        "ten_chi": (r_chi, y_chi),
        "two_u2": (r_u2, y_u2),
        "cartan_signed": cartan_signed,
        "cartan_magnitude": (r_cm_frac, y_cm_frac),
        "cartan_unhalved_magnitude": (r_cm_frac * 4, cyclo_scale(y_cm_frac, 4)),
        "cartan_over_hQ2": (r_cm_frac / hQ2, cyclo_scale(y_cm_frac, 1 / hQ2)),
        "cartan_over_sum_w2": (r_cm_frac / sum_w2, cyclo_scale(y_cm_frac, 1 / sum_w2)),
    }


def golden_sine_decomposition(c: Cyclo) -> tuple[Fraction, Fraction, Fraction, Fraction] | None:
    """Exact coefficients (a, b, c, d) in c = a + b phi + (c + d phi) sqrt(3 - phi) inside Q(zeta_60),
    where phi = 2 cos(pi/5) = z^6 + z^-6 and sqrt(3 - phi) = 2 sin(pi/5) = -i(z^6 - z^-6); None if outside that subfield."""
    one = cyclo_zeta_power(0)
    phi = cyclo_add(cyclo_zeta_power(6), cyclo_zeta_power(-6))
    rt = cyclo_mul(cyclo_zeta_power(DAY + DAY // 2), cyclo_add(cyclo_zeta_power(6), cyclo_scale(cyclo_zeta_power(-6), -1)))
    basis = (one, phi, rt, cyclo_mul(phi, rt))
    n_rows, n_cols = len(one), len(basis)
    mat = [[basis[j][i] for j in range(n_cols)] + [c[i]] for i in range(n_rows)]
    piv_rows: list[int] = []
    r = 0
    for col in range(n_cols):
        piv = next((i for i in range(r, n_rows) if mat[i][col] != 0), None)
        if piv is None:
            return None
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1) / mat[r][col]
        mat[r] = [x * inv for x in mat[r]]
        for i in range(n_rows):
            if i != r and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [mat[i][k] - fac * mat[r][k] for k in range(n_cols + 1)]
        piv_rows.append(r)
        r += 1
    if any(mat[i][n_cols] != 0 for i in range(r, n_rows)):
        return None
    return (mat[0][n_cols], mat[1][n_cols], mat[2][n_cols], mat[3][n_cols])


def one_loop_by_corner_separation(start: Root, n_ticks: int = DAY,
                                  turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                                  ) -> dict[str, Cyclo]:
    """On an e line (-chi_k), split the 1-loop turning part y by intermediate A4 orbit:
    step_1 (chi_{(k+-1)%5} - chi_k) vs step_2 (chi_{(k+-2)%5} - chi_k)."""
    chis = [Root(c) for c in five_chi()]
    e_orbit = {Root(tuple(-x for x in c)) for c in chis}
    if Root(start) not in e_orbit:
        raise ValueError("corner-separation split is defined on the five e lines")
    n_chi = len(chis)
    orb1: set[Root] = set()
    orb2: set[Root] = set()
    for i in range(n_chi):
        for step, target in ((1, orb1), (2, orb2)):
            for sgn in (1, -1):
                j = (i + sgn * step) % n_chi
                target.add(Root(tuple(chis[j][k] - chis[i][k] for k in range(len(chis[i])))))
    M_all = photon_corners()
    idx_e = {INDEX[r] for r in e_orbit}
    out: dict[str, Cyclo] = {}
    for name, orb in (("step_1", orb1), ("step_2", orb2)):
        idx_o = {INDEX[r] for r in orb}
        M_d = np.zeros_like(M_all)
        for ia in idx_e:
            for ib in idx_o:
                M_d[ib, ia] = M_all[ib, ia]
                M_d[ia, ib] = M_all[ia, ib]
        _, y_d = _one_loop_modem_with(start, M_d, n_ticks, turn_of, nyquist)
        out[name] = y_d
    return out


def _insertion_modem_k2_parts(start: Root, M: NDArray[np.int64], n_ticks: int,
                              X: Mapping[Root, Fraction] | Callable[[Root], Fraction],
                              nyquist: int = 1) -> tuple[Cyclo, Cyclo]:
    """Split the k = 2 turning part of insertion_modem into external-leg (k1, k2) in {(2, 0), (0, 2)} vs vertex (1, 1)."""
    f = X if callable(X) else (lambda r: X[r])
    vals = [Fraction(f(r)) for r in ROOTS]
    d = lcm(*(v.denominator for v in vals))
    x = np.array([int(v * d) for v in vals], dtype=np.int64)
    Sp = _tick_powers()
    cols, rows = _graded_powers(start, M, n_ticks, 2)
    B_ext = np.zeros((DAY, DAY), dtype=object)
    B_vtx = np.zeros((DAY, DAY), dtype=object)
    for t in range(n_ticks):
        r0 = rows[n_ticks - t - 1]
        r = r0.copy()
        r[1:] += r0[:-1] @ M
        for k1 in range(3):
            k2 = 2 - k1
            V = np.stack([x * (Sp[s] @ cols[t][k1]) for s in range(DAY)])
            U = np.stack([r[k2] @ Sp[s + 1] for s in range(DAY)])
            term = (U @ V.T).astype(object)
            if k1 == 1:
                B_vtx += term
            else:
                B_ext += term
    W, den = _phase_weights(nyquist)
    Wo = W.astype(object)
    out = []
    for B in (B_ext, B_vtx):
        tot = np.tensordot(B, Wo, axes=([0, 1], [0, 1]))
        out.append(cyclo_reduce([Fraction(int(c), DAY * DAY * den * d) for c in tot]))
    return out[0], out[1]


def one_loop_turn_and_ward_split(start: Root, n_ticks: int = DAY,
                                 turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                                 ) -> dict[str, object]:
    """Decompose one_loop_modem into J and Q numerators, tree denominators, Ward's return ratio, and vertex vs external."""
    M = photon_corners()
    sJ, yJ = insertion_modem(start, M, n_ticks, 2, turn_of, nyquist)
    sQ, yQ = insertion_modem(start, M, n_ticks, 2, charge, nyquist)
    ret = feynman.returns(start, M, n_ticks, 2)[n_ticks]
    yJ_ext, yJ_vtx = _insertion_modem_k2_parts(start, M, n_ticks, turn_of, nyquist)
    return {
        "sJ0": sJ[0],
        "sQ0": sQ[0],
        "tree_ratio": sJ[0] / sQ[0],
        "sJ2": sJ[2],
        "sQ2": sQ[2],
        "r": sJ[2] / sJ[0] - sQ[2] / sQ[0],
        "return_ratio": Fraction(int(ret[2]), int(ret[0])),
        "yJ2": yJ[2],
        "yQ2": yQ[2],
        "yJ_over_sJ0": cyclo_scale(yJ[2], 1 / sJ[0]),
        "yQ_over_sQ0": cyclo_scale(yQ[2], -1 / sQ[0]),
        "yJ_over_neg_sQ0": cyclo_scale(yJ[2], -1 / sQ[0]),
        "yJ_external": yJ_ext,
        "yJ_vertex": yJ_vtx,
    }


def _phase_weights_window(nyquist: int, u_start: Fraction, u_end: Fraction) -> tuple[NDArray[np.int64], int]:
    """Exact Q(zeta_60) phase weights for (1/(u_end - u_start)) int_(u_start)^(u_end) S^-u X S^u du,
    restricted to u_start, u_end integer multiples of 1/2."""
    span = u_end - u_start
    den = lcm(*range(1, DAY)) * int(span.numerator) * int((2 * u_start).denominator) * int((2 * u_end).denominator)
    minus_i = 3 * ORDER // 4
    s = np.arange(DAY)
    W = np.zeros((DAY, DAY, ORDER), dtype=np.int64)
    ss, ss2 = np.meshgrid(s, s, indexing="ij")
    for j in range(DAY):
        for jj in range(DAY):
            if j == jj:
                continue
            m = _principal(jj, nyquist) - _principal(j, nyquist)
            q_frac = Fraction(1, m) / span
            num_fac = q_frac * den
            assert num_fac.denominator == 1
            q = int(num_fac)
            e_hi = int(2 * m * u_end)
            e_lo = int(2 * m * u_start)
            base = -2 * (j * ss + jj * ss2)
            np.add.at(W, (ss, ss2, (base + e_hi + minus_i) % ORDER), q)
            np.add.at(W, (ss, ss2, (base + e_lo + minus_i) % ORDER), -q)
    return freeze((W, den))


def _one_loop_modem_variant(start: Root, M: NDArray[np.int64], n_ticks: int,
                            turn_of: Callable[[Root], Fraction], nyquist: int,
                            u_start: Fraction, u_end: Fraction, after_tick: bool = False
                            ) -> tuple[Fraction, Cyclo]:
    """Evaluate one-loop (r, y) for a custom integration interval [u_start, u_end] or after-tick placement X_bar S."""
    W, den = _phase_weights_window(nyquist, u_start, u_end)
    Wo = W.astype(object)
    Sp = _tick_powers()
    cols, rows = _graded_powers(start, M, n_ticks, 2)

    def _run(X_fn: Callable[[Root], Fraction]) -> tuple[list[Fraction], list[Cyclo]]:
        steady = insertion(start, M, n_ticks, 2, steady_part(X_fn))
        vals = [Fraction(X_fn(r)) for r in ROOTS]
        d = lcm(*(v.denominator for v in vals))
        x = np.array([int(v * d) for v in vals], dtype=np.int64)
        B = np.zeros((3, DAY, DAY), dtype=object)
        for t in range(n_ticks):
            r0 = rows[n_ticks - t - 1]
            r = r0.copy()
            r[1:] += r0[:-1] @ M
            for k1 in range(3):
                s_col = Sp[1:] if after_tick else Sp[:DAY]
                s_row = Sp[:DAY] if after_tick else Sp[1:]
                V = np.stack([x * (s_col[s] @ cols[t][k1]) for s in range(DAY)])
                for k2 in range(3 - k1):
                    U = np.stack([r[k2] @ s_row[s] for s in range(DAY)])
                    B[k1 + k2] += (U @ V.T).astype(object)
        turning = []
        for k in range(3):
            tot = np.tensordot(B[k], Wo, axes=([0, 1], [0, 1]))
            turning.append(cyclo_reduce([Fraction(int(c), DAY * DAY * den * d) for c in tot]))
        return steady, turning

    sJ, yJ = _run(turn_of)
    sQ, yQ = _run(charge)
    r = sJ[2] / sJ[0] - sQ[2] / sQ[0]
    y = cyclo_add(cyclo_scale(yJ[2], 1 / sJ[0]), cyclo_scale(yQ[2], -1 / sQ[0]))
    return r, y


def one_loop_modem_variants(start: Root, n_ticks: int = DAY,
                            turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                            ) -> dict[str, tuple[Fraction, Cyclo]]:
    """Compare read-out placements (S X_bar, X_bar S, symmetric u in [-1/2, 1/2]) and windows (1 tick, period p, DAY)."""
    M = photon_corners()
    p, _ = return_period(start)
    return {
        "before_tick": one_loop_modem(start, n_ticks, turn_of, nyquist),
        "after_tick": _one_loop_modem_variant(start, M, n_ticks, turn_of, nyquist, Fraction(0), Fraction(1), after_tick=True),
        "symmetric_tick": _one_loop_modem_variant(start, M, n_ticks, turn_of, nyquist, Fraction(-1, 2), Fraction(1, 2)),
        "period_average": _one_loop_modem_variant(start, M, n_ticks, turn_of, nyquist, Fraction(0), Fraction(p)),
        "day_average": _one_loop_modem_variant(start, M, n_ticks, turn_of, nyquist, Fraction(0), Fraction(DAY)),
    }


def one_loop_candidate_coefficients(start: Root, n_ticks: int = DAY,
                                    turn_of: Callable[[Root], Fraction] = theta_turn, nyquist: int = 1
                                    ) -> dict[str, complex]:
    """Coefficient c in a_2 = c / (2 pi) (i.e. 2 pi * a_2) across all photon-weight, normalization, read-out, and coupling candidates."""
    T = alphabet.turn()
    h = alphabet.half_turn()
    split = one_loop_photon_split(start, n_ticks, turn_of, nyquist)
    ward = one_loop_turn_and_ward_split(start, n_ticks, turn_of, nyquist)
    variants = one_loop_modem_variants(start, n_ticks, turn_of, nyquist)

    def _c(r_val: Fraction, y_val: Cyclo) -> complex:
        return T * float(r_val) + DAY * cyclo_value(y_val)

    out: dict[str, complex] = {
        "modem_unit_12": _c(*split["unit_12"]),  # type: ignore[misc]
        "modem_cartan_signed": _c(*split["cartan_signed"]),  # type: ignore[misc]
        "modem_cartan_magnitude": _c(*split["cartan_magnitude"]),  # type: ignore[misc]
        "modem_cartan_unhalved_magnitude": _c(*split["cartan_unhalved_magnitude"]),  # type: ignore[misc]
        "modem_cartan_over_hQ2": _c(*split["cartan_over_hQ2"]),  # type: ignore[misc]
        "modem_cartan_over_sum_w2": _c(*split["cartan_over_sum_w2"]),  # type: ignore[misc]
        "modem_norm_neg_sQ0": _c(Fraction(0), ward["yJ_over_neg_sQ0"]),  # type: ignore[arg-type]
        "modem_symmetric_tick": _c(*variants["symmetric_tick"]),
        "modem_after_tick": _c(*variants["after_tick"]),
        "modem_period_average": _c(*variants["period_average"]),
        "modem_walk_kernel_pi": _c(*split["unit_12"]) * h,  # type: ignore[misc]
        "modem_heaviside_lorentz_4pi": _c(*split["unit_12"]) * 4 * h,  # type: ignore[misc]
    }
    disc = anomaly_series(start, photon_corners(), n_ticks, 2, turn_of)
    if disc is not None:
        out["discrete_day"] = float(disc[2]) * T
    return out
