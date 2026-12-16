"""What breaks both the even-tick repetition and the ring's reflection (run 2585; exploring: a match is a guide).

Run 2581 (physics.observer.particles.mixing) found the package's Dirac tables give no mixing: each table repeats on every even
tick of the day, and the ring's reflection keeps up and down alike. This module carries the constructions of run 2585,
each fixed before the comparison with the CKM:

(c) The odd ticks. A tick swaps weak isospin, so an odd tick carries the crossed blocks u|Q(-1/3) and d|Q(2/3) and no
    own block (half_profile). With the doublet aligned by the weak lowering root the crossed table is +1 (up) or -1
    (down) times the own table (odd_sign): reading the odd ticks gives the bare V.
(a) The carriers. The own table on carrier d is sum_(t even) c_d(t) times one tick's table (carrier_factors): any
    carrier scales or empties a table. The doublet read as one object q_j = E_(Q_u) + s_j E_(Q_d)
    (doublet_object_tables): on the steady carrier the down table cancels, on the carrier of two the up table.
(b) The thirds. A character e^(2 pi i <a, w_k>/3) on the doublet roots (character_tables) differs between the
    doublet's two charges by the W root's character, the same for every family. The hand's phase by family, omega^(+-j)
    on up and omega^(-+j) on down (hand_tables), is a guess, not built from the tick.
(d) The day's histories with three corners, in time order, one corner a tick at most and the later acting last
    (feynman.histories), the corners of a standing set at the amplitudes the lifted tick carries, each turned by
    e^(i delta t) at its tick:
        A_k = sum over t_1 < ... < t_k in 1..DAY of A(t_k) ... A(t_1),   A(t) = e^(i delta t) S^-t M S^t
    read as the three-corner term A_3, the day up to three corners A_1 + A_3, or the whole day prod_t (1 + A(t)).
    The table of a sector is its own-charge block, as in run 2581.
"""
from __future__ import annotations

import cmath
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import disk_cache, freeze
from physics.math.e8 import INDEX, ROOTS
from physics.machine.tick import DAY
from physics.modem.modulation import CARRIERS, ramanujan
from physics.modem.screen import feynman
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import masses as Ms
from physics.observer.particles import mixing as X

SECTORS = ("up", "down")
STANDING_SETS: tuple[tuple[str, ...], ...] = (("H",), ("H", "X"), ("H", "gluon"), ("H", "X", "gluon"))
READINGS = ("three", "one and three", "day")
TRIPLES = (X.FAMILIES, (1, 2, 4))
PARTNERS = ("families", "all")
THIRDS = 3                                   # the tick's thirds: a phase of the thirds is a cube root of one
SHARED_TOL = 10 ** -9                        # |V_ij| this close to 1 is an exact shared state


def turns() -> tuple[float, float]:
    """The turns of (d): 0, and the thirds' turn sigma_e sigma_o at the side u = 1/3 (the leptons' Koide angle, hand_pairing)."""
    (delta,) = HP.rule_delta("leptons")
    return 0.0, float(delta)


# ------------------------------------------------------------------------------------------------ the half tables

def half_tables(sector: str, families: tuple[int, ...] = X.FAMILIES, colour: int = 0, partners: str = "families",
                A: NDArray | None = None) -> tuple[NDArray, NDArray]:
    """(own, crossed): the sector's block of A (default the plain day) against its own-charge doublet roots and against
    the other charge's, both aligned to the doublet (the down column's sign s_j = eps(w, Q_u)); rows as
    mixing.family_matrix."""
    A = X.day().real if A is None else A
    rows = ([X.right_roots(sector, i, colour) for i in families] if partners == "families"
            else X.all_right_roots(sector, colour))
    up = [X.doublet_root("up", j, colour) for j in families]
    down = [X.doublet_root("down", j, colour) for j in families]
    U = np.array([[A[INDEX[r.root], INDEX[a.root]] * s for a, s in up] for r in rows])
    D = np.array([[A[INDEX[r.root], INDEX[a.root]] * s for a, s in down] for r in rows])
    return (U, D) if sector == "up" else (D, U)


@disk_cache
def _terms(name: str) -> tuple[NDArray[np.float64], ...]:
    return freeze(tuple(X._orbit_terms(corners(name))))  # pyright: ignore[reportPrivateUsage]


def half_profile(sector: str, families: tuple[int, ...] = tuple(range(1, Ms.RING))) -> list[tuple[int, int]]:
    """For each tick of the day: (own block non-zero, crossed block non-zero) of S^-t M S^t (M the Higgs corners)."""
    out = []
    for T in _terms("H"):
        own, crossed = half_tables(sector, families, 0, "all", T)
        out.append((int(np.abs(own).max() > X.ZERO_TOL), int(np.abs(crossed).max() > X.ZERO_TOL)))
    return out


def odd_sign(sector: str) -> int:
    """The sign sigma with crossed = sigma own on the sector's whole table (all places, every right-handed root)."""
    own, crossed = half_tables(sector, tuple(range(Ms.RING)), 0, "all")
    (s,) = {int(round(float(x))) for x in crossed[np.abs(own) > X.ZERO_TOL] / own[np.abs(own) > X.ZERO_TOL]}
    return s


# ------------------------------------------------------------------------------------------------ (a) carriers

def carrier_factors() -> dict[int, int]:
    """sum over the even ticks of Ramanujan's c_d(t): the factor of one tick's table on carrier d."""
    return {d: sum(ramanujan(d, t) for t in range(0, DAY, 2)) for d in CARRIERS}


@disk_cache
def _carrier_day(d: int) -> NDArray[np.float64]:
    return freeze(Ms.day(Ms.standing_higgs_corners(), 0.0, d).real)


def carrier_table(sector: str, d: int, families: tuple[int, ...] = X.FAMILIES, colour: int = 0) -> NDArray:
    return X.family_matrix(sector, families, colour, _carrier_day(d))


def doublet_object_tables(d: int, families: tuple[int, ...] = X.FAMILIES, colour: int = 0) -> tuple[NDArray, NDArray]:
    """(up, down) on the doublet read as one object q_j = E_(Q_u(j)) + s_j E_(Q_d(j)), the day on carrier d."""
    out = []
    for sector in SECTORS:
        own, crossed = half_tables(sector, families, colour, "families", _carrier_day(d))
        out.append(own + crossed)
    return out[0], out[1]


# ------------------------------------------------------------------------------------------------ (b) the thirds

def _phase(k: int, root) -> complex:
    """e^(2 pi i <a, w_k>/3): <a, w_k> is the k-th simple-root coordinate of a (E8 is simply laced)."""
    return alphabet.spiral(root[k] / THIRDS)


def character_relative_phases(k: int, families: tuple[int, ...] = X.FAMILIES, colour: int = 0) -> NDArray:
    """The phase of each family's down doublet root over its up doublet root."""
    return np.array([_phase(k, X.doublet_root("down", j, colour)[0].root) / _phase(k, X.doublet_root("up", j, colour)[0].root)
                     for j in families])


def character_tables(k: int, families: tuple[int, ...] = X.FAMILIES, colour: int = 0) -> tuple[NDArray, NDArray]:
    """The bare tables with every doublet column turned by its root's character."""
    out = []
    for sector in SECTORS:
        M = X.family_matrix(sector, families, colour)
        ph = np.array([_phase(k, X.doublet_root(sector, j, colour)[0].root) for j in families])
        out.append(M * ph[None, :])
    return out[0], out[1]


def hand_keys() -> list[tuple[int, tuple[int, ...]]]:
    return [(sign, fam) for sign in (1, -1) for fam in TRIPLES]


def hand_tables(sign: int, families: tuple[int, ...] = X.FAMILIES, colour: int = 0) -> tuple[NDArray, NDArray]:
    """(guess) the partners' tables with the doublet column of family j turned by omega^(sign j) for up and
    omega^(-sign j) for down, omega = e^(2 pi i/3)."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    out = []
    for sector, s in zip(SECTORS, (sign, -sign)):
        M = X.family_matrix(sector, families, colour, partners="all").astype(complex)
        ph = np.array([cmath.exp(I * full_turn * s * j / THIRDS) for j in families])
        out.append(M * ph[None, :])
    return out[0], out[1]


def hand_result(sign: int, families: tuple[int, ...] = X.FAMILIES) -> dict:
    return result(*hand_tables(sign, families))


# ------------------------------------------------------------------------------------------------ (d) histories

@disk_cache
def corners(name: str) -> NDArray[np.float64]:
    """The corners of the standing roots of a name at the amplitudes the lifted tick carries ('H': the neutral L, Lbar)."""
    if name == "H":
        return freeze(Ms.standing_higgs_corners().astype(float))
    return freeze(feynman.standing_corners(X._standing(name)).astype(float))  # pyright: ignore[reportPrivateUsage]


def _frames(S: tuple[str, ...], delta: float) -> list[NDArray]:
    """A(t) for t = 1 .. DAY in the order of feynman.histories (the line ticks, then may meet; S^DAY = 1, so the last
    frame is the frame of tick 0)."""
    I = alphabet.i()  # the chronon's i
    out = []
    for t in range(1, DAY + 1):
        A = sum(_terms(n)[t % DAY] for n in S)
        out.append(cmath.exp(I * delta * t) * A)
    return out


def ordered_sum(frames: list[NDArray], k: int) -> NDArray:
    """sum over t_1 < ... < t_k of frames[t_k] ... frames[t_1]."""
    n = frames[0].shape[0]
    cum = [np.eye(n, dtype=complex)] + [np.zeros((n, n), dtype=complex) for _ in range(k)]
    for F in frames:
        for j in range(k, 0, -1):
            cum[j] = cum[j] + F @ cum[j - 1]
    return cum[k]


def two_corner_matrix(name: str) -> NDArray:
    return ordered_sum(_frames((name,), 0.0), 2).real


@disk_cache
def history_matrix(S: tuple[str, ...], reading: str, delta: float) -> NDArray:
    frames = _frames(S, delta)
    if reading == "three":
        return freeze(ordered_sum(frames, 3))
    if reading == "one and three":
        return freeze(ordered_sum(frames, 1) + ordered_sum(frames, 3))
    if reading == "day":
        P = np.eye(frames[0].shape[0], dtype=complex)
        for F in frames:
            P = (np.eye(len(P)) + F) @ P
        return freeze(P)
    raise ValueError(reading)


def history_keys() -> list[tuple]:
    """(S, reading, delta, families, partners) of the 96 constructions of (d)."""
    return [(S, r, d, fam, p) for S in STANDING_SETS for r in READINGS for d in turns() for fam in TRIPLES
            for p in PARTNERS]


def history_tables(S, reading, delta, families=X.FAMILIES, partners="families", colour: int = 0):
    A = history_matrix(S, reading, delta)
    return tuple(half_tables(sector, families, colour, partners, A)[0] for sector in SECTORS)


def history_result(S, reading, delta, families=X.FAMILIES, partners="families") -> dict:
    return result(*history_tables(S, reading, delta, families, partners))


def repetition_residual(S: tuple[str, ...], sector: str) -> float:
    """|T - c E| / |T| at the best c: T the three-corner own table (turn 0), E the bare one (families (1, 2, 3), every
    right-handed root): zero when the three corners only scale the table."""
    T = half_tables(sector, X.FAMILIES, 0, "all", history_matrix(S, "three", 0.0).real)[0].ravel()
    E = X.family_matrix(sector, X.FAMILIES, 0, partners="all").ravel()
    c = float(T @ E / (E @ E))
    return float(np.linalg.norm(T - c * E) / np.linalg.norm(T))


# ------------------------------------------------------------------------------------------------ V

def result(Mu: NDArray, Md: NDArray) -> dict:
    su, Uu = X.left_basis(Mu)
    sd, Ud = X.left_basis(Md)
    V = X.mixing(Uu, Ud)
    Lu, Ld = X.levels(su), X.levels(sd)
    whole = all(len(x) == 1 for x in Lu + Ld) and su[-1] > X.ZERO_TOL and sd[-1] > X.ZERO_TOL
    return {"masses_up": su, "masses_down": sd, "defined": whole, "V": V, "J": X.jarlskog(V) if whole else None,
            "shared": bool(np.max(np.abs(V)) > 1 - SHARED_TOL) if whole else None,
            "commutator": X.commutator_norm(Mu, Md) if su[-1] > X.ZERO_TOL and sd[-1] > X.ZERO_TOL else None}


def all_results() -> list[tuple[str, tuple, dict]]:
    """Every construction with a full V: ('history', key, result) and ('hand', key, result)."""
    out = [("history", k, history_result(*k)) for k in history_keys()]
    out += [("hand", k, hand_result(*k)) for k in hand_keys()]
    return out


# ------------------------------------------------------------------------------------------------ the count

def lambda_window(n_sigma: float = 2, which: str = "sigma") -> tuple[float, float]:
    """(centre, half width) of a lambda hit: n_sigma errors of the 2024 fit, or which='per cent' one per cent."""
    from physics.data import pdg
    m = pdg.review("lambda")
    if which == "per cent":
        return m.value, m.value / 10 ** 2
    return m.value, n_sigma * max(m.error_positive, m.error_negative)


def lambda_hits(results, n_sigma: float = 2, which: str = "sigma") -> int:
    c, w = lambda_window(n_sigma, which)
    return sum(1 for _, _, r in results if r["defined"] and abs(abs(r["V"][0, 1]) - c) <= w)


def chance_of_lambda(n_full: int, n_sigma: float = 2, which: str = "sigma") -> float:
    """Expected lambda hits by chance with |V_us| uniform on [0, 1]: n_full times the window's width."""
    return n_full * 2 * lambda_window(n_sigma, which)[1]
