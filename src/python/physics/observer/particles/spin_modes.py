"""The electron as the machine's modes times the walk's spin (run 2876).

The machine side: the day's table on the five right electrons, m^2 = B B^dagger (B the block e x L(-1),
observer.particles.kramers), its ring modes and its time reversal sigma K (a keeping lift of a time-reversing mirror;
T^2 = +1 there, ONE-609). The walk side: one doublet of the walk's spin one half (observer.atoms.seesaw_on_walk's
spin space: J_z = +1/2 state and J_- of it), its antiunitaries V K with V conj(s_a) = -s_a V solved for. The product:
m^2 x 1 on ten states, T = (sigma_e x V) K. Floating point, 1e-9. Put in: nothing here.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache

import numpy as np

from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

TOL = 1e-9


@lru_cache(maxsize=None)
def _doublet_spin() -> tuple:
    from physics.observer.atoms import seesaw_on_walk as SW
    _, jb, u = SW._spin_space()
    up = u[:, 0]
    down = (jb[0] - alphabet.i() * jb[1]) @ up
    down = down / np.linalg.norm(down)
    D = np.stack([up, down], axis=1)
    return tuple(D.conj().T @ g @ D for g in jb)


def _walk_reversals() -> np.ndarray:
    """the 2 x 2 V (as rows of a basis of the solution space) with V conj(s_a) = -s_a V"""
    s = _doublet_spin()
    rows = []
    for a in range(3):
        for i in range(2):
            for j in range(2):
                row = np.zeros(4, complex)
                for p in range(2):
                    row[i * 2 + p] += np.conj(s[a][p, j])      # (V conj(s))_ij
                    row[p * 2 + j] += s[a][i, p]               # (s V)_ij
                rows.append(row)
    A = np.array(rows)
    _, sv, vh = np.linalg.svd(A)
    null = [vh[k] for k in range(4) if k >= len(sv) or sv[k] < 1e-9]
    return np.array(null)


def walk_reversal_solutions() -> int:
    return len(_walk_reversals())


@lru_cache(maxsize=None)
def _v() -> np.ndarray:
    v = _walk_reversals()[0].reshape(2, 2)
    return v / np.sqrt(abs(np.linalg.det(v)))


def walk_reversal_square() -> int:
    sq = _v() @ _v().conj()
    assert np.allclose(sq, sq[0, 0] * np.eye(2), atol=TOL)
    return int(round(sq[0, 0].real))


def machine_reversal_keeps_the_mode() -> bool:
    from physics.observer.particles import kramers as KR
    return all(all(v == k for k, v in KR.maps_mode(i, y, True).items()) for i, y in KR.keeping_lifts())


@tick_cache()
def _parts():
    from physics.observer.particles import kramers as KR
    e, _ = KR._sides()
    i, y = KR.keeping_lifts()[0]
    sig = KR._sigma(i, y)[np.ix_(e, e)]
    B = KR._block()
    M = np.kron(B @ B.conj().T, np.eye(2))
    U = np.kron(sig, _v())
    return M, U, (i, y)


def product_reversal_keeps_the_masses() -> bool:
    M, U, _ = _parts()
    return bool(np.allclose(U @ M.conj() @ U.conj().T, M, atol=1e-7))


def product_reversal_square() -> int:
    _, U, _ = _parts()
    sq = U @ U.conj()
    assert np.allclose(sq, sq[0, 0] * np.eye(len(sq)), atol=TOL)
    return int(round(sq[0, 0].real))


def level_multiplicities() -> tuple[int, ...]:
    M, _, _ = _parts()
    vals = np.linalg.eigvalsh((M + M.conj().T) / 2)
    levels = Counter(round(float(v), 6) for v in vals if v > 1e-6)
    return tuple(levels[k] for k in sorted(levels))


def partner_modes() -> dict[int, int]:
    """the ring mode of T's image of a mode-k state (the e part; the walk part only flips the spin)"""
    from physics.observer.particles import kramers as KR
    _, _, (i, y) = _parts()
    return KR.maps_mode(i, y, True)


def why_not() -> str:
    M, _, _ = _parts()
    vals = sorted({round(float(v) ** 0.5, 6) for v in np.linalg.eigvalsh((M + M.conj().T) / 2) if v > 1e-6})
    return ("Kramers holds on the product, but T reverses the tick and so keeps each ring mode (k -> " +
            str(partner_modes()) + "): a Kramers partner is the spin flip inside one mode, and k and -k stay two "
            "particles; the massive levels hold " + str(level_multiplicities()) + " states at masses " + str(vals) +
            ": five spin-one-half particles at three masses, not three")
