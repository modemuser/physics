"""The swap sign of many electrons from the sixteen's fermion modes (run 2323).

Each place carries one sixteen (Weil16's Basis B, `src/lean/Physics/Stack/Weil16.lean`) with its two fermion modes
(CRY-766, `Physics/SpaceTime/PauliOnTheSixteen`): mode_a = (T2 + i T3)/2, mode_b = (T0 T2 + i T1 T3)/2. Places are taken in
one fixed order; the parity of a place, (1 - 2 n_a)(1 - 2 n_b), its hand, is carried past every earlier place
(Jordan-Wigner), so modes at different places anticommute. Electrons put in by these modes have the amplitude
det[phi_k(x_j) delta(s_j, sigma_k)]: the Slater determinant, and with it psi(x2 s2, x1 s1) = -psi(x1 s1, x2 s2).

Put in: the machine's counting order of the places (machine_order; any order gives the same amplitudes). The spin is code: a place's spin operators are built from its two modes (place_spin) and close as su(2).
"""

from __future__ import annotations

from collections.abc import Sequence
from functools import reduce

import numpy as np
import scipy.sparse as sp
from numpy.typing import NDArray

from physics.math import alphabet

BORROWED_LAWS: tuple[str, ...] = ("law_pauli_antisymmetry",)

UP, DOWN = 0, 1

_PERMS: dict[int, tuple[int, int]] = {0: (4, 0), 1: (1, 1), 2: (1, 2), 3: (2, 3), 4: (1, 4), 5: (10, 5), 6: (1, 6),
                                      7: (2, 7), 8: (1, 8)}


def _bit(i: int, k: int) -> bool:
    return bool((i >> k) & 1)


def _sign(k: int, i: int) -> bool:
    b0, b1, b2, b3 = (_bit(i, n) for n in range(4))
    return [b2, b0 ^ b1 ^ b3, not (b0 ^ b1 ^ b2 ^ b3), not b1, not (b0 ^ b1), b1, not (b0 ^ b3), b0 ^ b1, b0][k]


def hat_t(k: int) -> NDArray[np.int64]:
    """Weil16.hatT k: the signed permutation (i, i xor mask) -> (-1)^sgn(i), as in the Lean file."""
    mask = _PERMS[k][0]
    m = np.zeros((16, 16), dtype=np.int64)
    for i in range(16):
        m[i, i ^ mask] = -1 if _sign(k, i) else 1
    return m


def place_modes() -> tuple[NDArray[np.complex128], NDArray[np.complex128]]:
    """The sixteen's two fermion modes (CRY-766): up = (T2 + i T3)/2, down = (T0 T2 + i T1 T3)/2."""
    I = alphabet.i()  # the chronon's i
    t = [hat_t(k).astype(np.complex128) for k in range(4)]
    return 0.5 * (t[2] + I * t[3]), 0.5 * (t[0] @ t[2] + I * t[1] @ t[3])


def place_parity() -> NDArray[np.complex128]:
    """A place's hand: (1 - 2 n_up)(1 - 2 n_down) = (-1)^N."""
    one = np.eye(16, dtype=np.complex128)
    a, b = place_modes()
    return (one - 2 * a.conj().T @ a) @ (one - 2 * b.conj().T @ b)


def place_vacuum() -> NDArray[np.complex128]:
    """A state of the sixteen that both modes empty (the first vector of their common kernel)."""
    a, b = place_modes()
    _, _, vh = np.linalg.svd(np.vstack([a, b]))
    v = vh[-1].conj()
    assert np.allclose(a @ v, 0) and np.allclose(b @ v, 0)
    return v / np.linalg.norm(v)


def net_modes(n_places: int) -> list[list[sp.csr_matrix]]:
    """c[x][s] on n_places sixteens, each carrying the parities of all earlier places (Jordan-Wigner); sparse."""
    one, par = sp.identity(16, dtype=np.complex128, format="csr"), sp.csr_matrix(place_parity())
    modes = [sp.csr_matrix(m) for m in place_modes()]
    out: list[list[sp.csr_matrix]] = []
    for x in range(n_places):
        row = []
        for s in (UP, DOWN):
            factors = [par] * x + [modes[s]] + [one] * (n_places - x - 1)
            row.append(sp.csr_matrix(reduce(lambda u, v: sp.kron(u, v, format="csr"), factors)))
        out.append(row)
    return out


def net_vacuum(n_places: int) -> NDArray[np.complex128]:
    return reduce(np.kron, [place_vacuum()] * n_places)


def machine_order(coords: NDArray[np.int64], L: int) -> NDArray[np.int64]:
    """The machine's counting order of places (put in, config 'place_order'): a place's rank is its number when the
    net's places are counted coordinate by coordinate, (x, y, z) -> (x mod L) L^2 + (y mod L) L + (z mod L). Any other
    value of the setting names no order the code knows."""
    from physics import config
    if config.get("place_order") != config.DEFAULTS["place_order"].value:
        raise ValueError(f"place_order = {config.get('place_order')!r}: the code counts places in the machine's order only")
    w = np.mod(np.asarray(coords, dtype=np.int64), L)
    return np.asarray(w[..., 0] * L * L + w[..., 1] * L + w[..., 2], dtype=np.int64)


def mode_amplitude(orbitals: Sequence[Sequence[complex]], spins: Sequence[int],
                   positions: Sequence[int], electron_spins: Sequence[int],
                   order: Sequence[int] | None = None) -> complex:
    """<vac| c_(xN,sN) .. c_(x1,s1) prod_k c^dagger(phi_k, sigma_k) |vac> computed with the modes themselves; place x
    sits at slot order[x] of the count (default: the places' own numbering)."""
    n = len(orbitals[0])
    slot = list(range(n)) if order is None else list(order)
    c = net_modes(n)
    state = net_vacuum(n)
    for phi, sg in reversed(list(zip(orbitals, spins))):
        state = sum(complex(phi[x]) * (c[slot[x]][sg].conj().T @ state) for x in range(n))
    for x, s in zip(positions, electron_spins):
        state = c[slot[x]][s] @ state
    return complex(np.vdot(net_vacuum(n), state))


def place_spin() -> tuple[NDArray[np.complex128], NDArray[np.complex128], NDArray[np.complex128]]:
    """A place's spin, built from its two modes (the reading made code): S+ = up^dagger down, S- = down^dagger up,
    S_z = (n_up - n_down)/2; returns (S_x, S_y, S_z)."""
    I = alphabet.i()  # the chronon's i
    a, b = place_modes()
    sp_ = a.conj().T @ b
    sm = b.conj().T @ a
    return (sp_ + sm) / 2, (sp_ - sm) / (2 * I), (a.conj().T @ a - b.conj().T @ b) / 2


def net_spin(n_places: int) -> tuple[sp.csr_matrix, sp.csr_matrix, sp.csr_matrix]:
    """The total spin of a net, sum over places of each place's spin (built from the net's modes)."""
    I = alphabet.i()  # the chronon's i
    c = net_modes(n_places)
    tot = []
    for comp in range(3):
        acc = sp.csr_matrix(c[0][0].shape, dtype=np.complex128)
        for x in range(n_places):
            u, d = c[x][UP], c[x][DOWN]
            splus, sminus = u.conj().T @ d, d.conj().T @ u
            nz = u.conj().T @ u - d.conj().T @ d
            acc = acc + [(splus + sminus) / 2, (splus - sminus) / (2 * I), nz / 2][comp]
        tot.append(sp.csr_matrix(acc))
    return tot[0], tot[1], tot[2]


def amplitude(orbital_values: NDArray[np.float64], spins: Sequence[int],
              electron_spins: Sequence[int]) -> NDArray[np.float64]:
    """The many-electron amplitude the modes give: det[phi_k(x_j) delta(s_j, sigma_k)].

    orbital_values[..., j, k] = phi_k(x_j) for electron j and orbital k (any leading batch shape); spins[k] the spin of
    orbital k, electron_spins[j] that of electron j. Swapping two electrons (position and spin) flips the sign."""
    vals = np.asarray(orbital_values, dtype=np.float64)
    mask = np.array([[1.0 if es == sk else 0.0 for sk in spins] for es in electron_spins])
    return np.asarray(np.linalg.det(vals * mask), dtype=np.float64)


def space_sign(spin: str) -> int:
    """The swap sign of two electrons' places in a spin state, read from the modes on two places: put one electron in
    each place as the triplet (both up) or the singlet (up down minus down up), and compare the amplitude with the
    places swapped (spins kept, electron up first). Triplet -1, singlet +1."""
    c, v = net_modes(2), net_vacuum(2)
    up0, up1, dn0, dn1 = (c[0][UP].conj().T, c[1][UP].conj().T, c[0][DOWN].conj().T, c[1][DOWN].conj().T)
    if spin == "triplet":
        state, s_a, s_b = up0 @ (up1 @ v), UP, UP
    else:
        state, s_a, s_b = up0 @ (dn1 @ v) - dn0 @ (up1 @ v), UP, DOWN
    def amp(x_a: int, x_b: int) -> complex:
        return complex(np.vdot(v, c[x_b][s_b] @ (c[x_a][s_a] @ state)))
    return int(round((amp(1, 0) / amp(0, 1)).real))
