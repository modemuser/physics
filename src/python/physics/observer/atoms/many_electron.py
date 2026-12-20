"""Many-electron atoms from H to Ca: the first ionization energies, the shell closures and the ground terms (run 2738).

  first_ionization(z)   eV. Up to lithium from the net's walkers in the limit alpha -> 0 solved variationally
                        (observer.atoms.correlated); beyond, the exact-exchange field with second-order correlation
                        (observer.atoms.field.correlation) on the configuration the screened field builds (observer.atoms.valence), the
                        electron taken from the outermost subshell (highest n, then highest l).
  closures(z_max)       the Z after which the computed first ionization drops by more than config's shell_drop.
  terms(l, k, f_k)      the terms of k electrons in one subshell of angular momentum l: the electrons put in by the
                        sixteen's fermion modes on the subshell's 2l + 1 places (observer.quantum.fermions.net_modes), their
                        repulsion H = (1/2) sum <m1 m2|1/r12|m3 m4> c+_(m1 s) c+_(m2 s') c_(m4 s') c_(m3 s) with
                        <m1 m2|1/r12|m3 m4> = sum_k c^k(m1, m3) c^k(m4, m2) F^k (Condon and Shortley; c^k the Gaunt
                        factor of observer.atoms.field.correlation), diagonalized; each level named by S^2 (fermions.net_spin)
                        and L^2 read on it. Lowest first.
  ground_term(z)        the lowest term of the open subshell, F^k from the atom's own exact-exchange field: Hund's
                        first and second rules come out (observer.atoms.valence put the first one in as a reading).
  ground_level(z)       the J of the ground level, with the spin-orbit term of observer.atoms.spin_orbit (run 2741).

Standard physics used: Coulomb's 1/r between the electrons (its multipoles), the central field, the swap sign of the
modes. Not here: relativity (the spin-orbit coupling and the J are observer.atoms.spin_orbit's), recoil.
"""
from __future__ import annotations

import itertools
import math
from functools import lru_cache

import numpy as np
import scipy.sparse as sp

from physics import config
from physics.cache import disk_cache
from physics.observer.quantum import fermions

BORROWED_LAWS: tuple[str, ...] = ("law_coulomb_1_over_r", "law_pauli_antisymmetry")

LETTERS = "SPDFGHI"


# ------------------------------------------------------------------------------------------------ ionization

def _outer(cfg: dict[str, int]) -> str:
    return max((o for o, k in cfg.items() if k), key=lambda o: (int(o[:-1]), "spdfg".index(o[-1])))


@disk_cache
def first_ionization(z: int) -> float:
    """The neutral atom's first ionization energy, eV."""
    if z <= 3:
        from physics.observer.atoms import correlated
        return float(correlated.ionization(z))
    from physics.observer.atoms import valence
    from physics.observer.atoms.field import correlation, hartree_fock
    cfg = dict(valence.built_configuration(z))
    ion = dict(cfg)
    ion[_outer(cfg)] -= 1
    return float(correlation.ionization(z, hartree_fock.hund(cfg), hartree_fock.hund(ion))[0])


def closures(z_max: int) -> list[int]:
    """The Z < z_max after which the computed first ionization falls by more than config's shell_drop of itself."""
    drop = float(config.get("shell_drop"))
    ie = {z: first_ionization(z) for z in range(1, z_max + 1)}
    return [z for z in range(1, z_max) if ie[z + 1] < (1 - drop) * ie[z]]


# ------------------------------------------------------------------------------------------------ terms

@lru_cache(maxsize=None)
def _operators(l: int) -> tuple[tuple[tuple[sp.csr_matrix, ...], ...], sp.csr_matrix, sp.csr_matrix, sp.csr_matrix]:
    """The modes c[m + l][s] on the subshell's 2l + 1 places, S^2, L^2 and L_z, all on the modes' space."""
    places = 2 * l + 1
    c = fermions.net_modes(places)
    sx, sy, sz = fermions.net_spin(places)
    s2 = (sx @ sx + sy @ sy + sz @ sz).real
    dag = [[op.conj().T for op in row] for row in c]
    lz = sum(m * (dag[m + l][s] @ c[m + l][s]) for m in range(-l, l + 1) for s in (0, 1))
    lp = sum((math.sqrt(l * (l + 1) - m * (m + 1)) * (dag[m + 1 + l][s] @ c[m + l][s])
              for m in range(-l, l) for s in (0, 1)), sp.csr_matrix(lz.shape, dtype=complex))
    l2 = lp.conj().T @ lp + lz @ lz + lz
    return tuple(tuple(row) for row in c), sp.csr_matrix(s2), sp.csr_matrix(l2.real), sp.csr_matrix(lz.real)


def _states(l: int, k: int) -> np.ndarray:
    """The k-electron states of the subshell, one column for each set of k spin-orbitals, put in on the vacuum."""
    places = 2 * l + 1
    c = _operators(l)[0]
    vac = fermions.net_vacuum(places)
    cols = []
    for occ in itertools.combinations([(x, s) for x in range(places) for s in (0, 1)], k):
        v = vac
        for x, s in reversed(occ):
            v = c[x][s].conj().T @ v
        cols.append(v)
    return np.array(cols).T


def repulsion(l: int, k: int, f_k: dict[int, float]) -> tuple[np.ndarray, np.ndarray]:
    """(B, h): the k-electron states of the subshell (columns of B, orthonormal) and the repulsion's matrix on them."""
    from physics.observer.atoms.field.correlation import gaunt
    c = _operators(l)[0]
    dag = [[op.conj().T for op in row] for row in c]
    B = _states(l, k)
    HB = np.zeros_like(B)
    ms = range(-l, l + 1)
    for m1, m2, m3, m4 in itertools.product(ms, ms, ms, ms):
        if m1 + m2 != m3 + m4:
            continue
        g = sum(gaunt(l, m1, q, l, m3) * gaunt(l, m4, q, l, m2) * f for q, f in f_k.items())
        if g == 0:
            continue
        for s, t in itertools.product((0, 1), (0, 1)):
            v = c[m4 + l][t] @ (c[m3 + l][s] @ B)                       # a_(m4 t) a_(m3 s): a_(m3 s) first
            HB += 0.5 * g * (dag[m1 + l][s] @ (dag[m2 + l][t] @ v))
    gram = (B.conj().T @ B).real
    assert np.allclose(gram, np.eye(len(gram))), "the modes' k-electron states are orthonormal"
    h = (B.conj().T @ HB).real
    return B, (h + h.T) / 2


def terms(l: int, k: int, f_k: dict[int, float]) -> list[tuple[str, float]]:
    """[(2S+1 L, energy)] of k electrons in a subshell of angular momentum l with radial integrals F^k, lowest first."""
    _, s2, l2, _ = _operators(l)
    B, h = repulsion(l, k, f_k)
    e, vec = np.linalg.eigh(h)
    out: list[tuple[str, float]] = []
    for i in range(len(e)):
        if out and abs(e[i] - out[-1][1]) < 1e-9 * (1 + abs(e[i])):
            continue
        v = B @ vec[:, i]
        v = v / np.linalg.norm(v)
        S2 = float(np.vdot(v, s2 @ v).real)
        L2 = float(np.vdot(v, l2 @ v).real)
        S = (-1 + math.sqrt(1 + 4 * S2)) / 2
        L = (-1 + math.sqrt(1 + 4 * L2)) / 2
        assert abs(S2 - S * (S + 1)) < 1e-8 and abs(round(2 * S) - 2 * S) < 1e-8, (S2, L2)
        assert abs(round(L) - L) < 1e-8, L2
        out.append((f"{int(round(2 * S)) + 1}{LETTERS[int(round(L))]}", float(e[i])))
    return out


def slater_integrals(z: int, subshell: str) -> dict[int, float]:
    """F^k (k = 0, 2, .., 2l) of the subshell's radial function in the atom's own exact-exchange field, E_h."""
    from physics.observer.atoms import valence
    from physics.observer.atoms.field import hartree_fock as X
    cfg = valence.built_configuration(z)
    st = X.solve(z, X.hund(cfg))
    n, l = int(subshell[:-1]), "spdfg".index(subshell[-1])
    b = st["basis"]
    P = st["coef"][(l, 0)][:, n - l - 1] @ b.l(l)["chi"]
    rho = P * P
    return {q: float(np.sum(rho * X._yk(b, rho, q) * b.w)) for q in range(0, 2 * l + 1, 2)}


@disk_cache
def ground_term(z: int) -> str:
    """The ground term 2S+1 L of the neutral atom: its open subshell's lowest term (closed shells: 1S)."""
    from physics.observer.atoms import valence
    cfg = valence.built_configuration(z)
    open_ = [o for o, k in cfg.items() if 0 < k < 2 * (2 * "spdfg".index(o[-1]) + 1)]
    if not open_:
        return "1S"
    assert len(open_) == 1, open_
    o = open_[0]
    return terms("spdfg".index(o[-1]), cfg[o], slater_integrals(z, o))[0][0]


def ground_level(z: int) -> tuple[str, str]:
    """(term, J) of the ground level: the repulsion and each electron's spin-orbit coupling diagonalized together on the
    open subshell (observer.atoms.spin_orbit, run 2741)."""
    from physics.observer.atoms import spin_orbit
    return spin_orbit.ground_level(z)
