"""The switches as spin (run 2873).

A left electron a and its three partners b_k (modem.stack.both_hands) are four roots; the switch a -> b_k has the
neutrino nu_k = b_k - a, a root. The rotations of the switches are solved for on the four states (a, b_1, b_2, b_3):
hermitian traceless J_i with [J_i, X_j] = i eps_ijk X_k, X_k = |b_k><a| + |a><b_k|. The machine's full turn of a switch
is its lift to E8's group done twice, exp(i pi H_nu), which acts on the root r as (-1)^<r, nu> (the Tits lift of a
reflection squares to that torus element). Fermions of a family SO(10) are the roots of its sixteens
(modem.stack.family_d5), bosons the other roots. Exact integers except the 4 x 4 solve (floating point, 1e-9).
Put in: nothing here.
"""
from __future__ import annotations

import itertools

import numpy as np

from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@tick_cache()
def _form() -> np.ndarray:
    from physics.math import e8
    return np.asarray(e8.CARTAN, dtype=np.int64)


def _ip(x, y) -> int:
    return int(np.array(x) @ _form() @ np.array(y))


@tick_cache()
def _roots() -> frozenset:
    from physics.math import e8
    return frozenset(_t(r) for r in e8.ROOTS)


def electrons() -> tuple[Root, ...]:
    from physics.modem.stack import both_hands as BH
    return tuple(_t(a) for a in BH.left())


def partners(a) -> tuple[Root, ...]:
    from physics.modem.stack import both_hands as BH
    return tuple(_t(b) for b in BH.partners(a))


def neutrinos(a) -> tuple[Root, ...]:
    return tuple(_t(np.array(b) - np.array(a)) for b in partners(a))


def gram(a) -> tuple:
    n = neutrinos(a)
    return tuple(tuple(_ip(x, y) for y in n) for x in n)


def switch_is_the_reflection(a) -> bool:
    """s_nu(a) = a - <a, nu> nu = b for every switch, nu a root."""
    out = True
    for b, n in zip(partners(a), neutrinos(a)):
        out &= n in _roots() and _t(np.array(a) - _ip(a, n) * np.array(n)) == b
    return out


def switch_roots(a) -> frozenset:
    n = [np.array(x) for x in neutrinos(a)]
    vecs = [x for x in n] + [n[i] - n[j] for i, j in itertools.permutations(range(3), 2)]
    return frozenset(_t(s * v) for v in vecs for s in (1, -1))


def switch_sorts(a) -> set:
    """For each family SO(10) holding a (its sixteens hold a): (sorts of the three neutrinos, sorts of the partner
    differences b_i - b_j, sorts of a and the b_k), a sort being F (a sixteen's root), A3 (the copies' SU(4)), D5 (the
    SO(10)) or V (the (10, 6), the rest)."""
    from physics.modem.stack import family_d5 as FD
    out = set()
    P = partners(a)
    for pair in FD.family_d5s():
        ferm = frozenset(_t(r) for s in FD.sixteens(pair) for r in s)
        if a not in ferm:
            continue
        a3, d5 = frozenset(_t(r) for r in pair[0]), frozenset(_t(r) for r in pair[1])
        tag = lambda r: "F" if r in ferm else "A3" if r in a3 else "D5" if r in d5 else "V"
        diffs = frozenset(tag(_t(np.array(P[i]) - np.array(P[j]))) for i in range(3) for j in range(3) if i != j)
        out.add((tuple(tag(n) for n in neutrinos(a)), diffs, (tag(a),) + tuple(tag(b) for b in P)))
    return out


def switches_are_the_mass_coupling(a) -> bool:
    """In both family SO(10)s holding a: a and the b_k in sixteens, the three neutrinos in the (10, 6), the
    partners' differences in the copies' SU(4): a + nu = b is 16 + 10 -> 16."""
    return switch_sorts(a) == {(("V", "V", "V"), frozenset({"A3"}), ("F", "F", "F", "F"))} and len(
        _families_holding(a)) == 2


def _x(k: int) -> np.ndarray:
    m = np.zeros((4, 4), dtype=complex)
    m[k + 1, 0] = m[0, k + 1] = 1
    return m


def _herm_basis() -> list[np.ndarray]:
    out = []
    for i in range(4):
        for j in range(i, 4):
            if i == j:
                if i < 3:
                    m = np.zeros((4, 4), dtype=complex)
                    m[i, i], m[3, 3] = 1, -1
                    out.append(m)
            else:
                m = np.zeros((4, 4), dtype=complex)
                m[i, j] = m[j, i] = 1
                out.append(m)
                m = np.zeros((4, 4), dtype=complex)
                m[i, j], m[j, i] = -alphabet.i(), alphabet.i()
                out.append(m)
    return out


_EPS = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}


def _solve(i: int):
    """J_i: hermitian traceless with [J_i, X_j] = i eps_ijk X_k for j = 1..3; returns (J_i, null dimension)."""
    basis = _herm_basis()
    rows, rhs = [], []
    for j in range(3):
        target = sum(alphabet.i() * _EPS.get((i, j, k), 0) * _x(k) for k in range(3))
        cols = [(b @ _x(j) - _x(j) @ b).ravel() for b in basis]
        A = np.array(cols).T
        rows.append(np.vstack([A.real, A.imag]))
        t = np.asarray(target, dtype=complex).ravel() if not np.isscalar(target) else np.zeros(16, complex)  # number: the walk's sixteen amplitudes
        rhs.append(np.concatenate([t.real, t.imag]))
    A, y = np.vstack(rows), np.concatenate(rhs)
    c, *_ = np.linalg.lstsq(A, y, rcond=None)
    assert np.allclose(A @ c, y, atol=1e-9), "no solution"
    s = np.linalg.svd(A, compute_uv=False)
    return sum(ci * b for ci, b in zip(c, basis)), int(sum(1 for v in s if v < 1e-9)) + max(0, len(basis) - len(s))


@tick_cache()
def rotations() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """The same on every electron's four states (a, b_1, b_2, b_3): the X_k do not depend on the roots."""
    return tuple(_solve(i)[0] for i in range(3))


def rotation_solution_dimension(a=None) -> int:
    return max(_solve(i)[1] for i in range(3))


def rotations_close(a=None) -> bool:
    J = rotations()
    return all(np.allclose(J[i] @ J[j] - J[j] @ J[i], alphabet.i() * J[k] * e, atol=1e-9) for (i, j, k), e in _EPS.items())


def casimir() -> np.ndarray:
    J = rotations()
    return sum(j @ j for j in J)


def spins_on_the_four_states() -> tuple[float, ...]:
    """J^2 on a, b_1, b_2, b_3."""
    c = casimir()
    assert np.allclose(c, np.diag(np.diag(c)), atol=1e-9)
    return tuple(round(float(np.real(c[i, i])), 9) for i in range(4))


def spin_of_the_electron(a=None) -> float:
    return spins_on_the_four_states()[0]


def full_turn_on_the_electron(a=None) -> int:
    """a state of spin j comes back from a full turn with the sign (-1)^(2j): the electron's shares of whole and half spin"""
    j, v = np.linalg.eigh(rotations()[2])
    twice = np.rint(2 * j).astype(int)
    assert np.abs(2 * j - twice).max() < 1e-9
    return int(round(float(np.sum((-1.0) ** twice * np.abs(v[0]) ** 2))))


def full_turn_of_a_switch(a) -> dict:
    """The lifted switch done twice, exp(i pi H_nu), on the electron, its partner and the neutrino, and how many of
    the 240 roots it flips (the 56 + 56 of E7 x SU(2))."""
    out = {}
    for k, n in enumerate(neutrinos(a)):
        sign = lambda r: (-1) ** (_ip(r, n) % 2)
        out[k] = {"switched": sign(a), "partner": sign(partners(a)[k]), "switch": sign(n),
                  "flipped": sum(1 for r in _roots() if _ip(r, n) % 2)}
    return out


def _families_holding(a) -> list:
    from physics.modem.stack import family_d5 as FD
    out = []
    for pair in FD.family_d5s():
        fermions = frozenset(_t(r) for s in FD.sixteens(pair) for r in s)
        if a in fermions:
            out.append(fermions)
    return out


def fermion_sign_from_switches(a) -> bool:
    n = [np.array(x) for x in neutrinos(a)]
    for fermions in _families_holding(a):
        for c in itertools.product((0, 1), repeat=3):
            if not any(c):
                continue
            x = sum(ci * ni for ci, ni in zip(c, n))
            if frozenset(r for r in _roots() if _ip(r, x) % 2) == fermions:
                return True
    return False


def fermion_sign_report(a) -> list:
    """For each family SO(10) holding a and each nonzero product of the switches' full turns: (flipped, fermions
    flipped, of how many)."""
    n = [np.array(x) for x in neutrinos(a)]
    out = []
    for fermions in _families_holding(a):
        for c in itertools.product((0, 1), repeat=3):
            if any(c):
                x = sum(ci * ni for ci, ni in zip(c, n))
                fl = frozenset(r for r in _roots() if _ip(r, x) % 2)
                out.append((c, len(fl), len(fl & fermions), len(fermions)))
    return out


def why_not_spin() -> str:
    return ("the rotations that turn the three switches into each other ([J_i, X_j] = i eps_ijk X_k, one solution, "
            "closing to so(3)) give J^2 = " + str(spins_on_the_four_states()) + " on (a, b_1, b_2, b_3): the partners "
            "a vector, the electron a scalar, a full turn +1; spin one half is not the switches' rotation. Each switch "
            "lifted to E8's group and done twice is -1 on the electron and on its partner and +1 on the neutrino "
            "(flipping 112 roots, E7 x SU(2)): the two hands are a doublet of the switch's own SU(2), not of space's")


def why_no_fermion_sign(a=None) -> str:
    a = a or electrons()[0]
    return ("no product of the switches' full turns flips exactly a family's 128 fermions: <nu_k, sum c_j nu_j> = "
            "2 c_k + sum_(j != k) c_j is never odd for all three neutrinos, so the neutrinos never turn with the "
            "electron; the product of all three flips 128 roots (a Spin(16) split) but only 64 of the family's: "
            + str(sorted(set(fermion_sign_report(a)))))
