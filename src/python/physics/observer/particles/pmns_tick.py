"""The thirtieth of the neutrino mixing read as one tick of the day, not as a symmetry (run 2590).

Run 2586 (observer.particles.pmns_turn) found no element of W(E8) keeping the family roots that turns them by 1/DAY. Here the
turn is looked for as TIME: the lifted tick S (modem.screen.feynman.tick, the day's element, S^DAY = 1) moves every root
one ring place on and, on the leptons, turns the charged doublet into the neutral one:

    S e(j) = +-e(j + 1),    S L(-1){a, b} = +-L(0){a + 1, b + 1},    S L(0){a, b} = +-L(-1){a + 1, b + 1}.

(a) The charged-lepton table tick by tick, M_e(t) = the families' block of S^-t M S^t (M the standing neutral L, Lbar
corners), against the doublet component it meets: M_e(t) = (-1)^t M_e(0) in the aligned doublet basis, L(-1) at even
ticks and L(0) at odd ones (lepton_tick_table). The mass bases of neighbouring ticks coincide (relative_rotation). The
powers S^t that keep the families are t = 0 mod RING, acting as one sign (family_keeping_powers).

(b) The charged leptons and the neutrinos read s ticks apart: U(s) = F^dagger U_nu(t + s), F run 2586's cycle basis,
U_nu from three neutrino tables (KINDS): 'dirac' the ring|L block at that tick, 'type one' m = A - B M_R^+ C with the
doublet blocks at that tick and the ring orbit's day (as mixing.neutrino_matrix), 'ring tick' the same with the ring
orbit's own corners at that tick (S^-t M_R S^t), 'ring offset' the doublet blocks at the e's tick and the ring orbit's
corners s ticks later (the two meetings of the lonely neutrino at different ticks). scan scores every offset in both row orders and both mass orderings.

(c) The tick's spectrum on a name's roots (tick_spectrum), exact from the signed cycles: a cycle of length n with sign
product p has the eigen-angles (m + h)/n, h = 0 for p = 1 and 1/2 for p = -1. The angles per tick are the energies;
mismatches lists the differences between two names' angles.

(d) The exchange E of run 2586 on the neutrino tables at every offset (exchange_residual).
"""
from __future__ import annotations

import cmath
import itertools
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.modem import kind as P
from physics.math.alphabet import DALETH as DAY
from physics.cache import disk_cache, freeze, tick_cache
from physics.math.e8 import INDEX
from physics.modem.screen import feynman
from physics.observer.particles import masses as Ms
from physics.data import pdg
from physics.observer.particles import mixing as X
from physics.observer.particles import pmns_guesses as G
from physics.observer.particles import pmns_turn as T
from physics.observer import dictionary

FAMILIES = X.FAMILIES
N = len(FAMILIES)
COMPONENTS = ("L(-1)", "L(0)")                       # the doublet component met at even and at odd ticks
LEPTON_NAMES = ("e", "L", "ring")
QUARK_NAMES = ("Q", "u", "d")
KINDS = ("dirac", "type one", "ring tick", "ring offset")
ORDERINGS = ("normal", "inverted")
ZERO_TOL = 10 ** -9
PHASE_DENOMINATOR = 2 * DAY * DAY                    # an eigen-angle is read exactly with a denominator below this


# -- the tick on the roots ---------------------------------------------------------------------------------------------

@disk_cache
def _tick() -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """(image index, sign) of the lifted tick for every root: S E_i = sign_i E_(image_i)"""
    w = Ms._w()
    perm = np.argmax(np.abs(w), axis=0)
    return freeze((perm, np.rint(w[perm, np.arange(w.shape[1])]).astype(np.int64)))


def _power(t: int) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    perm, sign = _tick()
    img, sg = np.arange(len(perm)), np.ones(len(perm), dtype=np.int64)
    for _ in range(t % DAY):
        sg = sg * sign[img]
        img = perm[img]
    return img, sg


def _conjugate_by_tick(M: NDArray[np.float64], t: int) -> NDArray[np.float64]:
    """S^-t M S^t via exact signed-permutation indexing (S E_i = sign_i E_{perm[i]})."""
    img, sg = _power(t)
    return (sg[:, None] * sg[None, :]) * M[np.ix_(img, img)]


@tick_cache()
def _terms() -> tuple[NDArray[np.float64], ...]:
    """S^-t M S^t for t = 0 .. DAY - 1, M the standing neutral L, Lbar corners."""
    M = Ms.standing_higgs_corners().astype(float)
    return freeze(tuple(_conjugate_by_tick(M, t) for t in range(DAY)))


def _e_roots() -> list[tuple[P.Particle, int]]:
    return [(X.right_roots("leptons", j, None), 1) for j in FAMILIES]


def doublets(component: str) -> list[tuple[P.Particle, int]]:
    """the families' doublet roots of one component, aligned in sign (mixing.doublet_root, neutrino_doublet_root)"""
    if component == COMPONENTS[0]:
        return [X.doublet_root("leptons", j, None) for j in FAMILIES]
    if component == COMPONENTS[1]:
        return [X.neutrino_doublet_root(j) for j in FAMILIES]
    raise ValueError(component)


def _ring() -> list[tuple[P.Particle, int]]:
    return [(p, 1) for p in P.all_particles() if dictionary.name(p) == "ring"]


@tick_cache()
def _e_indices() -> tuple[tuple[int, ...], tuple[int, ...]]:
    rows = _e_roots()
    return tuple(INDEX[r.root] for r, _ in rows), tuple(u for _, u in rows)


@tick_cache()
def _doublet_indices(component: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    rows = doublets(component)
    return tuple(INDEX[r.root] for r, _ in rows), tuple(u for _, u in rows)


@tick_cache()
def _ring_indices() -> tuple[tuple[int, ...], tuple[int, ...]]:
    rows = _ring()
    return tuple(INDEX[r.root] for r, _ in rows), tuple(u for _, u in rows)


def _block(D: NDArray, rows: list[tuple[P.Particle, int]], cols: list[tuple[P.Particle, int]]) -> NDArray[np.float64]:
    return np.array([[D[INDEX[r.root], INDEX[a.root]] * u * s for a, s in cols] for r, u in rows])


def _block_idx(D: NDArray, rows: tuple[tuple[int, ...], tuple[int, ...]],
               cols: tuple[tuple[int, ...], tuple[int, ...]]) -> NDArray[np.float64]:
    ri, ru = rows
    ci, cs = cols
    return D[np.ix_(ri, ci)] * np.outer(ru, cs)


def _met_idx(D: NDArray, rows: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[str, NDArray[np.float64]]:
    """(the doublet component the rows meet in D, the block): exactly one component may be met"""
    blocks = {c: _block_idx(D, rows, _doublet_indices(c)) for c in COMPONENTS}
    met = [c for c, B in blocks.items() if np.abs(B).max() > ZERO_TOL]
    if len(met) != 1:
        raise ValueError(f"the rows meet {met}")
    return met[0], blocks[met[0]]


def _met(D: NDArray, rows: list[tuple[P.Particle, int]]) -> tuple[str, NDArray[np.float64]]:
    """(the doublet component the rows meet in D, the block): exactly one component may be met"""
    return _met_idx(D, (tuple(INDEX[r.root] for r, _ in rows), tuple(u for _, u in rows)))


# -- (a) the charged-lepton table tick by tick -------------------------------------------------------------------------

def lepton_tick_table(t: int) -> tuple[str, NDArray[np.float64]]:
    """(component, M_e(t)): the families' e against the families' doublets at tick t"""
    return _met_idx(_terms()[t % DAY], _e_indices())


def tick_signs() -> tuple[int, ...]:
    """s_t with M_e(t) = s_t M_e(0)"""
    M0 = lepton_tick_table(0)[1]
    i = np.unravel_index(int(np.argmax(np.abs(M0))), M0.shape)
    out = []
    for t in range(DAY):
        M = lepton_tick_table(t)[1]
        s = int(round(M[i] / M0[i]))
        if not np.allclose(M, s * M0):
            raise ValueError(f"tick {t} carries another table")
        out.append(s)
    return tuple(out)


def _square(M: NDArray) -> NDArray:
    return M.conj().T @ M


def square_drift(t: int) -> float:
    """|H(t + 1) - H(t)| / |H(t)|, H = M_e^T M_e"""
    H0, H1 = _square(lepton_tick_table(t)[1]), _square(lepton_tick_table(t + 1)[1])
    return float(np.linalg.norm(H1 - H0) / np.linalg.norm(H0))


def _diagonalises(U: NDArray, H: NDArray) -> bool:
    A = U.conj().T @ H @ U
    return float(np.linalg.norm(A - np.diag(np.diag(A)))) <= ZERO_TOL * float(np.linalg.norm(H))


def relative_rotation(t: int) -> NDArray[np.complex128]:
    """U_e(t)^dagger U_e(t + 1) with U_e the cycle basis F wherever it diagonalises the tick's square"""
    F = T.fourier_basis()
    for tt in (t, t + 1):
        if not _diagonalises(F, _square(lepton_tick_table(tt)[1])):
            raise ValueError(f"the cycle basis does not diagonalise tick {tt}")
    return F.conj().T @ F


def family_keeping_powers(kind: str) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
    """t -> (perm, signs) for every power S^t, t in 0 .. DAY - 1, that maps the families' e ('e') or the families'
    charged doublets ('L', onto either aligned component) onto themselves up to sign: S^t r_j = sign_j r'_perm(j)"""
    if kind == "e":
        src, targets = _e_roots(), [_e_roots()]
    elif kind == "L":
        src, targets = doublets(COMPONENTS[0]), [doublets(c) for c in COMPONENTS]
    else:
        raise ValueError(kind)
    out = {}
    for t in range(DAY):
        img, sg = _power(t)
        perm, signs = [], []
        for p, s in src:
            i = INDEX[p.root]
            hit = [(k, int(sg[i]) * s * u) for tg in targets for k, (q, u) in enumerate(tg) if INDEX[q.root] == img[i]]
            if not hit:
                break
            perm.append(hit[0][0])
            signs.append(hit[0][1])
        else:
            out[t] = (tuple(perm), tuple(signs))
    return out


# -- (c) the tick's spectrum ------------------------------------------------------------------------------------------

def _cycles(indices: list[int]) -> list[tuple[int, int]]:
    """(length, sign product) of the tick's signed cycles on a set of roots closed under it"""
    perm, sign = _tick()
    left, out = set(indices), []
    while left:
        i0 = min(left)
        i, n, p = i0, 0, 1
        while True:
            if i not in left:
                raise ValueError("the roots are not closed under the tick")
            left.discard(i)
            p *= int(sign[i])
            i = int(perm[i])
            n += 1
            if i == i0:
                break
        out.append((n, p))
    return out


def tick_spectrum(name: str) -> tuple[Fraction, ...]:
    """the tick's eigen-angles, in turns in [0, 1), on the span of a name's roots (with multiplicity, sorted)"""
    idx = [INDEX[p.root] for p in P.all_particles() if dictionary.name(p) == name]
    out = []
    for n, p in _cycles(idx):
        h = Fraction(0) if p == 1 else Fraction(1, 2)
        out += [(m + h) / n for m in range(n)]
    return tuple(sorted(out))


def mismatches(a: str, b: str) -> set[Fraction]:
    """the differences, in turns mod 1, between the tick's angles on two names' roots"""
    return {(x - y) % 1 for x in set(tick_spectrum(a)) for y in set(tick_spectrum(b))}


# -- (b) the neutrino tables tick by tick -------------------------------------------------------------------------------

def neutrino_tick_table(t: int) -> tuple[str, NDArray[np.float64]]:
    """(component, the ring|L block): every ring root against the families' doublets at tick t"""
    return _met_idx(_terms()[t % DAY], _ring_indices())


@tick_cache()
def _ring_terms(orbit: int) -> tuple[NDArray[np.float64], ...]:
    M = feynman.standing_corners(Ms.ring_orbits()[orbit]).astype(float)
    return freeze(tuple(_conjugate_by_tick(M, t) for t in range(DAY)))


@disk_cache
def _ring_day(orbit: int) -> NDArray[np.float64]:
    return freeze(Ms.standing_day(Ms.ring_orbits()[orbit]))


def type_one_tick(t: int, orbit: int = 0, ring_at: int | None = None) -> NDArray[np.float64]:
    """m = A - B M_R^+ C on the families' doublets met at tick t: A, B, C the doublet blocks of tick t, M_R the ring
    orbit's day (ring_at None, as mixing.neutrino_matrix) or the orbit's corners at tick ring_at"""
    comp, _ = neutrino_tick_table(t)
    D = _terms()[t % DAY]
    nus, ring = _doublet_indices(comp), _ring_indices()
    A, B, C = _block_idx(D, nus, nus), _block_idx(D, nus, ring), _block_idx(D, ring, nus)
    MR = _block_idx(_ring_day(orbit) if ring_at is None else _ring_terms(orbit)[ring_at % DAY], ring, ring)
    return A - B @ np.linalg.pinv(MR) @ C


def neutrino_table(kind: str, t: int, s: int = 0) -> NDArray[np.float64]:
    """the neutrino table read s ticks after the charged leptons' tick t: the whole table at t + s ('dirac', 'type one',
    'ring tick'), or the doublet blocks at t (the standing doublet met with the e) and the ring orbit at t + s
    ('ring offset')"""
    if kind == "dirac":
        return neutrino_tick_table(t + s)[1]
    if kind == "type one":
        return type_one_tick(t + s)
    if kind == "ring tick":
        return type_one_tick(t + s, ring_at=t + s)
    if kind == "ring offset":
        return type_one_tick(t, ring_at=t + s)
    raise ValueError(kind)


def neutrino_square(kind: str, t: int, s: int = 0) -> NDArray:
    """H on the families' doublets: M^T M of the Dirac block (columns the doublets), m m^dagger of a Majorana table"""
    m = neutrino_table(kind, t, s)
    return _square(m) if kind == "dirac" else m @ m.conj().T


def neutrino_basis(kind: str, t: int, s: int = 0) -> tuple[NDArray[np.float64], NDArray]:
    """(masses ascending, U_nu)"""
    w, U = np.linalg.eigh(neutrino_square(kind, t, s))
    return np.sqrt(np.clip(w, 0, None)), U


def pmns(kind: str, s: int, t: int = 0) -> NDArray[np.complex128]:
    """U = U_e(t)^dagger U_nu(t, s): rows the cycle modes (e, k = +1, k = -1), columns the neutrino masses ascending.
    The e basis is F at every tick (relative_rotation)."""
    if not _diagonalises(T.fourier_basis(), _square(lepton_tick_table(t)[1])):
        raise ValueError("the cycle basis does not diagonalise the charged leptons")
    return T.fourier_basis().conj().T @ neutrino_basis(kind, t, s)[1]


def _variants(U: NDArray) -> list[tuple[bool, str, NDArray]]:
    """(rows swapped, ordering, U): the mu row either cycle mode; the columns (1, 2, 3) ascending for the normal
    ordering and (middle, heaviest, lightest) for the inverted"""
    out = []
    for swap, ordering in itertools.product((False, True), ORDERINGS):
        V = G.SWAP @ U if swap else U
        cols = [0, 1, 2] if ordering == "normal" else [1, 2, 0]
        out.append((swap, ordering, V[:, cols]))
    return out


@disk_cache
def _scan(kind: str) -> tuple[Mapping, ...]:
    out = []
    for s in range(DAY):
        for swap, ordering, V in _variants(pmns(kind, s)):
            a = G.angles(V)
            pulls = {q: G.pull(q, a[q], ordering) for q in ("s12", "s23", "s13")}
            out.append({"s": s, "swap": swap, "ordering": ordering, **a, "J": G.jarlskog(V), "pulls": pulls,
                        "chi2": sum(x * x for x in pulls.values())})
    return freeze(tuple(out))


def scan(kind: str) -> list[dict]:
    """every offset s and variant: angles, delta, J, chi2 (three angles, the variant's ordering)"""
    return [{**dict(r), "pulls": dict(r["pulls"])} for r in _scan(kind)]


def mu_tau_gap(kind: str, s: int) -> float:
    """max_i | |U_(k=+1) i|^2 - |U_(k=-1) i|^2 |: zero whenever the neutrino table is real, since the cycle modes k = +-1
    are complex conjugates (|f_-1 . v|^2 = |conj(f_+1) . v|^2 for real v); then theta23 = pi/4 and, with J != 0,
    delta = +-pi/2 exactly"""
    A = np.abs(pmns(kind, s)) ** 2
    return float(np.max(np.abs(A[1] - A[N - 1])))


def forced_offsets(kind: str, n_sigma: float) -> list[int]:
    """the offsets at which some variant has all three angles within n_sigma"""
    return sorted({r["s"] for r in scan(kind) if all(abs(x) <= n_sigma for x in r["pulls"].values())})


def offset_period(kind: str) -> int:
    """the smallest p > 0 with |U(s + p)|^2 = |U(s)|^2 for every s"""
    A = [np.abs(pmns(kind, s)) ** 2 for s in range(DAY)]
    for p in range(1, DAY + 1):
        if DAY % p == 0 and all(np.allclose(A[s], A[(s + p) % DAY]) for s in range(DAY)):
            return p
    raise ValueError("no period")


def ring_orbit_cycle() -> tuple[int, ...]:
    """the permutation the tick makes of the ring's four orbits (orbit i -> the orbit holding S of its roots)"""
    orbits = [[INDEX[r] for r in o] for o in Ms.ring_orbits()]
    perm, _ = _tick()
    out = []
    for o in orbits:
        img = {int(perm[i]) for i in o}
        (k,) = [k for k, q in enumerate(orbits) if img == set(q)]
        out.append(k)
    return tuple(out)


def offset_one_turns(kind: str) -> list[Fraction]:
    """the eigen-angles, in turns in [0, 1), of U(0)^dagger U(1) = U_nu(0)^dagger U_nu(1)"""
    full_turn = alphabet.turn()
    R = pmns(kind, 0).conj().T @ pmns(kind, 1)
    return [Fraction(cmath.phase(z) / full_turn % 1).limit_denominator(PHASE_DENOMINATOR) % 1
            for z in np.linalg.eigvals(R)]


# -- (d) the exchange ---------------------------------------------------------------------------------------------------

def exchange_residual(kind: str, s: int) -> float:
    """|E H E - H| / |H| for the neutrino table at offset s, E the signed exchange of run 2586"""
    H, E = neutrino_square(kind, 0, s), T.exchange()
    return float(np.linalg.norm(E @ H @ E - H) / np.linalg.norm(H))


def measured_targets(ordering: str = "normal") -> dict[str, float]:
    """sin^2 of the three angles at the PDG values (for the report)"""
    m = pdg.pmns(ordering)
    return {k: m[k].value for k in ("sin2_theta12", "sin2_theta23", "sin2_theta13")}
