"""The neutrino mixing guess of run 2584 turned into a construction, one round (run 2586).

The guess (observer.particles.pmns_guesses, CRY-NEW-397): U = SWAP_mu,tau R_12(1/DAY, -1/5)^dagger U_TBM, tribimaximal turned on
the charged leptons' side by the Coxeter element's smallest turn with the clock of five's phase. Here each piece is
looked for in the package, and what is not found is counted as put in.

(1) Tribimaximal from the structure. The bare charged-lepton table on the families 1, 2, 3 (mixing.family_matrix) has
the square

    M_e^T M_e = ENTRY^2 D (N 1 - J) D,      D = diag(1, -1, -1),  N = 3 families,  J the all-ones table,

a signed circulant: it commutes with the signed family cycle C = D S D (S: place j -> j + 1) and with the signed
exchange E = D P D (P the ring's reflection j -> 4 - j, which keeps {1, 2, 3}); E C E = C^-1, one S3. Its massless
state is the cycle's symmetric mode D (1, 1, 1)/sqrt N: the electron, trimaximal on the places. mu and tau are the
cycle's modes k = +-1, degenerate (ENTRY sqrt N). Against the Klein split of E's even plane (the fixed place alone),

    K = (D(e_1 + e_3)/sqrt2, D e_2, D(e_1 - e_3)/sqrt2),   U = F^dagger K,   |U|^2 = TBM,

the zero on the electron's row. The package's own light neutral table of type I (mixing.neutrino_matrix) does not keep
E and is not TBM in any ring orbit (type_one).

(2) The turn. An element of W(E8) that keeps the three family roots up to sign acts on them as a signed permutation,
whose eigen-angles are multiples of 1/4 or 1/6 of a turn: never 1/DAY (signed_permutation_turns, family_keepers). The
Coxeter element's plane (coxeter_family_steps) is listed as a guide.

(3) The guess at its fixed construction: guess_matrix, its structural form (the electron mode turned toward the cycle's
k = -1 mode at the phase structural_phase), the untouched row and its sum rule, the choices the data made, the same
turn on the down quarks, theta_12 + theta_turn against pi/4. (4) The splitting ratio of the light neutral tables.
"""
from __future__ import annotations

import cmath
import itertools
import math
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math import e8
from physics.modem import kind as P
from physics.math.alphabet import DALETH as DAY
from physics.cache import freeze, TICK_SETTINGS, setting_cache, tick_cache
from physics.observer.particles import masses as Ms
from physics.data import pdg
from physics.observer.particles import mixing as X
from physics.observer.particles import pmns_guesses as G
from physics.observer import dictionary

FAMILIES = X.FAMILIES
N = len(FAMILIES)
ZERO_TOL = 10 ** -9
PHASE_DENOMINATOR = 2 * DAY * N * Ms.RING          # the largest denominator a structural phase is read with


# -- (1) tribimaximal from the structure --------------------------------------------------------------------------------

def lepton_table() -> NDArray[np.float64]:
    """the bare charged-lepton table: rows the families' e, columns their L(-1), aligned (mixing.family_matrix)"""
    return X.family_matrix("leptons")


def lepton_square() -> NDArray[np.float64]:
    M = lepton_table()
    return M.T @ M


def circulant_law() -> NDArray[np.float64]:
    """ENTRY^2 (N 1 - J)"""
    return X.ENTRY ** 2 * (N * np.eye(N) - np.ones((N, N)))


def __getattr__(name: str):
    if name == "ENTRY":
        return X.ENTRY
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


@tick_cache()
def alignment() -> NDArray[np.float64]:
    """the diagonal signs D, first +1, that make D M_e^T M_e D equal to the circulant law"""
    H = lepton_square()
    for s in itertools.product((1, -1), repeat=N - 1):
        D = np.diag((1, *s)).astype(float)
        if np.allclose(D @ H @ D, circulant_law()):
            return freeze(D)
    raise ValueError("the bare square is no signed circulant")


def cycle() -> NDArray[np.float64]:
    """the signed family cycle D S D, S the place step j -> j + 1 on the families"""
    D = alignment()
    return D @ np.roll(np.eye(N), 1, axis=0) @ D


def reflection_image() -> tuple[int, ...]:
    """the ring's reflection j -> m - j that keeps the families, as the image of each family (m = first + last)"""
    m = FAMILIES[0] + FAMILIES[-1]
    return tuple((m - j) % Ms.RING for j in FAMILIES)


def exchange() -> NDArray[np.float64]:
    """the signed exchange D P D, P the ring's reflection on the families"""
    D = alignment()
    perm = [FAMILIES.index(j) for j in reflection_image()]
    return D @ np.eye(N)[perm] @ D


def fourier_basis() -> NDArray[np.complex128]:
    """columns D f_k, f_k(j) = w^(jk)/sqrt N, w = e^(2 pi i/N): the cycle's eigenvectors, k = 0 the electron"""
    w = alphabet.spiral(Fraction(1, N))
    F = np.array([[w ** (j * k) for k in range(N)] for j in range(N)]) / math.sqrt(N)
    return alignment() @ F


def _fixed_and_pair() -> tuple[int, tuple[int, int]]:
    img = reflection_image()
    (b,) = [i for i, j in enumerate(FAMILIES) if img[i] == j]
    a, c = [i for i in range(N) if i != b]
    return b, (a, c)


def klein_basis(split: float = 0.0) -> NDArray[np.float64]:
    """D (e_a + e_c)/sqrt2, D e_b, D (e_a - e_c)/sqrt2 (b the reflection's fixed place, a and c exchanged): the even
    plane split at the fixed place; split turns the even pair by that angle (radians) inside the plane"""
    b, (a, c) = _fixed_and_pair()
    I = np.eye(N)
    even1, even2, odd = (I[a] + I[c]) / math.sqrt(2), I[b], (I[a] - I[c]) / math.sqrt(2)
    co, si = math.cos(split), math.sin(split)
    K = np.column_stack([co * even1 + si * even2, -si * even1 + co * even2, odd])
    return alignment() @ K


def structural_tbm(split: float = 0.0) -> NDArray[np.complex128]:
    """U = F^dagger K: rows the cycle's modes (e, k = +1, k = -1), columns the Klein basis"""
    return fourier_basis().conj().T @ klein_basis(split)


def even_split_s12(split: float) -> float:
    """sin^2 theta12 of F^dagger K when the even pair is turned by split inside its plane"""
    return G.angles(structural_tbm(split))["s12"]


def type_one(orbit: int) -> dict:
    """the package's light neutral table of type I (mixing.neutrino_matrix, the ring orbit at large weight) against
    the electron mode: masses ascending, the electron row |U_e i|^2, s12, s13, the splitting ratio, and how far the
    table's square m m^dagger is from keeping the exchange, |E H E - H| / |H|"""
    m = X.neutrino_matrix(FAMILIES, orbit)
    s, Un = X.majorana_basis(m)
    row = np.abs(fourier_basis()[:, 0].conj() @ Un) ** 2
    H = m @ m.conj().T
    E = exchange()
    return {"masses": s, "e_row": row, "s13": float(row[2]), "s12": float(row[1] / (1 - row[2])),
            "ratio": X.splitting_ratio(s),
            "exchange_residual": float(np.linalg.norm(E @ H @ E - H) / np.linalg.norm(H))}


# -- (2) the turn of a thirtieth ----------------------------------------------------------------------------------------

def permutations_of_three() -> tuple[tuple[int, ...], ...]:
    return tuple(itertools.permutations(range(N)))


def signed_permutation_turns() -> set[Fraction]:
    """the eigen-angles, in turns in [0, 1), of the 3 x 3 signed permutations (exact: read with a small denominator)"""
    full_turn = alphabet.turn()
    out = set()
    for perm in permutations_of_three():
        for signs in itertools.product((1, -1), repeat=N):
            Q = np.diag(signs) @ np.eye(N)[list(perm)]
            for z in np.linalg.eigvals(Q):
                out.add(Fraction(cmath.phase(z) / full_turn % 1).limit_denominator(PHASE_DENOMINATOR) % 1)
    return out


def _ring_simple_roots() -> list[tuple[int, ...]]:
    out = []
    for i in range(Ms.RING - 1):
        want = tuple(1 if k == i else -1 if k == i + 1 else 0 for k in range(Ms.RING))
        (p,) = [p for p in P.all_particles() if dictionary.name(p) == "ring" and p.ring == want]
        out.append(p.root)
    return out


@tick_cache()
def ring_weyl_group() -> tuple[NDArray[np.int64], ...]:
    """the Weyl group of the ring's SU(5) inside W(E8), from the reflections in its simple roots (on root coordinates)"""
    gens = [e8.reflection(r) for r in _ring_simple_roots()]
    I = np.eye(len(e8.THETA), dtype=np.int64)
    seen, frontier = {I.tobytes(): I}, [I]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = s @ g
                if h.tobytes() not in seen:
                    seen[h.tobytes()] = h
                    nxt.append(h)
        frontier = nxt
    return freeze(tuple(seen.values()))


def family_roots(kind: str) -> list[tuple[int, ...]]:
    """'L': the families' charged doublet roots L(-1); 'e': their charged singlets e"""
    if kind == "L":
        return [X.doublet_root("leptons", j, None)[0].root for j in FAMILIES]
    if kind == "e":
        return [X.right_roots("leptons", j, None).root for j in FAMILIES]
    raise ValueError(kind)


def family_keepers(kind: str) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """(permutation, signs) of every element of the ring's Weyl group that maps the family roots onto themselves up
    to sign: g r_j = s_j r_perm(j)"""
    rs = [np.array(r) for r in family_roots(kind)]
    out = []
    for g in ring_weyl_group():
        perm, signs = [], []
        for r in rs:
            im = g @ r
            hit = [(k, s) for k, q in enumerate(rs) for s in (1, -1) if np.array_equal(im, s * q)]
            if not hit:
                break
            perm.append(hit[0][0])
            signs.append(hit[0][1])
        else:
            out.append((tuple(perm), tuple(signs)))
    return out


@lru_cache(maxsize=1)
def coxeter_elements() -> tuple[NDArray[np.int64], ...]:
    """E8's Coxeter elements: the products of the eight simple reflections in every order, distinct"""
    seen = {}
    for order in itertools.permutations(range(1, len(e8.THETA) + 1)):
        c = e8.word(order)
        seen.setdefault(c.tobytes(), c)
    return freeze(tuple(seen.values()))


def coxeter_plane(c: NDArray[np.int64]) -> NDArray[np.complex128]:
    """the eigenvector u of c for e^(2 pi i/DAY); a root r projects to z(r) = u^dagger G r, and z(c r) = e^(2 pi i/DAY) z(r).
    The day's first root is found with no turn read (math.e8.lattice.first_root_of_the_day)."""
    from physics.math.e8.lattice import first_root_of_the_day
    vals, vecs = np.linalg.eig(np.array(c, dtype=float))
    i = first_root_of_the_day(vals)
    return vecs[:, i]


def coxeter_steps(c: NDArray[np.int64], roots: list[tuple[int, ...]]) -> tuple[Fraction, ...]:
    """the angles between the roots' projections on c's plane, pairwise, in turns in [0, 1/2], sorted"""
    full_turn = alphabet.turn()
    u = coxeter_plane(c)
    Gm = np.array(e8.CARTAN, dtype=float)
    z = [u.conj() @ Gm @ np.array(r, dtype=float) for r in roots]
    out = []
    for a, b in itertools.combinations(z, 2):
        t = Fraction(cmath.phase(b / a) / full_turn % 1).limit_denominator(PHASE_DENOMINATOR)
        out.append(min(t, 1 - t))
    return tuple(sorted(out))


@tick_cache()
def coxeter_family_steps(kind: str) -> Mapping[tuple[Fraction, ...], int]:
    """how many of the Coxeter elements give each sorted triple of steps between the families' roots"""
    rs = family_roots(kind)
    return freeze(Counter(coxeter_steps(c, rs) for c in coxeter_elements()))


def coxeter_share_with_step(step: Fraction, kind: str) -> float:
    """the share of Coxeter elements with some step between two families' roots equal to step"""
    st = coxeter_family_steps(kind)
    return sum(n for k, n in st.items() if step in k) / sum(st.values())


# -- (3) the guess at its fixed construction ----------------------------------------------------------------------------

def turn() -> Fraction:
    """the Coxeter element's smallest turn, 1/DAY (pmns_guesses.smallest_turn)"""
    return G.smallest_turn()


def clock_of_five() -> Fraction:
    """a ring step, 1/5 of a turn (w^6 on ring mode k = 1; the tick's angle 6/DAY)"""
    return Fraction(1, Ms.RING)


def guess_matrix(psi: Fraction | None = None, swap: bool = True, flip_mu: bool = False) -> NDArray[np.complex128]:
    """SWAP R_12(turn, psi)^dagger U_TBM (U_TBM the package's real form, its mu row negated with flip_mu); psi = -1/5"""
    psi = -clock_of_five() if psi is None else psi
    U0 = G.left_matrices()["TBM"]
    if flip_mu:
        U0 = np.diag([1, -1, 1]) @ U0
    U = G.rotation(0, 1, float(turn()), float(psi)).conj().T @ U0
    return G.SWAP @ U if swap else U


@setting_cache(*TICK_SETTINGS, "turn", maxsize=1)
def rephasing_offset() -> Fraction:
    """the phase, in turns, of the cycle's k = -1 row of F^dagger K relative to the real TBM's mu row (the column
    phases fixed by the electron's row): the two are one matrix up to rephasing, and a turn's phase moves by it"""
    U0, Ut = structural_tbm(), G.left_matrices()["TBM"]
    j = int(np.argmax(np.abs(Ut[0])))
    col = U0[0, j] / Ut[0, j]
    ph = cmath.phase(U0[N - 1, j] / (Ut[1, j] * col)) / alphabet.turn() % 1
    return Fraction(ph).limit_denominator(PHASE_DENOMINATOR)


def structural_phase() -> Fraction:
    """the guess's phase in the cycle's own basis: -1/5 + the rephasing offset, in turns in [0, 1)"""
    return (-clock_of_five() + rephasing_offset()) % 1


def structural_guess() -> NDArray[np.complex128]:
    """F^dagger K with the electron mode (row 0) turned by 1/DAY toward the cycle's k = -1 mode (row N - 1)"""
    return G.rotation(0, N - 1, float(turn()), float(structural_phase())).conj().T @ structural_tbm()


def pulls(ordering: str = "normal") -> dict[str, float]:
    a = G.angles(guess_matrix())
    return {q: G.pull(q, a[q], ordering) for q in ("s12", "s23", "s13", "delta")}


def sum_rule_cos_delta(s12: float, s23: float, s13: float) -> float:
    """cos delta from |U_mu1|^2 = 1/(2N) with sin^2 of the three angles: (1/(2N) - s12 c23 - c12 s23 s13) /
    (2 sqrt(s12 c12 s23 c23 s13)), c = 1 - s"""
    num = Fraction(1, 2 * N) - s12 * (1 - s23) - (1 - s12) * s23 * s13
    return float(num) / (2 * math.sqrt(s12 * (1 - s12) * s23 * (1 - s23) * s13))


def sum_rule_delta(ordering: str = "normal") -> tuple[float, float]:
    """delta / pi in [1, 2) from the sum rule at the measured angles, and its error (each angle moved by its larger
    error, in quadrature)"""
    pm = pdg.pmns(ordering)
    keys = ("sin2_theta12", "sin2_theta23", "sin2_theta13")
    x = [pm[k].value for k in keys]
    half = alphabet.half_turn()                          # delta in half turns
    d = lambda v: 2 - math.acos(max(-1.0, min(1.0, sum_rule_cos_delta(*v)))) / half
    d0 = d(x)
    var = 0.0
    for i, k in enumerate(keys):
        e = max(pm[k].error_positive, pm[k].error_negative)
        v = list(x)
        v[i] += e
        var += (d(v) - d0) ** 2
    return d0, math.sqrt(var)


def choices() -> list[dict]:
    """the two binary choices the data made: the phase's sign and the row order (which of the two rows is mu)"""
    out = []
    for sign, swap in itertools.product((1, -1), (False, True)):
        U = guess_matrix(psi=sign * clock_of_five(), swap=swap)
        a = G.angles(U)
        chi2 = G.chi2(a)
        out.append({"sign": sign, "swap": swap, **a, "J": G.jarlskog(U), "chi2": chi2,
                    "chi2_4": chi2 + G.pull("delta", a["delta"]) ** 2})
    return out


def quark_turn(psi: Fraction) -> NDArray[np.complex128]:
    """V = R_12(turn, psi): the bare V's unit block with the down side turned by the same thirtieth"""
    return G.rotation(0, 1, float(turn()), float(psi))


def complementarity() -> tuple[float, float]:
    """(theta_12 of the guess + 2 pi turn, measured theta_12 + arcsin |V_us| of the fit), radians"""
    s12 = G.angles(guess_matrix())["s12"]
    c = math.asin(math.sqrt(s12)) + alphabet.turn() * float(turn())
    m12 = pdg.pmns("normal")["sin2_theta12"].value
    vus = pdg.ckm_review("fit")[0][1].value
    return c, math.asin(math.sqrt(m12)) + math.asin(vus)
