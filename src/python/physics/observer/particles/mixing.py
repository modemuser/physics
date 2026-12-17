"""The mixing matrices from the package's own Dirac tables (run 2581; exploring: a match is a guide).

The tables. The day of the standing neutral L and Lbar with the amplitudes the lifted tick carries (the day of
observer.particles.hand_pairing, masses.standing_day) has the Dirac tables u|Q(2/3), d|Q(-1/3), e|L(-1) and ring|L(0)
(masses.mass_tables): rows the right-handed roots, columns the left-handed ones, every non-zero entry +-15.

A family. Two conventions, both the package's own:
    places  convention C1 (particles.in_family, modem.translation.unification.family): a ring place k0 is set aside; family j is
            Q(j), u(j), e(j) at place j and d({j, k0}), L({j, k0}) on the pair; generations j = 1, 2, 3 (the default
            of modem.translation.unification). One colour at a time; the doublet Q(j, c) is one object, so its charge -1/3 root is
            taken as eps(W, Q_u) [E_W, E_(Q_u)] with W = Q_d - Q_u the weak lowering root (the same for L(0) and
            L(-1)).
    modes   masses.masses_by_mode: a family is a ring mode k = 0, +-1, +-2 of a whole table.

The mixing. M = U_R Sigma U_L^dagger (rows right-handed), the masses ascending; V = U_L,u^dagger U_L,d (CKM),
U = U_L,e^dagger U_L,nu (PMNS). Where a sector's masses are degenerate V is fixed only blockwise; then the block
weights W_ab = sum_(i in a, j in b) |V_ij|^2 are what is defined.

The rule CRY-837 states: a mass table that commutes with the family cycle gives a permutation. On the ring of five the
cycle is one ring step (w^6); the whole tables commute with it (modes). Setting k0 aside and taking three of the four
families breaks it; what is then missing is a split of the degenerate pairs and a difference between up and down.

The tries for what splits them (each fixed before the comparison, run 2581's lab notes):
    partners   the left-handed square M^dagger M of the whole table (every right-handed root) on the families
    turn       the day at the observer's turn delta = the leptons' Koide angle 2/9 (hand_pairing.rule_delta)
    chronon    the day at delta = 2 pi f / DAY, f the sector's joined-pair chronon (hand_pairing.chronon_numerator)
    X, gluon   the roots standing beside the doublets, entering the Dirac tables at second order (D_H D_S + D_S D_H);
               V taken as the small-weight limit, which does not depend on the weight
    order      the same with the two meetings time-ordered in the day (the later meeting acts last)
"""
from __future__ import annotations

import cmath
import itertools
import math
from fractions import Fraction
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, counts
from physics.math import kind as P
from physics.cache import disk_cache, freeze
from physics.math.e8 import INDEX
from physics.machine.tick import DAY
from physics.modem.screen import feynman
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import masses as Ms
from physics.data import pdg
from physics.observer import dictionary

K0 = 0                                  # the ring place set aside (particles.in_family's default)
FAMILIES = tuple(range(1, counts.FAMILIES + 1))   # the generations (modem.translation.unification's default)
COLOURS = tuple(range(counts.COLOURS))
DEGENERATE_TOL = 10 ** -7               # relative: two masses closer than this are one degenerate level
ZERO_TOL = 10 ** -12                    # a number below this is zero
PERTURB_EPS = 10 ** -6                  # the small weight of a second-order term (the limit does not depend on it)


@lru_cache(maxsize=1)
def _entry() -> int:
    (e,) = HP.entry_sizes("up") | HP.entry_sizes("down") | HP.entry_sizes("leptons")
    return e


def _get_entry() -> int:
    return _entry()


# ------------------------------------------------------------------------------------------------ the roots

def colour_of(p: P.Particle) -> int:
    """The colour slot of a quark root: the slot of the +1 for Q, d (triplets), of the 0 for u (an antitriplet)."""
    c = p.colour
    if dictionary.name(p) == "u":
        (i,) = [k for k in COLOURS if c[k] == 0]
    else:
        (i,) = [k for k in COLOURS if c[k] != 0]
    return i


def _one(name: str, charge: Fraction | None, places: set[int], colour: int | None) -> P.Particle:
    out = [p for p in P.all_particles() if dictionary.name(p) == name and (charge is None or p.charge == charge)
           and set(p.places) == places and (colour is None or colour_of(p) == colour)]
    (p,) = out
    return p


def _left_charge(sector: str) -> Fraction:
    """The charge of the sector's doublet roots in the package's Dirac table (masses.mass_tables)."""
    (q,) = {p.charge for p in HP.table(sector)[1]}
    return q


# (right-handed name, its places for family i, left-handed charge, the aligned upper charge or None, doublet name)
_SECTORS_CACHE: dict[str, tuple] | None = None


def _sectors() -> dict[str, tuple]:
    global _SECTORS_CACHE
    if _SECTORS_CACHE is None:
        _SECTORS_CACHE = {
            "up": ("u", lambda i: {i}, _left_charge("up"), None, "Q"),
            "down": ("d", lambda i: {i, K0}, _left_charge("down"), _left_charge("up"), "Q"),
            "leptons": ("e", lambda i: {i}, _left_charge("leptons"), None, "L"),
        }
    return _SECTORS_CACHE


def __getattr__(name: str):
    if name == "ENTRY":
        return _entry()
    if name == "SECTORS":
        return _sectors()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def doublet_root(sector: str, j: int, colour: int | None) -> tuple[P.Particle, int]:
    """(the left-handed root of family j in the sector, its sign): the sign aligns a doublet's lower charge with its
    upper by the weak lowering root, eps(W, a_upper) with W = a_lower - a_upper."""
    secs = _sectors()
    name = secs[sector][4]
    places = {j} if name == "Q" else {j, K0}
    col = colour if name == "Q" else None
    a = _one(name, secs[sector][2], places, col)
    upper = secs[sector][3]
    if upper is None:
        return a, 1
    b = _one(name, upper, places, col)
    w = tuple(x - y for x, y in zip(a.root, b.root))
    assert dictionary.name(P.particle(w)) == "W"
    return a, feynman.eps(w, b.root)


def neutrino_doublet_root(j: int) -> tuple[P.Particle, int]:
    """L(0) of family j, aligned to the charged L(-1) of the same family (the lepton doublet's two charges)."""
    places = {j, K0}
    nu, e = _one("L", Fraction(0), places, None), _one("L", _left_charge("leptons"), places, None)
    w = tuple(x - y for x, y in zip(e.root, nu.root))
    assert dictionary.name(P.particle(w)) == "W"
    return nu, feynman.eps(w, nu.root)


# ------------------------------------------------------------------------------------------------ the days

@disk_cache
def day(delta: float = 0.0) -> NDArray[np.complex128]:
    """The package's day of the standing neutral L and Lbar at the observer's turn delta (delta = 0: hand_pairing's)."""
    return freeze(Ms.day(Ms.standing_higgs_corners(), delta))


def _orbit_terms(M: NDArray) -> list[NDArray[np.float64]]:
    """S^-t M S^t for the ticks of one day (S the lifted tick)."""
    w = Ms._w()
    out, A = [], np.eye(len(w))
    for _ in range(DAY):
        out.append(A.T @ M @ A)
        A = w @ A
    return out


def _standing(name: str) -> list:
    return [p.root for p in P.all_particles() if dictionary.name(p) == name]


@lru_cache(maxsize=None)
def second_order(name: str, ordered: bool = False) -> NDArray[np.float64]:
    """The Dirac term through one meeting with a standing root of the name and one with the doublets in a day:
    D_H D_S + D_S D_H (all pairs of ticks), or time-ordered (sum over t < t' of A(t') B(t), the later acting last)."""
    MH = feynman.standing_corners(Ms.standing_higgs()).astype(float)
    MS = feynman.standing_corners(_standing(name)).astype(float)
    if not ordered:
        DH, DS = Ms.day(MH).real, Ms.day(MS).real
        return freeze(DH @ DS + DS @ DH)
    AH, AS = _orbit_terms(MH), _orbit_terms(MS)
    out = np.zeros_like(MH)
    cH, cS = np.zeros_like(MH), np.zeros_like(MH)          # sums over the earlier ticks
    for t in range(DAY):
        out += AS[t] @ cH + AH[t] @ cS
        cH += AH[t]
        cS += AS[t]
    return freeze(out)


# ------------------------------------------------------------------------------------------------ the family tables

def right_roots(sector: str, i: int, colour: int | None) -> P.Particle:
    sec = _sectors()[sector]
    name, places = sec[0], sec[1](i)
    return _one(name, None, places, colour if sector != "leptons" else None)


def all_right_roots(sector: str, colour: int | None) -> list[P.Particle]:
    """Every right-handed root of the sector's table (of one colour for the quarks)."""
    rows, _ = HP.table(sector)
    return [p for p in rows if sector == "leptons" or colour_of(p) == colour]


def family_matrix(sector: str, families: tuple[int, ...] = FAMILIES, colour: int = 0, D: NDArray | None = None,
                  partners: str = "families") -> NDArray:
    """The table's block: rows the right-handed roots (the families' own, or every one of the table with
    partners='all'), columns the families' left-handed roots, aligned in sign."""
    D = day().real if D is None else D
    rows = ([right_roots(sector, i, colour) for i in families] if partners == "families"
            else all_right_roots(sector, colour))
    cols = [doublet_root(sector, j, colour) for j in families]
    return np.array([[D[INDEX[r.root], INDEX[a.root]] * s for a, s in cols] for r in rows])


def neutrino_matrix(families: tuple[int, ...] = FAMILIES, orbit: int = 0) -> NDArray[np.float64]:
    """The light neutral table on the families' L(0) by type I (masses.seesaw_day, D_H + G D_R, the ring orbit at
    large G): the ring roots eliminated, m_nu = A - B M_R^+ C (the factor 1/G dropped: it does not move a basis),
    with A the L(0)|L(0), B the L(0)|ring and C the ring|L(0) blocks of the doublets' day and M_R the ring|ring block
    of the ring orbit's day; M_R^+ its pseudo-inverse. Rows and columns the families' L(0), aligned in sign."""
    ring = [p for p in P.all_particles() if dictionary.name(p) == "ring"]
    nus = [neutrino_doublet_root(j) for j in families]
    D = day().real
    A = np.array([[D[INDEX[b.root], INDEX[a.root]] * s * t for a, s in nus] for b, t in nus])
    B = np.array([[D[INDEX[b.root], INDEX[r.root]] * t for r in ring] for b, t in nus])
    C = np.array([[D[INDEX[r.root], INDEX[a.root]] * s for a, s in nus] for r in ring])
    DR = Ms.standing_day(Ms.ring_orbits()[orbit])
    MR = Ms.block(DR, ring, ring).real
    return A - B @ np.linalg.pinv(MR) @ C


# ------------------------------------------------------------------------------------------------ the decomposition

def singular_values(M: NDArray) -> NDArray[np.float64]:
    return np.sort(np.linalg.svd(M, compute_uv=False))


def left_basis(M: NDArray) -> tuple[NDArray[np.float64], NDArray]:
    """(masses ascending, U_L): M = U_R Sigma U_L^dagger, the columns of U_L the left-handed singular vectors."""
    H = M.conj().T @ M
    w, U = np.linalg.eigh(H)
    return np.sqrt(np.clip(w, 0, None)), U


def majorana_basis(m: NDArray) -> tuple[NDArray[np.float64], NDArray]:
    """(|masses| ascending, U) of a symmetric Majorana matrix: the left singular vectors of m."""
    return left_basis(m.conj().T)


def levels(s: NDArray[np.float64]) -> list[list[int]]:
    """Indices of equal masses, ascending."""
    scale = max(float(np.max(s)), 1.0)
    out: list[list[int]] = []
    for i, x in enumerate(s):
        if out and abs(x - s[out[-1][-1]]) <= DEGENERATE_TOL * scale:
            out[-1].append(i)
        else:
            out.append([i])
    return out


def mixing(Uu: NDArray, Ud: NDArray) -> NDArray:
    return Uu.conj().T @ Ud


def block_weights_of(su, Uu, sd, Ud) -> NDArray[np.float64]:
    V = mixing(Uu, Ud)
    Lu, Ld = levels(su), levels(sd)
    return np.array([[float(np.sum(np.abs(V[np.ix_(a, b)]) ** 2)) for b in Ld] for a in Lu])


def block_weights(Mu: NDArray, Md: NDArray) -> NDArray[np.float64]:
    su, Uu = left_basis(Mu)
    sd, Ud = left_basis(Md)
    return block_weights_of(su, Uu, sd, Ud)


def commutator_norm(Mu: NDArray, Md: NDArray) -> float:
    """|[M_u^dagger M_u, M_d^dagger M_d]| / |M_u|^2 |M_d|^2: zero when one basis diagonalises both (V a permutation
    or blockwise free)."""
    Hu, Hd = Mu.conj().T @ Mu, Md.conj().T @ Md
    return float(np.linalg.norm(Hu @ Hd - Hd @ Hu) / (np.linalg.norm(Hu) * np.linalg.norm(Hd)))


def modes_commute(colour: int = 0) -> float:
    """The commutator norm of the whole ring (all five places as families, every right-handed root of the table)."""
    fam = tuple(range(Ms.RING))
    Mu = family_matrix("up", fam, colour, partners="all")
    Md = family_matrix("down", fam, colour, partners="all")
    return commutator_norm(Mu, Md)


# ------------------------------------------------------------------------------------------------ the tries

def try_matrices(name: str, families: tuple[int, ...] = FAMILIES, colour: int = 0) -> tuple[NDArray, NDArray]:
    """(M_u, M_d) of a try (see the module's docstring); 'bare' is the construction of (1)."""
    full_turn = alphabet.turn()
    if name == "bare":
        return family_matrix("up", families, colour), family_matrix("down", families, colour)
    if name == "partners":
        return (family_matrix("up", families, colour, partners="all"),
                family_matrix("down", families, colour, partners="all"))
    if name == "turn":
        (delta,) = HP.rule_delta("leptons")
        D = day(float(delta))
        return family_matrix("up", families, colour, D), family_matrix("down", families, colour, D)
    if name == "chronon":
        out = []
        for sector in ("up", "down"):
            (f,) = {x[2] for x in HP.chronon_numerator(sector)}
            D = day(full_turn * f / DAY)
            out.append(family_matrix(sector, families, colour, D))
        return out[0], out[1]
    if name in ("X", "gluon", "X ordered"):
        S = second_order(name.split()[0], ordered=name.endswith("ordered"))
        D0 = day().real
        out = []
        for sector in ("up", "down"):
            M0, M1 = family_matrix(sector, families, colour, D0), family_matrix(sector, families, colour, S)
            scale = np.linalg.norm(M0) / max(np.linalg.norm(M1), 1.0)
            out.append(M0 + PERTURB_EPS * scale * M1)
        return out[0], out[1]
    raise ValueError(name)


TRIES = ("bare", "partners", "turn", "chronon", "X", "gluon", "X ordered")


def second_order_block(name: str, sector: str, ordered: bool = False, colour: int = 0) -> NDArray:
    """The second-order term's own family block (to see whether it is there at all)."""
    return family_matrix(sector, FAMILIES, colour, second_order(name, ordered))


def kept_reflection(families: tuple[int, ...] = FAMILIES) -> tuple[int, ...] | None:
    """The reflection of the ring of five (j -> m - j mod 5) that keeps a set of three places, as the image of the
    families, if it keeps both partners' squares M^dagger M of up and down up to one sign a family (the same signs
    for both); None otherwise. Every three places of a ring of five are kept by exactly one reflection."""
    Mu, Md = try_matrices("partners", families)
    Hu, Hd = Mu.conj().T @ Mu, Md.conj().T @ Md
    for m in range(Ms.RING):
        image = tuple((m - j) % Ms.RING for j in families)
        if set(image) != set(families) or image == tuple(families):
            continue
        perm = [families.index(x) for x in image]
        for signs in itertools.product((1, -1), repeat=len(families)):
            Pm = np.diag(signs) @ np.eye(len(families))[perm]
            if np.allclose(Pm @ Hu @ Pm.T, Hu) and np.allclose(Pm @ Hd @ Pm.T, Hd):
                return image
    return None


def try_result(name: str, families: tuple[int, ...] = FAMILIES, colour: int = 0) -> dict:
    Mu, Md = try_matrices(name, families, colour)
    su, Uu = left_basis(Mu)
    sd, Ud = left_basis(Md)
    V = mixing(Uu, Ud)
    Lu, Ld = levels(su), levels(sd)
    whole = all(len(x) == 1 for x in Lu + Ld)
    return {"masses_up": su, "masses_down": sd, "levels_up": Lu, "levels_down": Ld, "V": V, "defined": whole,
            "weights": block_weights_of(su, Uu, sd, Ud), "commutator": commutator_norm(Mu, Md),
            "J": jarlskog(V) if whole else None}


# ------------------------------------------------------------------------------------------------ against the CKM

def ckm_measured(which: str = "fit") -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """(|V_ij|, error) of the 2024 review, rows u, c, t, columns d, s, b (the larger of the two errors)."""
    m = pdg.ckm_review(which)
    val = np.array([[x.value for x in row] for row in m])
    err = np.array([[max(x.error_positive, x.error_negative) for x in row] for row in m])
    return val, err


def jarlskog(V: NDArray) -> float:
    return float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))


def wolfenstein(V: NDArray) -> dict[str, float]:
    """lambda = |V_us|, A = |V_cb|/lambda^2, rho-bar + i eta-bar = -V_ud V_ub^* / (V_cd V_cb^*), J."""
    lam = abs(V[0, 1])
    A = abs(V[1, 2]) / lam ** 2 if lam > ZERO_TOL else math.inf
    den = V[1, 0] * np.conj(V[1, 2])
    z = -V[0, 0] * np.conj(V[0, 2]) / den if abs(den) > ZERO_TOL else math.nan * (1 + alphabet.i())
    return {"lambda": float(lam), "A": float(A), "rho_bar": float(z.real), "eta_bar": float(z.imag),
            "J": jarlskog(V)}


def measured_wolfenstein() -> dict[str, float]:
    names = {"lambda": "lambda", "A": "A", "rho_bar": "rho_bar", "eta_bar": "eta_bar", "J": "J"}
    return {k: pdg.review(v).value for k, v in names.items()}


def measured_block_weights(Lu: list[list[int]], Ld: list[list[int]], which: str = "fit") -> NDArray[np.float64]:
    val, _ = ckm_measured(which)
    return np.array([[float(np.sum(val[np.ix_(a, b)] ** 2)) for b in Ld] for a in Lu])


def pulls(V: NDArray, which: str = "fit") -> NDArray[np.float64]:
    """(|V_ij| - measured) / error, all nine."""
    val, err = ckm_measured(which)
    return (np.abs(V) - val) / err


def hits(V: NDArray, n_sigma: float = 3, which: str = "fit") -> int:
    return int(np.sum(np.abs(pulls(V, which)) <= n_sigma))


# ------------------------------------------------------------------------------------------------ the leptons

def pmns_result(families: tuple[int, ...] = FAMILIES, orbit: int = 0, partners: str = "families") -> dict:
    """The charged leptons' table (the families' own e, or every e with partners='all') against the light neutral
    table of type I with ring orbit `orbit` standing (masses.seesaw_day's default is orbit 0)."""
    Me = family_matrix("leptons", families, partners=partners)
    se, Ue = left_basis(Me)
    mnu = neutrino_matrix(families, orbit)
    sn, Un = majorana_basis(mnu)
    U = mixing(Ue, Un)
    Le, Ln = levels(se), levels(sn)
    return {"masses_e": se, "masses_nu": sn, "levels_e": Le, "levels_nu": Ln, "U": U,
            "defined": all(len(x) == 1 for x in Le + Ln), "weights": block_weights_of(se, Ue, sn, Un),
            "m_nu": mnu, "splitting_ratio": splitting_ratio(sn)}


def splitting_ratio(m: NDArray[np.float64]) -> float:
    """(m_2^2 - m_1^2) / (m_3^2 - m_2^2) of three masses ascending (the measured Delta m^2_21 / Delta m^2_32)."""
    return float((m[1] ** 2 - m[0] ** 2) / (m[2] ** 2 - m[1] ** 2))


def measured_pmns(ordering: str = "normal") -> dict[str, float]:
    m = pdg.pmns(ordering)
    out = {k: m[k].value for k in ("sin2_theta12", "sin2_theta23", "sin2_theta13")}
    out["splitting_ratio"] = m["dm2_21"].value / m["dm2_32"].value
    return out


def measured_pmns_matrix(ordering: str = "normal") -> NDArray[np.complex128]:
    """The standard parametrisation U = R23 U13(delta) R12 at the measured angles and phase."""
    m = pdg.pmns(ordering)
    s12, s23, s13 = (math.sqrt(m[k].value) for k in ("sin2_theta12", "sin2_theta23", "sin2_theta13"))
    c12, c23, c13 = (math.sqrt(1 - x * x) for x in (s12, s23, s13))
    e = alphabet.spiral(m["delta_cp"].value / 2)     # the PDG gives delta in units of pi, half turns
    return np.array([[c12 * c13, s12 * c13, s13 / e],
                     [-s12 * c23 - c12 * s23 * s13 * e, c12 * c23 - s12 * s23 * s13 * e, s23 * c13],
                     [s12 * s23 - c12 * c23 * s13 * e, -c12 * s23 - s12 * c23 * s13 * e, c23 * c13]])


def measured_pmns_block_weights(Le: list[list[int]], Ln: list[list[int]]) -> NDArray[np.float64]:
    U = np.abs(measured_pmns_matrix()) ** 2
    return np.array([[float(np.sum(U[np.ix_(a, b)])) for b in Ln] for a in Le])


def pmns_pulls(U: NDArray, ordering: str = "normal") -> dict[str, float]:
    """(computed - measured) / error of the three angles' sin^2."""
    m = pdg.pmns(ordering)
    a = pmns_angles(U)
    return {k: (a[k] - m[k].value) / max(m[k].error_positive, m[k].error_negative) for k in a}


def pmns_angles(U: NDArray) -> dict[str, float]:
    """sin^2 theta_13 = |U_e3|^2, sin^2 theta_12 = |U_e2|^2/(1 - |U_e3|^2), sin^2 theta_23 = |U_mu3|^2/(1 - |U_e3|^2)."""
    s13 = abs(U[0, 2]) ** 2
    return {"sin2_theta13": float(s13), "sin2_theta12": float(abs(U[0, 1]) ** 2 / (1 - s13)),
            "sin2_theta23": float(abs(U[1, 2]) ** 2 / (1 - s13))}


def tick_profile(sector: str, families: tuple[int, ...] = tuple(range(1, Ms.RING))) -> list[int]:
    """n_t: the Dirac block S^-t M S^t of tick t on the sector's families (every right-handed root) is n_t times the
    day's block divided by the number of ticks that carry it; the day is the sum of identical tables."""
    M = Ms.standing_higgs_corners().astype(float)
    B = family_matrix(sector, families, 0, day().real, "all")
    mask = np.abs(B) > ZERO_TOL
    terms = [family_matrix(sector, families, 0, A, "all") for A in _orbit_terms(M)]
    carried = sum(1 for T in terms if np.abs(T).max() > ZERO_TOL)
    out = []
    for T in terms:
        r = T[mask] / B[mask] * carried
        if not (np.allclose(r, r[0]) and np.allclose(T[~mask], 0)):
            raise ValueError("a tick carries another table")
        out.append(int(round(float(r[0]))))
    return out


def turn_factor(delta: float) -> complex:
    """The one number the day at the observer's turn delta multiplies every Dirac table by: the mean of e^(i delta t)
    over the ticks that carry the table (the even ticks)."""
    I = alphabet.i()  # the chronon's i
    n = tick_profile("up")
    return complex(sum(k * cmath.exp(I * delta * t) for t, k in enumerate(n)) / sum(n))


def ring_orbit_count() -> int:
    return len(Ms.ring_orbits())


def phase_of(z: complex) -> float:
    return cmath.phase(z)
