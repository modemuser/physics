"""The neutrinos' table: Koide's table (observer.particles.koide_table) at the neutrinos' own pairs.

The Dirac table. quark_angle's labels pair each doublet with a singlet (DOUBLET, SINGLET) and have none for the
neutrino. The package's own mass tables (masses.mass_tables) name it: ring|L0, the twenty ring roots as the
right-handed rows and the ten neutral L roots as the columns (the ring orbits are the right-handed neutrino's partners
in the seesaw, masses.ring_orbits).

The rule, applied unchanged (hand_pairing, fixed on the leptons): the joined pairs are the non-zero entries of the
lifted day's Dirac block; each pair fused into one vector has a side |u|, and the phase is the side product
delta = sigma_e sigma_o = (1 - u^2)/4, read in the unit config.get("family_phase_unit") names. On ring|L0 the day
joins 60 pairs, each a Yukawa vertex (b - a a standing root), each with the leptons' entry size, each sharing a ring
place (no joined lepton pair does), all fused to |u| = 1/13: delta_nu = 42/169 rad, against the leptons' 2/9 (a shift
of 40/1521).

The table is the one koide_table builds (config.get("family_root_table"), the three events of two round the family
cycle) at delta_nu:

    T = 1 + s (u P + conj(u) P^-1),   s = 1/sqrt2,   u = spiral(delta/turn),
    sqrt m_k = 1 + sqrt2 cos(delta + k turn/3),   Q = 2/3 for every delta.

The masses are then a function of delta alone (the scale is not fixed here), and so is the splitting ratio
Delta m^2_21/|Delta m^2_32| with the ordering the spectrum has: normal when the smaller splitting is the lower pair.
On the fundamental domain [0, turn/6] (a turn of the phase by turn/3 relabels the families, a reflection flips its
sign) the ordering is normal below one phase (ordering_flip) and inverted above it; the ratio rises from 0 on the
normal branch and falls to 0 on the inverted one, so each measured ratio is reached at one phase on each branch
(phases_reaching): a fact about the function, not adopted.

Brannen (2006) wrote the neutrinos in Koide's form with Q = 2/3 and the leptons' phase shifted by pi/12
(brannen_phase): a published relative, set beside the package's phase, not used by the table.

Side: this module reads masses, hand_pairing and koide_table (application side); it is an application, like
koide_table, and needs its line in physics.sides.SIDES.
"""
from __future__ import annotations

import itertools
import math
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Any, Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math import alphabet, counts
from physics import config
from physics.math import kind as P
from physics.cache import freeze
from physics.observer.particles import composites as C
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.observer.particles import masses as Ms
from physics.data import pdg as PM
from physics.observer.particles import quark_angle as QA
from physics.observer import dictionary

TABLE = "ring|L0"                                   # masses.mass_tables: the neutrinos' Dirac table
ORDERINGS = ("normal", "inverted")


# ---- the Dirac table and hand_pairing's rule on it -------------------------------------------------------------------

def dirac_table() -> tuple[list[P.Particle], list[P.Particle]]:
    """(rows, columns) = (the right-handed ring roots, the neutral L roots)."""
    return Ms.mass_tables()[TABLE]


def singlet_name() -> str:
    (name,) = {dictionary.name(p) for p in dirac_table()[0]}
    return name


def doublet_name() -> str:
    (name,) = {dictionary.name(p) for p in dirac_table()[1]}
    return name


@lru_cache(maxsize=1)
def _entries() -> Mapping[tuple, float]:
    rows, cols = dirac_table()
    B = Ms.block(Ms.standing_day(Ms.standing_higgs()), rows, cols)
    return freeze({(a.root, b.root): float(B[i, j]) for i, b in enumerate(rows) for j, a in enumerate(cols)})


def joined_pairs() -> frozenset:
    """(doublet root, singlet root) with a non-zero entry in the lifted day's block (hand_pairing.joined_pairs)."""
    return frozenset(k for k, v in _entries().items() if abs(v) > HP.ENTRY_TOL)


def vertex_pairs() -> frozenset:
    """The pairs whose difference b - a is a standing root: the Yukawa vertex a + h = b."""
    st = frozenset(Ms.standing_higgs())
    return frozenset(k for k in _entries() if tuple(y - x for x, y in zip(*k)) in st)


def entry_sizes() -> set[int]:
    return {round(abs(v)) for v in _entries().values() if abs(v) > HP.ENTRY_TOL}


def joined_pairs_share_a_place() -> set[bool]:
    """For each joined pair, whether its two roots share a ring place."""
    return {bool(set(P.particle(a).places) & set(P.particle(b).places)) for a, b in joined_pairs()}


def rule_u() -> frozenset:
    """|u| of the joined pairs fused (hand_pairing.fused_u)."""
    return frozenset(HP.fused_u(a, b) for a, b in joined_pairs())


def phase() -> Fraction:
    """delta_nu = sigma_e sigma_o, the side product at the joined pairs' side |u| (one |u|, so one phase), in the
    unit's number."""
    (d,) = {QA.side_product(u) for u in rule_u()}
    return d


# ---- the table -------------------------------------------------------------------------------------------------------

def table(delta: Fraction | None = None) -> sp.Matrix:
    """koide_table's table law (config family_root_table) at delta (the neutrinos' phase by default), read in the unit
    config family_phase_unit names."""
    d = phase() if delta is None else delta
    exact = K.PHASE_UNITS[config.get("family_phase_unit")](sp.Rational(d.numerator, d.denominator))
    return K.TABLE_LAWS[config.get("family_root_table")](exact)


def root_masses(delta: Fraction | None = None) -> NDArray[np.float64]:
    """The table's eigenvalues (sqrt m, signed), ascending."""
    return np.sort(np.linalg.eigvalsh(np.array(table(delta).evalf().tolist(), dtype=complex)))


def masses(delta: Fraction | None = None) -> NDArray[np.float64]:
    """The squares, ascending, in the table's scale."""
    return np.sort(root_masses(delta) ** 2)


def brannen(delta: Fraction | None = None) -> tuple[float, float, float]:
    """(A, r, delta) of the table's eigenvalues in quark_angle's form."""
    return QA.koide_parameters(list(root_masses(delta)))


def masses_of_phase(delta: float) -> NDArray[np.float64]:
    """The events table's masses at any delta (radians): (1 + sqrt2 cos(delta + k turn/3))^2, ascending; the closed
    form of the circulant 1 + s (u P + conj(u) P^-1)."""
    s = float(K.half_share())
    return np.sort(np.linalg.eigvalsh(K.circulant_numeric(1, s * alphabet.spiral(delta / alphabet.turn()))) ** 2)


# ---- the ordering and the splitting ratio ----------------------------------------------------------------------------

def _gaps(m: Sequence[float]) -> tuple[float, float]:
    """(lower, upper) differences of the squared masses, the masses ascending."""
    q = np.sort(np.asarray(m, dtype=float)) ** 2
    return float(q[1] - q[0]), float(q[2] - q[1])


def ordering(m: Sequence[float]) -> str:
    """'normal' when the smaller splitting (Delta m^2_21) is the lower pair, 'inverted' when it is the upper."""
    lo, hi = _gaps(m)
    return ORDERINGS[0] if lo < hi else ORDERINGS[1]


def splittings(m: Sequence[float]) -> tuple[float, float]:
    """(Delta m^2_21, |Delta m^2_32|) in the PDG's labels for the ordering the masses have."""
    lo, hi = _gaps(m)
    return (lo, hi) if ordering(m) == ORDERINGS[0] else (hi, hi + lo)


def splitting_ratio(m: Sequence[float]) -> float:
    d21, d32 = splittings(m)
    return d21 / d32


def ratio_of_phase(delta: float) -> float:
    return splitting_ratio(masses_of_phase(delta))


def ordering_of_phase(delta: float) -> str:
    return ordering(masses_of_phase(delta))


def fundamental_domain() -> tuple[float, float]:
    """[0, turn/6]: turn/3 relabels the families, delta -> -delta reflects."""
    return 0.0, alphabet.turn() / 6


def _bisect(f, a: float, b: float, tol: float = 1e-15) -> float:
    fa = f(a)
    while b - a > tol:
        c = (a + b) / 2
        if (f(c) > 0) == (fa > 0):
            a, fa = c, f(c)
        else:
            b = c
    return (a + b) / 2


def ordering_flip() -> float:
    """The phase on the fundamental domain where the two splittings are equal: normal below, inverted above."""
    lo, hi = fundamental_domain()
    return _bisect(lambda d: (lambda g: g[0] - g[1])(_gaps(masses_of_phase(d))), lo, hi)


def phases_reaching(R: float, which: str) -> tuple[float, ...]:
    """The phases on the branch of the given ordering at which the splitting ratio equals R (the ratio is monotone on
    each branch, so none or one)."""
    lo, hi = fundamental_domain()
    flip = ordering_flip()
    a, b = (lo, flip) if which == ORDERINGS[0] else (flip, hi)
    f = lambda d: ratio_of_phase(d) - R
    if (f(a) > 0) == (f(b) > 0):
        return ()
    return (_bisect(f, a, b),)


# ---- the measured ratio and the published relative -------------------------------------------------------------------

def measured_ratio(which: str) -> tuple[float, float]:
    """(Delta m^2_21/|Delta m^2_32|, its error) of the PDG's fit for the given ordering (data.pdg.pmns), the
    errors the larger side of each, added in quadrature."""
    p = PM.pmns(which)
    d21, d32 = p["dm2_21"], p["dm2_32"]
    R = d21.value / abs(d32.value)
    rel = lambda m: max(m.error_positive, m.error_negative) / abs(m.value)
    return R, R * math.hypot(rel(d21), rel(d32))


def brannen_phase() -> float:
    """Brannen (2006): the neutrinos' phase is the leptons' plus pi/12, here the package's lepton phase plus
    half_turn/12. A published relative, not used by the table."""
    return float(K.phase("leptons")) + alphabet.half_turn() / 12


# ---- the Z's invisible width: which neutral doublet members are light (run 2701) -------------------------------------
# The Z couples to g_Z = T3 - Q sin^2 theta_W (the hinge's angle, modem.translation.unification); a neutral member couples with
# g_Z = T3, so the ring roots (Y = T3 = 0) do not couple and the neutral L roots do, all alike. A member is light when a
# pair of it fits under the Z: PAIR m < m_Z. The invisible width over one neutrino's is
#     Gamma_inv/Gamma_nu = sum over light members of (g_Z/g_nu)^2,     g_nu = g_Z of one neutral L root.
# Two of the package's mass laws decide "light":
#   the modem's projection, m^2 = E^2 - p^2 = 4 E_e E_o of the root's two sides (modem.screen.reflect.sides), with the Z as
#     the W root's m over cos theta_W at the hinge: no free number; it depends on the name only, so every neutral L
#     root has one mass;
#   the ring seesaw (masses.seesaw_day: the standing doublet plus ring orbits at the weight G, read by the hand rule
#     masses.split): light states counted with their Z weight, N(mu) = |C|_F^2, C = V^T P_L V over the states below mu.
#     G and the unit mu (the table's mass at m_Z/2) are put in; the masses below are in the table's units.

def neutral_members(k0: int | None = 0) -> list[P.Particle]:
    """The neutral roots of the lepton doublet L on the families that leave ring place k0 out (convention C1), or all
    ten on the ring (k0 None)."""
    return [p for p in dictionary.of("L") if p.charge == 0 and (k0 is None or P.in_family(p, k0))]


def z_coupling(p: P.Particle) -> Fraction:
    """g_Z = T3 - Q sin^2 theta_W, the angle at the hinge (modem.translation.unification.hinge_weak_angle)."""
    from physics.modem.translation import unification
    return p.T3 - p.charge * unification.hinge_weak_angle()


def modem_mass_squared(root) -> int:
    """m^2 = E^2 - p^2 = 4 E_e E_o, E = E_e + E_o, p = E_e - E_o: the modem's projection of one root."""
    from physics.modem.screen import reflect
    ev, od = reflect.sides(root)
    return (ev + od) ** 2 - (ev - od) ** 2


def modem_z_mass_squared() -> Fraction:
    """m_Z^2 = m_W^2/cos^2 theta_W: the W root's modem mass and the hinge's angle."""
    from physics.modem.translation import unification
    (w, *_) = dictionary.of("W")
    return modem_mass_squared(w.root) / (1 - unification.hinge_weak_angle())


def light_by_the_modem(k0: int | None = 0) -> list[P.Particle]:
    """The Z-coupled neutral members with PAIR m < m_Z under the modem's projection."""
    from physics.math import counts
    mz2 = modem_z_mass_squared()
    return [p for p in neutral_members(k0) if z_coupling(p) and counts.PAIR ** 2 * modem_mass_squared(p.root) < mz2]


def invisible_count(light: Sequence[P.Particle]) -> Fraction:
    """Gamma_inv/Gamma_nu = sum (g_Z/g_nu)^2 over the light members, g_nu the coupling of one neutral L root."""
    (g_nu,) = {z_coupling(p) for p in neutral_members(None)}
    return sum((z_coupling(p) / g_nu) ** 2 for p in light) if light else Fraction(0)


@lru_cache(maxsize=1)
def _standing_days() -> tuple[NDArray[np.float64], tuple[NDArray[np.float64], ...]]:
    """The standing doublet's day and each ring orbit's day (masses.standing_day), computed once."""
    return freeze((Ms.standing_day(Ms.standing_higgs()), tuple(Ms.standing_day(o) for o in Ms.ring_orbits())))


def seesaw_states(G: float, orbits: Sequence[int]) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """(masses ascending, right singular vectors as columns) of the neutral table's masses (hand rule) with the
    standing doublet and the given ring orbits at weight G. The columns are the left-handed inputs."""
    DH, DR = _standing_days()
    mass, _ = Ms.split(DH + G * sum(DR[o] for o in orbits), Ms.seesaw_table())
    _, s, Vt = np.linalg.svd(np.asarray(mass).real)
    order = np.argsort(s)
    return s[order], Vt[order].T


def _z_weighted(s: NDArray[np.float64], V: NDArray[np.float64], mu: float) -> float:
    PL = np.diag([1.0 if dictionary.name(p) == "L" else 0.0 for p in Ms.seesaw_table()])
    Vl = V[:, s < mu]
    C = Vl.T @ PL @ Vl
    return float((C ** 2).sum())


def z_weighted_light_count(G: float, orbits: Sequence[int], mu: float) -> float:
    """N(mu) = |V_l^T P_L V_l|_F^2 over the seesaw states with mass below mu (P_L the neutral L roots, all coupled
    alike): the invisible width over one neutrino's when mu is the table's mass at m_Z/2."""
    return _z_weighted(*seesaw_states(G, orbits), mu)


def seesaw_levels(G: float, orbits: Sequence[int], tol: float = 1e-6) -> list[tuple[float, float]]:
    """(mass level, N just above it): the plateaus of z_weighted_light_count, one per distinct mass."""
    s, V = seesaw_states(G, orbits)
    levels: list[float] = []
    for x in s:
        if not levels or x - levels[-1] > tol * max(1.0, x):
            levels.append(float(x))
    return [(x, _z_weighted(s, V, x + tol * max(1.0, x))) for x in levels]


def ring_mode_zero_masses() -> NDArray[np.float64]:
    """The Dirac masses of the neutrinos' table (ring|L0) in ring mode k = 0, where the ring orbits give no Majorana
    mass: they stay whatever G is (masses.masses_by_mode on the standing doublet's day)."""
    rows, cols = dirac_table()
    D = Ms.day(Ms.standing_higgs_corners()).real
    return np.sort([m.m for m in Ms.masses_by_mode(D, rows, cols) if m.k_left == 0 and m.k_right == 0 and m.m > HP.ENTRY_TOL])


# ---- Route A: seesaw at the ring scale (CRY-NEW-547, u/v = YEAR) -------------------------------------------------------

def ring_scale_scales() -> dict[str, Any]:
    """GeV scales of the ring condensate at u/v = YEAR (CRY-NEW-547) and the required M_R for m_D ~ v."""
    from physics.modem.translation import condensate, unification
    from physics.observer import properties
    from physics.observer.particles import mass_law_guesses as G

    u_over_v = counts.YEAR
    v_gev = G.vev()
    z_gev = PM.mass("S044").value / PM.TO_MEV["GeV"]
    u_gev = u_over_v * v_gev
    neutral_h = [r for r in properties.higgs_roots() if properties.reading(r).charge == 0][0]
    plane = condensate.carrier_space(1) + condensate.carrier_space(2)
    (mz2_unit,) = [m for m, _ in condensate.neutral_masses({neutral_h: Fraction(1)}, plane, plane) if m]
    ring_ms = condensate.ring_masses(condensate.ring_condensate())
    light_over_z = math.sqrt(float(u_over_v ** 2) * min(ring_ms) / float(mz2_unit))
    heavy_over_z = math.sqrt(float(u_over_v ** 2) * max(ring_ms) / float(mz2_unit))

    dm32 = abs(PM.pmns("normal")["dm2_32"].value)
    m_atm_gev = math.sqrt(dm32) * PM.TO_MEV["eV"] / PM.TO_MEV["GeV"]
    ev_per_gev = PM.TO_MEV["GeV"] * PM.TO_MEV["MeV"] / PM.TO_MEV["eV"]
    meetings_gev = {
        f"meeting_{i}{j}": unification.mass_at(unification.meeting(i, j), z_gev)
        for i, j in ((1, 2), (1, 3), (2, 3))
    }
    return {
        "u_over_v": u_over_v,
        "v_GeV": v_gev,
        "z_GeV": z_gev,
        "u_GeV": u_gev,
        "lightest_boson_over_z": light_over_z,
        "heaviest_boson_over_z": heavy_over_z,
        "lightest_boson_GeV": light_over_z * z_gev,
        "heaviest_boson_GeV": heavy_over_z * z_gev,
        "m_atm_eV": m_atm_gev * ev_per_gev,
        "required_mr_for_v_GeV": v_gev ** 2 / m_atm_gev,
        **meetings_gev,
    }


def scalar_seesaw_eV(m_d_ev: float, m_r_gev: float) -> float:
    """Type-I scalar seesaw m_nu = m_D^2 / M_R in eV, given m_D in eV and M_R in GeV."""
    ev_per_gev = PM.TO_MEV["GeV"] * PM.TO_MEV["MeV"] / PM.TO_MEV["eV"]
    return (m_d_ev ** 2) / (m_r_gev * ev_per_gev)


def route_a_scalar_seesaw() -> dict[str, Any]:
    """Scalar seesaw m_nu = m_D^2 / M_R at the ring scale u = YEAR * v (and lightest ring boson ~70.5 m_Z) across
    three Dirac-scale candidates: ring|L0 best uniform form, charged leptons, and weak VEV v."""
    from physics.observer.particles import mass_law_guesses as G

    scales = ring_scale_scales()
    ev_per_mev = PM.TO_MEV["MeV"] / PM.TO_MEV["eV"]
    ev_per_gev = PM.TO_MEV["GeV"] * ev_per_mev
    dirac_best = list(G.neutrino_prediction()["dirac_masses_eV"])
    leptons_ev = [PM.mass(pid).value * ev_per_mev for pid in QA.TRIPLES["leptons"]]
    weak_ev = [scales["v_GeV"] * ev_per_gev]
    mr_u = scales["u_GeV"]
    mr_zprime = scales["lightest_boson_GeV"]

    def _eval(ms_ev: list[float]) -> dict[str, Any]:
        at_u = [scalar_seesaw_eV(m, mr_u) for m in ms_ev]
        at_zp = [scalar_seesaw_eV(m, mr_zprime) for m in ms_ev]
        return {
            "m_D_eV": ms_ev,
            "masses_eV": at_u,
            "sum_eV": sum(at_u),
            "masses_at_zprime_eV": at_zp,
            "sum_at_zprime_eV": sum(at_zp),
        }

    m_d_for_atm_eV = math.sqrt(scales["m_atm_eV"] * mr_u * ev_per_gev)
    return {
        "M_R_u_GeV": mr_u,
        "M_R_zprime_GeV": mr_zprime,
        "dirac_best_form": _eval(dirac_best),
        "charged_leptons": _eval(leptons_ev),
        "weak_vev": _eval(weak_ev),
        "m_D_needed_for_atm_at_u_eV": m_d_for_atm_eV,
    }


def type_one_seesaw_matrix(
    families: Sequence[int] = (1, 2, 3),
    orbits: Sequence[int] = (0,),
    use_hand_rule: bool = True,
) -> tuple[NDArray[np.float64], int]:
    """(m_nu, rank(M_R)): light neutral Type-I seesaw matrix A - B M_R^+ C on the chosen family triple's L(0)
    (leaving place k0 = 0 out) with the given ring orbits summed in M_R. When use_hand_rule is True (masses.split),
    L(0)|L(0) is a hop and A vanishes identically."""
    from physics.observer.particles import mixing as X

    ring = [p for p in P.all_particles() if dictionary.name(p) == "ring"]
    nus = [X.neutrino_doublet_root(j) for j in families]
    DH, DR_all = _standing_days()
    if use_hand_rule:
        all_fields = [*[p for p, _ in nus], *ring]
        mass_DH, _ = Ms.split(DH, all_fields)
        n_nu = len(nus)
        sg = np.array([s for _, s in nus], dtype=float)
        A = np.zeros((n_nu, n_nu), dtype=float)
        B = sg[:, None] * mass_DH[:n_nu, n_nu:].real
        C_mat = mass_DH[n_nu:, :n_nu].real * sg[None, :]
    else:
        A = np.array([[DH[Ms.INDEX[b.root], Ms.INDEX[a.root]] * s * t for a, s in nus] for b, t in nus], dtype=float)
        B = np.array([[DH[Ms.INDEX[b.root], Ms.INDEX[r.root]] * t for r in ring] for b, t in nus], dtype=float)
        C_mat = np.array([[DH[Ms.INDEX[r.root], Ms.INDEX[a.root]] * s for a, s in nus] for r in ring], dtype=float)
    DR = sum((DR_all[o] for o in orbits), np.zeros_like(DH))
    MR = Ms.block(DR, ring, ring).real
    rank_mr = int(np.linalg.matrix_rank(MR, tol=1e-9))
    return A - B @ np.linalg.pinv(MR) @ C_mat, rank_mr


def _ratios_from_masses(m: Sequence[float]) -> tuple[str, float, float] | None:
    """(ordering, dm2_21/|dm2_32|, dm2_21/(m3^2 - m1^2)) for three ascending non-degenerate masses, or None."""
    q = np.sort(np.asarray(m, dtype=float)) ** 2
    lo, hi = float(q[1] - q[0]), float(q[2] - q[1])
    span = float(q[2] - q[0])
    if span <= 1e-12:
        return None
    if lo < hi:
        return ("normal", lo / hi if hi > 1e-12 else math.inf, lo / span)
    return ("inverted", hi / (lo + hi), hi / span)


def route_a_matrix_scan() -> dict[str, Any]:
    """Exhaustive scan of Type-I seesaw -M_D^T M_R^{-1} M_D over all 4 triples of {1, 2, 3, 4} and all 15 non-empty
    subsets of the 4 ring orbits, plus the full 10-L0 x 20-ring seesaw at G = YEAR and YEAR^2."""
    fams = tuple(range(1, Ms.RING))
    triples = tuple(itertools.combinations(fams, counts.FAMILIES))
    n_orbits = len(Ms.ring_orbits())
    orbit_subsets = tuple(
        sub for r in range(1, n_orbits + 1) for sub in itertools.combinations(range(n_orbits), r)
    )
    entries: list[dict[str, Any]] = []
    normal_32: list[float] = []
    inverted_32: list[float] = []
    a_max_without_hand = 0.0
    for tri in triples:
        for orb in orbit_subsets:
            m_hand, r_mr = type_one_seesaw_matrix(tri, orb, use_hand_rule=True)
            m_full, _ = type_one_seesaw_matrix(tri, orb, use_hand_rule=False)
            a_max_without_hand = max(a_max_without_hand, float(np.max(np.abs(m_full - m_hand))))
            s = np.sort(np.linalg.svd(m_hand, compute_uv=False))
            parsed = _ratios_from_masses(s)
            row = {
                "triple": tri,
                "orbits": orb,
                "rank_MR": r_mr,
                "singular_values": tuple(float(x) for x in s),
                "ordering": parsed[0] if parsed else None,
                "ratio_32": parsed[1] if parsed else None,
                "ratio_31": parsed[2] if parsed else None,
            }
            entries.append(row)
            if parsed is not None:
                if parsed[0] == "normal":
                    normal_32.append(parsed[1])
                else:
                    inverted_32.append(parsed[1])

    # Full 10 x 20 seesaw spectrum at G = YEAR and G = YEAR^2 (all 4 orbits vs 1 orbit)
    full_10: dict[tuple[int, int], tuple[float, ...]] = {}
    for g in (counts.YEAR, counts.YEAR ** 2):
        for n_orb in (1, n_orbits):
            s_all, _ = seesaw_states(float(g), tuple(range(n_orb)))
            full_10[g, n_orb] = tuple(float(x) for x in s_all[:len(neutral_members(None))])

    return {
        "triple_count": len(triples),
        "orbit_subset_count": len(orbit_subsets),
        "entries": entries,
        "normal_ratios_32": sorted(set(round(x, 9) for x in normal_32)),
        "inverted_ratios_32": sorted(set(round(x, 9) for x in inverted_32)),
        "max_diff_hand_vs_full": a_max_without_hand,
        "k0_unlowered_masses": tuple(float(x) for x in ring_mode_zero_masses()),
        "full_10_light_states": full_10,
    }


# ---- Route B: Dirac pair from the dictionary's own roots & numbers surprise ------------------------------------------

def neutral_dirac_pair_census() -> dict[tuple[str, str], dict[str, Any]]:
    """Exact census of fused (E_e, E_o) sides, |u|, and delta = sigma_e sigma_o = (1 - u^2)/4 over all neutral
    colourless pairs (L0, Lbar0, ring) and over all 240 x 240 root pairs in E8."""
    groups: dict[str, list[P.Particle]] = {
        "L0": [p for p in dictionary.of("L") if p.charge == 0],
        "Lbar0": [p for p in dictionary.of("Lbar") if p.charge == 0],
        "ring": [p for p in dictionary.of("ring")],
        "gluon": [p for p in dictionary.of("gluon")],
    }
    pair_kinds = (("L0", "ring"), ("Lbar0", "ring"), ("L0", "Lbar0"), ("L0", "L0"), ("Lbar0", "Lbar0"), ("ring", "ring"), ("gluon", "gluon"))
    out: dict[tuple[str, str], dict[str, Any]] = {}
    for ka, kb in pair_kinds:
        sides_set: set[tuple[int, int]] = set()
        us: set[Fraction] = set()
        deltas: set[Fraction] = set()
        for pa in groups[ka]:
            for pb in groups[kb]:
                s = C.sides(C.vsum((pa.root, pb.root)))
                if sum(s):
                    sides_set.add(s)
                    u = abs(C.u_of(s))
                    us.add(u)
                    deltas.add(QA.side_product(u))
        out[(ka, kb)] = {
            "sides": frozenset(sides_set),
            "u_values": tuple(sorted(us)),
            "deltas": tuple(sorted(deltas)),
            "max_delta": max(deltas),
        }

    # Global bound over all 240 x 240 pairs of E8 roots (unordered pairs; sides is even under negation)
    all_ps = P.all_particles()
    unique_sums = {C.vsum((pa.root, pb.root)) for i, pa in enumerate(all_ps) for pb in all_ps[i:]}
    all_us = set()
    for v in unique_sums:
        s = C.sides(v)
        if sum(s):
            all_us.add(abs(C.u_of(s)))
    out[("all_E8", "all_E8")] = {
        "u_values": tuple(sorted(all_us)),
        "deltas": tuple(sorted(QA.side_product(u) for u in all_us)),
        "max_delta": max(QA.side_product(u) for u in all_us),
    }
    return out


def route_b_dirac_variants() -> dict[str, Any]:
    """Compare Route B Dirac constructions on ring|L0: Koide triangle (r = 1), Koide shares (r^2 = sigma_+/(2 sigma_-)),
    raw ring|L0 Dirac blocks by family triple, and ring|L0 by ring mode k."""
    from physics.observer.particles import mass_law_guesses as G

    (u,) = rule_u()
    delta = phase()
    m_tri = masses()
    r2_shares = HP.r_squared(u, "shares")
    r_shares = math.sqrt(float(r2_shares))
    m_shares = np.sort(np.array(QA.koide_sqrt(1.0, r_shares, float(delta))) ** 2)

    rows, _ = dirac_table()
    DH, _ = _standing_days()
    from physics.observer.particles import mixing as X

    raw_triples: dict[tuple[int, ...], dict[str, Any]] = {}
    for tri in itertools.combinations(range(1, Ms.RING), counts.FAMILIES):
        cols = [X.neutrino_doublet_root(j) for j in tri]
        B = np.array([[DH[Ms.INDEX[r.root], Ms.INDEX[a.root]] * s for a, s in cols] for r in rows], dtype=float)
        sv = np.sort(np.linalg.svd(B, compute_uv=False))
        parsed = _ratios_from_masses(sv)
        raw_triples[tri] = {
            "singular_values": tuple(float(x) for x in sv),
            "ordering": parsed[0] if parsed else None,
            "ratio_32": parsed[1] if parsed else None,
            "ratio_31": parsed[2] if parsed else None,
        }

    cols_all = dirac_table()[1]
    by_mode = Ms.masses_by_mode(DH.astype(complex), rows, cols_all)
    mode_nonzero = sorted({(m.k_left, round(m.m, 9)) for m in by_mode if m.m > HP.ENTRY_TOL})

    return {
        "u": u,
        "delta": delta,
        "koide_triangle": {
            "r_squared": Fraction(1),
            "ordering": ordering(m_tri),
            "ratio_32": splitting_ratio(m_tri),
            "ratio_31": _ratios_from_masses(m_tri)[2],
        },
        "koide_shares": {
            "r_squared": r2_shares,
            "r": r_shares,
            "Q": QA.q_of_r(r_shares),
            "masses": tuple(float(x) for x in m_shares),
            "ordering": ordering(m_shares),
            "ratio_32": splitting_ratio(m_shares),
            "ratio_31": _ratios_from_masses(m_shares)[2],
        },
        "raw_dirac_triples": raw_triples,
        "raw_dirac_modes": mode_nonzero,
        "dirac_best_form_eV": list(G.neutrino_prediction()["dirac_masses_eV"]),
    }


def route_b_numbers_surprise(tol: float = 1e-2, max_size: int = 6) -> dict[str, Any]:
    """Modem expression hits and look-elsewhere chance (modem.demodulation.numbers) for the needed Koide phase
    (~0.481 rad), that phase in turns, and the measured splitting ratio (~0.0311)."""
    from physics.modem.demodulation import numbers

    r_meas, _ = measured_ratio("normal")
    (d_needed,) = phases_reaching(r_meas, "normal")
    d_turns = d_needed / alphabet.turn()
    targets = {
        "delta_needed": d_needed,
        "delta_needed_turns": d_turns,
        "ratio": r_meas,
    }
    out: dict[str, Any] = {}
    for key, val in targets.items():
        hs = numbers.hits(val, tol, max_size=max_size)
        if hs:
            best = hs[0]
            ch = numbers.chance(val, tol, best.size, max_size=max_size)
            out[key] = {
                "target": val,
                "hits": len(hs),
                "best_expr": str(best),
                "best_value": best.value,
                "best_size": best.size,
                "chance": ch,
            }
        else:
            out[key] = {"target": val, "hits": 0, "best_expr": None, "best_value": None, "best_size": None, "chance": 0.0}
    return out


# ---- Route C: modem reading of a chronon that never meets (the 20 A4 ring movers) -------------------------------------

def route_c_ring_movers() -> dict[str, Any]:
    """Exact modem properties of the 20 A4 ring movers (config neutrino_screen): screen projection m = (0,0,0,0),
    sides (E_e, E_o), |u| = 0, clock_energy, day_sum = 0, g_Z = 0, tick_spectrum, and Cartan orbit spectra."""
    from physics.modem import day_sums, screen
    from physics.modem.screen import reflect
    from physics.modem.translation import condensate
    from physics.observer.matter.thermo import information
    from physics.observer.particles import pmns_tick

    cfg = config.get("neutrino_screen")
    rings = dictionary.of("ring")
    pdata = information.particle_phases("neutrino")
    screen_m = {screen.pi5(p.root) for p in rings}
    sides_set = {reflect.sides(p.root) for p in rings}
    u_set = {abs(C.u_of(reflect.sides(p.root))) for p in rings}
    clock_energies = {tuple(sorted(condensate.clock_energy(p.root).items())) for p in rings}
    day_sum_set = {day_sums.day_sum(p.root) for p in rings}
    g_z_set = {z_coupling(p) for p in rings}
    p5_norms = {condensate.piece_norm(p.root, Ms.RING) for p in rings}
    t_spec = pmns_tick.tick_spectrum("ring")
    orb_spectra = {tuple(round(x, 9) for x in condensate.ring_masses(o)) for o in Ms.ring_orbits()}
    phase_norms = {sum(x * x for x in ph) for ph in pdata["phases"]}
    return {
        "config": dict(cfg),
        "count": len(rings),
        "screen_m": screen_m,
        "sides": sides_set,
        "u_values": u_set,
        "clock_energies": clock_energies,
        "day_sums": day_sum_set,
        "g_z_values": g_z_set,
        "p5_norms": p5_norms,
        "tick_spectrum": t_spec,
        "orbit_cartan_spectra": orb_spectra,
        "screen_phase_count": len(pdata["phases"]),
        "screen_phase_sq_norms": phase_norms,
        "mass_scale_eV": 0.0,
        "splitting_ratio": None,
    }
