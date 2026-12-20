"""The modem's screening: the charge seen at an energy is the machine's charge screened by charged pairs (run 2374).

Standard QED vacuum polarization at one loop. A pair of mass m, colours N_c and charge Q screens the coupling seen at
energy sqrt(s) by

    Delta alpha_f(s) = (alpha/(3 pi)) N_c Q^2 [ -5/3 - 4 r + (1 + 2 r) L(r) ],   r = m^2/s,
    L(r) = beta ln((1 + beta)/(1 - beta)),  beta = sqrt(1 - 4 r)         above the threshold (r < 1/4),
    L(r) = 2 b arctan(1/b),                 b = sqrt(4 r - 1)            below it,

which for m^2 << s is (alpha/(3 pi)) N_c Q^2 (ln(s/m^2) - 5/3). On the modem ln(s/m^2) = 2 (phi_s - phi_m): charge squared
times the distance on the Mercator from the pair's mass to the energy read at. The coupling seen is

    alpha(s) = alpha(0) / (1 - sum_f Delta alpha_f(s)).

Nothing measured is held here: masses, alpha(0) and the hadrons' part are arguments.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Iterable

from physics.cache import tick_cache
from physics.math import alphabet

BORROWED_LAWS: tuple[str, ...] = ("spin_screening_law",)


def pair_screening(s: float, mass: float, colours_charge2: float, alpha0: float) -> float:
    """Delta alpha of one charged pair (real part, one loop), s and mass^2 in the same units"""
    if s <= 0:
        return 0.0
    r = mass * mass / s
    if r < 0.25:
        beta = math.sqrt(1 - 4 * r)
        L = beta * math.log((1 + beta) / (1 - beta))
    elif r == 0.25:
        L = 0.0
    else:
        b = math.sqrt(4 * r - 1)
        L = 2 * b * math.atan(1 / b)
    return alpha0 / (3 * alphabet.half_turn()) * colours_charge2 * (-5.0 / 3 - 4 * r + (1 + 2 * r) * L)     # pi, the half turn


def mercator_distance(energy: float, mass: float) -> float:
    """phi_s - phi_m = ln(sqrt(s)/m): the distance on the modem's Mercator from a pair's mass to the energy read at"""
    return math.log(energy / mass)


def free_quark_running(energy: float, from_energy: float, colours_charge2: float, alpha0: float, alpha_s: float) -> float:
    """Delta alpha added by free quarks between two energies far above their masses: (alpha/3pi) N_c Q^2 2 ln(E/E0)(1 + alpha_s/pi)"""
    half = alphabet.half_turn()                          # pi, the half turn
    return alpha0 / (3 * half) * colours_charge2 * 2 * math.log(energy / from_energy) * (1 + alpha_s / half)


def coupling_seen(energy: float, alpha0: float, pairs: Iterable[tuple[float, float]], hadrons: float = 0.0) -> float:
    """1/alpha(s) at sqrt(s) = energy: pairs is (mass, N_c Q^2) for each pair screened in full; hadrons a Delta alpha
    added as given"""
    s = energy * energy
    d = sum(pair_screening(s, m, c, alpha0) for m, c in pairs) + hadrons
    return (1 - d) / alpha0


def energy_where(inverse_coupling: float, alpha0: float, pairs, hadrons_at, lo: float, hi: float) -> float:
    """the energy at which 1/alpha(s) equals inverse_coupling (bisection on ln E); hadrons_at(E) gives their Delta alpha"""
    f = lambda E: coupling_seen(E, alpha0, pairs, hadrons_at(E)) - inverse_coupling
    a, b = math.log(lo), math.log(hi)
    assert f(lo) * f(hi) < 0
    for _ in range(200):
        m = (a + b) / 2
        if f(math.exp(a)) * f(math.exp(m)) <= 0:
            b = m
        else:
            a = m
    return math.exp((a + b) / 2)



def alpha_at_zero(inverse_coupling: float, energy: float, pairs: Iterable[tuple[float, float]],
                  hadrons: float = 0.0) -> float:
    """alpha(0) such that the coupling seen at `energy` is 1/inverse_coupling (run 2459): the inverse of
    coupling_seen in alpha(0), by bisection (1/alpha(s) grows with 1/alpha(0) at one loop)."""
    pairs = list(pairs)
    f = lambda inv0: coupling_seen(energy, 1 / inv0, pairs, hadrons) - inverse_coupling
    lo, hi = inverse_coupling, 4 * inverse_coupling
    assert f(lo) < 0 < f(hi)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return 2 / (lo + hi)


def energy_for_alpha_at_zero(alpha0: float, inverse_coupling: float, pairs: Iterable[tuple[float, float]],
                             lo: float, hi: float) -> float:
    """the energy at which the coupling 1/inverse_coupling must be read for alpha(0) to come out as alpha0 (run 2459)"""
    pairs = list(pairs)
    g = lambda E: 1 / alpha_at_zero(inverse_coupling, E, pairs) - 1 / alpha0
    a, b = math.log(lo), math.log(hi)
    assert g(lo) * g(hi) < 0
    for _ in range(200):
        mid = (a + b) / 2
        a, b = (mid, b) if g(math.exp(a)) * g(math.exp(mid)) > 0 else (a, mid)
    return math.exp((a + b) / 2)

# ---------------------------------------------------------------- the weights and places from the package (run 2375)

def charges_squared_per_family(k0: int = 0) -> dict[int, "Fraction"]:
    """sum Q^2 over each family's sixteen left-handed roots (colours are separate roots): the screening's weight.
    A Dirac pair counts its two hands, so sum_f N_c Q^2 over a family's Dirac pairs is half of this."""
    from collections import defaultdict
    from fractions import Fraction
    from physics.modem import kind as P
    out: dict[int, Fraction] = defaultdict(Fraction)
    for p in P.all_particles():
        if P.in_family(p, k0) and p.hand == 1:
            j = [i for i in p.places if i != k0][0]
            out[j] += p.charge ** 2
    return dict(out)


def lepton_places(delta: float) -> tuple[float, float, float]:
    """the charged leptons' places on the Mercator, ln m up to one common shift, from Koide's form at angle delta
    (projection.koide_sqrt_masses: sqrt m_k = 1 + sqrt2 cos(delta + 2 pi k/3)), lightest first"""
    from physics.modem.projection import koide_sqrt_masses
    r = sorted(x * x for x in koide_sqrt_masses(delta))
    return tuple(math.log(m / r[0]) for m in r)


def place_for_screening(target: float, energy: float, weight: float, alpha0: float,
                        fixed: Iterable[tuple[float, float]] = (), lo: float = 1e-4, hi: float = 1e3) -> float:
    """the mass m at which pairs of total weight N_c Q^2 = weight, together with the fixed pairs (mass, weight), screen
    Delta alpha = target at sqrt(s) = energy: the modem read in reverse (run 2376)"""
    s = energy * energy
    fixed = list(fixed)
    f = lambda m: pair_screening(s, m, weight, alpha0) + sum(pair_screening(s, mm, w, alpha0) for mm, w in fixed) - target
    a, b = math.log(lo), math.log(hi)
    assert f(math.exp(a)) > 0 > f(math.exp(b))
    for _ in range(200):
        m = (a + b) / 2
        if f(math.exp(m)) > 0:
            a = m
        else:
            b = m
    return math.exp((a + b) / 2)


def strong_inverse_coupling(energy: float, from_energy: float, inverse_alpha0: float,
                            thresholds: Iterable[float], colours: int = 3, light: int = 3) -> float:
    """1/alpha_s at energy, run at one loop from 1/alpha_s(from_energy) = inverse_alpha0 (run 2392).

    d(1/alpha_s)/d ln mu = b0/(2 pi), b0 = 11 N_c/3 - 2 n_f/3 counted on E8's gluon roots (strong_b0_from_roots,
    run 2539; colours must be E8's 3), with n_f the number of quark masses in thresholds below
    the scale (one step at each) plus the light quarks always on (light: u, d, s by default). On the modem ln mu is the Mercator distance, so 1/alpha_s is a straight line on it,
    bent at each quark's place. Masses are arguments: nothing measured is held here.
    """
    full_turn = alphabet.turn()
    assert colours == 3, "E8's colour roots are SU(3)'s"
    marks = sorted(set(thresholds))
    lo, hi = sorted((from_energy, energy))
    points = [lo] + [m for m in marks if lo < m < hi] + [hi]
    inv = 0.0
    for a, b in zip(points, points[1:]):
        nf = light + sum(1 for m in marks if m <= a)
        b0 = float(strong_b0_from_roots(nf))
        inv += b0 / full_turn * math.log(b / a)
    return inverse_alpha0 + (inv if energy > from_energy else -inv)


# ------------------------------------------------------------------- the hinge read the modem's way (run 2538)
# The on-shell form above is the coupling of a scattering at energy sqrt(s): each light pair carries ln(s/m^2) - 5/3.
# The modem reads distance only: a pair lighter than the scale mu screens by w (charge squared, colours counted) times
# its Mercator distance ln(mu^2/m^2) = 2 (phi_mu - phi_m), a heavier pair not at all (MS-bar, decoupled). Above M_W
# the W pair antiscreens with weight -21/4 and a matching constant 1/6 (counted on E8's W roots, run 2539). Then
#     1/alpha(0) = 1/alpha(mu) + sum_f (w_f / 3 pi) ln(mu^2/m_f^2) - (1/6)/pi.

def _with_the_w(pairs, w_mass: float):
    return list(pairs) + [(w_mass, float(w_weight()))]


def modem_screening(mu: float, pairs) -> float:
    """sum over pairs lighter than mu of (w/3 pi) ln(mu^2/m^2): what the pairs add to 1/alpha between 0 and mu"""
    half = alphabet.half_turn()                          # pi, the half turn
    return sum(w / (3 * half) * 2 * math.log(mu / m) for m, w in pairs if m < mu)


def inverse_alpha_at_zero_read_by_the_modem(inverse_coupling: float, mu: float, pairs, w_mass: float) -> float:
    """1/alpha(0) when 1/inverse_coupling is the modem's coupling at the scale mu (mu >= w_mass: the W counted)"""
    assert mu >= w_mass
    return inverse_coupling + modem_screening(mu, _with_the_w(pairs, w_mass)) - float(w_matching()) / alphabet.half_turn()


def modem_reading_slope(mu: float, pairs, w_mass: float) -> float:
    """d(1/alpha(0))/d ln mu at fixed 1/alpha(mu): (2/3 pi) times the weights of the pairs lighter than mu"""
    half = alphabet.half_turn()                          # pi, the half turn
    return sum(2 * w / (3 * half) for m, w in _with_the_w(pairs, w_mass) if m < mu)


def scale_for_inverse_alpha_at_zero(target: float, inverse_coupling: float, pairs, w_mass: float,
                                    lo: float, hi: float) -> float:
    """the scale mu in [lo, hi] at which reading inverse_coupling the modem's way gives 1/alpha(0) = target"""
    g = lambda mu: inverse_alpha_at_zero_read_by_the_modem(inverse_coupling, mu, pairs, w_mass) - target
    a, b = math.log(lo), math.log(hi)
    assert g(lo) * g(hi) < 0
    for _ in range(200):
        c = (a + b) / 2
        a, b = (c, b) if g(math.exp(a)) * g(math.exp(c)) > 0 else (a, c)
    return math.exp((a + b) / 2)


def screening_tension_breakdown(
    inv_pkg_mz: float,
    z_mass: float,
    pairs,
    w_mass: float,
    inv0_codata: float,
    inv_pdg_mz: float,
    delta_alpha_had5_pdg: float,
    delta_alpha_msbar_minus_onshell_pdg: float,
    inv_pdg_mz_2022: float | None = None,
    alpha_s_mz: float | None = None,
) -> dict[str, float]:
    """Decompose 1/alpha(0)_pkg - 1/alpha(0)_CODATA into the M_Z anchor offset against PDG 1/alpha-hat^(5)(M_Z)
    and an exact partition of the M_Z -> 0 screening difference (five light quarks at one place vs PDG's
    Delta alpha_had^(5), one-loop leptons vs higher-order QED, and MS-bar/on-shell scheme conversion)."""
    from fractions import Fraction
    half = alphabet.half_turn()
    inv_pkg_0 = inverse_alpha_at_zero_read_by_the_modem(inv_pkg_mz, z_mass, pairs, w_mass)
    anchor_offset = inv_pkg_mz - inv_pdg_mz
    pkg_total_shift = inv_pkg_0 - inv_pkg_mz
    pdg_total_shift = inv0_codata - inv_pdg_mz
    screening_offset = pkg_total_shift - pdg_total_shift
    total_tension = inv_pkg_0 - inv0_codata

    lepton_pairs = [(m, w) for m, w in pairs if m < z_mass and abs(w - 1.0) < 1e-9]
    had_pairs = [(m, w) for m, w in pairs if m < z_mass and abs(w - 1.0) >= 1e-9]
    top_pairs = [(m, w) for m, w in pairs if m >= z_mass]

    leptons_1loop_msbar = modem_screening(z_mass, lepton_pairs)
    leptons_1loop_onshell = inv0_codata * sum(
        pair_screening(z_mass * z_mass, m, w, 1.0 / inv0_codata) for m, w in lepton_pairs
    )
    w_running = modem_screening(z_mass, [(w_mass, float(w_weight()))])
    w_matching_term = -float(w_matching()) / half
    top_active = modem_screening(z_mass, top_pairs)
    had5_one_place_msbar = modem_screening(z_mass, had_pairs)

    had5_weight = sum(w for _, w in had_pairs)
    pdg_had5_onshell_inv = inv0_codata * delta_alpha_had5_pdg
    five_thirds = float(Fraction(5) / 3)
    had5_onshell_to_msbar_1loop = had5_weight * (five_thirds / (3 * half))
    pdg_had5_msbar_1loop = pdg_had5_onshell_inv + had5_onshell_to_msbar_1loop
    had5_diff = had5_one_place_msbar - pdg_had5_msbar_1loop

    pdg_delta_alpha_hat = 1.0 - inv_pdg_mz / inv0_codata
    pdg_delta_alpha_lep_onshell = pdg_delta_alpha_hat - delta_alpha_msbar_minus_onshell_pdg - delta_alpha_had5_pdg
    lep_order_diff = leptons_1loop_onshell - inv0_codata * pdg_delta_alpha_lep_onshell

    conversion_1loop_inv = (leptons_1loop_msbar - leptons_1loop_onshell) + had5_onshell_to_msbar_1loop + w_running + w_matching_term
    pdg_conversion_inv = inv0_codata * delta_alpha_msbar_minus_onshell_pdg
    scheme_conversion_diff = conversion_1loop_inv - pdg_conversion_inv

    out = {
        "inv_pkg_mz": inv_pkg_mz,
        "inv_pkg_0": inv_pkg_0,
        "inv0_codata": inv0_codata,
        "inv_pdg_mz": inv_pdg_mz,
        "total_tension": total_tension,
        "anchor_offset": anchor_offset,
        "pkg_total_shift": pkg_total_shift,
        "pdg_total_shift": pdg_total_shift,
        "screening_offset": screening_offset,
        "leptons_1loop_msbar": leptons_1loop_msbar,
        "leptons_1loop_onshell": leptons_1loop_onshell,
        "w_running": w_running,
        "w_matching_term": w_matching_term,
        "top_active": top_active,
        "had5_one_place_msbar": had5_one_place_msbar,
        "pdg_had5_onshell_inv": pdg_had5_onshell_inv,
        "had5_onshell_to_msbar_1loop": had5_onshell_to_msbar_1loop,
        "pdg_had5_msbar_1loop": pdg_had5_msbar_1loop,
        "had5_diff": had5_diff,
        "pdg_lep_onshell_inv": inv0_codata * pdg_delta_alpha_lep_onshell,
        "lep_order_diff": lep_order_diff,
        "conversion_1loop_inv": conversion_1loop_inv,
        "pdg_conversion_inv": pdg_conversion_inv,
        "scheme_conversion_diff": scheme_conversion_diff,
    }
    if inv_pdg_mz_2022 is not None:
        out["anchor_offset_2022"] = inv_pkg_mz - inv_pdg_mz_2022
    if alpha_s_mz is not None:
        out["qcd_5_3_shift"] = had5_onshell_to_msbar_1loop * (alpha_s_mz / half)
    return out



def gravitational_coupling_read_by_the_proton(u, mu: float, pairs, w_mass: float,
                                              charge_squared: float | None = None) -> float:
    """alpha_G as the proton reads it (run 2760): the machine's alpha(u) 2^-120 (tick_laws.gravitational_coupling, exact)
    times the screening the proton's own charge adds over one full turn of the Mercator, read from the charge at rest:
        1/alpha(0) = the hinge's 1/alpha(u) read at mu the modem's way (inverse_alpha_at_zero_read_by_the_modem),
        S = (1/3 pi) x q^2 x 2 pi = 2/3 q^2   (one pair of charge squared q^2, Mercator distance ln(mu'^2/m^2) = 2 pi),
        alpha_G = alpha(u) 2^-120 x (1/alpha(0)) / (1/alpha(0) - S)   = 2^-127 (1 + 2 alpha(0)/3 + ...) at the hinge.
    q^2 is the reader's charge squared, the proton's 1 unless given (run 2779 gives it the electron's root: also 1).
    The full turn and the unit charge are the reading of this run, chosen with 1 + 2 alpha/3 as a guide (not forced):
    ansatz: gravity_full_turn (a config Setting of kind 'ansatz')."""
    from physics.modem.modulation import tick_laws
    machine = tick_laws.gravitational_coupling(u)
    inv0 = inverse_alpha_at_zero_read_by_the_modem(1 / float(tick_laws.fine_structure(u)), mu, pairs, w_mass)
    unit = 1.0                                           # number: the proton's charge squared, one colourless pair
    q2 = unit if charge_squared is None else float(charge_squared)
    from physics import config
    span = config.get("gravity_full_turn")              # ln(mu'^2/m^2): one full turn (an ansatz, config)
    one_turn = modem_screening(math.exp(span / 2), [(unit, q2)])
    return float(machine) * inv0 / (inv0 - one_turn)

# ---------------------------------------------------------- one spin law on E8's gauge roots (run 2539)
# c(s) = -(-1)^(2s) ((2s)^2 - 1/3) Tr G^2 (config "spin_screening_law", borrowed): 2/3 a Weyl fermion, 1/3 a complex
# scalar, -11/3 a gauge root. Tr G^2 over the force roots is counted on E8 (particles: gluon, W, X).

def spin_weight(two_s: int) -> "Fraction":
    """c(s) per Weyl fermion (2s = 1), complex scalar (0) or gauge root (2), per unit Tr G^2"""
    from fractions import Fraction
    from physics import config
    dia, _ = config.get("spin_screening_law")
    return -(-1) ** two_s * (Fraction(two_s * two_s) - dia)


def photon_charge(p) -> "Fraction":
    return p.charge


_COLOUR, _WEAK = (0, 2, 0), (0, 0, 2)       # the gauge roots' kinds (physics.math.kind.KIND_GAUGE_COLOUR, _WEAK)


def colour_t3(p) -> "Fraction":
    """the colour generator T3c = (w0 - w1)/2 on a root's force weight"""
    from fractions import Fraction
    return Fraction(p.force[0] - p.force[1], 2)


def gauge_root_trace(kind: tuple[int, int, int], generator) -> "Fraction":
    """sum over E8's roots of that kind (physics.math.kind: KIND_GAUGE_COLOUR, _WEAK, _MIXED) of the generator squared"""
    from fractions import Fraction
    from physics.modem import kind as particles
    return sum((generator(p) ** 2 for p in particles.with_kind(kind)), Fraction(0))


def w_weight() -> "Fraction":
    """the W pair's screening weight in units of a Dirac pair's 4/3: its roots (spin 1) and the Goldstones they eat
    (one complex scalar per pair of roots, spin 0)"""
    from fractions import Fraction
    t = gauge_root_trace(_WEAK, photon_charge)
    return (spin_weight(2) * t + spin_weight(0) * t / 2) / Fraction(4, 3)


def w_matching() -> "Fraction":
    """the W's matching constant when it decouples: (1/12) Tr Q^2 over its roots"""
    from physics import config
    _, m = config.get("spin_screening_law")
    return m * gauge_root_trace(_WEAK, photon_charge)


@tick_cache()
def strong_b0_from_roots(n_f: int) -> "Fraction":
    """b0 = -(c(1) Tr_gluon T3c^2 + n_f x 2 Weyl x c(1/2) x 1/2): 11 - (2/3) n_f"""
    from fractions import Fraction
    return -(spin_weight(2) * gauge_root_trace(_COLOUR, colour_t3) + n_f * 2 * spin_weight(1) * Fraction(1, 2))
