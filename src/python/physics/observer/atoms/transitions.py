"""Hydrogen's and deuterium's transition frequencies from the package (run 2708).

A level (n, l, j) of the atom is Dirac's level through the lens less its rest mass, plus what the lens leaves out:

    E(n, l, j) = -mu u^2/(1 + sqrt(1 - u^2)) + level_shift(n, l, j),       u = tanh y = modem.projection.lens.level_speed(n, j),

the binding mu (1 - sech y) written as mu u^2/(1 + sqrt(1 - u^2)) (the same law; the form mu (1 - sech y) loses
mu x 1e-16 = 5e-11 eV, 12 kHz, to the rounding of two numbers near one, more than the finest measured interval's 10 Hz),
level_shift the recoil, the Lamb shift to two loops and alpha (Z alpha)^6, Salpeter's recoil and the nucleus's size
(observer.atoms.lamb.level_shift). A transition's frequency is nu = [E(upper) - E(lower)]/h times the scale (config
hydrogen_scale; observer.atoms.lamb.rydberg_scale): 1 for alpha^2 m_e/2 from the measured alpha and m_e, CODATA's R_inf over it
for 'Rydberg constant'.

The nucleus: the proton (the PDG's mass) for 'H', the deuteron (CODATA's mass) for 'D' (NUCLEUS); each brings its
own rms charge radius (observer.atoms.lamb.finite_size), and the deuteron its polarizability and its spin-one recoil (CODATA 2022
eqs. 31, 55; observer.atoms.lamb_orders; run 2709).

How well the package's lines lie on the measured ones, one number (run 2709): the Birge ratio over N rows,

    R_B = sqrt( (1/N) sum_i ((nu_i^package - nu_i^measured)/sigma_i)^2 ),

(a) of the lines as they are (birge_lines); (b) of their shape, each row a ratio to hydrogen's 1S-2S (A7) so that the
scale, one factor on every level, divides out (birge_shape; birge_fitted fits the factor instead); (c) of NIST's 66
rows of hydrogen in the same shape form, ratios to NIST's 2s1/2 (birge_nist_shape); beside them the data's own, the
rows of one interval about their weighted mean (birge_data, birge_pairs). And two plain numbers: the order of NIST's
levels (order_against_nist) and the digits (digits).
"""
from __future__ import annotations

import math
import re
from fractions import Fraction

from physics import config
from physics.observer import si

LETTERS = "SPDFGHIK"
NUCLEUS = {"H": "proton", "D": "deuteron"}
REFERENCE = "A7"                    # hydrogen's 1S-2S, Matveev 2013, the finest row: the shape's one reference


def alpha() -> float:
    return float(config.get("alpha_em"))


def electron_mass() -> float:
    """m_e in eV (the PDG)"""
    from physics.data import pdg as PM
    return si.convert(PM.mass("S003").value, "MeV", "eV")


def nucleus_mass(isotope: str) -> float:
    """the nucleus's mass in eV: the proton's (the PDG) for 'H', the deuteron's (CODATA 2022) for 'D'"""
    if isotope == "H":
        from physics.data import pdg as PM
        return si.convert(PM.mass("S016").value, "MeV", "eV")
    if isotope == "D":
        from physics.data import codata
        return si.convert(codata.value("deuteron mass energy equivalent in MeV")[0], "MeV", "eV")
    raise ValueError(f"no nucleus for {isotope!r}")


def reduced_mass(isotope: str) -> float:
    m, big = electron_mass(), nucleus_mass(isotope)
    return m * big / (m + big)


def lens_binding(mu: float, u: float) -> float:
    """the lens's binding mu (1 - sech y) at the speed u = tanh y, written mu u^2/(1 + sqrt(1 - u^2)): the same law,
    with no difference of two numbers near one, so a difference of two levels keeps its digits (run 2708, 2709)"""
    return mu * u * u / (1 + math.sqrt(1 - u * u))


def binding(n: int, j: float, isotope: str) -> float:
    """mu (1 - sech y) = mu u^2/(1 + sqrt(1 - u^2)), eV: the lens's binding of the level (n, j)"""
    from physics.modem.projection import lens
    return lens_binding(reduced_mass(isotope), lens.level_speed(n, j, alpha()))


def energy(n: int, l: int, j: float, isotope: str) -> float:
    """the level's energy less the rest masses, eV: minus the lens's binding plus what the lens leaves out"""
    from physics.observer.atoms import lamb
    return -binding(n, j, isotope) + lamb.level_shift(n, l, j, 1, alpha(), electron_mass(), reduced_mass(isotope),
                                                      NUCLEUS[isotope])


def parse(level: str) -> tuple[tuple[Fraction, int, int, float], ...]:
    """'2S1/2' -> ((1, 2, 0, 0.5),): (weight, n, l, j); a level without j ('4P') is the centroid of its j levels,
    weighted by 2j + 1"""
    m = re.fullmatch(r"(\d+)([A-Z])(?:(\d+)/2)?", level)
    if not m:
        raise ValueError(f"no level {level!r}")
    n, l = int(m.group(1)), LETTERS.index(m.group(2))
    if m.group(3):
        return ((Fraction(1), n, l, int(m.group(3)) / 2),)
    js = [Fraction(2 * l + s, 2) for s in (-1, 1) if 2 * l + s > 0]
    total = sum(2 * j + 1 for j in js)
    return tuple((Fraction(2 * j + 1) / total, n, l, float(j)) for j in js)


def level_energy(level: str, isotope: str, part=energy) -> float:
    """the level's energy, eV (a centroid's weighted over its j levels); part another energy of (n, l, j, isotope),
    e.g. one term of it"""
    return sum(float(w) * part(n, l, j, isotope) for w, n, l, j in parse(level))


def frequency(isotope: str, lower: str, upper: str, part=energy) -> float:
    """nu = [E(upper) - E(lower)]/h on the scale (config hydrogen_scale), kHz; part as in level_energy"""
    from physics.data import codata
    from physics.observer.atoms import lamb
    de = level_energy(upper, isotope, part) - level_energy(lower, isotope, part)
    per_khz = codata.value("Planck constant")[0] * 1e3                       # J per kHz, h exact
    return si.to_si(de, "eV") / per_khz * lamb.rydberg_scale(alpha(), electron_mass())


def observed(t, part=energy) -> float:
    """CODATA's observational equation for a measured row t (physics.data.codata_transitions.Transition), kHz: the
    interval [E(upper) - E(lower)]/h of t's isotope, less t.less's factor times its interval when it has one; part as
    in level_energy"""
    nu = frequency(t.isotope, t.lower, t.upper, part)
    if t.less:
        factor, iso, lo, up = t.less
        nu -= float(factor) * frequency(iso, lo, up, part)
    return nu


# ------------------------------------------------------------------------------------------- the Birge ratio

def birge(z) -> float:
    """R_B = sqrt((1/N) sum z_i^2) of N normalized residuals"""
    z = list(z)
    return math.sqrt(sum(x * x for x in z) / len(z))


def pulls(isotope: str) -> list[tuple[str, float, float]]:
    """(label, package - measured in kHz, pull) of every measured row of an isotope (CODATA 2022, Table XI)"""
    from physics.data import codata_transitions as T
    out = []
    for t in (r for r in T.rows() if r.isotope == isotope):
        d = observed(t) - t.value
        out.append((t.label, d, d / t.uncertainty))
    return out


def birge_lines(isotope: str) -> float:
    """(a) the Birge ratio of the lines as they are, the scale from config hydrogen_scale"""
    return birge(p for *_, p in pulls(isotope))


def _ratio_pull(nu: float, nu_ref: float, value: float, u: float, ref_value: float, ref_u: float) -> float:
    """the pull of the measured ratio value/ref_value against the package's nu/nu_ref, errors propagated,
    sigma_r^2 = (u/ref)^2 + (value ref_u/ref^2)^2; written in differences, d = nu - value, d_ref = nu_ref - ref_value,
    (nu/nu_ref - value/ref) ref = d - nu d_ref/nu_ref, since a ratio near one formed in floating point loses the
    digits the finest rows need (1e-16 of a ratio is 0.4 of 1S-3S's error)"""
    d, d_ref = nu - value, nu_ref - ref_value
    return (d - nu * d_ref / nu_ref) / math.hypot(u, value * ref_u / ref_value)


def shape_pulls(isotope: str) -> list[tuple[str, float]]:
    """(label, pull) of the rows of an isotope as ratios to hydrogen's 1S-2S (REFERENCE): the scale, one factor on
    every level of either isotope, divides out; the reference row itself is left out"""
    from physics.data import codata_transitions as T
    ref = T.row(REFERENCE)
    nu_ref = observed(ref)
    return [(t.label, _ratio_pull(observed(t), nu_ref, t.value, t.uncertainty, ref.value, ref.uncertainty))
            for t in T.rows() if t.isotope == isotope and t.label != REFERENCE]


def birge_shape(isotope: str) -> float:
    """(b) the Birge ratio of the shape: ratios to hydrogen's 1S-2S, fit-free"""
    return birge(p for _, p in shape_pulls(isotope))


def birge_fitted(isotope: str) -> float:
    """the scale fitted out instead: the one factor s minimising sum ((s nu_i - m_i)/sigma_i)^2,
    s = sum nu m/sigma^2 / sum nu^2/sigma^2, and R_B = sqrt(chi^2/(N - 1))"""
    from physics.data import codata_transitions as T
    rows = [(observed(t), t.value, t.uncertainty) for t in T.rows() if t.isotope == isotope]
    s = sum(nu * m / u ** 2 for nu, m, u in rows) / sum(nu * nu / u ** 2 for nu, m, u in rows)
    return math.sqrt(sum(((s * nu - m) / u) ** 2 for nu, m, u in rows) / (len(rows) - 1))


def data_groups() -> list[list[str]]:
    """the rows of Table XI that measure one interval (isotope, levels and the interval taken off alike), in groups"""
    from physics.data import codata_transitions as T
    groups: dict[tuple, list[str]] = {}
    for t in T.rows():
        groups.setdefault((t.isotope, t.lower, t.upper, t.less), []).append(t.label)
    return [g for g in groups.values() if len(g) > 1]


def birge_data() -> float:
    """the data's own Birge ratio, no theory: each group of rows of one interval about its weighted mean,
    R_B = sqrt(sum chi^2/sum (k - 1))"""
    from physics.data import codata_transitions as T
    chi2, dof = 0.0, 0
    for g in data_groups():
        rows = [T.row(k) for k in g]
        w = [1 / t.uncertainty ** 2 for t in rows]
        mean = sum(wi * t.value for wi, t in zip(w, rows)) / sum(w)
        chi2 += sum(((t.value - mean) / t.uncertainty) ** 2 for t in rows)
        dof += len(rows) - 1
    return math.sqrt(chi2 / dof)


def apart_pairs() -> list[tuple[str, str, float]]:
    """pairs of rows of one interval whose one-sigma bands do not overlap, with z = |x - y|/sqrt(u_x^2 + u_y^2)"""
    from physics.data import codata_transitions as T
    out = []
    for g in data_groups():
        rows = [T.row(k) for k in g]
        for i, x in enumerate(rows):
            for y in rows[i + 1:]:
                if abs(x.value - y.value) > x.uncertainty + y.uncertainty:
                    out.append((x.label, y.label, abs(x.value - y.value) / math.hypot(x.uncertainty, y.uncertainty)))
    return out


def birge_pairs() -> float:
    """sqrt of the mean z^2 over the pairs whose bands do not overlap (apart_pairs)"""
    return birge(z for *_, z in apart_pairs())


# ------------------------------------------------------------------------------------------- NIST's 66 rows

def nist_rows() -> list[tuple[str, float, float, float]]:
    """(name, NIST's level, its uncertainty, the package's level) in cm^-1 above the ground, for NIST's levels of
    hydrogen (H I) named by n, l, j and the ionization limit; the package's level E(n, l, j) - E(1S1/2), the limit
    -E(1S1/2), on the scale (config hydrogen_scale)"""
    import re
    from physics.observer.atoms import lamb
    from physics.data import nist
    per_cm = si.convert(1, "eV", "cm^-1") * lamb.rydberg_scale(alpha(), electron_mass())
    ground = energy(1, 0, 0.5, "H")
    out = []
    for r in nist.nist_levels("H I"):
        c, J, v = r["config"], r["J"], r["level"]
        named = re.fullmatch(r"(\d+)([spdfghik])", c)
        if c == "Limit":
            out.append(("limit", v.x, v.s, -ground * per_cm))
        elif named and J and c != "1s" and not math.isnan(v.x) and not math.isnan(v.s):
            n, l, j = int(named.group(1)), "spdfghik".index(named.group(2)), float(Fraction(J))
            out.append((f"{c}{J}", v.x, v.s, (energy(n, l, j, "H") - ground) * per_cm))
    return out


def nist_shape_pulls() -> list[tuple[str, float]]:
    """(name, pull) of NIST's rows as ratios to NIST's 2s1/2 (the measured 1S-2S), errors propagated; 2s1/2 left out"""
    rows = nist_rows()
    _, ref, ref_u, ref_p = next(r for r in rows if r[0] == "2s1/2")
    return [(k, _ratio_pull(p, ref_p, v, u, ref, ref_u)) for k, v, u, p in rows if k != "2s1/2"]


def birge_nist_shape() -> float:
    """(c) the Birge ratio of NIST's rows in the shape form"""
    return birge(p for _, p in nist_shape_pulls())


def order_against_nist() -> tuple[float, int, int]:
    """(d) NIST's rows in NIST's order against the package's: (Spearman's rank correlation, the pairs the package
    puts the other way round, all pairs)"""
    from scipy.stats import spearmanr
    rows = nist_rows()
    ours, theirs = [p for *_, p in rows], [v for _, v, _, _ in rows]
    inverted = sum((theirs[a] - theirs[b]) * (ours[a] - ours[b]) < 0
                   for a in range(len(rows)) for b in range(a + 1, len(rows)))
    return float(spearmanr(theirs, ours)[0]), inverted, len(rows) * (len(rows) - 1) // 2


def digits() -> dict[str, float]:
    """(e) -log10 of the relative deviation |nu^package - nu^measured|/nu^measured: of hydrogen's 1S-2S (REFERENCE),
    the median over hydrogen's rows; and the median relative deviation over NIST's rows ('median NIST')"""
    import statistics
    from physics.data import codata_transitions as T
    rel = {k: abs(d) / T.row(k).value for k, d, _ in pulls("H")}
    nist = [abs(p - v) / v for _, v, _, p in nist_rows()]
    return {"1S-2S": -math.log10(rel[REFERENCE]),
            "median H": statistics.median(-math.log10(x) for x in rel.values()),
            "median NIST": statistics.median(nist)}
