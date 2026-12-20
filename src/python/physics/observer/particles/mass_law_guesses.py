"""Guessing the universal mass law for the particles, and the Higgs from it (run 2583; guessing mode: every candidate
is a guide, every family of candidates is counted with its chance).

The holon's mass law on one vector of the lattice (composites): with the sides (E_e, E_o), E = E_e + E_o an energy and
D = E_e - E_o a momentum,
    m^2 = 4 E_e E_o = E^2 - D^2,   u = D/E.
The W root (15, 15) sets the unit: m_W <-> 30 on the sides. The scale v = (sqrt2 G_F)^(-1/2) comes from CODATA's
Fermi constant; the package's W and Z are m_W^2 = pi alpha_W v^2 with alpha_W = 1/day, m_Z = m_W/cos theta_W with
sin^2 theta_W = 15/64 at the hinge.

1. The Higgs, four families of candidates:
   roots     two Higgs-shaped roots (the neutral L, H_d, and the neutral Lbar, H_u) fused into one vector (the whole
             rule) or taken as free parts, neutral sums only: m_H/m_W = m(pair)/m(W root);
   radial    m_H^2 = 2 lambda v^2 with lambda = f x, x from the structure's vocabulary (the four side products of the
             holon's u, the hinge's weak angle and its two shares, the three couplings at the hinge), f in {1/2, 1, 2};
   sums      sum rules over the bosons and the top (the literature's guides), with the package's W and Z;
   ratios    m_H/m_W, m_H/m_Z, m_H/m_t against the root candidates read on the W root, the Z (W root over the
             hinge's cos) and the top's fused Dirac pair.
   A hit is within ONE_PER_CENT; the chance of a family is the share of the log-domain its windows cover.

2. One law for all: m_i = M g(i) h(i), M one scale fitted on the log-masses (one number), g from i's sides (the fused
   Dirac pair for a fermion, the root or the fused pair for a boson, the fused quark vector for the proton), h the
   Koide ring factor (1 + r sqrt2 cos(delta + 2 pi k/3))^2 for a family member k, its ring mean 1 + r^2 for a single.
   G_FORMS: g = 2 sqrt(E_e E_o) ("mass"), E, |D|, 1. H_RULES: delta = sigma_e sigma_o of the sector's fused pair, r = 1
   ("tick", run 2576); delta = sigma_e sigma_o/3 ("hop"); (delta, r) of the measured triple at one scale ("measured",
   six fitted numbers: the reference for what g alone can do, not a law). Scored by the rms of log10(m/m_measured)
   over e, mu, tau, u, d, s, c, b, t (one scale, the Z mass), W, Z, H, p.

3. Predictions of the best law-like form (tick or hop) for what is not measured: the neutrinos (the ring|L(0) Dirac
   pair fused, by the same rule), the X root.
"""
from __future__ import annotations

import math
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

from physics.math import alphabet
from physics.cache import freeze, tick_cache
from physics.data import codata
from physics.modem import kind as P
from physics.math.alphabet import DALETH
from physics.math.e8 import inner
from physics.modem import projection
from physics.modem.translation import unification
from physics.observer.particles import composites as C
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import masses as Ms
from physics.data import pdg as M
from physics.observer.particles import quark_angle as QA
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = ()

ONE_PER_CENT = 1 / 100                  # a hit is within one per cent (this run's window, written before computing)
HALF = Fraction(1, 2)
GEV = M.TO_MEV["GeV"]
ENTRY_TOL = 10 ** -9
HIGGS_SHAPED = ("L", "Lbar")
W_KIND, X_KIND = "W", "X"
SECTORS = ("leptons", "up", "down")
NEUTRINO_TABLE = "ring|L0"
FAMILY = {"leptons": ("S003", "S004", "S035"), "up": ("Q002", "Q004", "Q007"), "down": ("Q001", "Q003", "Q005")}
SINGLES = {"W": "S043", "Z": "S044", "H": "S126", "p": "S016"}
G_FORMS = ("mass", "E", "D", "one")
H_RULES = ("tick", "hop", "measured")
LAW_LIKE = ("tick", "hop")
RING_MEAN = 1 + 1.0                     # the ring factor's mean over k, 1 + r^2 at r = 1: a single's h


# ------------------------------------------------------------------------------------------------ the scale

def vev() -> float:
    """v = (sqrt2 G_F)^(-1/2) in GeV, G_F from CODATA"""
    return QA.fermi_vev(codata.value("Fermi coupling constant")[0])


def cos_hinge() -> float:
    """cos theta_W at the hinge: sqrt(1 - 15/64) = 7/8"""
    return math.sqrt(1 - unification.hinge_weak_angle())


def package_w() -> float:
    """m_W^2 = g^2 v^2/4 = pi alpha_W v^2, alpha_W = 1/day (GeV)"""
    return vev() * math.sqrt(alphabet.half_turn() * float(projection.weak_coupling()))     # pi, the half turn


def package_z() -> float:
    return package_w() / cos_hinge()


def measured_gev(pid: str) -> float:
    return M.mass(pid).value / GEV


def _sigma_gev(pid: str) -> float:
    m = M.mass(pid)
    return (m.error_positive + m.error_negative) / 2 / GEV


def _m(s) -> float:
    return math.sqrt(C.mass_squared(s))


@tick_cache()
def w_root_mass() -> float:
    (s,) = {C.sides(p.root) for p in dictionary.of(W_KIND)}
    return _m(s)


# ------------------------------------------------------------------------------------------------ 1. the Higgs: roots

@tick_cache()
def higgs_shaped() -> tuple[P.Particle, ...]:
    """the neutral L (H_d) and neutral Lbar (H_u) roots"""
    return tuple(p for p in P.all_particles() if dictionary.name(p) in HIGGS_SHAPED and p.charge == 0)


@tick_cache()
def higgs_pair_census() -> Mapping[tuple, int]:
    """every ordered pair of distinct Higgs-shaped roots: (kinds, <a, b>, fused sides, parts sides) -> count"""
    out = Counter()
    hs = higgs_shaped()
    for a in hs:
        for b in hs:
            if a.root == b.root:
                continue
            whole = C.sides(C.vsum((a.root, b.root)))
            parts = C.add(C.sides(a.root), C.sides(b.root))
            out[(dictionary.name(a), dictionary.name(b), inner(a.root, b.root), whole, parts)] += 1
    return freeze(dict(out))


def root_candidates() -> dict[str, float]:
    """m(pair)/m(W root) for every distinct non-zero fused (whole) and free (parts) pair of Higgs-shaped roots"""
    out = {}
    for (ka, kb, ip, whole, parts) in higgs_pair_census():
        for rule, s in (("whole", whole), ("parts", parts)):
            m = _m(s)
            if m:
                key = f"{rule} {s}"
                out[key] = m / w_root_mass()
    return out


def higgs_pair() -> tuple[int, int]:
    """the fused pair nearest the measured m_H/m_W: two H_d (or two H_u) roots with <a, b> = 1"""
    target = measured_gev(SINGLES["H"]) / measured_gev(SINGLES["W"])
    best = min(root_candidates(), key=lambda k: abs(math.log(root_candidates()[k] / target)))
    for (ka, kb, ip, whole, parts) in higgs_pair_census():
        if f"whole {whole}" == best:
            return whole
    raise ValueError(best)


def higgs_pair_kinds() -> set[tuple]:
    """(kind a, kind b, <a, b>) of the pairs that fuse to the Higgs pair's sides, and their count"""
    hp = higgs_pair()
    return {(ka, kb, ip, n) for (ka, kb, ip, whole, parts), n in higgs_pair_census().items() if whole == hp}


# ------------------------------------------------------------------------------------------------ 1. the Higgs: radial

def vocabulary() -> dict[str, Fraction]:
    """the structure's numbers: the side product sigma_e sigma_o at the holon's four side u, the hinge's weak angle
    and its two shares, the couplings alpha_W, alpha_s, alpha_em at the hinge. The shares are read at |u| = 1/4, the
    hinge's own reading at u = -1/4 mirrored: the smaller, (1 - |u|)/2, is omega at the hinge, the larger, (1 + |u|)/2,
    is alpha at the hinge (at u = -1/4 alpha = 5/8, omega = 3/8)."""
    out = {f"sigma_e sigma_o({u})": QA.side_product(u) for u in QA.holon_u_values()}
    from physics.observer.matter.thermo.modem_information import HINGE_U   # read when called, not while importing
    hinge_u = HINGE_U
    small, large = projection.alpha_omega_from_u(abs(hinge_u))      # the hinge's typed u, read at |u| = 1/4
    out.update({"sin2 theta_W hinge": unification.hinge_weak_angle(), "omega at the hinge": small,
                "alpha at the hinge": large, "alpha_W": projection.weak_coupling(),
                "alpha_s": projection.strong_coupling(), "alpha_em": projection.fine_structure(hinge_u)})
    return out


def radial_candidates() -> dict[str, float]:
    """m_H = v sqrt(2 lambda), lambda = f x, f in {1/2, 1, 2}"""
    out = {}
    for name, x in vocabulary().items():
        for f in (HALF, Fraction(1), Fraction(2)):
            out[f"lambda = {f} {name}"] = vev() * math.sqrt(2 * float(f * x))
    return out


def measured_lambda() -> float:
    return measured_gev(SINGLES["H"]) ** 2 / (2 * vev() ** 2)


# ------------------------------------------------------------------------------------------------ 1. the Higgs: sums

def sum_rule_candidates() -> dict[str, float]:
    """m_H from sum rules, the package's W and Z: bosons = v^2/2 (the same as bosons + top = v^2 with the top's
    Yukawa 1, m_t = v/sqrt2); bosons + top = v^2 with the measured top; Veltman's supertrace
    3 m_H^2 + 6 m_W^2 + 3 m_Z^2 = 12 m_t^2 (measured top). With the measured W and Z beside them as a check."""
    v, w, z, t = vev(), package_w(), package_z(), measured_gev("Q007")
    wm, zm = measured_gev(SINGLES["W"]), measured_gev(SINGLES["Z"])
    root = lambda x: math.sqrt(x) if x > 0 else float("nan")
    return {
        "bosons: W^2 + Z^2 + H^2 = v^2/2": root(v * v / 2 - w * w - z * z),
        "with the top: W^2 + Z^2 + H^2 + t^2 = v^2": root(v * v - w * w - z * z - t * t),
        "Veltman: H^2 = 4 t^2 - 2 W^2 - Z^2": root(4 * t * t - 2 * w * w - z * z),
        "bosons, measured W and Z": root(v * v / 2 - wm * wm - zm * zm),
    }


def boson_share_of_roots() -> dict[str, Fraction]:
    """the shares of the 240 roots held by the gauge kinds (W, gluon, X) and by the Higgs-shaped roots: can a root
    count give the sum rule's half?"""
    ps = P.all_particles()
    n = len(ps)
    gauge = sum(1 for p in ps if dictionary.name(p) in (W_KIND, "gluon", X_KIND))
    higgs = len(higgs_shaped())
    doublets = sum(1 for p in ps if dictionary.name(p) in HIGGS_SHAPED)
    return {"gauge": Fraction(gauge, n), "neutral Higgs-shaped": Fraction(higgs, n),
            "doublets L, Lbar": Fraction(doublets, n), "W of the gauge": Fraction(len(dictionary.of(W_KIND)), gauge)}


# ------------------------------------------------------------------------------------------------ 1. the Higgs: ratios

@tick_cache()
def fused_pair_sides(sector: str) -> tuple[int, int]:
    """the one pair of sides of the sector's joined Dirac pairs, fused (run 2576), larger side first"""
    if sector == "neutrinos":
        pairs = neutrino_joined_pairs()
    else:
        pairs = HP.joined_pairs(sector)
    (s,) = {tuple(sorted(C.sides(C.vsum(p)), reverse=True)) for p in pairs}
    return s


def ratio_candidates() -> dict[tuple[str, str], float]:
    """(root candidate, reference) -> m(pair)/m(reference), reference the W root, the Z (W root over cos_hinge) and
    the top's fused Dirac pair"""
    refs = {"W": w_root_mass(), "Z": w_root_mass() / cos_hinge(), "t": _m(fused_pair_sides("up"))}
    out = {}
    for k, r in root_candidates().items():
        for ref, m in refs.items():
            out[k, ref] = r * w_root_mass() / m
    return out


def measured_ratios() -> dict[str, float]:
    h = measured_gev(SINGLES["H"])
    return {"W": h / measured_gev(SINGLES["W"]), "Z": h / measured_gev(SINGLES["Z"]), "t": h / measured_gev("Q007")}


# ------------------------------------------------------------------------------------------------ 1. scores and chances

def _cover_log(values, rel: float, lo: float, hi: float) -> float:
    """share of [ln lo, ln hi] covered by the windows value (1 +- rel)"""
    iv = sorted((max(math.log(lo), math.log(v) - rel), min(math.log(hi), math.log(v) + rel)) for v in values if v > 0)
    total, end = 0.0, math.log(lo)
    for a, b in iv:
        a = max(a, end)
        if b > a:
            total += b - a
            end = b
    return total / (math.log(hi) - math.log(lo))


def score(values: dict, target: float, rel: float = ONE_PER_CENT) -> dict:
    """each candidate against the target: rel = value/target - 1; hits within rel; chance = share of the log-domain
    [min, max] of the candidates (widened to hold the target) covered by their windows"""
    vals = {k: v for k, v in values.items() if v == v and v > 0}
    lo, hi = min([*vals.values(), target]), max([*vals.values(), target])
    out = {k: v / target - 1 for k, v in vals.items()}
    best = min(out, key=lambda k: abs(out[k]))
    return {"rel": out, "hits": sorted(k for k, r in out.items() if abs(r) <= rel), "best": best,
            "best_rel": out[best], "count": len(vals), "chance": _cover_log(vals.values(), rel, lo, hi)}


def higgs_table() -> dict[str, dict]:
    """the four families scored: roots (as m_H/m_W), radial and sums (as m_H in GeV), ratios (each reference)"""
    mr = measured_ratios()
    out = {"roots": score(root_candidates(), mr["W"]),
           "radial": score(radial_candidates(), measured_gev(SINGLES["H"])),
           "sums": score(sum_rule_candidates(), measured_gev(SINGLES["H"]))}
    rc = ratio_candidates()
    for ref in ("W", "Z", "t"):
        out[f"ratios m_H/m_{ref}"] = score({k[0]: v for k, v in rc.items() if k[1] == ref}, mr[ref])
    return out


def higgs_from_pair() -> dict[str, float]:
    """m_H = m(Higgs pair)/m(W root) times the W: the measured W and the package's W (GeV); pulls in the Higgs error"""
    r = _m(higgs_pair()) / w_root_mass()
    h, sh = measured_gev(SINGLES["H"]), _sigma_gev(SINGLES["H"])
    out = {"ratio": r, "ratio_squared": r * r}
    for name, w in (("measured W", measured_gev(SINGLES["W"])), ("package W", package_w())):
        out[name] = r * w
        out[name + " rel"] = r * w / h - 1
        out[name + " pull"] = (r * w - h) / sh
    return out


# ------------------------------------------------------------------------------------------------ 2. one law for all

def neutrino_joined_pairs() -> frozenset:
    """the (L(0) root, ring root) pairs the lifted day's Dirac block ring|L(0) joins (as hand_pairing's sectors)"""
    rows, cols = Ms.mass_tables()[NEUTRINO_TABLE]
    B = Ms.block(HP._day(), rows, cols)
    return frozenset((a.root, b.root) for i, b in enumerate(rows) for j, a in enumerate(cols)
                     if abs(float(B[i, j])) > ENTRY_TOL)


def _u(s) -> Fraction:
    return abs(Fraction(s[0] - s[1], s[0] + s[1]))


def g_of(s, form: str) -> float:
    E, D = C.energy_momentum(s)
    return {"mass": _m(s), "E": float(E), "D": float(abs(D)), "one": 1.0}[form]


def ring_factors(delta: float, r: float) -> list[float]:
    """(1 + r sqrt2 cos(delta + 2 pi k/3))^2, lightest first"""
    return sorted(x * x for x in QA.koide_sqrt(1, r, delta))


def sector_rule(sector: str, rule: str) -> tuple[float, float]:
    """(delta, r) of a sector under a rule"""
    if rule in LAW_LIKE:
        d = QA.side_product(_u(fused_pair_sides(sector)))
        return float(d / QA.HOPS_A_TICK if (rule == "hop" and sector in ("up", "down")) else d), 1.0
    t = QA.triple(sector, "quoted" if sector == "leptons" else "common")
    return t.delta, t.r


@lru_cache(maxsize=1)
def measured_masses() -> Mapping[str, float]:
    """GeV: leptons pole, quarks run to the Z mass (quark_angle), W, Z, H, proton"""
    run = QA.common_scale_masses()
    out = {}
    for sector, ids in FAMILY.items():
        for pid in ids:
            out[pid] = (run[QA.QUARK[pid]] if pid in QA.QUARK else M.mass(pid).value) / GEV
    for name, pid in SINGLES.items():
        out[name] = M.mass(pid).value / GEV
    return freeze(out)


def _single_sides() -> dict[str, tuple[int, int]]:
    (w,) = {C.sides(p.root) for p in dictionary.of(W_KIND)}
    return {"W": w, "Z": w, "H": higgs_pair(), "p": C.composite_sides("p", "whole", "left")}


def model_shape(form: str, rule: str) -> dict[str, float]:
    """g h of every particle (M left out)"""
    out = {}
    for sector, ids in FAMILY.items():
        d, r = sector_rule(sector, rule)
        g = g_of(fused_pair_sides(sector), form)
        for pid, h in zip(ids, ring_factors(d, r)):
            out[pid] = g * h
    for name, s in _single_sides().items():
        g = g_of(s, form) / (cos_hinge() if name == "Z" else 1)
        out[name] = g * RING_MEAN
    return out


def uniform_form(form: str, rule: str) -> dict:
    """M fitted on the log-masses; rms of log10(model/measured); the particles the form makes massless"""
    shape, meas = model_shape(form, rule), measured_masses()
    live = [k for k in meas if shape[k] > 0]
    log_m = sum(math.log(meas[k] / shape[k]) for k in live) / len(live)
    scale = math.exp(log_m)
    res = {k: math.log10(scale * shape[k] / meas[k]) for k in live}
    rms = math.sqrt(sum(x * x for x in res.values()) / len(res))
    return {"M": scale, "M_over_v": scale / vev(), "rms": rms, "residuals": res,
            "massless": sorted(k for k in meas if shape[k] == 0), "worst": max(res, key=lambda k: abs(res[k]))}


def all_forms() -> dict[tuple[str, str], dict]:
    return {(f, r): uniform_form(f, r) for f in G_FORMS for r in H_RULES}


def best_form(rules=LAW_LIKE) -> tuple[str, str]:
    """the law-like form with the smallest rms among those that leave nothing massless"""
    forms = {k: v for k, v in all_forms().items() if k[1] in rules and not v["massless"]}
    return min(forms, key=lambda k: forms[k]["rms"])


# ------------------------------------------------------------------------------------------------ 3. predictions

def neutrino_prediction(form: str | None = None, rule: str | None = None) -> dict:
    """the best law-like form on the neutrinos' fused Dirac pair: the three masses (eV), the ratio of the splittings
    against the measured (normal ordering), and the masses with the scale set by the measured Delta m^2_31 instead"""
    form, rule = (form, rule) if form else best_form()
    s = fused_pair_sides("neutrinos")
    d = float(QA.side_product(_u(s)))
    hs = ring_factors(d, 1.0)
    fit = uniform_form(form, rule)
    ev = GEV * M.TO_MEV["MeV"] / M.TO_MEV["eV"]
    masses = [fit["M"] * g_of(s, form) * h * ev for h in hs]
    pm = M.pmns("normal")
    m21, m32 = pm["dm2_21"].value, pm["dm2_32"].value
    dm31_meas = m21 + abs(m32)
    split = lambda ms: (ms[1] ** 2 - ms[0] ** 2) / (ms[2] ** 2 - ms[0] ** 2)
    k = math.sqrt(dm31_meas / (hs[2] ** 2 - hs[0] ** 2))
    scaled = [k * h for h in hs]
    return {"sides": s, "u": _u(s), "delta": d, "dirac_masses_eV": masses, "sum_dirac_eV": sum(masses),
            "beta_limit_eV": M.value("S066MAE").value,
            "split_ratio": split(hs), "split_ratio_measured": m21 / dm31_meas,
            "masses_from_dm31_eV": scaled, "sum_from_dm31_eV": sum(scaled)}


def x_prediction(form: str | None = None, rule: str | None = None) -> dict:
    """the X root (10, 5) on the best form (its ring mean, like the W), on the sides read against the W, and the
    package's own X mass where alpha_2 = alpha_3 meet (GeV)"""
    form, rule = (form, rule) if form else best_form()
    (s,) = {tuple(sorted(C.sides(p.root), reverse=True)) for p in dictionary.of(X_KIND)}
    fit = uniform_form(form, rule)
    return {"sides": s, "form_GeV": fit["M"] * g_of(s, form) * (1 + 1.0),
            "on_W_GeV": _m(s) / w_root_mass() * measured_gev(SINGLES["W"]),
            "meeting_23_GeV": unification.mass_at(unification.meeting(2, 3), measured_gev(SINGLES["Z"])),
            "meeting_12_GeV": unification.mass_at(unification.meeting(1, 2), measured_gev(SINGLES["Z"]))}


def count() -> dict[str, int]:
    """the number of candidates tried in each family"""
    t = higgs_table()
    return {k: v["count"] for k, v in t.items()} | {"uniform forms": len(G_FORMS) * len(H_RULES)}
