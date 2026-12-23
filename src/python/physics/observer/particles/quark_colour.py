"""The gluons put in, two ways, on the quarks' Koide angle (run 2579; exploring: a crossing at a scale no law names is a
guide).

The angle against the scale. Koide's form sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)) (observer.particles.quark_angle)
gives r and delta from the ratios of the three masses only: m -> lambda m moves A by sqrt(lambda) and leaves r and
delta. QCD's running of a quark mass is the same for every flavour,

    d ln m_q / d ln mu = -gamma_m(alpha_s),   gamma_m = gamma0 alpha_s/(4 pi) + ...,   gamma0 = 6 C_F,

so with all six run to one scale mu (convention "common") delta(mu) and r(mu) are one pair of numbers at every mu.
The angle moves with the scale only where a heavy quark is held at its own mass below it (convention "decoupled":
u, d, s run from 2 GeV to mu; c, b, t at m_q(max(mu, m_q(m_q)))), and that motion ends at the heaviest's own mass.
The running is the package's one loop (observer.particles.quark_angle: b0 = 11 - (2/3) n_f counted on E8's gluon roots,
C_F = (N^2 - 1)/(2N), the top's direct mass taken to m_t(m_t) = M/(1 + C_F alpha_s/pi)), anchored at
the measured alpha_s(m_Z) (PDG, quark_angle.inverse_alpha_s_anchor, since run 2935). The package's own alpha_s,
strong_per_day/day where config "strong_reading" says, is strong_anchor, a prediction.

The package's own scales: the Z mass (where its couplings are read), the thresholds m_c, m_b, m_t(m_t), the three
meetings of the couplings run from the hinge (modem.translation.unification) and the Planck mass (CODATA). A crossing of a target
angle is stated with the package scale nearest to it and its distance in e-folds, ln(mu/scale).

Colour. The Dirac table's angle of a sector (observer.particles.hand_pairing: the joined pair fused, delta = sigma_e sigma_o at
|u| = 5/47 up, 1/51 down) and the colour-summed pair's (15/61, 3/73), times a colour factor: every ratio below one of
SU(3)'s invariants 1, T_F = 1/2, C_F, C_A = N, d_A = N^2 - 1 (N the colours, N^2 - 1 the gluon roots plus the colour
rank), all of them, counted. Compared at the quoted scales, at one scale and with c and b at their one-loop pole masses,
in a window of the larger of n_sigma PDG errors and the scheme spread (quoted minus one scale).

What the running would need: the factor k on m_2/m_3 (the heaviest divided by k at one scale) that brings a branch's
angle to its sector's Dirac-table angle; the flavour-blind running gives k = 1 exactly.
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache, freeze, TICK_SETTINGS, setting_cache
from physics.data import codata
from physics.math.alphabet import DALETH
from physics.modem.translation import unification as U
from physics.modem.kind import COLOUR
from physics.observer.dictionary import of
from physics.observer.particles import hand_pairing as H
from physics.data import pdg as M
from physics.observer.particles import quark_angle as K

BORROWED_LAWS: tuple[str, ...] = ("one_loop_running", "quark_mass_running", "pole_mass_step")

BRANCHES = {"up": "up", "minus_up": "up", "down": "down", "minus_down": "down"}   # branch -> its Dirac table
CONVENTIONS = ("common", "decoupled")
SCHEMES = ("quoted", "common", "pole")
HEAVY = ("c", "b", "t")
LIGHT = ("u", "d", "s")
READ_AT = {"m_Z": "S044"}                                       # config "strong_reading" -> the PDG id of the scale
PLANCK = "Planck mass energy equivalent in GeV"
MEETINGS = ((1, 2), (1, 3), (2, 3))


# ------------------------------------------------------------------------------------------------ the running

def strong_anchor() -> tuple[float, Fraction]:
    """(scale in MeV, 1/alpha_s there): the package's alpha_s = strong_per_day/day, read where config says"""
    return M.mass(READ_AT[config.get("strong_reading")]).value, Fraction(DALETH, config.get("strong_per_day"))


def _pdg() -> dict[str, float]:
    return {q: M.mass(pid).value for pid, q in K.QUARK.items()}


def thresholds() -> tuple[float, float, float]:
    """where n_f steps (as observer.particles.quark_angle): m_c(m_c), m_b(m_b) and the top's direct mass"""
    q = _pdg()
    return q["c"], q["b"], q["t"]


def _alpha_s(mu: float) -> float:
    return 1 / K.inverse_alpha_s(mu, thresholds())


@alphabet.turn_cache(maxsize=1)
def own_masses() -> Mapping[str, tuple[float, float]]:
    """q -> (MS-bar mass, the scale it is quoted at), MeV: u, d, s at 2 GeV; c and b at themselves; the top's direct
    mass taken as its pole mass M and stepped to m_t(m_t) = M/(1 + C_F alpha_s(M)/pi)"""
    q = _pdg()
    cf = float(K.casimir_fundamental())
    mt = q["t"] / (1 + cf * _alpha_s(q["t"]) / alphabet.half_turn())     # pi, the half turn
    out = {x: (q[x], K.LIGHT_SCALE) for x in LIGHT}
    out.update({x: (q[x], q[x]) for x in ("c", "b")})
    out["t"] = (mt, mt)
    return freeze(out)


def masses_at(mu: float, convention: str = "common") -> dict[str, float]:
    """the six MS-bar masses at the scale mu (MeV): all six run to mu ("common"), or each heavy quark held at its own
    mass below it ("decoupled")"""
    if convention == "common":
        return K.common_scale_masses(mu)
    assert convention == "decoupled", convention
    out = {}
    for q, (m, at) in own_masses().items():
        held = q in HEAVY and mu < at
        out[q] = m if held else K.run_mass(m, at, mu, thresholds())
    return out


def branch_angle(branch: str, masses: dict[str, float]) -> tuple[float, float]:
    """(r, delta) of a branch's triple (the lightest's root negative on a minus branch)"""
    ids, signs = K.TRIPLES[branch], K.SIGNS.get(branch, (1, 1, 1))
    _, r, d = K.koide_parameters([s * math.sqrt(masses[K.QUARK[pid]]) for s, pid in zip(signs, ids)])
    return r, d


def angle_at(branch: str, mu: float, convention: str = "common") -> tuple[float, float]:
    """(r, delta) of a branch at the scale mu"""
    return branch_angle(branch, masses_at(mu, convention))


@disk_cache
def package_scales() -> Mapping[str, float]:
    """the scales the package names (MeV), lowest first"""
    mz = M.mass("S044").value
    own = own_masses()
    s = {"m_c": own["c"][1], "m_b": own["b"][1], "m_Z": mz, "m_t(m_t)": own["t"][1]}
    s.update({f"alpha_{i} = alpha_{j}": U.mass_at(U.meeting(i, j), mz) for i, j in MEETINGS})
    s["Planck"] = codata.value(PLANCK)[0] * M.TO_MEV["GeV"]
    return freeze(dict(sorted(s.items(), key=lambda kv: kv[1])))


def scale_grid(n_points: int = 400) -> list[float]:
    """log-spaced scales from 2 GeV to the Planck mass, with every package scale in it"""
    lo, hi = math.log(K.LIGHT_SCALE), math.log(package_scales()["Planck"])
    grid = {math.exp(lo + (hi - lo) * i / (n_points - 1)) for i in range(n_points)}
    return sorted(grid | {mu for mu in package_scales().values() if mu >= K.LIGHT_SCALE})


def curve(branch: str, convention: str = "common", n_points: int = 400) -> list[tuple[float, float, float]]:
    """(mu, r(mu), delta(mu)) over the grid"""
    return [(mu, *angle_at(branch, mu, convention)) for mu in scale_grid(n_points)]


def nearest_package_scale(mu: float) -> tuple[str, float]:
    """(name, ln(mu/scale)) of the package scale nearest to mu in e-folds"""
    name = min(package_scales(), key=lambda n: abs(math.log(mu / package_scales()[n])))
    return name, math.log(mu / package_scales()[name])


def crossings(branch: str, convention: str, target: float, n_points: int = 400,
              iters: int = 60) -> list[tuple[float, str, float]]:
    """every scale where delta(mu) = target: (mu, nearest package scale, e-folds from it), by bisection on ln mu"""
    pts = curve(branch, convention, n_points)
    out = []
    for (a, _, da), (b, _, db) in zip(pts, pts[1:]):
        if (da - target) * (db - target) > 0 or da == db:
            continue
        lo, hi = math.log(a), math.log(b)
        f = lambda x: angle_at(branch, math.exp(x), convention)[1] - target
        for _ in range(iters):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(lo) * f(mid) > 0 else (lo, mid)
        mu = math.exp((lo + hi) / 2)
        out.append((mu, *nearest_package_scale(mu)))
    return out


def targets(sector: str) -> dict[str, Fraction]:
    """the angles the running is asked to reach: the sector's Dirac-table angle, its colour-summed angle, a quarter
    (u = 0), the leptons' (the Dirac table's 2/9) and the floor of any fused pair of roots"""
    (rule,) = H.rule_delta(sector)
    (cs,) = H.colour_sum_u(sector)
    (lep,) = H.rule_delta("leptons")
    return {"Dirac table": rule, "colour sum": K.side_product(cs), "a quarter": K.side_product(Fraction(0)),
            "leptons": lep, "floor": K.side_product(H.largest_pair_u())}


@disk_cache
def run_verdict(n_points: int = 400) -> Mapping[tuple[str, str, str], tuple]:
    """(branch, convention, target) -> its crossings from 2 GeV to the Planck mass"""
    return freeze({(branch, conv, name): crossings(branch, conv, float(t), n_points)
                   for branch, sector in BRANCHES.items() for conv in CONVENTIONS for name, t in targets(sector).items()})


def one_loop_spread(branch: str) -> float:
    """the largest move of the one-scale angle when every conversion to one scale (from the PDG's mass to its value at
    m_Z) is scaled in the logarithm by (1 +- a), a = alpha_s(2 GeV)/pi: the size of the next loop"""
    q = _pdg()
    run = masses_at(M.mass("S044").value, "common")
    d0 = branch_angle(branch, run)[1]
    a = _alpha_s(K.LIGHT_SCALE) / alphabet.half_turn()
    moves = []
    for sign in (1, -1):
        ms = {x: q[x] * (run[x] / q[x]) ** (1 + sign * a) for x in q}
        moves.append(abs(branch_angle(branch, ms)[1] - d0))
    return max(moves)


def scaled_heaviest(branch: str, k: float) -> dict[str, float]:
    """the one-scale masses with the branch's heaviest divided by k (m_2/m_3 times k)"""
    ms = masses_at(M.mass("S044").value, "common")
    heaviest = K.QUARK[K.TRIPLES[branch][-1]]
    return dict(ms, **{heaviest: ms[heaviest] / k})


def needed_factor(branch: str, iters: int = 200) -> float:
    """the factor k on m_2/m_3 that brings the one-scale angle to the sector's Dirac-table angle (bisection on ln k
    between 1 and the heaviest falling to the middle mass)"""
    target = float(targets(BRANCHES[branch])["Dirac table"])
    ms = masses_at(M.mass("S044").value, "common")
    ids = K.TRIPLES[branch]
    hi_k = ms[K.QUARK[ids[-1]]] / ms[K.QUARK[ids[1]]]
    f = lambda x: branch_angle(branch, scaled_heaviest(branch, math.exp(x)))[1] - target
    lo, hi = 0.0, math.log(hi_k)
    assert f(lo) < 0 < f(hi), (branch, f(lo), f(hi))
    for _ in range(iters):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return math.exp((lo + hi) / 2)


# ------------------------------------------------------------------------------------------------ the schemes

def pole_masses() -> dict[str, float]:
    """c and b at their one-loop pole masses M = m(m)(1 + C_F alpha_s(m)/pi); the top's direct mass; u, d, s at 2 GeV"""
    q = _pdg()
    cf = float(K.casimir_fundamental())
    half = alphabet.half_turn()                          # pi, the half turn
    return dict(q, **{x: q[x] * (1 + cf * _alpha_s(q[x]) / half) for x in ("c", "b")})


def pole_spread(branch: str) -> float:
    """the largest move of the pole-scheme angle when the pole step's C_F alpha_s/pi is scaled by (1 +- alpha_s/pi)
    at each mass: the size of the next loop"""
    q = _pdg()
    cf = float(K.casimir_fundamental())
    d0 = scheme_angle(branch, "pole")[1]
    half = alphabet.half_turn()                          # pi, the half turn
    moves = []
    for sign in (1, -1):
        ms = dict(q, **{x: q[x] * (1 + cf * _alpha_s(q[x]) / half * (1 + sign * _alpha_s(q[x]) / half))
                        for x in ("c", "b")})
        moves.append(abs(branch_angle(branch, ms)[1] - d0))
    return max(moves)


def next_loop(branch: str, scheme: str) -> float:
    """the next loop's size on the angle: none for the quoted masses, the one-scale and the pole spreads"""
    return {"quoted": lambda b: 0.0, "common": one_loop_spread, "pole": pole_spread}[scheme](branch)


def scheme_angle(branch: str, scheme: str) -> tuple[float, float]:
    """(r, delta) at the quoted scales, at one scale, or with the pole masses of c and b"""
    ms = {"quoted": _pdg, "pole": pole_masses, "common": lambda: masses_at(M.mass("S044").value, "common")}[scheme]()
    return branch_angle(branch, ms)


# ------------------------------------------------------------------------------------------------ colour

def colour_invariants() -> dict[str, Fraction]:
    """SU(3)'s invariants counted on E8's roots: 1, T_F = N C_F / d_A, C_F = (N^2 - 1)/(2N), C_A = N, d_A = N^2 - 1"""
    n = len(COLOUR)
    c_f = K.casimir_fundamental()
    d_a = Fraction(len(of("gluon")) + n - 1)
    t_f = Fraction(n) * c_f / d_a
    return {"1": Fraction(n, n), "T_F": t_f, "C_F": c_f, "C_A": Fraction(n), "d_A": d_a}


def colour_factors() -> dict[str, Fraction]:
    """every ratio below one of two invariants, each value once (named by its first pair)"""
    inv = colour_invariants()
    out: dict[str, Fraction] = {}
    for a, x in inv.items():
        for b, y in inv.items():
            v = x / y
            if v < 1 and v not in out.values():
                out[f"{a}/{b}"] = v
    return out


def colour_candidates(sector: str) -> dict[str, Fraction]:
    """the Dirac-table angle and the colour-summed angle of the sector, each times every colour factor"""
    t = targets(sector)
    return {f"{f} x {base}": t[base] * v for base in ("Dirac table", "colour sum") for f, v in colour_factors().items()}


@setting_cache(*TICK_SETTINGS, "turn", maxsize=None)
def _colour_verdict(n_sigma: float = 2) -> Mapping[tuple[str, str], Mapping]:
    """(branch, scheme) -> delta, its window, the candidates inside it, the nearest, and the chance (the share of
    [0, pi/3] the candidates' windows cover); the same in the narrow window, the larger of n_sigma PDG errors and the
    next loop's size in that scheme"""
    sixth = alphabet.turn() / 6                          # [0, pi/3], a sixth of the turn
    out = {}
    for branch, sector in BRANCHES.items():
        cand = {k: float(v) for k, v in colour_candidates(sector).items()}
        err = K.triple(branch, "quoted").delta_err
        window = max(n_sigma * err, H.scheme_spread(branch)[0])
        for scheme in SCHEMES:
            d = scheme_angle(branch, scheme)[1]
            narrow = max(n_sigma * err, next_loop(branch, scheme))
            near = min(cand, key=lambda k: abs(cand[k] - d))
            out[branch, scheme] = {
                "delta": d, "window": window, "narrow": narrow,
                "hits": sorted(k for k, v in cand.items() if abs(v - d) <= window),
                "narrow_hits": sorted(k for k, v in cand.items() if abs(v - d) <= narrow),
                "nearest": (near, (d - cand[near]) / window, (d - cand[near]) / err),
                "chance": K._cover(cand.values(), window, 0, sixth),
                "narrow_chance": K._cover(cand.values(), narrow, 0, sixth),
            }
    return freeze(out)


def colour_verdict(n_sigma: float = 2) -> dict[tuple[str, str], dict]:
    """(branch, scheme) -> delta, its window, the candidates inside it, the nearest, and the chance (the share of
    [0, pi/3] the candidates' windows cover); the same in the narrow window, the larger of n_sigma PDG errors and the
    next loop's size in that scheme"""
    return {
        k: {**v, "hits": list(v["hits"]), "narrow_hits": list(v["narrow_hits"])}
        for k, v in _colour_verdict(n_sigma).items()
    }


def colour_count(n_sigma: float = 2) -> dict[str, float]:
    """entries, candidates per sector, hits (candidates inside a window), entries with a hit, and the entries with a
    hit chance gives (the sum of the entries' chances), in the wide and the narrow window"""
    v = colour_verdict(n_sigma)
    return {"entries": len(v), "candidates": len(colour_candidates("up")),
            "hits": sum(len(e["hits"]) for e in v.values()),
            "entries_hit": sum(1 for e in v.values() if e["hits"]), "expected": sum(e["chance"] for e in v.values()),
            "narrow_hits": sum(len(e["narrow_hits"]) for e in v.values()),
            "narrow_entries_hit": sum(1 for e in v.values() if e["narrow_hits"]),
            "narrow_expected": sum(e["narrow_chance"] for e in v.values())}


def shared_factor(n_sigma: float = 2) -> dict[str, list[str]]:
    """for each scheme, the colour factors that hit an up branch and a down branch at once (wide window)"""
    v = colour_verdict(n_sigma)
    fac = lambda key: {h.split(" x ")[0] for h in v[key]["hits"]}
    return {s: sorted((fac(("up", s)) | fac(("minus_up", s))) & (fac(("down", s)) | fac(("minus_down", s))))
            for s in SCHEMES}
