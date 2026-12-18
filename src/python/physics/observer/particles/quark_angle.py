"""Koide's angle for the quarks, against the holon's ladder of u (run 2570; exploring: a candidate that hits is a guide).

The form. Three masses of one kind, read as
    sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)),   k = 0, 1, 2,
    Q = sum m / (sum sqrt m)^2 = (1 + r^2)/3,
so r = 1 is Koide's Q = 2/3 and r^2 = 2p with p the hop share of three events of two (CRY-725, Q = (1 + 2p)/3).
With F = sum_k sqrt(m_k) e^(-2 pi i k/3): A = (sum sqrt m)/3, r sqrt2 = 2|F|/(3A), delta = arg F folded into
[0, pi/3] (the heaviest at k = 0; a relabelling turns delta by 2 pi/3, a reflection flips its sign).

The holon's ladder. Each root a of E8 has two sides, the squared bits of its day on even and odd ticks (E_e, E_o)
(modem.screen.reflect.sides), and u = (E_e - E_o)/(E_e + E_o). Over the 240 roots |u| takes the values 0, 1/19, 1/5, 1/3,
and the side product at u is sigma_e sigma_o = (1 - u^2)/4, with sigma_e, sigma_o = (1 +- u)/2 the side shares
(side_product): 1/4, 90/361, 6/25, 2/9. It reads the sides, not the ticks: the tick shares alpha, omega of a root
give another product (tests/modem/demodulation/test_two_pairs.py).
The leptons' delta is 2/9, at u = 1/3. A law of the package picks u by kind: every root of a kind has the same
sides up to their exchange (u_by_kind): the quark doublet Q at 1/19, the lepton doublet L at 1/5, the leptoquark
gauge roots X at 1/3, all singlets, gluons, W and ring roots at 0. So the lepton doublet's own u gives 6/25, and the
2/9 that the leptons carry is the X's (kind_law_delta).

The candidates (counted): delta in {sigma_e sigma_o(u)/3, sigma_e sigma_o(u), 3 sigma_e sigma_o(u)} for the four u (the hop, the
tick and the ring of nine of CRY-1171: three hops a tick), 12 values; r^2 = 2p with p = (1 +- u)/2, a hop share equal
to one of the holon's shares (a guess, CRY-725 has p = 1/2 for the leptons), 7 values. A hit is a value within
n_sigma errors; its chance is the share of the domain (delta in [0, pi/3], r in [0, sqrt2]) the windows cover.

The scales. Measured masses come from data.pdg (PDG): e, mu, tau pole; u, d, s MS-bar at 2 GeV; c at
m_c(m_c), b at m_b(m_b), MS-bar; t from direct measurements (taken as the pole mass). The quarks are also run to one
scale at one loop: 1/alpha_s runs with b0 = 11 - (2/3) n_f counted on E8's gluon roots as in modem.translation.screening
(strong_b0, the spin law of config "spin_screening_law"), and m(mu) with the borrowed one-loop law
    m(mu_2)/m(mu_1) = (alpha_s(mu_2)/alpha_s(mu_1))^(gamma0/(2 b0)),  gamma0 = 6 C_F,
C_F = (N^2 - 1)/(2N) with N^2 - 1 the gluon roots plus the colour rank; the top's pole mass is taken to m_t(m_t) by
the borrowed one-loop step m(m) = M/(1 + C_F alpha_s/pi). The flavour-blind running scales all six by one factor
between any two scales, so the ratios at "one scale" do not depend on which scale. The anchor is the package's
alpha_s = strong_per_day/day = 1/10 (config), read at the Z mass: where the package reads its alpha_s is open
(CRY-NEW-180), so this is the run's choice. The PDG table holds no alpha_s.

The module stands on the machine's side (physics.math.kind): it reads the roots, their labels, the sides, the PDG
table and config only. The comparison with modem.translation.screening is in its test.
"""
from __future__ import annotations

import cmath
import math
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Callable

from physics.math import alphabet
from physics import config
from physics.math.alphabet import DALETH
from physics.cache import freeze, tick_cache
from physics.modem.screen import reflect
from physics.modem.kind import COLOUR, all_particles
from physics.observer.dictionary import of
from physics.data import pdg as M
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = ("spin_screening_law", "one_loop_running", "quark_mass_running", "pole_mass_step")

# ------------------------------------------------------------------------------------------------ the triples

TRIPLES: dict[str, tuple[str, str, str]] = {
    "leptons": ("S003", "S004", "S035"),
    "up": ("Q002", "Q004", "Q007"),
    "down": ("Q001", "Q003", "Q005"),
    "minus_up": ("Q002", "Q004", "Q007"),                       # the lightest root taken negative: the second branch
    "minus_down": ("Q001", "Q003", "Q005"),
    "strange_charm_bottom": ("Q003", "Q004", "Q005"),           # the literature's waterfall triples
    "minus_strange_charm_bottom": ("Q003", "Q004", "Q005"),     # the same, the strange root taken negative
    "charm_bottom_top": ("Q004", "Q005", "Q007"),
}
SIGNS: dict[str, tuple[int, int, int]] = {name: (-1, 1, 1) for name in ("minus_up", "minus_down",
                                                                        "minus_strange_charm_bottom")}
SCHEME: dict[str, str] = {
    "S003": "pole", "S004": "pole", "S035": "pole",
    "Q002": "MS-bar at 2 GeV", "Q001": "MS-bar at 2 GeV", "Q003": "MS-bar at 2 GeV",
    "Q004": "MS-bar m_c(m_c)", "Q005": "MS-bar m_b(m_b)", "Q007": "direct measurements, taken as the pole mass",
}
QUARK = {"Q002": "u", "Q001": "d", "Q003": "s", "Q004": "c", "Q005": "b", "Q007": "t"}
LIGHT_SCALE = 2 * M.TO_MEV["GeV"]                                # the PDG's 2 GeV for u, d, s, in MeV
LIGHT_FLAVOURS = 3                                               # u, d, s always on (as modem.translation.screening)
HOPS_A_TICK = 3                                                  # CRY-1171: the fixed thirds, three hops a tick
DOUBLET = {"leptons": "L", "up": "Q", "down": "Q"}               # the doublet of each Dirac mass
SINGLET = {"leptons": "e^c", "up": "u^c", "down": "d^c"}         # and its singlet


# ------------------------------------------------------------------------------------------------ the form

def koide_sqrt(A: float, r: float, delta: float) -> tuple[float, float, float]:
    """A (1 + r sqrt2 cos(delta + 2 pi k/3)), k = 0, 1, 2"""
    full_turn = alphabet.turn()
    return tuple(A * (1 + r * math.sqrt(2) * math.cos(delta + full_turn * k / 3)) for k in range(3))


def koide_parameters(sqrt_masses) -> tuple[float, float, float]:
    """(A, r, delta) of three (signed) square roots of masses, delta folded into [0, pi/3]"""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    s = list(sqrt_masses)
    F = sum(x * cmath.exp(-I * full_turn * k / 3) for k, x in enumerate(s))
    A = sum(s) / 3
    r = 2 * abs(F) / (3 * abs(A) * math.sqrt(2))
    third = full_turn / 3
    d = (cmath.phase(F) + third / 2) % third - third / 2
    return A, r, abs(d)


def q_of_r(r: float) -> float:
    """Koide's Q = (1 + r^2)/3"""
    return (1 + r * r) / 3


def member_from_two(m1: float, m2: float, r: float, signs: tuple[int, int] = (1, 1), larger: bool = True) -> float:
    """The signed square root y of a third mass that gives Q = (1 + r^2)/3 with m1 and m2 (their roots signed): a root
    of (1 - Q) y^2 - 2 Q s y + (m1 + m2 - Q s^2) = 0, s the sum of the two signed roots; the larger or the smaller.
    None if there is none (the two cannot make that Q with any third)."""
    q = q_of_r(r)
    s = signs[0] * math.sqrt(m1) + signs[1] * math.sqrt(m2)
    a, b, c = 1 - q, -2 * q * s, m1 + m2 - q * s * s
    disc = b * b - 4 * a * c
    if disc < 0:
        return None
    return (-b + (1 if larger else -1) * math.sqrt(disc)) / (2 * a)


def heaviest_from_two(m1: float, m2: float, r: float, signs: tuple[int, int] = (1, 1)) -> float:
    """the heaviest mass from the two lighter at Q = (1 + r^2)/3"""
    return member_from_two(m1, m2, r, signs) ** 2


# ------------------------------------------------------------------------------------------------ the holon's ladder

def side_product(u: Fraction) -> Fraction:
    """the side product at a side |u|: sigma_e sigma_o = (1 - u^2)/4, sigma_e, sigma_o = (1 +- u)/2 the shares of the
    squared bits on even and odd ticks. Every caller passes a side u; the tick shares' product alpha omega is another
    count (tests/modem/test_two_pairs)."""
    return (1 - u * u) / 4


def _u(e: int, o: int) -> Fraction:
    return abs(Fraction(e - o, e + o))


@tick_cache()
def u_by_kind() -> Mapping[str, frozenset]:
    """|u| of every root, gathered by the root's kind (its label's name)"""
    out: dict[str, set] = {}
    for p in all_particles():
        out.setdefault(dictionary.name(p), set()).add(_u(*reflect.sides(p.root)))
    return freeze({k: frozenset(v) for k, v in out.items()})


def holon_u_values() -> tuple[Fraction, ...]:
    """the distinct |u| over the 240 roots, smallest first"""
    return tuple(sorted(set().union(*u_by_kind().values())))


def kind_law_delta() -> dict[str, Fraction]:
    """the side product at the u of each sector's doublet (every root of a kind has one |u|)"""
    out = {}
    for sector, kind in DOUBLET.items():
        (u,) = u_by_kind()[kind]
        out[sector] = side_product(u)
    return out


def _sides_of(kind: str) -> tuple[int, int]:
    return reflect.sides(of(kind)[0].root)


def yukawa_pair_u() -> dict[str, Fraction]:
    """|u| of the Dirac mass's pair, doublet and singlet on summed sides (the mediant, as storeys.pair_mediant_shares):
    the larger of the two ways to add the doublet's exchanged sides"""
    out = {}
    for sector in DOUBLET:
        e1, o1 = _sides_of(DOUBLET[sector])
        e2, o2 = _sides_of(SINGLET[sector])
        out[sector] = max(_u(e1 + e2, o1 + o2), _u(o1 + e2, e1 + o2))
    return out


def delta_candidates() -> dict[str, Fraction]:
    """sigma_e sigma_o(u)/3 (a hop), sigma_e sigma_o(u) (a tick), 3 sigma_e sigma_o(u) (the ring of nine), for each
    holon u"""
    out = {}
    for u in holon_u_values():
        sp = side_product(u)
        out[f"sigma_e sigma_o({u})/{HOPS_A_TICK}"] = sp / HOPS_A_TICK
        out[f"sigma_e sigma_o({u})"] = sp
        out[f"{HOPS_A_TICK} sigma_e sigma_o({u})"] = sp * HOPS_A_TICK
    return out


def r_squared_candidates() -> dict[str, Fraction]:
    """r^2 = 2p, p = (1 +- u)/2: a hop share equal to one of the holon's shares at u"""
    out = {}
    for u in holon_u_values():
        if u == 0:
            out["r(0)"] = Fraction(1)
            continue
        out[f"r(+{u})"] = 1 + u
        out[f"r(-{u})"] = 1 - u
    return out


def root_mass(kind: str) -> float:
    """a root's mass on the holon's sides: m^2 = (E_e + E_o)^2 (1 - u^2) = 4 E_e E_o"""
    e, o = _sides_of(kind)
    return 2 * math.sqrt(e * o)


# ------------------------------------------------------------------------------------------------ one-loop running

def _colour_t3(p) -> Fraction:
    return Fraction(p.force[0] - p.force[1], 2)


@lru_cache(maxsize=None)
def strong_b0(n_f: int) -> Fraction:
    """b0 = -(c(1) Tr_gluon T3c^2 + n_f 2 c(1/2) 1/2) with c(s) = -(-1)^(2s)((2s)^2 - dia) (config
    "spin_screening_law"): 11 - (2/3) n_f, counted on E8's gluon roots as modem.translation.screening.strong_b0_from_roots"""
    dia, _ = config.get("spin_screening_law")
    c = lambda two_s: -(-1) ** two_s * (Fraction(two_s * two_s) - dia)
    trace = sum((_colour_t3(p) ** 2 for p in of("gluon")), Fraction(0))
    return -(c(2) * trace + n_f * 2 * c(1) * Fraction(1, 2))


@lru_cache(maxsize=1)
def casimir_fundamental() -> Fraction:
    """C_F = (N^2 - 1)/(2N): N the colours, N^2 - 1 the gluon roots and the colour rank N - 1"""
    n = len(COLOUR)
    return Fraction(len(of("gluon")) + n - 1, 2 * n)


def mass_exponent_numerator() -> Fraction:
    """gamma0 = 6 C_F, the one-loop mass anomalous dimension (borrowed): m runs as alpha_s^(gamma0/(2 b0))"""
    return 6 * casimir_fundamental()


def inverse_alpha_s_anchor() -> tuple[float, Fraction]:
    """(scale in MeV, 1/alpha_s there): the package's alpha_s = strong_per_day/day read at the Z mass (this run's choice)"""
    return M.mass("S044").value, Fraction(DALETH, config.get("strong_per_day"))


def _segments(lo: float, hi: float, thresholds) -> list[tuple[float, float, int]]:
    marks = sorted(thresholds)
    pts = [lo] + [m for m in marks if lo < m < hi] + [hi]
    return [(a, b, LIGHT_FLAVOURS + sum(1 for m in marks if m <= a)) for a, b in zip(pts, pts[1:])]


def inverse_alpha_s(mu: float, thresholds, anchor: tuple[float, float] | None = None) -> float:
    """1/alpha_s at mu (MeV), one loop from the anchor, b0 stepping at each threshold"""
    full_turn = alphabet.turn()
    mu0, inv0 = anchor or inverse_alpha_s_anchor()
    lo, hi = sorted((mu0, mu))
    inv = sum(float(strong_b0(nf)) / full_turn * math.log(b / a) for a, b, nf in _segments(lo, hi, thresholds))
    return float(inv0) + (inv if mu > mu0 else -inv)


def run_mass(m: float, mu_from: float, mu_to: float, thresholds, anchor=None) -> float:
    """m(mu_to) from m(mu_from) at one loop: (alpha_s(b)/alpha_s(a))^(gamma0/(2 b0(n_f))) on each segment"""
    lo, hi = sorted((mu_from, mu_to))
    g = float(mass_exponent_numerator())
    log_factor = 0.0
    for a, b, nf in _segments(lo, hi, thresholds):
        ia, ib = inverse_alpha_s(a, thresholds, anchor), inverse_alpha_s(b, thresholds, anchor)
        log_factor += g / (2 * float(strong_b0(nf))) * math.log(ia / ib)
    return m * math.exp(log_factor if mu_to > mu_from else -log_factor)


def common_scale_masses(scale: float | None = None, masses: dict[str, float] | None = None, anchor=None) -> dict[str, float]:
    """the six quarks run to one scale (MeV; the Z mass if none): u, d, s from 2 GeV, c and b from their own masses,
    t from its pole mass to m_t(m_t) = M/(1 + C_F alpha_s/pi) and on from there"""
    mq = masses or {q: M.mass(pid).value for pid, q in QUARK.items()}
    scale = scale or M.mass("S044").value
    thresholds = (mq["c"], mq["b"], mq["t"])
    cf = float(casimir_fundamental())
    mt_bar = mq["t"] / (1 + cf / (alphabet.half_turn() * inverse_alpha_s(mq["t"], thresholds, anchor)))     # pi, the half turn
    start = {"u": LIGHT_SCALE, "d": LIGHT_SCALE, "s": LIGHT_SCALE, "c": mq["c"], "b": mq["b"], "t": mt_bar}
    value = dict(mq, t=mt_bar)
    return {q: run_mass(value[q], start[q], scale, thresholds, anchor) for q in mq}


# ------------------------------------------------------------------------------------------------ measured triples

@dataclass(frozen=True)
class Triple:
    name: str
    scale: str
    masses: tuple[float, float, float]
    A: float
    r: float
    r_err: float
    delta: float
    delta_err: float

    @property
    def Q(self) -> float:
        return q_of_r(self.r)


def _sigma(pid: str) -> float:
    m = M.mass(pid)
    return (m.error_positive + m.error_negative) / 2


def _params(name: str, scale: str) -> Callable[[list[float]], tuple[float, float, float, tuple]]:
    ids, signs = TRIPLES[name], SIGNS.get(name, (1, 1, 1))

    def f(ms: list[float]) -> tuple:
        if scale == "common":
            mq = {q: M.mass(pid).value for pid, q in QUARK.items()}
            mq.update({QUARK[pid]: x for pid, x in zip(ids, ms)})
            run = common_scale_masses(masses=mq)
            ms = [run[QUARK[pid]] for pid in ids]
        A, r, d = koide_parameters([s * math.sqrt(x) for s, x in zip(signs, ms)])
        return A, r, d, tuple(ms)
    return f


@lru_cache(maxsize=None)
def triple(name: str, scale: str = "quoted", rel_step: float = 1e-6) -> Triple:
    """r and delta of a triple, errors propagated linearly from the PDG errors (symmetrised); scale 'quoted' or
    'common' (the quarks run to one scale)"""
    ids = TRIPLES[name]
    f = _params(name, scale)
    ms = [M.mass(pid).value for pid in ids]
    A, r, d, at = f(ms)
    vr = vd = 0.0
    for i, pid in enumerate(ids):
        h = ms[i] * rel_step
        up = list(ms)
        up[i] += h
        _, r2, d2, _ = f(up)
        vr += ((r2 - r) / h * _sigma(pid)) ** 2
        vd += ((d2 - d) / h * _sigma(pid)) ** 2
    return Triple(name, scale, at, A, r, math.sqrt(vr), d, math.sqrt(vd))


def _cover(centres, half_width: float, lo: float, hi: float) -> float:
    """share of [lo, hi] covered by the windows centre +- half_width"""
    iv = sorted((max(lo, c - half_width), min(hi, c + half_width)) for c in centres)
    total, end = 0.0, lo
    for a, b in iv:
        a = max(a, end)
        if b > a:
            total += b - a
            end = b
    return total / (hi - lo)


def scales_of(name: str) -> tuple[str, ...]:
    return ("quoted",) if name == "leptons" else ("quoted", "common")


def verdicts(n_sigma: float = 2) -> dict[tuple[str, str], dict]:
    """for each triple and scale: the candidates within n_sigma errors, the nearest of each, and the chance"""
    dc = {k: float(v) for k, v in delta_candidates().items()}
    rc = {k: math.sqrt(v) for k, v in r_squared_candidates().items()}
    sixth = alphabet.turn() / 6                          # delta uniform on [0, pi/3], a sixth of the turn
    out = {}
    for name in TRIPLES:
        for scale in scales_of(name):
            t = triple(name, scale)
            near_d = min(dc, key=lambda k: abs(dc[k] - t.delta))
            near_r = min(rc, key=lambda k: abs(rc[k] - t.r))
            out[name, scale] = {
                "r": [k for k, v in rc.items() if abs(v - t.r) <= n_sigma * t.r_err],
                "delta": [k for k, v in dc.items() if abs(v - t.delta) <= n_sigma * t.delta_err],
                "nearest_delta": (near_d, (t.delta - dc[near_d]) / t.delta_err),
                "nearest_r": (near_r, (t.r - rc[near_r]) / t.r_err),
                "delta_chance": _cover(dc.values(), n_sigma * t.delta_err, 0, sixth),
                "r_chance": _cover(rc.values(), n_sigma * t.r_err, 0, math.sqrt(2)),
                "triple": t,
            }
    return out


def koide_predictions(r: float = 1.0) -> dict[str, tuple[float, float, float]]:
    """Koide's Q = (1 + r^2)/3 (the literature's r = 1) on a triple, one member from the other two, quoted scales:
    (predicted, measured, pull) in MeV. The top from (c, b); the strange from (c, b) with its root negative (the
    smaller root); the tau from (e, mu) as the control."""
    out = {}
    for name, known, pid, signs, larger in (("leptons", ("S003", "S004"), "S035", (1, 1), True),
                                            ("charm_bottom_top", ("Q004", "Q005"), "Q007", (1, 1), True),
                                            ("minus_strange_charm_bottom", ("Q004", "Q005"), "Q003", (1, 1), False)):
        y = member_from_two(M.mass(known[0]).value, M.mass(known[1]).value, r, signs, larger)
        m = M.mass(pid)
        out[name] = (y * y, m.value, (y * y - m.value) / _sigma(pid))
    return out


# ------------------------------------------------------------------------------------------------ the Higgs, guides

def fermi_vev(g_f: float) -> float:
    """v = (sqrt2 G_F)^(-1/2), in the inverse root of G_F's unit"""
    return 1 / math.sqrt(math.sqrt(2) * g_f)


def higgs_guides(v: float) -> dict[str, dict[str, float]]:
    """the literature's Higgs relations, as guides (masses and v in MeV): value, target, value/target - 1"""
    W, Z, H, t = (M.mass(p).value for p in ("S043", "S044", "S126", "Q007"))
    g = {
        "m_H = v/2": (v / 2, H),
        "m_W^2 + m_Z^2 + m_H^2 = v^2/2": (W * W + Z * Z + H * H, v * v / 2),
        "m_W^2 + m_Z^2 + m_H^2 + m_t^2 = v^2": (W * W + Z * Z + H * H + t * t, v * v),
        "m_H^2 = (m_W^2 + m_Z^2 + m_t^2)/2": (math.sqrt((W * W + Z * Z + t * t) / 2), H),
        "Q(W, Z, H) = 2/3": ((W + Z + H) / (math.sqrt(W) + math.sqrt(Z) + math.sqrt(H)) ** 2, q_of_r(1)),
        "m_H/m_W = m(L root)/m(W root)": (root_mass("L") / root_mass("W"), H / W),
    }
    return {k: {"value": a, "target": b, "rel": a / b - 1} for k, (a, b) in g.items()}
