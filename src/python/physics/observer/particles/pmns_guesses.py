"""Guesses for the neutrino mixing from the structure's own angles (run 2584). GUESSING MODE: every candidate here is a
guide, counted with the family it belongs to, and the chance that the family hits by luck is computed beside it.

The targets (data.pdg, the PDG's neutrino mixing for the normal ordering): sin^2 theta12, sin^2 theta23,
sin^2 theta13, the phase delta (in units of pi) and the splitting ratio dm2_21/dm2_32. A pull is (x - value)/error with
the error on x's side; a hit at n sigma is |pull| < n.

The vocabulary, each read from the structure:
    tick_thirtieths()   the tick's angles on R^8 in thirtieths of a turn (positive ones: 6, 10, 12, 15)
    smallest_turn()     E8's Coxeter element's smallest angle, one thirtieth of a turn
    ladder()            the holon's |u| over its 240 roots (modem.screen.reflect.sides): 0, 1/19, 1/5, 1/3
    thirds()            the side shares (sigma_o, sigma_e) at the side u = 1/3: (1/3, 2/3)
    PHI                 the ring of five's golden ratio
    structural_angles() k/DAY of a turn and its half, k in the tick's angles and the smallest turn

The single-number shapes (SHAPES): rationals of the counts, sin^2/cos^2 of the structural angles (clock), golden
powers, the shares on the ladder (thirds), lambda^2 times a share (small turn: lambda = sin(2 pi/DAY), and the CKM's
measured Wolfenstein lambda as the quark-lepton guide), the thirtieths of a turn for the phase. census() counts each
shape's distinct values per quantity, its hits at 1 and 2 sigma and its chance: the probability that a target drawn
from the reference distribution (Haar on U(3) for the angles: s12^2, s23^2 uniform, c13^4 uniform; delta uniform;
the ratio log-uniform over three decades) falls in the union of the shape's windows.

The whole-matrix patterns: a left matrix from the structure (TBM from the thirds, bimaximal, two golden ones, the
family cycle's Fourier matrix F3) times one structural rotation R_ij(theta, psi), on the neutrinos' side (L R) or on
the charged leptons' side (R^dagger L), rows mu and tau exchanged or not. pattern_results() ranks the distinct angle
triples by chi^2 over the three angles; pattern_chance() is the share of Haar-random triples some pattern hits;
prediction() gives delta and the Jarlskog invariant of every pattern that holds within 2 sigma on all three angles.
"""
from __future__ import annotations

import cmath
import itertools
import math
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math import e8
from physics.math.alphabet import DALETH as DAY
from physics.cache import freeze
from physics.modem.screen import reflect
from physics.machine import tick
from physics.data import pdg
from physics.observer.particles.hand_pairing import side_shares   # (sigma_o, sigma_e) at a side |u|

PHI = alphabet.phi()          # the golden ratio, forced (no setting): 2 cos(turn/10)
GOLDEN_POWERS = range(1, len(e8.THETA) + 1)     # n = 1 .. 8, the rank
RATIO_DECADES = 3                                # the splitting ratio's reference: log-uniform over 10^-3 .. 1
ROUND_DIGITS = 12                                # two values equal to this many digits are one candidate
ZERO_TOL = 10 ** -12


# -- the targets --------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Target:
    value: float
    plus: float
    minus: float


@lru_cache(maxsize=None)
def targets(ordering: str = "normal") -> Mapping[str, Target]:
    """s12, s23, s13 (sin^2), delta (units of pi), ratio = dm2_21/dm2_32, from data.pdg.pmns."""
    pm = pdg.pmns(ordering)
    t = {k: Target(pm[n].value, pm[n].error_positive, pm[n].error_negative)
         for k, n in (("s12", "sin2_theta12"), ("s23", "sin2_theta23"), ("s13", "sin2_theta13"), ("delta", "delta_cp"))}
    a, b = pm["dm2_21"], pm["dm2_32"]
    r = a.value / b.value
    rel = lambda m: (m.error_positive + m.error_negative) / 2 / abs(m.value)
    e = abs(r) * math.hypot(rel(a), rel(b))
    t["ratio"] = Target(abs(r), e, e)
    return freeze(t)


def _wrap(d: float) -> float:
    """a phase difference in units of pi, into (-1, 1]"""
    d = math.fmod(d, 2)
    if d > 1:
        d -= 2
    elif d <= -1:
        d += 2
    return d


def pull(q: str, x: float, ordering: str = "normal") -> float:
    t = targets(ordering)[q]
    d = _wrap(x - t.value) if q == "delta" else x - t.value
    return d / (t.plus if d > 0 else t.minus)


# -- the vocabulary -----------------------------------------------------------------------------------------------------

def _thirtieths(M: NDArray) -> tuple[int, ...]:
    full_turn = alphabet.turn()
    ev = np.linalg.eigvals(np.array(M, dtype=float))
    ks = {int(round(abs(cmath.phase(z)) / full_turn * DAY)) for z in ev}
    return tuple(sorted(k for k in ks if k > 0))


@lru_cache(maxsize=1)
def tick_thirtieths() -> tuple[int, ...]:
    """the tick's angles on R^8 in thirtieths of a turn, the positive ones"""
    return _thirtieths(tick.tick_matrix())


@lru_cache(maxsize=1)
def smallest_turn() -> Fraction:
    """E8's Coxeter element s_1 ... s_8: its smallest angle, in turns"""
    return Fraction(min(_thirtieths(e8.word(range(1, len(e8.THETA) + 1)))), DAY)


@lru_cache(maxsize=1)
def ladder() -> tuple[Fraction, ...]:
    """the distinct |u| = |E_e - E_o|/(E_e + E_o) over the 240 roots, smallest first"""
    us = set()
    for r in e8.ROOTS:
        ev, od = reflect.sides(r)
        us.add(abs(Fraction(ev - od, ev + od)))
    return tuple(sorted(us))


def thirds() -> tuple[Fraction, Fraction]:
    """the side shares (sigma_o, sigma_e) = ((1 - u)/2, (1 + u)/2) at the top of the side ladder"""
    return side_shares(ladder()[-1])


@lru_cache(maxsize=1)
def structural_angles() -> tuple[Fraction, ...]:
    """k/DAY of a turn and its half, k in the tick's angles and the smallest turn's; in turns, distinct, ascending"""
    ks = (smallest_turn().numerator * DAY // smallest_turn().denominator,) + tick_thirtieths()
    return tuple(sorted({Fraction(k, DAY) for k in ks} | {Fraction(k, 2 * DAY) for k in ks}))


@lru_cache(maxsize=1)
def structural_phases() -> tuple[Fraction, ...]:
    """0 and +- every structural angle, in turns, reduced to [0, 1)"""
    return tuple(sorted({Fraction(0)} | {(s * a) % 1 for a in structural_angles() for s in (1, -1)}))


# -- the single-number shapes -------------------------------------------------------------------------------------------

def _rationals() -> dict[str, float]:
    qs = {d for u in ladder() for x in (*side_shares(u), (1 - u * u) / 4) for d in (Fraction(x).denominator,)}
    qs = {q for q in qs if 1 < q <= DAY} | {DAY}
    vals = {Fraction(p, q) for q in qs for p in range(1, q)}
    return {f"{v.numerator}/{v.denominator}": float(v) for v in sorted(vals)}


def _clock() -> dict[str, float]:
    full_turn = alphabet.turn()
    out = {}
    for a in structural_angles():
        s = math.sin(full_turn * a) ** 2
        out[f"sin^2({a} turn)"] = s
        out[f"cos^2({a} turn)"] = 1 - s
    return out


def _golden() -> dict[str, float]:
    out = {}
    for n in GOLDEN_POWERS:
        out[f"phi^-{n}"] = PHI ** -n
        out[f"1/(1+phi^{n})"] = 1 / (1 + PHI ** n)
        out[f"phi^-{n}/2"] = PHI ** -n / 2
    out["1-phi^2/4"] = 1 - PHI ** 2 / 4
    return out


def _thirds() -> dict[str, float]:
    out = {}
    for u in ladder():
        so, se = side_shares(u)
        for name, v in (("sigma_o", so), ("sigma_e", se), ("sigma_e sigma_o", so * se), ("sigma_o^2", so * so),
                        ("sigma_e^2", se * se), ("sigma_o/2", so / 2), ("sigma_e/2", se / 2)):
            out[f"{name} at u={u}"] = float(v)
    return out


def _small_turn() -> dict[str, float]:
    so, se = thirds()
    lams = {"sin^2(2pi/DAY)": math.sin(alphabet.turn() * smallest_turn()) ** 2,
            "lambda_CKM^2": pdg.review("lambda").value ** 2}
    out = {}
    for name, l2 in lams.items():
        for fname, f in (("", 1), ("/2", Fraction(1, 2)), ("*2", 2), ("*sigma_o", so), ("*sigma_e", se),
                         ("*sigma_e sigma_o", so * se)):
            out[f"{name}{fname}"] = l2 * float(f)
    return out


def _phase() -> dict[str, float]:
    return {f"{2 * k}/{DAY} pi": 2 * k / DAY for k in range(DAY)}


SHAPES = {"rationals": (_rationals, ("s12", "s23", "s13", "ratio")),
          "clock": (_clock, ("s12", "s23", "s13", "ratio")),
          "golden": (_golden, ("s12", "s23", "s13", "ratio")),
          "thirds": (_thirds, ("s12", "s23", "s13", "ratio")),
          "small turn": (_small_turn, ("s12", "s23", "s13", "ratio")),
          "phase": (_phase, ("delta",))}


def _in_domain(q: str, x: float) -> bool:
    if q == "delta":
        return 0 <= x < 2
    if q == "ratio":
        return 10 ** -RATIO_DECADES <= x <= 1
    return 0 < x < 1


@lru_cache(maxsize=None)
def candidates(shape: str, q: str) -> Mapping[str, float]:
    """the shape's distinct values in the quantity's domain, by label (the first label of a value)"""
    make, qs = SHAPES[shape]
    if q not in qs:
        raise KeyError((shape, q))
    out, seen = {}, set()
    for k, v in make().items():
        key = round(v, ROUND_DIGITS)
        if _in_domain(q, v) and key not in seen:
            seen.add(key)
            out[k] = v
    return freeze(out)


def _cdf(q: str, x: float) -> float:
    """the reference distribution of a target: Haar on U(3) for the angles, uniform phase, log-uniform ratio"""
    if q == "delta":
        return min(max(x / 2, 0.0), 1.0)
    if q == "ratio":
        if x <= 0:
            return 0.0
        return min(max((math.log10(x) + RATIO_DECADES) / RATIO_DECADES, 0.0), 1.0)
    x = min(max(x, 0.0), 1.0)
    return 1 - (1 - x) ** 2 if q == "s13" else x


def chance(shape: str, q: str, n_sigma: float, ordering: str = "normal", values: tuple[float, ...] = ()) -> float:
    """the probability that a reference target falls within n_sigma of some value of the shape (the union of windows);
    values, when given, replace the shape's"""
    t = targets(ordering)[q]
    wins = []
    for c in values or tuple(candidates(shape, q).values()):
        lo, hi = c - n_sigma * t.plus, c + n_sigma * t.minus     # x hits c when (c - x)/err(c side) < n
        if q == "delta":
            for s in (-2, 0, 2):
                wins.append((lo + s, hi + s))
        else:
            wins.append((lo, hi))
    wins.sort()
    total, cur = 0.0, None
    for lo, hi in wins:
        if cur and lo <= cur[1]:
            cur = (cur[0], max(cur[1], hi))
        else:
            if cur:
                total += _cdf(q, cur[1]) - _cdf(q, cur[0])
            cur = (lo, hi)
    if cur:
        total += _cdf(q, cur[1]) - _cdf(q, cur[0])
    return min(total, 1.0)


def combined_chance(q: str, n_sigma: float, ordering: str = "normal") -> float:
    """the chance that a reference target is hit by some value of any shape serving q (the union over the shapes)"""
    vals = {round(v, ROUND_DIGITS): v for shape, (_m, qs) in SHAPES.items() if q in qs
            for v in candidates(shape, q).values()}
    return chance("", q, n_sigma, ordering, tuple(vals.values()))


@lru_cache(maxsize=1)
def census() -> Mapping[tuple[str, str], Mapping]:
    """(shape, quantity) -> count, hits at 1 and 2 sigma, chance at 1 and 2 sigma, the best candidate and its pull"""
    out = {}
    for shape, (_m, qs) in SHAPES.items():
        for q in qs:
            cs = candidates(shape, q)
            pulls = {k: pull(q, v) for k, v in cs.items()}
            best = min(pulls, key=lambda k: abs(pulls[k]))
            out[shape, q] = {"count": len(cs),
                             "hits_1": sum(abs(p) < 1 for p in pulls.values()),
                             "hits_2": sum(abs(p) < 2 for p in pulls.values()),
                             "chance_1": chance(shape, q, 1), "chance_2": chance(shape, q, 2),
                             "best": (best, cs[best], pulls[best]),
                             "hit_labels_2": tuple(k for k, p in pulls.items() if abs(p) < 2)}
    return freeze(out)


# -- matrices -----------------------------------------------------------------------------------------------------------

def pdg_matrix(s12: float, s23: float, s13: float, delta: float) -> NDArray[np.complex128]:
    """the standard form R_23 U_13(delta) R_12 from sin^2 of the three angles and delta in units of pi, half turns"""
    c = lambda s: math.sqrt(1 - s)
    r = math.sqrt
    e = alphabet.spiral(delta / 2)                                    # delta half turns
    R23 = np.array([[1, 0, 0], [0, c(s23), r(s23)], [0, -r(s23), c(s23)]], dtype=complex)
    U13 = np.array([[c(s13), 0, r(s13) / e], [0, 1, 0], [-r(s13) * e, 0, c(s13)]], dtype=complex)
    R12 = np.array([[c(s12), r(s12), 0], [-r(s12), c(s12), 0], [0, 0, 1]], dtype=complex)
    return R23 @ U13 @ R12


def jarlskog(U: NDArray) -> float:
    """J = Im(U_e1 U_mu2 U_e2^* U_mu1^*)"""
    return float((U[0, 0] * U[1, 1] * np.conj(U[0, 1]) * np.conj(U[1, 0])).imag)


def angles(U: NDArray) -> dict[str, float]:
    """sin^2 of the three angles and delta (units of pi, half turns, in [0, 2)) of a unitary 3 x 3, rephasing-invariant"""
    A = np.abs(U) ** 2
    s13 = float(A[0, 2])
    c13 = 1 - s13
    s12 = float(A[0, 1] / c13) if c13 > ZERO_TOL else 0.0
    s23 = float(A[1, 2] / c13) if c13 > ZERO_TOL else 0.0
    k = math.sqrt(max(s12 * (1 - s12) * s23 * (1 - s23) * s13, 0.0))
    if k < ZERO_TOL:
        return {"s12": s12, "s23": s23, "s13": s13, "delta": 0.0}
    cos_d = (s12 * s23 + (1 - s12) * (1 - s23) * s13 - float(A[2, 0])) / (2 * k)
    sin_d = jarlskog(U) / (k * c13)
    d = math.atan2(sin_d, cos_d) / alphabet.half_turn()
    return {"s12": s12, "s23": s23, "s13": s13, "delta": d % 2}


def rotation(i: int, j: int, theta: float, psi: float) -> NDArray[np.complex128]:
    """R_ij(theta, psi), theta and psi in turns: cos on (i, i), (j, j); sin e^-i psi on (i, j), -sin e^i psi on (j, i)"""
    full_turn = alphabet.turn()
    R = np.eye(3, dtype=complex)
    c, s = math.cos(full_turn * theta), math.sin(full_turn * theta)
    e = alphabet.spiral(psi)
    R[i, i] = R[j, j] = c
    R[i, j], R[j, i] = s / e, -s * e
    return R


@alphabet.turn_cache(maxsize=1)
def left_matrices() -> Mapping[str, NDArray[np.complex128]]:
    """TBM from the thirds (|U_e|^2 = omega, alpha, 0), bimaximal, golden 1 (tan theta12 = 1/phi), golden 2
    (cos theta12 = phi/2), and the family cycle's Fourier matrix F3 (the cycle a third of a turn)"""
    a, _w = thirds()
    half = Fraction(1, 2)
    w3 = alphabet.spiral(a)
    F3 = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3)
    return freeze({"TBM": pdg_matrix(float(a), float(half), 0.0, 0.0),
                   "BM": pdg_matrix(float(half), float(half), 0.0, 0.0),
                   "GR1": pdg_matrix(1 / (1 + PHI ** 2), float(half), 0.0, 0.0),
                   "GR2": pdg_matrix(1 - PHI ** 2 / 4, float(half), 0.0, 0.0),
                   "F3": F3})


PLANES = ((0, 1), (0, 2), (1, 2))
SWAP = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex)


def chi2(a: dict[str, float]) -> float:
    return sum(pull(q, a[q]) ** 2 for q in ("s12", "s23", "s13"))


@lru_cache(maxsize=1)
def all_patterns() -> tuple[Mapping, ...]:
    """every left matrix x side x plane x structural angle x structural phase x (mu, tau) exchange"""
    out = []
    for (name, L), side, (i, j), th, ps, swap in itertools.product(
            left_matrices().items(), ("right", "left"), PLANES, structural_angles(), structural_phases(), (False, True)):
        R = rotation(i, j, float(th), float(ps))
        U = L @ R if side == "right" else R.conj().T @ L
        if swap:
            U = SWAP @ U
        a = angles(U)
        pulls = {q: pull(q, a[q]) for q in ("s12", "s23", "s13")}
        out.append({"left": name, "side": side, "plane": f"{i + 1}{j + 1}", "theta": th, "psi": ps, "swap": swap,
                    "angles": a, "pulls": pulls, "chi2": sum(p * p for p in pulls.values()),
                    "max_pull": max(abs(p) for p in pulls.values()), "J": jarlskog(U)})
    return freeze(tuple(out))


def _key(a: dict[str, float]) -> tuple[float, float, float]:
    return tuple(round(a[q], ROUND_DIGITS - 3) for q in ("s12", "s23", "s13"))


@lru_cache(maxsize=1)
def pattern_results() -> tuple[Mapping, ...]:
    """one row per distinct angle triple (its first pattern), ranked by chi^2 over the three angles"""
    seen, rows = set(), []
    for p in all_patterns():
        k = _key(p["angles"])
        if k not in seen:
            seen.add(k)
            rows.append(p)
    return freeze(tuple(sorted(rows, key=lambda p: p["chi2"])))


def pattern_count() -> int:
    return len(pattern_results())


def pattern_chance(n_sigma: float, samples: int = 20000, seed: int = 2584, ordering: str = "normal") -> float:
    """the share of Haar-random angle triples (s12^2, s23^2 uniform, c13^4 uniform) that some distinct pattern hits
    within n_sigma on all three angles (the errors of the measured triple)"""
    rng = np.random.default_rng(seed)
    T = np.column_stack([rng.random(samples), rng.random(samples), 1 - np.sqrt(rng.random(samples))])
    C = np.array([[p["angles"][q] for q in ("s12", "s23", "s13")] for p in pattern_results()])
    tg = targets(ordering)
    plus = np.array([tg[q].plus for q in ("s12", "s23", "s13")])
    minus = np.array([tg[q].minus for q in ("s12", "s23", "s13")])
    hit = np.zeros(samples, dtype=bool)
    chunk = 500
    for s in range(0, samples, chunk):
        d = C[None, :, :] - T[s:s + chunk, None, :]
        err = np.where(d > 0, plus, minus)
        hit[s:s + chunk] = np.any(np.all(np.abs(d) < n_sigma * err, axis=2), axis=1)
    return float(hit.mean())


def prediction(n_sigma: float = 2) -> dict:
    """every pattern within n_sigma on all three angles, with its delta (units of pi), J, delta's pull and chi^2 over
    the four (the three angles and delta)"""
    held = [p for p in all_patterns() if p["max_pull"] < n_sigma]
    rows = [{"left": p["left"], "side": p["side"], "plane": p["plane"], "theta": p["theta"], "psi": p["psi"],
             "swap": p["swap"], "angles": p["angles"], "chi2": p["chi2"], "delta": p["angles"]["delta"],
             "J": p["J"], "delta_pull": pull("delta", p["angles"]["delta"]),
             "chi2_4": p["chi2"] + pull("delta", p["angles"]["delta"]) ** 2} for p in held]
    return {"patterns": sorted(rows, key=lambda r: r["chi2"])}
