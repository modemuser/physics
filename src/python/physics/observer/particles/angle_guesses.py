"""Guesses for the quarks' Koide angle and amplitude from the structure's own numbers, counted (run 2582; guessing
mode: a hit is a guide, read with its chance).

The form (observer.particles.quark_angle): sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)). The leptons carry delta = 2/9 and
r = 1 exactly (to their PDG errors); the quarks at one scale (the angle is scale-free under the gluons, run 2579) carry
delta near 0.061 (u, c, t) and 0.105 (d, s, b), r near 1.27 and 1.10.

The vocabulary, from the structure only. A sector's Dirac mass has five parts, each with two sides (E_e, E_o) of the
day, read sorted as (lo, hi), with E = lo + hi and D = hi - lo:
    doublet     the doublet's kind (L; Q)                          (observer.particles.quark_angle.DOUBLET)
    singlet     the singlet's kind (e^c; u^c; d^c)                 (quark_angle.SINGLET)
    fused       the joined pair of the lifted day's Dirac block, fused into one vector (observer.particles.hand_pairing)
    colour sum  the joined pairs summed over the three colours on the same ring places (the leptons: the pair itself)
    mediant     the doublet's and the singlet's sides summed, the orientation of the larger |u| (quark_angle)
A slot is one of (part, lo | hi | E | D), the same for every sector; a sector's slot value is its own number. Beside
them the counts: the tick 1, the event of two 2, the colours, the five ring places, the rank, the X roots, the day,
the year (alphabet).

Uniform forms (one rule, each sector reading its own slot; the leptons' exact values are the filter):
    delta   n/X (n = 1, 2, 3);  (2/9) (X_lep/X)^(+-1) (the leptons' angle carried by each sector's slot);
            sigma_e sigma_o(X/Y) = (1 - (X/Y)^2)/4 (the side product at u = X/Y);
    r^2     sigma_+/(2 sigma_-) at u = X/Y (the shares law of run 2576);  1 + X/Y;  1 - X/Y;  X/Y.
A form passes the leptons when its lepton value lies within 2 of their PDG errors; it is then scored on the quark
branches: narrow window 2 PDG errors at one scale, wide window the larger of that and the scheme spread. A double hit
is an up branch and a down branch at once. The double hits chance gives: over the passing forms, the sum of
p_up p_down, p the share of the domain (delta in [0, pi/3], r in [0, sqrt2]) the sector's windows cover.

Free forms (per sector, any slot or count): delta = p/q, delta = sigma_e sigma_o(a/b), r^2 = sigma_+/(2 sigma_-) at a/b,
r^2 = 1 +- a/b, r^2 = p/q, all numbers from the vocabulary. Their distinct values are counted, and at each target the
local chance is the share of the band [t/2, 3t/2] the candidates' windows cover: how likely a value there is to fall
next to some candidate.
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction

from physics.math import alphabet
from physics.modem import kind as P
from physics.math.alphabet import ALEPH, BETH, DALETH
from physics.cache import freeze, TICK_SETTINGS, setting_cache, tick_cache
from physics.observer.particles import composites as C
from physics.observer.particles import hand_pairing as H
from physics.observer.particles import quark_angle as QA
from physics.observer import dictionary

SECTORS = ("leptons", "up", "down")
QUARK_SECTORS = {"up": ("up", "minus_up"), "down": ("down", "minus_down")}
PARTS = ("doublet", "singlet", "fused", "colour sum", "mediant")
READS = ("lo", "hi", "E", "D")
NUMERATORS = (1, 2, 3)
DELTA_FAMILIES = ("n/X", "lepton scaled", "sigma_e sigma_o")
R_FAMILIES = ("shares", "1+u", "1-u", "X/Y")
FREE_SHAPES = ("p/q", "sigma_e sigma_o(a/b)", "r shares", "r 1+-u", "r p/q")
BAND = Fraction(1, 2)                                           # the local band [t (1 - BAND), t (1 + BAND)]


# ------------------------------------------------------------------------------------------------ the vocabulary

def _sorted(s) -> tuple[int, int]:
    return tuple(sorted(int(x) for x in s))


def _one(values: set) -> tuple[int, int]:
    (v,) = values
    return v


@tick_cache()
def part_sides(sector: str) -> Mapping[str, tuple[int, int]]:
    """the sorted sides (lo, hi) of the five parts of a sector's Dirac mass"""
    e1, o1 = QA._sides_of(QA.DOUBLET[sector])
    e2, o2 = QA._sides_of(QA.SINGLET[sector])
    med = max(((e1 + e2, o1 + o2), (o1 + e2, e1 + o2)), key=lambda s: abs(Fraction(s[0] - s[1], s[0] + s[1])))
    groups: dict[tuple, list] = {}
    for a, b in H.joined_pairs(sector):
        groups.setdefault((P.particle(a).places, P.particle(b).places), []).extend((a, b))
    return freeze({
        "doublet": _sorted((e1, o1)),
        "singlet": _sorted((e2, o2)),
        "fused": _one({_sorted(C.sides(C.vsum((a, b)))) for a, b in H.joined_pairs(sector)}),
        "colour sum": _one({_sorted(C.sides(C.vsum(v))) for v in groups.values()}),
        "mediant": _sorted(med),
    })


def slots(sector: str) -> dict[str, int]:
    """'part read' -> the sector's number: lo, hi, E = lo + hi, D = hi - lo of each part"""
    out = {}
    for part, (lo, hi) in part_sides(sector).items():
        out.update({f"{part} lo": lo, f"{part} hi": hi, f"{part} E": lo + hi, f"{part} D": hi - lo})
    return out


@tick_cache()
def uniform_slots() -> Mapping[str, tuple[int, ...]]:
    """the distinct slots as functions of the sector (value triple leptons, up, down), none zero; the first name kept"""
    out: dict[str, tuple[int, ...]] = {}
    for name in slots("leptons"):
        vals = tuple(slots(s)[name] for s in SECTORS)
        if 0 not in vals and vals not in out.values():
            out[name] = vals
    return freeze(out)


def counts() -> dict[str, int]:
    """the counts beside the slots"""
    from physics.math import counts as _counts
    return {"tick": ALEPH, "event of two": _counts.PAIR, "colours": len(P.COLOUR), "ring places": len(P.frames()[0]),
            "rank": C.RANK, "X roots": len(dictionary.of("X")), "day": DALETH, "year": BETH}


@tick_cache()
def vocabulary() -> frozenset:
    """every positive number of the slots of all sectors and the counts"""
    vals = {v for s in SECTORS for v in slots(s).values()} | set(counts().values())
    return frozenset(v for v in vals if v > 0)


# ------------------------------------------------------------------------------------------------ the targets

def _scale(branch: str) -> str:
    return "quoted" if branch == "leptons" else "common"


def target(branch: str, quantity: str) -> tuple[float, float]:
    """(value, PDG error) of delta or r: the leptons at their pole masses, the quarks at one scale"""
    t = QA.triple(branch, _scale(branch))
    return (t.delta, t.delta_err) if quantity == "delta" else (t.r, t.r_err)


def windows(branch: str, quantity: str) -> tuple[float, float]:
    """(narrow, wide): 2 PDG errors; the larger of that and the scheme spread"""
    narrow = 2 * target(branch, quantity)[1]
    spread = H.scheme_spread(branch)[0 if quantity == "delta" else 1]
    return narrow, max(narrow, spread)


def score(value: float, branch: str, quantity: str) -> dict:
    t, err = target(branch, quantity)
    narrow, wide = windows(branch, quantity)
    return {"value": value, "pull": (value - t) / err, "narrow": abs(value - t) <= narrow,
            "wide": abs(value - t) <= wide}


# ------------------------------------------------------------------------------------------------ uniform forms

def _ratios():
    """(name, per-sector u = X/Y) for ordered pairs of distinct slots with 0 < X/Y < 1 in every sector"""
    us = uniform_slots()
    for x, xv in us.items():
        for y, yv in us.items():
            if x != y:
                u = tuple(Fraction(a, b) for a, b in zip(xv, yv))
                if all(0 < q < 1 for q in u):
                    yield f"{x}/{y}", u


@tick_cache()
def uniform_forms() -> Mapping[str, Mapping[str, tuple]]:
    """family -> name -> (leptons, up, down) of the quantity (delta, or r^2 for the r families)"""
    us = uniform_slots()
    (lep,) = H.rule_delta("leptons")
    out: dict[str, dict[str, tuple]] = {f: {} for f in DELTA_FAMILIES + R_FAMILIES}
    for x, xv in us.items():
        for n in NUMERATORS:
            out["n/X"][f"{n}/{x}"] = tuple(Fraction(n, v) for v in xv)
        out["lepton scaled"][f"2/9 x lep/{x}"] = tuple(lep * Fraction(xv[0], v) for v in xv)
        out["lepton scaled"][f"2/9 x {x}/lep"] = tuple(lep * Fraction(v, xv[0]) for v in xv)
    for name, u in _ratios():
        out["sigma_e sigma_o"][name] = tuple(QA.side_product(q) for q in u)
        out["shares"][name] = tuple(H.r_squared(q, "shares") for q in u)
        out["1+u"][name] = tuple(1 + q for q in u)
        out["1-u"][name] = tuple(1 - q for q in u)
    for x, xv in us.items():
        for y, yv in us.items():
            if x != y:
                out["X/Y"][f"{x}/{y}"] = tuple(Fraction(a, b) for a, b in zip(xv, yv))
    return freeze(out)


def _quantity(family: str) -> str:
    return "delta" if family in DELTA_FAMILIES else "r"


def _as_measured(family: str, v: Fraction) -> float:
    return float(v) if _quantity(family) == "delta" else math.sqrt(v)


def domain() -> dict[str, float]:
    """the free shapes' domains: delta on [0, pi/3], a sixth of the turn; r on [0, sqrt 2]"""
    return {"delta": alphabet.turn() / 6, "r": math.sqrt(2)}


def _p(sector: str, quantity: str, which: int) -> float:
    """the share of the domain the sector's windows cover (narrow 0, wide 1), its branches together"""
    return min(1.0, sum(2 * windows(b, quantity)[which] for b in QUARK_SECTORS[sector]) / domain()[quantity])


@tick_cache()
def _uniform_verdict() -> Mapping[str, Mapping]:
    """family -> tried, the forms that pass the leptons (with their quark scores), the double hits, and the double
    hits chance gives"""
    out = {}
    for fam, forms in uniform_forms().items():
        q = _quantity(fam)
        passes, dn, dw, sw = [], [], [], []
        for name, (vl, vu, vd) in forms.items():
            if not score(_as_measured(fam, vl), "leptons", q)["narrow"]:
                continue
            sc = {b: score(_as_measured(fam, v), b, q)
                  for sector, v in (("up", vu), ("down", vd)) for b in QUARK_SECTORS[sector]}
            passes.append((name, {"values": (vl, vu, vd), "scores": sc}))
            hit = lambda sector, w: any(sc[b][w] for b in QUARK_SECTORS[sector])
            if hit("up", "narrow") and hit("down", "narrow"):
                dn.append(name)
            if hit("up", "wide") and hit("down", "wide"):
                dw.append(name)
            if hit("up", "wide") or hit("down", "wide"):
                sw.append(name)
        out[fam] = {"tried": len(forms), "passes": passes, "double_narrow": dn, "double_wide": dw, "single_wide": sw,
                    "expected_narrow": len(passes) * _p("up", q, 0) * _p("down", q, 0),
                    "expected_wide": len(passes) * _p("up", q, 1) * _p("down", q, 1)}
    return freeze(out)


def uniform_verdict() -> dict[str, dict]:
    """family -> tried, the forms that pass the leptons (with their quark scores), the double hits, and the double
    hits chance gives"""
    return {
        k: {**v, "double_narrow": list(v["double_narrow"]), "double_wide": list(v["double_wide"]),
            "single_wide": list(v["single_wide"])}
        for k, v in _uniform_verdict().items()
    }


def uniform_count() -> dict[str, dict]:
    """the uniform forms summed over the delta families and over the r families"""
    v = uniform_verdict()
    out = {}
    for q, fams in (("delta", DELTA_FAMILIES), ("r", R_FAMILIES)):
        out[q] = {"tried": sum(v[f]["tried"] for f in fams), "passed": sum(len(v[f]["passes"]) for f in fams),
                  "double_narrow": sum(len(v[f]["double_narrow"]) for f in fams),
                  "double_wide": sum(len(v[f]["double_wide"]) for f in fams),
                  "single_wide": sum(len(v[f]["single_wide"]) for f in fams),
                  "expected_narrow": sum(v[f]["expected_narrow"] for f in fams),
                  "expected_wide": sum(v[f]["expected_wide"] for f in fams)}
    return out


# ------------------------------------------------------------------------------------------------ free forms

@setting_cache(*TICK_SETTINGS, "turn", maxsize=None)
def free_candidates(shape: str) -> Mapping[Fraction, str]:
    """distinct values of a free shape in its domain (delta; r^2 for the r shapes), each with its first label"""
    V = sorted(vocabulary())
    dom = domain()
    out: dict[Fraction, str] = {}

    def put(v: Fraction, label: str, quantity: str) -> None:
        x = float(v) if quantity == "delta" else math.sqrt(v) if v > 0 else -1.0
        if 0 < x <= dom[quantity] and v not in out:
            out[v] = label

    for a in V:
        for b in V:
            q = Fraction(a, b)
            if shape == "p/q":
                put(q, f"{a}/{b}", "delta")
            elif shape == "r p/q":
                put(q, f"{a}/{b}", "r")
            elif q < 1:
                if shape == "sigma_e sigma_o(a/b)":
                    put(QA.side_product(q), f"sigma_e sigma_o({a}/{b})", "delta")
                elif shape == "r shares":
                    put(H.r_squared(q, "shares"), f"shares({a}/{b})", "r")
                elif shape == "r 1+-u":
                    put(1 + q, f"1 + {a}/{b}", "r")
                    put(1 - q, f"1 - {a}/{b}", "r")
    return freeze(out)


def _shape_quantity(shape: str) -> str:
    return "r" if shape.startswith("r ") else "delta"


@setting_cache(*TICK_SETTINGS, "turn", maxsize=1)
def _free_verdict() -> Mapping[tuple[str, str, str], Mapping]:
    """(shape, branch, quantity) -> nearest candidate, its pull, the candidates in the narrow and wide windows, the
    global chance (the share of the domain the windows cover) and the local chance (the share of the band)"""
    dom = domain()
    out = {}
    for shape in FREE_SHAPES:
        q = _shape_quantity(shape)
        cand = {lab: (float(v) if q == "delta" else math.sqrt(v)) for v, lab in free_candidates(shape).items()}
        for b in ("leptons",) + QUARK_SECTORS["up"] + QUARK_SECTORS["down"]:
            t, err = target(b, q)
            narrow, wide = windows(b, q)
            near = min(cand, key=lambda k: abs(cand[k] - t))
            lo, hi = t * (1 - BAND), t * (1 + BAND)
            out[shape, b, q] = {
                "target": t, "nearest": near, "nearest_value": cand[near], "pull": (cand[near] - t) / err,
                "narrow_hits": sorted(k for k, v in cand.items() if abs(v - t) <= narrow),
                "wide_hits": sorted(k for k, v in cand.items() if abs(v - t) <= wide),
                "global_narrow": QA._cover(cand.values(), narrow, 0, dom[q]),
                "global_wide": QA._cover(cand.values(), wide, 0, dom[q]),
                "local_narrow": QA._cover(cand.values(), narrow, lo, hi),
                "local_wide": QA._cover(cand.values(), wide, lo, hi),
                "in_band": sum(1 for v in cand.values() if lo <= v <= hi),
            }
    return freeze(out)


def free_verdict() -> dict[tuple[str, str, str], dict]:
    """(shape, branch, quantity) -> nearest candidate, its pull, the candidates in the narrow and wide windows, the
    global chance (the share of the domain the windows cover) and the local chance (the share of the band)"""
    return {
        k: {**v, "narrow_hits": list(v["narrow_hits"]), "wide_hits": list(v["wide_hits"])}
        for k, v in _free_verdict().items()
    }


def free_count() -> dict[str, dict]:
    """per shape: distinct values, quark entries hit (narrow, wide), and the entries' local chances summed"""
    v = free_verdict()
    out = {}
    for shape in FREE_SHAPES:
        q = _shape_quantity(shape)
        es = [v[shape, b, q] for s in QUARK_SECTORS.values() for b in s]
        out[shape] = {"values": len(free_candidates(shape)), "entries": len(es),
                      "narrow_hit": sum(1 for e in es if e["narrow_hits"]),
                      "wide_hit": sum(1 for e in es if e["wide_hits"]),
                      "expected_narrow": sum(e["local_narrow"] for e in es),
                      "expected_wide": sum(e["local_wide"] for e in es),
                      "leptons_hit": bool(v[shape, "leptons", q]["narrow_hits"])}
    return out


# ------------------------------------------------------------------------------------------------ the two guides

def guides() -> dict[tuple[str, str], dict]:
    """delta = 2/19 (19 = E of the quark doublet), 2/33 (33 = E of the down sector's mediant) and 2/31 (31 = E of the
    up sector's own mediant) against every quark branch, with the p/q shape's local chance at that branch"""
    g = {"2/19": Fraction(2, slots("down")["doublet E"]), "2/33": Fraction(2, slots("down")["mediant E"]),
         "2/31": Fraction(2, slots("up")["mediant E"])}
    fv = free_verdict()
    out = {}
    for name, v in g.items():
        for s in QUARK_SECTORS.values():
            for b in s:
                out[name, b] = dict(score(float(v), b, "delta"), local_narrow=fv["p/q", b, "delta"]["local_narrow"],
                                    local_wide=fv["p/q", b, "delta"]["local_wide"])
    return out
