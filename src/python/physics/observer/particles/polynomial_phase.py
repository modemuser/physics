"""The phase inside the polynomial (run 2883).

Run 2882 (observer.particles.square_and_cube) wrote a sector's masses as one polynomial in its wheel's value,

    m_k = A (lambda_k^2 + kappa lambda_k^3),   lambda_k = 1 + r sqrt2 cos(delta + k turn/3),   kappa = triality^2.

Brannen's (r, delta) of a quark triple (quark_angle) are the wheel read with the cube off. With the counted cube on,
the same three measured masses fix three numbers (A, r, delta) again: the polynomial's own wheel. This module reads
it, with errors propagated from PDG as quark_angle does, and scores against it what the structure offers for the
phase: the switch's side product (ONE-617), the electron's amplitude r = 1, and the uniform delta forms of
angle_guesses (one rule for every sector, the leptons' 2/9 its filter), with the same windows (two errors, or the
scheme spread where wider) and the same count of what chance gives.

The branch of the solution: the one continuous in kappa from Brannen's (kappa = 0), the sign of each root as the
branch says (quark_angle.SIGNS: 'minus_' has the middle root negative). Put in: nothing; the cube's weight is
square_and_cube's count.
"""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.optimize import least_squares

from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_koide_form",)
N_SIGMA = 2
KAPPA_STEPS = 20                                    # the continuation from kappa = 0 to the sector's weight
BRANCHES = {"down": ("down", "minus_down"), "up": ("up", "minus_up")}
SECTOR = {"down": "down", "minus_down": "down", "up": "up", "minus_up": "up"}


@dataclass(frozen=True)
class Wheel:
    branch: str
    scale: str
    kappa: float
    A: float
    r: float
    r_err: float
    delta: float
    delta_err: float


def _lam(r: float, delta: float) -> list[float]:
    return [1 + r * math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3) for k in range(3)]


def _masses(A: float, r: float, delta: float, kappa: float) -> list[float]:
    return sorted(A * (x * x + kappa * x ** 3) for x in _lam(r, delta))


def _solve(ms, kappa: float, start) -> np.ndarray:
    ms = sorted(ms)

    def f(p):
        mm = _masses(*p, kappa)
        if min(mm) <= 0:
            return [1e3] * 3
        return [math.log(a / b) for a, b in zip(mm, ms)]
    return least_squares(f, start, xtol=1e-15, ftol=1e-15, gtol=1e-15).x


def _continued(branch: str, ms, kappa: float, start=None) -> np.ndarray:
    """(A, r, delta) at kappa, continued from Brannen's at kappa = 0 on the branch"""
    from physics.observer.particles import quark_angle as QA
    if start is not None:
        return _solve(ms, kappa, start)
    signs = QA.SIGNS.get(branch, (1, 1, 1))
    A, r, d = QA.koide_parameters([s * math.sqrt(x) for s, x in zip(signs, ms)])
    p = np.array([A * A, r, d])
    for k in np.linspace(0, kappa, KAPPA_STEPS + 1)[1:] if kappa else ():
        p = _solve(ms, float(k), p)
    return p


def _measured(branch: str, scale: str):
    from physics.data import pdg as M
    from physics.observer.particles import quark_angle as QA
    base = SECTOR[branch]
    ids = QA.TRIPLES[base]
    return ids, [M.mass(p).value for p in ids], QA._params(base, scale)


@tick_cache()
def wheel_of(branch: str, scale: str = "common", kappa: float | None = None) -> Wheel:
    """the polynomial's (A, r, delta) of a measured quark triple, errors propagated linearly from PDG"""
    from physics.observer.particles import quark_angle as QA
    from physics.observer.particles import square_and_cube as SC
    k = float(SC.cube_weight(SECTOR[branch]) if kappa is None else kappa)
    ids, ms, f = _measured(branch, scale)
    at = f(ms)[3]
    A, r, d = _continued(branch, at, k)
    vr = vd = 0.0
    for i, pid in enumerate(ids):
        h = ms[i] * 1e-6
        up = list(ms)
        up[i] += h
        _, r2, d2 = _continued(branch, f(up)[3], k, start=(A, r, d))
        vr += ((r2 - r) / h * QA._sigma(pid)) ** 2
        vd += ((d2 - d) / h * QA._sigma(pid)) ** 2
    return Wheel(branch, scale, k, float(A), float(r), math.sqrt(vr), float(d), math.sqrt(vd))


def mass_miss(branch: str, scale: str) -> float:
    w = wheel_of(branch, scale)
    at = _measured(branch, scale)[2](_measured(branch, scale)[1])[3]
    return max(abs(a / b - 1) for a, b in zip(_masses(w.A, w.r, w.delta, w.kappa), sorted(at)))


def spread(branch: str) -> tuple[float, float]:
    """|quoted - common| of the polynomial's (delta, r): how far the scheme moves it"""
    q, c = wheel_of(branch, "quoted"), wheel_of(branch, "common")
    return abs(q.delta - c.delta), abs(q.r - c.r)


def window(branch: str, quantity: str) -> tuple[float, float]:
    """(narrow, wide): two errors at one scale; the larger of that and the scheme spread"""
    w = wheel_of(branch, "common")
    narrow = N_SIGMA * (w.delta_err if quantity == "delta" else w.r_err)
    return narrow, max(narrow, spread(branch)[0 if quantity == "delta" else 1])


def _hit(value: float, branch: str, quantity: str, which: int = 1) -> bool:
    w = wheel_of(branch, "common")
    t = w.delta if quantity == "delta" else w.r
    return abs(value - t) <= window(branch, quantity)[which]


def switch_phase(sector: str) -> float:
    from physics.observer.particles import quark_wheel as QW
    return float(QW.construction(sector)[1])


def switch_hits(sector: str) -> bool:
    return any(_hit(switch_phase(sector), b, "delta") for b in BRANCHES[sector])


def unit_amplitude_hits(sector: str) -> bool:
    from physics.observer.particles import square_and_cube as SC
    return any(_hit(SC.sector_wheel("leptons")[0], b, "r") for b in BRANCHES[sector])


def _sides(roots) -> tuple[int, int]:
    from physics.observer.particles import composites as C
    return tuple(sorted(int(x) for x in C.sides(C.vsum(tuple(roots)))))


def bundles(sector: str) -> dict[str, set]:
    """the sorted sides of the sector's objects at the switch: one right quark with its partners, the colour triple
    (the right quarks of one ring place, one of each colour), the triple with all its partners; one set of sides each"""
    from physics.modem import kind as P
    from physics.observer.particles import quark_wheel as QW
    rights = QW.right_downs() if sector == "down" else QW.right_ups()
    triples: dict = {}
    for r in rights:
        triples.setdefault(P.particle(r).places, []).append(r)
    return {
        "one right and its partners": {_sides((r,) + tuple(QW.partners(r, sector))) for r in rights},
        "colour triple": {_sides(t) for t in triples.values()},
        "colour triple and partners": {_sides(tuple(t) + tuple(a for r in t for a in QW.partners(r, sector)))
                                       for t in triples.values()},
    }


def side_product(sides: tuple[int, int]) -> float:
    lo, hi = sides
    return (1 - ((hi - lo) / (hi + lo)) ** 2) / 4


def needed_u(branch: str) -> float | None:
    """the u at which the side product (1 - u^2)/4 would be the polynomial's delta; None above 1/4"""
    d = wheel_of(branch, "common").delta
    return math.sqrt(1 - 4 * d) if d <= 0.25 else None  # number: the largest m^2/4E^2


# ------------------------------------------------------------------------------------------------ uniform forms

def _p(sector: str) -> float:
    """the share of delta's domain [0, pi/3] the sector's wide windows cover, its branches together"""
    from physics.observer.particles import angle_guesses as AG
    return min(1.0, sum(2 * window(b, "delta")[1] for b in BRANCHES[sector]) / AG.domain()["delta"])


@tick_cache()
def _uniform():
    from physics.observer.particles import angle_guesses as AG
    passes, double, single = [], [], []
    for fam in AG.DELTA_FAMILIES:
        for name, (vl, vu, vd) in AG.uniform_forms()[fam].items():
            if not AG.score(float(vl), "leptons", "delta")["narrow"]:
                continue
            passes.append(name)
            hu = [b for b in BRANCHES["up"] if _hit(float(vu), b, "delta")]
            hd = [b for b in BRANCHES["down"] if _hit(float(vd), b, "delta")]
            if hu and hd:
                double.append((fam, name, float(vu), float(vd), tuple(hu + hd)))
            elif hu or hd:
                single.append((fam, name, float(vu), float(vd), tuple(hu + hd)))
    return tuple(passes), tuple(double), tuple(single)


def uniform_count() -> dict:
    passes, double, single = _uniform()
    return {"passed": len(passes), "double_wide": len(double), "single_wide": len(single),
            "expected_wide": len(passes) * _p("up") * _p("down"), "double": list(double), "single": list(single)}


# ------------------------------------------------------------------------------------------------ the report

def _row(b: str) -> str:
    c, q = wheel_of(b, "common"), wheel_of(b, "quoted")
    return (f"{b}: r {c.r:.4f} +- {c.r_err:.4f} (quoted {q.r:.4f}), delta {c.delta:.4f} +- {c.delta_err:.4f} "
            f"(quoted {q.delta:.4f})")


def report(which: str) -> str:
    rows = "; ".join(_row(b) for s in BRANCHES.values() for b in s)
    if which == "switch":
        objs = "; ".join(f"{sec} {k} {sorted(v)} -> {side_product(min(v)):.4f}" for sec in BRANCHES
                         for k, v in bundles(sec).items())
        need = ", ".join(f"{b} {needed_u(b):.3f}" if needed_u(b) is not None else f"{b} none (delta > 1/4)"
                         for s in BRANCHES.values() for b in s)
        return (f"the switch's side product down {switch_phase('down'):.4f}, up {switch_phase('up'):.4f} against "
                f"the polynomial's wheel (kappa = 1): {rows}. The law (1 - u^2)/4 would need u = {need}; the "
                f"structure's quark objects: {objs}")
    if which == "amplitude":
        return f"the electron's r = 1 against the down quarks' polynomial r: {rows}"
    c = uniform_count()
    return (f"{c['passed']} uniform delta forms pass the leptons; {c['double_wide']} hit an up and a down branch at "
            f"once (chance gives {c['expected_wide']:.2f}), {c['single_wide']} one sector: "
            + "; ".join(f"{n} ({u:.4f}, {d:.4f}) on {h}" for _, n, u, d, h in c["double"]))
