"""The cube's own phase (run 2884).

One wheel for every sector, the electron's (r = 1 from the half share, the square's phase delta_2 = 2/9 the switch's
side product; observer.particles.compound_masses), and the polynomial of run 2882 with the cube carrying its own
phase:

    m_k = A (lambda_k(delta_2)^2 + kappa lambda_k(delta_3)^3),   lambda_k(delta) = 1 + r sqrt2 cos(delta + k turn/3),

kappa = triality^2 (observer.particles.square_and_cube.cube_weight). The cube's phase is counted from three ideas:
the phase goes with the power (a phase per factor: delta_3 = (3/2) delta_2), the cube turns the other way (the down
three runs P where the electron's runs P^-1, ONE-617), and the colour triple's turn shifts the cube by a third of a
turn. A negative value is a Dirac mass with a sign, which rotates away: the mass is |m_k| (since run 2885; run
2884 first counted it as a miss). A single wheel cannot see a sense: delta -> -delta only renames the generations (masses_one_wheel). Only A is
free: each variant predicts both mass ratios of both quark sectors. Compared with PDG (leptons) and the quark triples
of quark_angle at one scale, widened by two errors (window). Put in: nothing.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("Koide's form (Koide 1982), Brannen's r and delta",)
N_SIGMA = 2
POWER = Fraction(3, 2)                              # the cube's power over the square's
FAMILIES = ("power", "sense", "colour turn")
SECTORS = ("down", "up")


def _third() -> float:
    from physics.math import alphabet
    return float(alphabet.turn()) / 3


WHEELS = ("electron", "own")


def square_phase(sector: str = "leptons", wheel: str = "electron") -> float:
    """the square's phase: the electron's switch side product (2/9), or the sector's own (ONE-617)"""
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import quark_wheel as QW
    if wheel == "electron" or sector == "leptons":
        return float(CM.side_product())
    return float(QW.construction(sector)[1])


def amplitude() -> float:
    from physics.observer.particles import compound_masses as CM
    return math.sqrt(2 * float(CM.amplitude_squared()))


@lru_cache(maxsize=None)
def _variants(sector: str = "leptons", wheel: str = "electron") -> dict[str, tuple[str, float]]:
    d, p, t = square_phase(sector, wheel), float(POWER), _third()
    return {
        "power": ("power", p * d),
        "sense": ("sense", -d),
        "sense with the power": ("sense", -p * d),
        "colour turn +": ("colour turn", d + t),
        "colour turn -": ("colour turn", d - t),
        "colour turn + with the power": ("colour turn", p * d + t),
        "colour turn - with the power": ("colour turn", p * d - t),
    }


VARIANTS = tuple(_variants())


def _lam(r: float, delta: float) -> list[float]:
    return [1 + r * math.sqrt(2) * math.cos(delta + 2 * math.pi * k / 3) for k in range(3)]


def masses_one_wheel(delta: float) -> list[float]:
    return sorted(round(x * x, 12) for x in _lam(amplitude(), delta))


def masses(variant: str, sector: str, wheel: str = "electron", r: float | None = None) -> list[float]:
    from physics.observer.particles import square_and_cube as SC
    r = amplitude() if r is None else r
    kappa = SC.cube_weight(sector)
    d3 = _variants(sector, wheel)[variant][1]
    return sorted(abs(a * a + kappa * b ** 3) for a, b in zip(_lam(r, square_phase(sector, wheel)), _lam(r, d3)))


def ratios(ms) -> tuple[float, float]:
    return ms[1] / ms[0], ms[2] / ms[1]


def lepton_ratio_miss(variant: str, wheel: str = "electron") -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    a, b = ratios(masses(variant, "leptons", wheel))
    return max(abs(a / (mmu / me) - 1), abs(b / (mtau / mmu) - 1))


@lru_cache(maxsize=None)
def window(sector: str) -> tuple[tuple[float, float], tuple[float, float]]:
    """the measured ratios m_2/m_1 and m_3/m_2 with the three masses at one scale, widened by two PDG errors. Until run
    2935 it ran from the ratio of the quoted masses, each at its own scale and so no ratio of like with like. The
    running is one loop; at three loops m_t/m_c is a fifth higher and m_b/m_s six per cent (run 2935's lab notes)"""
    from physics.data import pdg as M
    from physics.observer.particles import quark_angle as QA
    rel = [QA._sigma(p) / M.mass(p).value for p in QA.TRIPLES[sector]]
    ms = QA.triple(sector, "common").masses
    out = []
    for i in (0, 1):
        q = ms[i + 1] / ms[i]
        e = N_SIGMA * q * math.hypot(rel[i], rel[i + 1])
        out.append((q - e, q + e))
    return tuple(out)


def hits(variant: str, sector: str, wheel: str = "electron") -> bool:
    rs = ratios(masses(variant, sector, wheel))
    return all(lo <= x <= hi for x, (lo, hi) in zip(rs, window(sector)))


def family_hits(family: str, wheel: str = "electron") -> bool:
    return any(hits(v, "down", wheel) and hits(v, "up", wheel) for v, (f, _) in _variants().items() if f == family)


def r_guide(variant: str, sector: str, wheel: str = "electron") -> tuple[float, float, float] | None:
    """a guide, not a result: the amplitude r in [0.5, 1.5] that brings m_2/m_1 nearest the window's middle, and the
    two ratios there"""
    (lo, hi), _ = window(sector)
    mid = math.sqrt(lo * hi)
    best = None
    for r in np.linspace(0.5, 1.5, 1001):
        ms = masses(variant, sector, wheel, float(r))
        if ms[0] <= 0:
            continue
        a, b = ratios(ms)
        miss = abs(math.log(a / mid))
        if best is None or miss < best[0]:
            best = (miss, float(r), a, b)
    return None if best is None else best[1:]


def report(family: str, wheel: str = "electron") -> str:
    rows = []
    for v, (f, _) in _variants().items():
        if f != family:
            continue
        parts = []
        for s in SECTORS:
            d3 = _variants(s, wheel)[v][1]
            ms = masses(v, s, wheel)
            a, b = ratios(ms)
            g = r_guide(v, s, wheel)
            gs = f"; at r {g[0]:.3f} (a guide) {g[1]:.1f}, {g[2]:.1f}" if g else ""
            parts.append(f"{s} (delta_3 {d3:+.4f}) {a:.1f}, {b:.1f}{gs}")
        rows.append(f"{v}: " + "; ".join(parts))
    meas = "; ".join(f"{s} m2/m1 {w[0][0]:.1f}-{w[0][1]:.1f}, m3/m2 {w[1][0]:.1f}-{w[1][1]:.1f}"
                     for s in SECTORS for w in (window(s),))
    return f"{wheel} wheel; measured: {meas}. Predicted: " + " | ".join(rows)
