"""A square and a cube (run 2882).

The masses of a sector as one polynomial in its wheel's value,

    m_k = lambda_k^2 + kappa lambda_k^3,   lambda_k = 1 + r sqrt2 cos(delta + k turn/3),

the square the electron's two halves (observer.particles.compound_masses), the cube colour's triple, weighted by
colour's charge on the clock of three: kappa = triality^2 (math.kind), zero for every lepton and one for every
quark. The sector's wheel: r from the event of two's half share, delta the switch's side product (leptons:
observer.particles.switch_wheel; quarks: observer.particles.quark_wheel). Compared with PDG (leptons) and with the
measured quark triples at one scale (quark_angle, two errors). Put in: nothing here; the cube's weight is the
counted candidate, not a fit.
"""
from __future__ import annotations

import math

import numpy as np

from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_koide_form",)
N_SIGMA = 2
LEPTONS = ("L", "e", "Lbar", "e^c")
QUARKS = ("Q", "u", "d", "Qbar", "u^c", "d^c")


def triality_squares() -> dict:
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    out = {"lepton": set(), "quark": set()}
    for p in P.all_particles():
        n = D.name(p)
        if n in LEPTONS:
            out["lepton"].add(p.triality ** 2)
        elif n in QUARKS:
            out["quark"].add(p.triality ** 2)
    return out


@tick_cache()
def cube_weight(sector: str) -> int:
    """triality^2 of the sector's right fermion (one value per sector, checked by triality_squares)"""
    from physics.modem import kind as P
    from physics.observer.particles import quark_wheel as QW
    from physics.observer.particles import switch_wheel as SW
    root = SW.partners(SW.electrons()[0])[0] if sector == "leptons" else (QW.right_downs() if sector == "down" else QW.right_ups())[0]
    return P.particle(root).triality ** 2


def wheel(r: float, delta: float) -> list[float]:
    return [1 + r * math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3) for k in range(3)]


def masses(r: float, delta: float, kappa: float) -> list[float]:
    return sorted(x * x + kappa * x ** 3 for x in wheel(r, delta))


def koide_q(ms) -> float:
    s = [math.sqrt(x) for x in ms]
    return sum(ms) / sum(s) ** 2


@tick_cache()
def sector_wheel(sector: str) -> tuple[float, float]:
    """(r, delta) of the sector's wheel: r from the half share, delta the switch's side product"""
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import quark_wheel as QW
    if sector == "leptons":
        return math.sqrt(2 * float(CM.amplitude_squared())), float(CM.side_product())
    return QW.construction(sector)


def sector_masses(sector: str, kappa: float | None = None) -> list[float]:
    r, d = sector_wheel(sector)
    return masses(r, d, cube_weight(sector) if kappa is None else kappa)


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    m = sector_masses("leptons")
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def parameters(ms) -> tuple[float, float]:
    """Brannen's (r, delta) of a mass triple"""
    from physics.observer.particles import quark_angle as QA
    _, r, d = QA.koide_parameters([math.sqrt(x) for x in ms])
    return r, d


def _hits(sector: str, kappa: float | None = None) -> list:
    from physics.observer.particles import hand_pairing as HP
    from physics.observer.particles import quark_angle as QA
    r, d = parameters(sector_masses(sector, kappa))
    out = []
    for branch in HP.BRANCHES[sector]:
        t = QA.triple(branch, "common")
        out.append((branch, abs(r - t.r) <= N_SIGMA * t.r_err and abs(d - t.delta) <= N_SIGMA * t.delta_err, t.r, t.delta))
    return out


def hits(sector: str) -> bool:
    return any(h for _, h, _, _ in _hits(sector))


def kappa_for_r(sector: str, target_r: float) -> float | None:
    """a guide, not a result: the cube weight that would bring the predicted r to target_r on the sector's wheel"""
    f = lambda k: parameters(sector_masses(sector, k))[0] - target_r
    ks = np.linspace(0, 200, 401)  # number: a grid
    vals = [f(k) for k in ks]
    for i in range(len(ks) - 1):
        if vals[i] * vals[i + 1] <= 0:
            lo, hi = ks[i], ks[i + 1]
            for _ in range(50):  # number: halvings of the bracket
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if f(lo) * f(mid) <= 0 else (mid, hi)
            return float(lo)
    return None


def report(sector: str) -> str:
    r, d = parameters(sector_masses(sector))
    rows = []
    for branch, _, tr, td in _hits(sector):
        k = kappa_for_r(sector, tr)
        guide = (f"a cube weight of {k:.2f} would give r, then delta {parameters(sector_masses(sector, k))[1]:.4f}"
                 if k is not None else "no cube weight reaches that r")
        rows.append(f"{branch}: measured r {tr:.3f}, delta {td:.4f} ({guide}, a guide)")
    return f"kappa = {cube_weight(sector)}: the square and the cube give r = {r:.3f}, delta = {d:.4f}; " + "; ".join(rows)
