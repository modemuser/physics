"""The quarks' phase, constructed (run 2888).

On the lifted wheel (observer.particles.lifted_wheel, ONE-623) the electron's phase 2/9 is the side product
(1 - u^2)/4 of one object: a generation's left and right, fused, where E8 joins them. The rule for every sector: the
phase is the side product of the generation's left and right roots that E8 joins, by their difference (a Higgs
root) or by their sum. The electrons and the down quarks join their own generation by the difference; the up quarks
only by the sum, the two colours unlike (colour's antisymmetric triple), the like-coloured pair not at all. The rule
leaves no choice: one value per sector (rule_phases). The masses from the lifted wheel's M = Y (1 + c P_L + conj(c)
P_L^-1) with arg c the rule's phase. Put in: nothing.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
SECTORS = ("leptons", "down", "up")


def _joins(sector: str) -> dict:
    """(how, sides, side product) -> count over the generation's left and right roots (all colours) E8 joins"""
    from physics.math import e8
    from physics.observer.particles import composites as C
    from physics.observer.particles import lifted_wheel as LW
    roots = {e8.Root(r) for r in e8.ROOTS}
    ln, rn = LW.SECTORS[sector]
    out: dict = {}
    for g in range(3):
        for l in LW.generation_roots(ln)[g]:
            for r in LW.generation_roots(rn)[g]:
                how = tuple(k for k, v in (("difference", np.array(r) - l), ("sum", np.array(r) + l))
                            if e8.Root(tuple(int(x) for x in v)) in roots)
                if how:
                    lo, hi = sorted(int(x) for x in C.sides(C.vsum((l, r))))
                    u = Fraction(hi - lo, hi + lo)
                    key = (how, (lo, hi), (1 - u * u) / 4)
                    out[key] = out.get(key, 0) + 1
    return out


def rule_phases() -> dict:
    """sector -> (how E8 joins the generation's left and right, the side product); one value each (checked)"""
    out = {}
    for s in SECTORS:
        (key,) = _joins(s)
        how, _, d = key
        (h,) = how
        out[s] = (h, d)
    return out


def needed(sector: str) -> dict:
    """a reading, not a result: the phases on the lifted wheel (r = 1, the square) that put each measured ratio in
    its window; the up's lightest is massless there, so only m_t/m_c"""
    from physics.observer.particles import phase_power as PP
    lam = lambda d: [1 + math.sqrt(2) * math.cos(d + alphabet.turn() * k / 3) for k in range(3)]
    ds = np.linspace(0, alphabet.half_turn() / 12 - 1e-6, 20001)  # number: a grid
    out = {}
    if sector == "up":
        (lo, hi) = PP.window("up")[1]
        ok = [d for d in ds if lo <= (lam(d)[2] / lam(d)[1]) ** 2 <= hi]
        out["m_t/m_c"] = (min(ok), max(ok)) if ok else None
        return out
    for i, name in ((0, "m_2/m_1"), (1, "m_3/m_2")):
        lo, hi = PP.window(sector)[i]
        ok = []
        for d in ds:
            m = sorted(x * x for x in lam(d))
            if lo <= m[i + 1] / m[i] <= hi:
                ok.append(d)
        out[name] = (min(ok), max(ok)) if ok else None
    return out


def masses(sector: str) -> list[float]:
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import lifted_wheel as LW
    Y = LW.yukawa(sector)
    lefts, _ = LW._basis(sector)
    PL = LW._restricted(list(lefts))
    c = math.sqrt(float(CM.amplitude_squared())) * cmath.exp(alphabet.i() * float(rule_phases()[sector][1]))
    M = Y @ (np.eye(3) + c * PL + np.conj(c) * np.linalg.inv(PL))
    return sorted(float(s) ** 2 for s in np.linalg.svd(M, compute_uv=False))


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    m = masses("leptons")
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def top_over_charm() -> float:
    m = masses("up")
    return m[2] / m[1]


def up_hits() -> bool:
    from physics.observer.particles import phase_power as PP
    lo, hi = PP.window("up")[1]
    return lo <= top_over_charm() <= hi


def down_hits() -> bool:
    from physics.observer.particles import phase_power as PP
    m = masses("down")
    return all(lo <= x <= hi for x, (lo, hi) in zip((m[1] / m[0], m[2] / m[1]), PP.window("down")))


def report(sector: str) -> str:
    from physics.observer.particles import quark_angle as QA
    how, d = rule_phases()[sector]
    m = masses(sector)
    need = "; ".join(f"{k} needs delta in [{v[0]:.4f}, {v[1]:.4f}]" if v else f"{k}: no phase"
                     for k, v in needed(sector).items())
    if sector == "up":
        tc = {s: QA.triple("up", s).masses[2] / QA.triple("up", s).masses[1] for s in ("quoted", "common")}
        return (f"up: joined by the {how}, phase {d} = {float(d):.4f}; masses {np.round(m, 6).tolist()} (the lightest "
                f"massless), m_t/m_c = {top_over_charm():.2f} against {tc['common']:.1f} at one scale, "
                f"{tc['quoted']:.1f} quoted; {need} (a reading)")
    return (f"down: joined by the {how}, phase {d} = {float(d):.4f}; ratios {m[1] / m[0]:.1f}, {m[2] / m[1]:.2f}; "
            f"{need} (a reading)")
