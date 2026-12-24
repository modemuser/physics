"""The lift of the lightest mode: one field of E8 as a group element (run 2891).

ONE-626: both quark sectors miss in the lightest mode on the lifted wheel, a near-cancellation no dressing of order
one undoes. Phi = E_h + sum over colours of S_c: the Higgs vector of lifted_wheel (weights with largest 1) and the
coloured field the lifted cycle keeps (colour_cube), S_c = sum w (E_k + E_-k), weights with largest 1, as the unit
coefficients of the Tits lift. The mass block is the left-to-right block of exp(ad Phi) on lifted_wheel's colour,
times the wheel W = 1 + c P + conj(c) P^-1 at the electrons' phase 2/9 (ONE-624). Third order holds the loop on
either leg (ONE-626) and the path with the Higgs inside the loop; all orders are kept. Put in: nothing (the unit
weights are the lift's).
"""
from __future__ import annotations

from collections.abc import Mapping
import cmath
import math

import numpy as np

from physics.observer.particles.mass_choices import mass_cache
from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _coloured_field(sector: str) -> list[tuple[tuple, float]]:
    """(root, weight) of the cycle-kept coloured field, E_k and E_-k each, weights with largest 1 per colour"""
    from physics.modem import kind as P
    from physics.observer.particles import colour_cube as CC
    from physics.observer.particles import lifted_wheel as LW
    if sector == "leptons":
        return []
    ks = CC.coloured(sector)
    cols = [P.particle(k).colour for k in ks]
    R = LW._restricted(ks)
    out = []
    for c in sorted(set(cols)):
        idx = [i for i, x in enumerate(cols) if x == c]
        vals, vecs = np.linalg.eig(R[np.ix_(idx, idx)])
        (one,) = [n for n, v in enumerate(vals) if abs(v - 1) < 1e-9]
        w = vecs[:, one].real
        w = w / w[np.argmax(abs(w))]
        for n, i in enumerate(idx):
            out += [(ks[i], float(w[n])), (tuple(-x for x in ks[i]), float(w[n]))]
    return out


@tick_cache()
def group_element(sector: str) -> np.ndarray:
    """exp(ad Phi) on the 248"""
    from scipy.linalg import expm

    from physics.observer.particles import lifted_wheel as LW
    hs, w = LW.higgs(sector)
    A = sum(float(x) * LW._ad(h) for h, x in zip(hs, w))
    for k, x in _coloured_field(sector):
        A = A + x * LW._ad(k)
    return expm(A)


def block(sector: str, lefts, rights) -> np.ndarray:
    """B[j, i]: the coefficient of E_(right_j) in exp(ad Phi) E_(left_i)"""
    from physics.observer.particles import lifted_wheel as LW
    U = group_element(sector)
    return np.array([[U[LW._idx(r), LW._idx(l)] for l in lefts] for r in rights])


def mass_block(sector: str) -> np.ndarray:
    from physics.observer.particles import lifted_wheel as LW
    lefts, rights = LW._basis(sector)
    return block(sector, lefts, rights)


def colour_blocks_agree(sector: str) -> bool:
    """the left-to-right block on each colour (left colour a, right the colour that joins it) agrees up to sign"""
    from physics.observer.dictionary import generations as G
    from physics.observer.particles import lifted_wheel as LW
    ln, rn = LW.SECTORS[sector]
    L, R = LW.generation_roots(ln), LW.generation_roots(rn)
    out = []
    for a in range(len(L[0])):
        lefts = [L[g][a] for g in range(3)]
        rights = []
        for g in range(3):
            ok = [r for r in R[g] if any(G.joins(l, r) for l in lefts)]
            rights.append(ok[0])
        out.append(np.abs(block(sector, lefts, rights)))
    return all(np.allclose(b, out[0]) for b in out)


def lepton_block_is_the_yukawa() -> bool:
    from physics.observer.particles import lifted_wheel as LW
    return np.allclose(mass_block("leptons"), LW.yukawa("leptons"))


@tick_cache()
def _wheel(sector: str):
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import lifted_wheel as LW
    lefts, _ = LW._basis(sector)
    PL = LW._restricted(list(lefts))
    return PL, np.linalg.inv(PL), math.sqrt(float(CM.amplitude_squared()))


def masses(sector: str, delta: float = 2 / 9) -> list[float]:  # number: the electron's angle, one_formula.phase
    PL, PLi, amp = _wheel(sector)
    c = amp * cmath.exp(alphabet.i() * delta)
    M = mass_block(sector) @ (np.eye(3) + c * PL + np.conj(c) * PLi)
    return sorted(float(s) ** 2 for s in np.linalg.svd(M, compute_uv=False))


def block_is_cycle_invariant(sector: str) -> bool:
    """Y^-1 B commutes with the lifted cycle on the lefts (the up: B itself, its Yukawa singular)"""
    from physics.observer.particles import lifted_wheel as LW
    PL, _, _ = _wheel(sector)
    B = mass_block(sector)
    C = B if sector == "up" else np.linalg.inv(LW.yukawa(sector)) @ B
    return bool(np.allclose(C @ PL, PL @ C))


def bare_ratios(delta: float = 2 / 9) -> tuple[float, float]:  # number: the electron's angle, one_formula.phase
    """the wheel alone: the masses (1 + sqrt2 cos(delta + 2 pi k / 3))^2, ratios of the sorted three"""
    m = sorted((1 + math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3)) ** 2 for k in range(3))
    return m[1] / m[0], m[2] / m[1]


def heaviest_factor(sector: str) -> float:
    """f^2: how much the block raises the heaviest wheel mode's m^2 against the two lighter (the same on both)"""
    return ratios(sector)[1] / bare_ratios()[1]


@mass_cache()
def down_needs() -> Mapping:
    """a reading: the phases that put m_s/m_d in its window (the wheel alone sets it), and the f^2 that m_b/m_s then
    needs"""
    from physics.observer.particles import phase_power as PP
    (a0, a1), (b0, b1) = PP.window("down")
    ds = [d for d in np.linspace(0.10, 0.25, 15001) if a0 <= bare_ratios(float(d))[0] <= a1]  # number: a grid
    lo, hi = min(ds), max(ds)
    return {"phase": (lo, hi), "f2": (b0 / bare_ratios(lo)[1], b1 / bare_ratios(hi)[1])}


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    m = masses("leptons")
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def ratios(sector: str) -> tuple[float, float]:
    m = masses(sector)
    return (m[1] / m[0] if m[0] > 1e-12 * m[2] else math.inf), m[2] / m[1]


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(sector), PP.window(sector)))


def report(sector: str) -> str:
    from physics.observer.particles import phase_power as PP
    (a0, a1), (b0, b1) = PP.window(sector)
    r1, r2 = ratios(sector)
    B = mass_block(sector)
    extra = ""
    if sector == "down":
        n = down_needs()
        extra = (f"; the block is cycle-invariant, so m_s/m_d is the wheel's alone at the phase: it needs "
                 f"[{n['phase'][0]:.4f}, {n['phase'][1]:.4f}], and m_b/m_s then needs the heaviest mode raised by "
                 f"f^2 in [{n['f2'][0]:.3f}, {n['f2'][1]:.3f}]; exp(ad Phi) gives f^2 = {heaviest_factor('down'):.4f}")
    return extra and (f"{sector} at 2/9 with exp(ad Phi): ratios {r1:.2f}, {r2:.2f} against {a0:.1f}-{a1:.1f}, "
                      f"{b0:.1f}-{b1:.1f}" + extra) or (f"{sector} at 2/9 with exp(ad Phi): ratios {r1:.2f}, {r2:.2f} against {a0:.1f}-{a1:.1f}, {b0:.1f}-{b1:.1f}; "
            f"the block {np.round(B, 4).tolist()}, masses {np.round(masses(sector), 6).tolist()}")
