"""The colour cube, built from E8's coloured joins (run 2890).

ONE-625: colour reaches the down quarks' mass only as a product of coloured joins closing as a colour singlet. A
coloured join k = Q + d (sum) carries Q to the conjugate of d through ad E_-k, K_k; emitted and reabsorbed it gives
a loop on the left quark, K_k^T K_k, traced over colour onto the generations. Three builds: each coloured root a
boson of its own (flavour-blind); three coloured joins of three colours (no bracket closes: not in E8); the coloured
field the lifted cycle keeps, one vector per colour, as the up quarks' Higgs was the cycle-kept vector of its roots
(ONE-623). The cube on the lifted wheel: M G, the Higgs join and the wheel M of lifted_wheel times the loop on the
incoming left quark; the loop's scale cancels in the ratios. The up quarks' coloured joins lie within a generation
(the sum join of ONE-624); the down quarks' across generations. Put in: nothing.
"""
from __future__ import annotations

import cmath
import itertools
import math
from fractions import Fraction

import numpy as np

from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
NAMES = {"down": ("Q_down", "d", True), "up": ("Q_up", "u", False)}


def _roots():
    from physics.math import e8
    return {e8.Root(r) for r in e8.ROOTS}


def _sector(sector: str):
    from physics.observer.particles import lifted_wheel as LW
    ln, rn, across = NAMES[sector]
    L = [(g, r) for g, rs in enumerate(LW.generation_roots(ln)) for r in rs]
    R = [(g, r) for g, rs in enumerate(LW.generation_roots(rn)) for r in rs]
    return L, R, across


def coloured(sector: str) -> list[tuple]:
    """the coloured roots k = Q + d of the sector's sum joins (across generations for the down, within for the up)"""
    from physics.math import e8
    roots = _roots()
    L, R, across = _sector(sector)
    out = []
    for gl, l in L:
        for gr, r in R:
            v = tuple(int(x) for x in np.array(r) + l)
            if (gl != gr) == across and e8.Root(v) in roots and v not in out:
                out.append(v)
    return out


def _K(sector: str, k: tuple) -> np.ndarray:
    """ad E_-k from the left quarks to the conjugates of the right quarks"""
    from physics.math.e8 import bracket as B
    from physics.observer.particles import lifted_wheel as LW
    L, R, _ = _sector(sector)
    H = np.zeros(B.DIM)
    H[LW._idx(tuple(-x for x in k))] = 1
    M = np.zeros((len(R), len(L)))
    for i, (_, l) in enumerate(L):
        e = np.zeros(B.DIM)
        e[LW._idx(l)] = 1
        o = B.bracket(H, e)
        for j, (_, r) in enumerate(R):
            M[j, i] = o[LW._idx(tuple(-x for x in r))]
    return M


def _on_generations(sector: str, G: np.ndarray) -> np.ndarray:
    from physics.modem import kind as P
    L, _, _ = _sector(sector)
    out = np.zeros((3, 3))
    for i, (gi, li) in enumerate(L):
        for j, (gj, lj) in enumerate(L):
            if P.particle(li).colour == P.particle(lj).colour:
                out[gi, gj] += G[i, j]
    return out


def _exact(x: float) -> Fraction:
    return Fraction(x).limit_denominator(1000)


def independent_loop(sector: str) -> Fraction | None:
    """each coloured root a boson of its own: the loop on the generations; its value if a multiple of 1, else None"""
    L, _, _ = _sector(sector)
    G = sum(_K(sector, k).T @ _K(sector, k) for k in coloured(sector))
    G3 = _on_generations(sector, G)
    return _exact(G3[0, 0]) if np.allclose(G3, G3[0, 0] * np.eye(3)) else None


def pairs_that_bracket(sector: str) -> int:
    from physics.math import e8
    roots = _roots()
    return sum(e8.Root(tuple(int(x) for x in np.array(a) + b)) in roots
               for a, b in itertools.combinations(coloured(sector), 2))


def triples_that_close(sector: str) -> int:
    """three coloured joins of three colours whose sum is a root or zero"""
    from physics.math import e8
    from physics.modem import kind as P
    roots = _roots()
    n = 0
    for t in itertools.combinations(coloured(sector), 3):
        if len({P.particle(x).colour for x in t}) < 3:
            continue
        s = tuple(int(x) for x in np.sum(t, axis=0))
        n += (not any(s)) or e8.Root(s) in roots
    return n


def kept_loop(sector: str) -> np.ndarray:
    return _kept_loop(sector).copy()


@tick_cache()
def _kept_loop(sector: str) -> np.ndarray:
    """the loop of the coloured field the lifted cycle keeps (one unit vector per colour), on the left quarks of one
    colour (the basis signs differ from colour to colour, so colours are not added up; corrected in run 2896)"""
    from physics.modem import kind as P
    from physics.observer.particles import lifted_wheel as LW
    ks = coloured(sector)
    cols = [P.particle(k).colour for k in ks]
    R = LW._restricted(ks)
    Ks = [_K(sector, k) for k in ks]
    L, _, _ = _sector(sector)
    G = np.zeros((len(L), len(L)))
    for c in sorted(set(cols)):
        idx = [i for i, x in enumerate(cols) if x == c]
        vals, vecs = np.linalg.eig(R[np.ix_(idx, idx)])
        (one,) = [n for n, v in enumerate(vals) if abs(v - 1) < 1e-9]
        w = vecs[:, one].real
        w = w / np.linalg.norm(w)
        S = sum(w[n] * Ks[i] for n, i in enumerate(idx))
        G += S.T @ S
    lefts, _ = LW._basis(sector)
    at = [[r for _, r in L].index(l) for l in lefts]
    return G[np.ix_(at, at)]


def kept_loop_commutes_with_the_cycle(sector: str) -> bool:
    _, PL, PLi, _ = _wheel(sector)
    G = kept_loop(sector)
    return bool(np.allclose(PL @ G @ PLi, G))


def kept_loop_eigenvalues(sector: str) -> tuple[Fraction, ...]:
    return tuple(_exact(x) for x in sorted(np.linalg.eigvalsh(kept_loop(sector))))


FORMS = ("built", "flipped", "divided")


@tick_cache()
def _wheel(sector: str):
    """the lifted wheel's pieces, built once: the Yukawa, the cycle on the lefts and its inverse, |c|"""
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import lifted_wheel as LW
    lefts, _ = LW._basis(sector)
    PL = LW._restricted(list(lefts))
    return LW.yukawa(sector), PL, np.linalg.inv(PL), math.sqrt(float(CM.amplitude_squared()))


def _form(sector: str, form: str) -> np.ndarray | None:
    """the cube's loop as built (G), with its flavour part's sign flipped (2 G_0 - G, G_0 its mean on the
    diagonal; the owner's proposal, 22 Dec), or dividing (G^-1)"""
    G = kept_loop(sector)
    if form == "flipped":
        return 2 * np.mean(np.diag(G)) * np.eye(3) - G
    if form == "divided":
        if abs(np.linalg.det(G)) < 1e-12:
            return None                                   # a mode the loop does not reach: nothing to divide by
        return np.linalg.inv(G)
    return G


def masses(sector: str, delta: float = 2 / 9, form: str = "built") -> list[float]:  # number: the electron's angle, one_formula.phase
    """the cube on the lifted wheel: M G at the phase delta (the leptons: G = 1, no coloured joins)"""
    Y, PL, PLi, amp = _wheel(sector)
    c = amp * cmath.exp(alphabet.i() * delta)
    M = Y @ (np.eye(3) + c * PL + np.conj(c) * PLi)
    G = np.eye(3) if sector == "leptons" else _form(sector, form)
    return sorted(float(s) ** 2 for s in np.linalg.svd(M @ G, compute_uv=False))


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    m = masses("leptons")
    return max(abs(m[1] / m[0] / (mmu / me) - 1), abs(m[2] / m[1] / (mtau / mmu) - 1))


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    m = masses(sector)
    if sector == "up":
        lo, hi = PP.window("up")[1]
        return lo <= m[2] / m[1] <= hi
    return all(lo <= x <= hi for x, (lo, hi) in zip((m[1] / m[0], m[2] / m[1]), PP.window("down")))


def reachable(form: str, both: bool, steps: int = 1201) -> bool:
    """a reading: is m_b/m_s (both: and m_s/m_d) in its window at any phase in [0, 0.6] with the cube's form"""
    from physics.observer.particles import phase_power as PP
    (a0, a1), (b0, b1) = PP.window("down")
    if _form("down", form) is None:
        return False
    for d in np.linspace(0.0, 0.6, steps):  # number: the range scanned
        m = masses("down", float(d), form)
        if b0 <= m[2] / m[1] <= b1 and (not both or a0 <= m[1] / m[0] <= a1):
            return True
    return False


def hits_flipped() -> bool:
    return reachable("flipped", True) or reachable("divided", True)


def report(sector: str) -> str:
    from physics.observer.particles import phase_power as PP
    m = masses(sector)
    if sector == "up":
        lo, hi = PP.window("up")[1]
        return (f"up with the cube at 2/9: the loop is 2 on every generation, m_t/m_c = {m[2] / m[1]:.2f} as without it, "
                f"against {lo:.1f}-{hi:.1f}")
    (a0, a1), (b0, b1) = PP.window("down")
    rows = []
    for f in FORMS:
        if _form("down", f) is None:
            rows.append(f"{f}: the loop leaves the mode apart at 0, nothing to divide by")
            continue
        x = masses("down", 2 / 9, f)  # number: the electron's angle
        light = f"{x[1] / x[0]:.2f}" if x[0] > 1e-12 * x[2] else "inf"
        rows.append(f"{f} {light}, {x[2] / x[1]:.2f} (m_b/m_s reachable at some phase "
                    f"{reachable(f, False)}, both {reachable(f, True)})")
    return (f"down with the cube at 2/9 (without it 206.77, 16.82) against m_s/m_d {a0:.1f}-{a1:.1f}, m_b/m_s "
            f"{b0:.1f}-{b1:.1f}: " + "; ".join(rows))
