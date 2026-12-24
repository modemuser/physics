"""The down quark's joins (run 2889).

Every join E8 makes between a sector's left and right roots, all generations and all colours, by difference (r - l a
root) or by sum (r + l a root). The leptons join within a generation by the difference only (the neutral L, the
Higgs). The down quarks join within a generation by the difference (the same L) and across generations by the sum,
through coloured roots of charge -2/3; the up quarks the mirror: within by the sum, through coloured roots of charge
4/3, across by the difference, through the neutral L-bar. A sum join r + l = k carries Q to the conjugate of d
(ad E_-k), so it cannot enter the Q -> d mass matrix linearly; and no vector in the span of the down's coloured roots
is colour-blind. Colour reaches the down's mass only through a product of joins closing as a colour singlet: the
cube, not yet built. The down quarks at the electrons' phase on the lifted wheel are the target the owner expects.
Put in: nothing.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
NAMES = {"leptons": ("L", "e"), "down": ("Q_down", "d"), "up": ("Q_up", "u")}


def _all(name: str) -> list[tuple[int, tuple]]:
    from physics.observer.particles import lifted_wheel as LW
    return [(g, r) for g, rs in enumerate(LW.generation_roots(name)) for r in rs]


def _side_product(l, r) -> Fraction:
    from physics.observer.particles import composites as C
    lo, hi = sorted(int(x) for x in C.sides(C.vsum((tuple(l), tuple(r)))))
    u = Fraction(hi - lo, hi + lo)
    return (1 - u * u) / 4


def join_table() -> dict:
    """sector -> {(how, within | across): (name, charge, side product)}, each one value (checked)"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    roots = {e8.Root(r) for r in e8.ROOTS}
    out: dict = {}
    for s, (ln, rn) in NAMES.items():
        seen: dict = {}
        for gl, l in _all(ln):
            for gr, r in _all(rn):
                for how, v in (("difference", np.array(r) - l), ("sum", np.array(r) + l)):
                    v = tuple(int(x) for x in v)
                    if e8.Root(v) in roots:
                        p = P.particle(v)
                        key = (how, "within" if gl == gr else "across")
                        seen.setdefault(key, set()).add((D.name(p), str(p.charge), _side_product(l, r)))
        out[s] = {k: v.pop() for k, v in seen.items() if len(v) == 1}
        assert all(len(v) == 0 for v in seen.values())
    return out


def coloured_roots() -> list[tuple]:
    """the roots k = Q + d of the down's sum joins across generations"""
    from physics.math import e8
    roots = {e8.Root(r) for r in e8.ROOTS}
    out = []
    for gl, l in _all("Q_down"):
        for gr, r in _all("d"):
            v = tuple(int(x) for x in np.array(r) + l)
            if gl != gr and e8.Root(v) in roots and v not in out:
                out.append(v)
    return out


def coloured_roots_closed_under_the_cycle() -> bool:
    from physics.observer.particles import lifted_wheel as LW
    ks = coloured_roots()
    return {LW.cycle(k) for k in ks} == set(ks)


def cycle_kept_vectors_are_single_coloured() -> bool:
    """the lifted cycle's eigenvectors of value 1 in the span of the coloured roots: one per colour, none mixing"""
    from physics.modem import kind as P
    from physics.observer.particles import lifted_wheel as LW
    ks = coloured_roots()
    cols = [P.particle(k).colour for k in ks]
    R = LW._restricted(ks)
    out = []
    for c in sorted(set(cols)):
        idx = [i for i, x in enumerate(cols) if x == c]
        sub = R[np.ix_(idx, idx)]
        off = np.delete(R[:, idx], idx, axis=0)
        if off.any():
            return False
        vals = np.linalg.eigvals(sub)
        out.append(sum(abs(v - 1) < 1e-9 for v in vals))
    return out == [1] * len(set(cols)) and len(set(cols)) == 3


def sum_join_reach() -> tuple[float, float]:
    """|ad E_-k| from Q to d and from Q to the conjugate of d, summed over the sum joins"""
    from physics.math import e8
    from physics.math.e8 import bracket as B
    from physics.observer.particles import lifted_wheel as LW
    roots = {e8.Root(x) for x in e8.ROOTS}
    to_d = to_dbar = 0.0
    for _, l in _all("Q_down"):
        for _, r in _all("d"):
            k = tuple(int(x) for x in np.array(r) + l)
            if e8.Root(k) not in roots:
                continue
            H = np.zeros(B.DIM)
            H[LW._idx(tuple(-x for x in k))] = 1
            e = np.zeros(B.DIM)
            e[LW._idx(l)] = 1
            out = B.bracket(H, e)
            to_d += abs(out[LW._idx(r)])
            to_dbar += abs(out[LW._idx(tuple(-x for x in r))])
    return to_d, to_dbar


def masses_at(delta: float) -> list[float]:
    """the down quarks on the lifted wheel at the phase delta"""
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import lifted_wheel as LW
    Y = LW.yukawa("down")
    lefts, _ = LW._basis("down")
    PL = LW._restricted(list(lefts))
    c = math.sqrt(float(CM.amplitude_squared())) * cmath.exp(alphabet.i() * delta)
    M = Y @ (np.eye(3) + c * PL + np.conj(c) * np.linalg.inv(PL))
    return sorted(float(s) ** 2 for s in np.linalg.svd(M, compute_uv=False))


def down_at_two_ninths_hits() -> bool:
    from physics.observer.particles import phase_power as PP
    m = masses_at(2 / 9)  # number: the electron's angle
    return all(lo <= x <= hi for x, (lo, hi) in zip((m[1] / m[0], m[2] / m[1]), PP.window("down")))


def report() -> str:
    from physics.observer.particles import phase_power as PP
    m = masses_at(2 / 9)  # number: the electron's angle
    (a0, a1), (b0, b1) = PP.window("down")
    return (f"the down quarks at 2/9 on the lifted wheel: {m[1] / m[0]:.2f}, {m[2] / m[1]:.2f} (the leptons' ratios: "
            f"same Higgs root, orthogonal Yukawa) against m_s/m_d {a0:.1f}-{a1:.1f}, m_b/m_s {b0:.1f}-{b1:.1f}; the "
            f"colour piece (a product of the coloured sum joins closing as a colour singlet) not yet built")
