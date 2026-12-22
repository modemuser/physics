"""The up quark, constructed (run 2886).

Koide's form for the leptons, read as a construction (ONE-615, ONE-616): the generation wheel is the circulant

    T = J_join + c P + conj(c) P^-1,    |c|^2 = 1/2 (the half share),   arg c = the switch's side product,

with J_join the sector's joining in the generation basis (observer.dictionary.generations: the identity for the
electrons and the down quarks, J - I for the up quarks; ONE-614) and P the name-keeping cycle of the generations;
the masses are |lambda^2 + kappa lambda^3| with lambda the values of T and kappa = triality^2 (ONE-618). With the
identity this is the electron's circulant of compound_masses, Koide's form.

A on the generations: T as above. B on the five ring places (the up quark only: u and Q both sit on single places,
so its joining is square, J - I on all five): T = (J - I)_5 + c P + conj(c) P^-1 with P the generation cycle, which
fixes the set-aside places 0 and 4; the up quarks are the three values whose vectors lie mostly on the generation
places. A and B sum the ten doublet roots the up joins through with every vev one (a choice). C makes none: the
electrons and the down quarks join their generations through one doublet root, the neutral L on {0, 4}; the up
quarks take its conjugate, which joins only the set-aside places, so the up's generation wheel has no centre,
T = c P + conj(c) P^-1. Put in: nothing.
"""
from __future__ import annotations

import cmath
import math

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("Koide's form (Koide 1982)",)
JOIN = {"leptons": ("e", "L"), "down": ("d", "Q"), "up": ("u", "Q")}


def phase(sector: str) -> float:
    """the sector's switch side product"""
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import quark_wheel as QW
    return float(CM.side_product()) if sector == "leptons" else float(QW.construction(sector)[1])


def _c(sector: str) -> complex:
    from physics.observer.particles import compound_masses as CM
    return math.sqrt(float(CM.amplitude_squared())) * cmath.exp(alphabet.i() * phase(sector))


def joining(sector: str) -> np.ndarray:
    from physics.observer.dictionary import generations as G
    return np.array(G.joining_matrix(*JOIN[sector]), dtype=complex)


def generation_wheel(sector: str) -> np.ndarray:
    """A: the joining plus the cycle's hops on the three generations"""
    P = np.roll(np.eye(3), 1, axis=0)
    c = _c(sector)
    return joining(sector) + c * P + np.conj(c) * P.T


def five_place_joining() -> np.ndarray:
    """which left Q on place j joins which right u on place i, all five places"""
    from physics.modem import kind as P
    from physics.observer.dictionary import generations as G
    from physics.observer.particles import quark_wheel as QW
    J = np.zeros((5, 5), dtype=int)
    for u in QW.right_ups():
        (i,) = P.particle(u).places
        for q in QW.partners(u, "up"):
            (j,) = P.particle(q).places
            assert G.joins(q, u)
            J[j, i] = 1
    return J


def five_place_wheel() -> np.ndarray:
    """B: the five-place joining plus the hops of the generation cycle, which fixes the set-aside places"""
    from physics.observer.dictionary import generations as G
    gens = list(G.places())
    P = np.zeros((5, 5))
    for n, g in enumerate(gens):
        P[gens[(n + 1) % 3], g] = 1
    for s in G.set_aside():
        P[s, s] = 0
    c = _c("up")
    return five_place_joining().astype(complex) + c * P + np.conj(c) * P.T


def doublet_roots(sector: str) -> set:
    """the doublet roots (name, charge, places) a sector's generations join through, from E8's signed brackets"""
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.dictionary import generations as G
    right, left = JOIN[sector]
    c = G._CHARGE[(right, left)]
    out = set()
    for i in G.places():
        for j in G.places():
            for a in G.member(left, c, i):
                for b in G.member(right, c, j):
                    if G.joins(a.root, b.root):
                        h = P.particle(tuple(y - x for x, y in zip(a.root, b.root)))
                        out.add((D.name(h), str(h.charge), tuple(h.places)))
    return out


def conjugate_joins() -> set:
    """the (Q place, u place) the conjugate of the electrons' doublet root (L-bar on {0, 4}) joins"""
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import quark_wheel as QW
    out = set()
    for u in QW.right_ups():
        for q in QW.partners(u, "up"):
            h = P.particle(tuple(y - x for x, y in zip(q, u)))
            if D.name(h) == "Lbar" and tuple(h.places) == (0, 4):
                out.add((P.particle(q).places[0], P.particle(u).places[0]))
    return out


def conjugate_wheel() -> np.ndarray:
    """C: the up's joining on the generations through the conjugate doublet (none) plus the cycle's hops"""
    P = np.roll(np.eye(3), 1, axis=0)
    c = _c("up")
    gens_joined = {(j, i) for j, i in conjugate_joins()} & {(j, i) for j in (1, 2, 3) for i in (1, 2, 3)}
    assert not gens_joined
    return c * P + np.conj(c) * P.T


def _cube_weight(sector: str) -> int:
    from physics.observer.particles import square_and_cube as SC
    return SC.cube_weight(sector)


def _mass(lam: float, kappa: int) -> float:
    return abs(lam * lam + kappa * lam ** 3)


def masses(which: str, sector: str = "up") -> list[float]:
    """the sector's three masses from construction A or B (B: the three values mostly on the generation places)"""
    k = _cube_weight(sector)
    if which == "A":
        return sorted(_mass(x, k) for x in np.linalg.eigvalsh(generation_wheel(sector)))
    if which == "C":
        return sorted(_mass(x, k) for x in np.linalg.eigvalsh(conjugate_wheel()))
    return sorted(_mass(x, k) for x, w in _five_values() if w > 0.5)


def _five_values() -> list[tuple[float, float]]:
    """(value, weight on the generation places) of B's five values"""
    from physics.observer.dictionary import generations as G
    vals, vecs = np.linalg.eigh(five_place_wheel())
    gens = list(G.places())
    return [(float(vals[n]), float(sum(abs(vecs[g, n]) ** 2 for g in gens))) for n in range(5)]


def extras() -> list[float]:
    k = _cube_weight("up")
    return sorted(_mass(x, k) for x, w in _five_values() if w <= 0.5)


def extra_heavier_than_top() -> bool:
    ms = masses("B")
    return len(ms) == 3 and all(x > ms[-1] for x in extras())


def ratios(ms) -> tuple[float, float]:
    return ms[1] / ms[0], ms[2] / ms[1]


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    a, b = ratios(masses("A", "leptons"))
    return max(abs(a / (mmu / me) - 1), abs(b / (mtau / mmu) - 1))


def hits(which: str) -> bool:
    from physics.observer.particles import phase_power as PP
    ms = masses(which)
    return len(ms) == 3 and ms[0] > 0 and all(lo <= x <= hi for x, (lo, hi) in zip(ratios(ms), PP.window("up")))


def report(which: str) -> str:
    from physics.observer.particles import phase_power as PP
    (a0, a1), (b0, b1) = PP.window("up")
    meas = f"measured m_c/m_u {a0:.0f}-{a1:.0f}, m_t/m_c {b0:.0f}-{b1:.0f}"
    ms = masses(which)
    if which == "A":
        vals = np.linalg.eigvalsh(generation_wheel("up"))
        return (f"A: the up wheel's values {np.round(vals, 4).tolist()}, masses {np.round(ms, 5).tolist()}, ratios "
                f"{ratios(ms)[0]:.1f}, {ratios(ms)[1]:.1f}; {meas}")
    if which == "C":
        vals = np.linalg.eigvalsh(conjugate_wheel())
        sq = sorted(x * x for x in vals)
        return (f"C: the centreless wheel's values {np.round(vals, 4).tolist()}; with the cube masses "
                f"{np.round(ms, 5).tolist()}, ratios {ratios(ms)[0]:.1f}, {ratios(ms)[1]:.1f}; the square alone "
                f"{sq[1] / sq[0]:.1f}, {sq[2] / sq[1]:.1f}; {meas}")
    five = ", ".join(f"{v:+.4f} ({w:.2f} on the generations)" for v, w in _five_values())
    r = f"ratios {ratios(ms)[0]:.1f}, {ratios(ms)[1]:.1f}" if len(ms) == 3 else f"{len(ms)} values mostly on the generations"
    return (f"B: five values {five}; the three up masses {np.round(ms, 5).tolist()}, {r}; the two others "
            f"{np.round(extras(), 5).tolist()}; {meas}")
