"""Composites on the holon's sides: the rule of composition, what X, W and the gluon are made of, and the hadrons
(run 2575; exploring: a match is a guide).

The sides. Each root a has two sides (E_e, E_o), the squared bits of its day on even and odd ticks
(modem.screen.reflect.sides). The day's bit at tick t is g_t(a) = <row, w^t a>, linear in a, so
    E_e(a) = sum_{t even} g_t(a)^2,   E_o(a) = sum_{t odd} g_t(a)^2
are quadratic forms, defined on every vector of the lattice, not only on roots. With
    E = E_e + E_o,   D = E_e - E_o,   m^2 = 4 E_e E_o = E^2 - D^2,
E reads as an energy and D as a momentum, and u = D/E is run 2570's u.

The rule of composition. For any two vectors
    sides(a + b) = sides(a) + sides(b) - defect(a, b),   defect = -2 (B_e(a, b), B_o(a, b)),
B the bilinear forms of the sides. Two rules follow, and they differ by the defect:
    parts   the sides of the parts summed: (sum E, sum D), the invariant mass of free parts (four-momenta added);
    whole   the sides of the summed vector: the parts fused into one vector of the lattice.
census() says on how many root sums alpha + beta = gamma the two agree, and the sign of the defect there.

The hadrons. A hadron is a set of quark roots from hadrons.baryon / hadrons.meson (colourless, Pauli checked; u, d at
one ring place, s the d of another). Its content is one of
    left          the Q roots (left-handed quarks; an antiquark the conjugate root);
    left+gluons   the same and one gluon for each pair of quarks: three gluons of a colour cycle for a baryon (the
                  owner's "1.5 doublets plus 3 gluons"), one gluon for a meson;
    right         each quark by its singlet kind (u or d; the conjugates u^c, d^c have the same sides);
    dirac         each quark by its Q root and its singlet kind.
COMPOSITIONS are the five pairs tried: parts on the four contents, whole on the left quarks (whole on left+gluons is
the same, since a colour cycle of gluons sums to the zero vector). The comparison with the PDG (data.pdg)
is by ratios to the proton and by the signs of three splittings.
"""
from __future__ import annotations

import math
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math import kind as P
from physics.cache import freeze
from physics.math.e8 import inner
from physics.modem.screen import reflect
from physics.observer.particles import hadrons as H
from physics.data import pdg as M
from physics.observer.particles.quark_angle import side_product
from physics.observer import dictionary

Sides = tuple[int, int]
RANK = len(P.CS5[0])                                       # the eight coordinates of a root

# ------------------------------------------------------------------------------------------------ sides as a form

def sides(v) -> Sides:
    """(E_e, E_o) of any vector of the lattice (modem.screen.reflect.sides read as a quadratic form)."""
    return reflect.sides(tuple(v))


def add(*ss: Sides) -> Sides:
    return (sum(s[0] for s in ss), sum(s[1] for s in ss))


def vsum(vs) -> tuple[int, ...]:
    return tuple(sum(x) for x in zip(*vs))


def energy_momentum(s: Sides) -> tuple[int, int]:
    """(E, D) = (E_e + E_o, E_e - E_o)"""
    return s[0] + s[1], s[0] - s[1]


def mass_squared(s: Sides) -> int:
    """m^2 = 4 E_e E_o = E^2 - D^2"""
    return 4 * s[0] * s[1]


def mass(s: Sides) -> float:
    return math.sqrt(mass_squared(s))


def u_of(s: Sides) -> Fraction | None:
    """u = D/E, signed; None for the zero vector"""
    E, D = energy_momentum(s)
    return Fraction(D, E) if E else None


def angle(s: Sides) -> Fraction | None:
    """the side product at the sides' u: sigma_e sigma_o = (1 - u^2)/4 (the side shares, not the tick shares'
    alpha omega)"""
    u = u_of(s)
    return None if u is None else side_product(u)


def _basis() -> list[tuple[int, ...]]:
    return [tuple(int(i == j) for j in range(RANK)) for i in range(RANK)]


@lru_cache(maxsize=1)
def forms() -> tuple[np.ndarray, np.ndarray]:
    """the matrices of E_e and E_o on the eight coordinates, from the sides of the basis vectors and their pair sums"""
    b = _basis()
    out = []
    for side in range(len(Sides.__args__)):
        F = np.zeros((RANK, RANK))
        for i in range(RANK):
            F[i, i] = sides(b[i])[side]
            for j in range(i + 1, RANK):
                F[i, j] = F[j, i] = (sides(vsum((b[i], b[j])))[side] - sides(b[i])[side] - sides(b[j])[side]) / 2
        out.append(F)
    return freeze((out[0], out[1]))


def form_reproduces_sides() -> bool:
    """the two matrices give the sides of all 240 roots"""
    Fe, Fo = forms()
    return all(sides(p.root) == (round(np.array(p.root) @ Fe @ np.array(p.root)),
                                 round(np.array(p.root) @ Fo @ np.array(p.root))) for p in P.all_particles())


def _metric() -> np.ndarray:
    b = _basis()
    return np.array([[inner(x, y) for y in b] for x in b], dtype=float)


def energy_spectrum() -> dict[int, int]:
    """eigenvalues of E against E8's metric, with their multiplicities"""
    Fe, Fo = forms()
    ev = np.linalg.eigvals(np.linalg.solve(_metric(), Fe + Fo)).real
    return dict(sorted(Counter(int(round(x)) for x in ev).items()))


def momentum_rank(rel_tol: float = 1e-9) -> int:
    """the rank of the form D = E_e - E_o"""
    Fe, Fo = forms()
    ev = np.linalg.eigvalsh(Fe - Fo)
    return int(sum(abs(x) > rel_tol * max(abs(ev)) for x in ev))


# ------------------------------------------------------------------------------------------------ root sums

def defect(a, b) -> Sides:
    """sides(a) + sides(b) - sides(a + b): what the fusing releases"""
    s, t, g = sides(a), sides(b), sides(vsum((a, b)))
    return (s[0] + t[0] - g[0], s[1] + t[1] - g[1])


@lru_cache(maxsize=1)
def root_sums() -> tuple[tuple[P.Particle, P.Particle, P.Particle], ...]:
    """every unordered pair of roots whose sum is a root: (gamma, alpha, beta)"""
    roots = {p.root: p for p in P.all_particles()}
    ps = P.all_particles()
    out = []
    for i, a in enumerate(ps):
        for b in ps[i + 1:]:
            g = vsum((a.root, b.root))
            if g in roots:
                out.append((roots[g], a, b))
    return tuple(out)


def census() -> dict[str, int]:
    """on how many root sums the sides add (as they are, or with one part's sides exchanged), on how many the defect
    is >= 0 on both sides, and on how many its energy E is >= 0"""
    out = Counter()
    for g, a, b in root_sums():
        out["root sums"] += 1
        d = defect(a.root, b.root)
        sa, sb, sg = sides(a.root), sides(b.root), sides(g.root)
        out["additive"] += d == (0, 0)
        out["additive exchanged"] += d != (0, 0) and sg in (add(sa, sb[::-1]), add(sa[::-1], sb))
        out["binding on both sides"] += min(d) >= 0
        out["energy released"] += sum(d) >= 0
    return dict(out)


@lru_cache(maxsize=1)
def vertices() -> Mapping[tuple[str, str, str], frozenset]:
    """(gamma's kind, the two parts' kinds sorted) -> the defects that occur"""
    out: dict[tuple[str, str, str], set] = {}
    for g, a, b in root_sums():
        key = (dictionary.name(g),) + tuple(sorted((dictionary.name(a), dictionary.name(b))))
        out.setdefault(key, set()).add(defect(a.root, b.root))
    return freeze({k: frozenset(v) for k, v in out.items()})


def made_of(kind: str) -> dict[tuple[str, str], frozenset]:
    """the pairs of kinds that sum to a root of this kind, with their defects"""
    return {k[1:]: v for k, v in vertices().items() if k[0] == kind}


def additive_vertices() -> set[tuple[str, str, str]]:
    """the kind triples on which the sides add with no defect"""
    return {k for k, v in vertices().items() if v == {(0, 0)}}


def kind_energy_momentum() -> dict[str, tuple[int, int]]:
    """(E, |D|) of each kind (one value per kind, run 2570)"""
    out = {}
    for p in P.all_particles():
        E, D = energy_momentum(sides(p.root))
        out[dictionary.name(p)] = (E, abs(D))
    return out


def pair_u(kind_a: str, kind_b: str) -> Counter:
    """every pair of roots of two kinds summed as one vector: (<a, b>, share a ring place, |u|, charge) -> count"""
    out = Counter()
    for a in dictionary.of(kind_a):
        for b in dictionary.of(kind_b):
            s = sides(vsum((a.root, b.root)))
            u = u_of(s)
            out[(inner(a.root, b.root), bool(set(a.places) & set(b.places)), None if u is None else abs(u),
                 a.charge + b.charge)] += 1
    return out


# ------------------------------------------------------------------------------------------------ the hadrons

U, D_, S = H.UP, H.DOWN, H.STRANGE
BARYON, MESON = "baryon", "meson"
HADRONS: dict[str, tuple[str, tuple, str]] = {           # name -> (shape, flavours, PDG particle id)
    "p": (BARYON, (U, U, D_), "S016"),
    "n": (BARYON, (U, D_, D_), "S017"),
    "Delta++": (BARYON, (U, U, U), "B033"),               # the PDG's Delta(1232), charges mixed
    "Lambda": (BARYON, (U, D_, S), "S018"),
    "Sigma+": (BARYON, (U, U, S), "S019"),
    "Xi0": (BARYON, (U, S, S), "S023"),
    "Omega-": (BARYON, (S, S, S), "S024"),
    "pi+": (MESON, (U, D_), "S008"),
    "pi0": (MESON, (U, U), "S009"),
    "K+": (MESON, (U, S), "S010"),
    "K0": (MESON, (D_, S), "S011"),
    "omega": (MESON, (U, U), "M001"),                     # the vector meson of the pi0's content (no rho mass in the table)
    "phi": (MESON, (S, S), "M004"),
}
SINGLET = {"u": "u", "d": "d"}                            # a quark's right-handed singlet kind, by its T3 kind
CONTENTS = ("left", "left+gluons", "right", "dirac")
COMPOSITIONS = (("parts", "left"), ("parts", "left+gluons"), ("parts", "right"), ("parts", "dirac"), ("whole", "left"))
RATIOS = ("Delta++", "Lambda", "Sigma+", "Xi0", "Omega-", "pi+", "K+", "omega", "phi")   # each against the proton
SIGNS = (("n", "p"), ("pi+", "pi0"), ("K0", "K+"))
MATCH_TOL = 5 * 10 ** -2                                   # a ratio matches within 5 per cent (this run's choice)


def quark_roots(name: str) -> list[P.Particle]:
    shape, fl, _ = HADRONS[name]
    return H.baryon(*fl) if shape == BARYON else H.meson(*fl)


def gluon_cycle() -> list[P.Particle]:
    """three gluon roots whose colour weights run round the three colours (the colourless set of three)"""
    by_colour = {p.colour: p for p in dictionary.of("gluon")}
    n = len(P.COLOUR)
    cyc = []
    for i in range(n):
        w = [0] * n
        w[i], w[(i + 1) % n] = 1, -1
        cyc.append(by_colour[tuple(w)])
    return cyc


def gluon_cycle_vector() -> tuple[int, ...]:
    return vsum(g.root for g in gluon_cycle())


def sides_of(shape: str, fl: tuple, rule: str, content: str) -> Sides:
    """the sides of a set of quarks of the given shape and flavours under a rule and a content (the hadrons' table and
    any other flavour set, run 2797: d dbar)"""
    qs = H.baryon(*fl) if shape == BARYON else H.meson(*fl)
    k = len(fl)
    gluons = gluon_cycle()[:k * (k - 1) // 2]              # one gluon for each pair of quarks
    if rule == "whole":
        extra = gluons if content == "left+gluons" else []
        if content not in ("left", "left+gluons"):
            raise ValueError("the whole rule needs roots: left quarks")
        return sides(vsum([p.root for p in qs + extra]))
    parts = []
    if content in ("left", "left+gluons", "dirac"):
        parts += [sides(p.root) for p in qs]
    if content in ("right", "dirac"):
        parts += [sides(dictionary.of(SINGLET[f[0]])[0].root) for f in fl]
    if content == "left+gluons":
        parts += [sides(g.root) for g in gluons]
    return add(*parts)


def composite_sides(name: str, rule: str, content: str) -> Sides:
    shape, fl, _ = HADRONS[name]
    return sides_of(shape, fl, rule, content)


def table(rule: str, content: str) -> dict[str, dict]:
    """every hadron: sides, u, the side product (angle), mass on the sides"""
    out = {}
    for name in HADRONS:
        s = composite_sides(name, rule, content)
        out[name] = {"sides": s, "u": u_of(s), "angle": angle(s), "mass": mass(s)}
    return out


def binding(name: str) -> Sides:
    """parts minus whole for the left quarks: > 0 bound, < 0 heavier than its parts"""
    p, w = composite_sides(name, "parts", "left"), composite_sides(name, "whole", "left")
    return (p[0] - w[0], p[1] - w[1])


def summed_kind(name: str) -> str | None:
    """the kind of the summed quark vector when it is a root"""
    v = vsum(p.root for p in quark_roots(name))
    return dictionary.name(P.particle(v)) if inner(v, v) == inner(P.all_particles()[0].root, P.all_particles()[0].root) else None


def whole_place_independent() -> bool:
    """the whole rule's table is the same for every choice of the two families' ring places"""
    ref = None
    places = range(len(P.CSB5))
    for a in places:
        for b in places:
            if a == b:
                continue
            u, d, s = ("u", a), ("d", a), ("d", b)
            got = tuple(sides(vsum(p.root for p in qs)) for qs in (
                H.baryon(u, u, d), H.baryon(u, u, u), H.baryon(u, d, s), H.baryon(s, s, s),
                H.meson(u, d), H.meson(u, s), H.meson(d, s)))
            ref = ref or got
            if got != ref:
                return False
    return True


def _measured(name: str) -> float:
    return M.mass(HADRONS[name][2]).value


def compare(rule: str, content: str) -> dict[str, dict]:
    """ratios to the proton (model, measured, rel = model/measured - 1, match within MATCH_TOL) and the signs of three
    splittings (model and measured as m_a/m_b - 1; a tie is a miss)"""
    t = table(rule, content)
    out = {}
    for name in RATIOS:
        mod, mea = t[name]["mass"] / t["p"]["mass"], _measured(name) / _measured("p")
        out[f"{name}/p"] = {"model": mod, "measured": mea, "rel": mod / mea - 1, "match": abs(mod / mea - 1) <= MATCH_TOL}
    for a, b in SIGNS:
        mod = t[a]["mass"] / t[b]["mass"] - 1 if t[b]["mass"] else math.inf
        mea = _measured(a) / _measured(b) - 1
        out[f"{a} - {b}"] = {"model": mod, "measured": mea, "match": mod != 0 and (mod > 0) == (mea > 0)}
    return out


def count() -> dict[str, int]:
    out = Counter(compositions=len(COMPOSITIONS))
    for rule, content in COMPOSITIONS:
        for key, row in compare(rule, content).items():
            kind = "ratios" if "/" in key else "signs"
            out[f"{kind} tried"] += 1
            out[f"{kind} matched"] += row["match"]
    return dict(out)


def closest_ratio() -> tuple[tuple[str, str], str, float]:
    """the composition and hadron whose ratio to the proton comes nearest the PDG's"""
    best = None
    for rc in COMPOSITIONS:
        for key, row in compare(*rc).items():
            if "/" in key and (best is None or abs(row["rel"]) < abs(best[2])):
                best = (rc, key.split("/")[0], row["rel"])
    return best
