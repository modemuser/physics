"""The family wheel (run 2603): the family triangle of E8 seen from the side, against Koide's wheel.

Inside E8 the three families are the three weights lambda_1, lambda_2, lambda_3 of the family A2's 3
(machine.trinification, run 2600), exchangeable with the three colours. Seen through the modem they part
(modem.families_from_the_side, run 2602): the family plane lies on the carrier of five, colour on the carrier of three.

The centre. Family j's left roots are x + lambda_j: the part x off the family plane is the same for j = 1, 2, 3 (the
family A2's reflections fix everything off its plane), so each kind is a triangle round a centre x, |x|^2 = 2|lambda|^2.
The colour triangles likewise, y + mu_c (triangles).

The law of a reading. Read along an axis a, g_j = <x + lambda_j, a> = A + <lambda_j, P_F a>, three corners equally
spaced on a circle read along one line: Brannen's form sqrt m_k = A (1 + r cos(delta + k turn/3)) with

    A = <x, a>,   r^2 = 2 sum d^2 / (3 A^2) = |lambda|^2 |P_F a|^2 / A^2,   d_j = g_j - A,
    cos 3 delta = sign(A) sqrt6 sum d^3 / (sum d^2)^(3/2),   Q = sum g^2/(sum g)^2 = (1 + r^2/2)/3      (wheel)

so Koide's Q = 2/3 is r^2 = 2; the triple then makes 45 degrees with (1, 1, 1) (cos^2 = 1/(3Q)). In E8's own form,
with a_x the axis's part along the centre, r^2 = (|lambda|^2/|x|^2) |P_F a|^2/a_x^2 = |P_F a|^2/(2 a_x^2): Koide is
|P_F a| = 2|a_x|, the axis leaning at arctan 2 from the centre towards the family plane (the three family roots have
Gram 1 + J, not the identity, so R^3's 45 degrees is E8's arctan 2). All kinds read on one axis share one |cos 3 delta|
(the direction of P_F a in the plane) and differ only in A.

The axes, each once (axes): theta (E9's node, the direction the day's bits are read along), the hypercharge direction b
(the steady direction), and the screen's and the window's parts of theta (the modem's cut-and-project planes,
P_(5:1), P_(5:2)); b lies wholly on the steady line, so its screen and window parts are nothing (hypercharge_pieces);
and the seesaw's E, the day's energy (seesaw_readings), a quadratic reading.

What the tests hold (tests/modem/test_family_wheel.py): theta gives r^2 in {1/4, 1, 4} with cos^2 3 delta = 1 (two
families alike) and splits the colours at one tick; b and the seesaw give no wheel; the screen and window parts of
theta give cos^2 3 delta = 5/32 for every kind, r^2 = 40 for the 10 and 40(13 - 3 phi)/121, 40(10 + 3 phi)/121 for
the 5bar, colour unsplit; over the day the screen wheel repeats with period five. No reading is Koide's r^2 = 2, none
has Brannen's phase (every phase of a projection is algebraic): those targets stand as expected failures.

The measured wheels (measured_wheel) take sqrt m from particles.measured, a target only.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
import sympy as sp

from physics import alphabet, counts
from physics.e8 import THETA, Root
from physics.machine import trinification as TR
from physics.machine import two_ticks as T
from physics.machine.tick import DAY
from physics.modem import families_from_the_side as FS
from physics.particles import measured as PM

GRAM = TR.GRAM
LEFT_KINDS: tuple[str, ...] = ("Q", "u^c", "e^c", "d^c", "L")
COLOURED: tuple[str, ...] = ("Q", "u^c", "d^c")
FAMILIES: tuple[int, ...] = tuple(range(1, counts.FAMILIES + 1))
SIDE_AXES: tuple[str, ...] = ("screen theta", "window theta")
SECTORS: dict[str, tuple[str, str, str]] = {"charged leptons": ("S003", "S004", "S035"),
                                            "up type": ("Q002", "Q004", "Q007"),
                                            "down type": ("Q001", "Q003", "Q005")}


def _s(x) -> sp.Expr:
    """Exact numbers simplified (in Q(phi) they come out as a + b sqrt5); floats (measured values) left as they are."""
    x = sp.sympify(x)
    if x.has(sp.Float):
        return x
    return sp.nsimplify(sp.radsimp(sp.simplify(x)))


def vec(v) -> sp.Matrix:
    if isinstance(v, sp.MatrixBase):
        return v
    return sp.Matrix([sp.Rational(str(c)) for c in v])


def inner(u, v) -> sp.Expr:
    return _s((vec(u).T * GRAM * vec(v))[0])


def norm(v) -> sp.Expr:
    return inner(v, v)


@lru_cache(maxsize=None)
def plane(name: str) -> sp.Matrix:
    """The projector onto one A2 of the quad (colour, family, right, weak)."""
    return TR.projector(TR.quad_part(name))


def weight_norm(name: str) -> sp.Expr:
    """|lambda|^2 of a weight of the A2's 3 (family: FS.family_weights; colour: FS.colour_weights)."""
    w = FS.family_weights()[FAMILIES[0]] if name == "family" else next(iter(FS.colour_weights().values()))
    return norm(w)


# ---- the triangles ---------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Triangle:
    name: str
    roots: tuple[Root, ...]
    centre: sp.Matrix
    lambdas: tuple[tuple[Fraction, ...], ...]


def _triangles(roots: Sequence[Root], name: str, order: Sequence[tuple[Fraction, ...]] | None) -> list[Triangle]:
    """Group the roots by their part off the A2's plane; each group a triangle (three corners adding to nothing)."""
    from physics import particles as P
    Pm = plane(name)
    groups: dict[tuple, list[tuple[Root, tuple[Fraction, ...]]]] = {}
    for r in roots:
        on = Pm * vec(r)
        off = tuple(vec(r) - on)
        groups.setdefault(off, []).append((r, tuple(Fraction(str(c)) for c in on)))
    out = []
    for off, g in groups.items():
        assert len(g) == len(FAMILIES), (name, len(g))
        assert not any(sum(c) for c in zip(*(w for _, w in g)))
        if order is not None:
            g = sorted(g, key=lambda rw: list(order).index(rw[1]))
        else:
            g = sorted(g, key=lambda rw: P.particle(rw[0]).colour)
        out.append(Triangle(P.particle(g[0][0]).name, tuple(r for r, _ in g), sp.Matrix(off),
                            tuple(w for _, w in g)))
    return sorted(out, key=lambda t: (t.name, t.roots))


@lru_cache(maxsize=1)
def _family_triangles() -> tuple[Triangle, ...]:
    roots = [p.root for j in FAMILIES for p in FS.family_roots(j, LEFT_KINDS)]
    order = [FS.family_weights()[j] for j in FAMILIES]
    return tuple(_triangles(roots, "family", order))


def family_triangles() -> list[Triangle]:
    """The fifteen left kinds of the families, each a triangle x + lambda_j, j = 1, 2, 3 (in that order)."""
    return list(_family_triangles())


@lru_cache(maxsize=1)
def _colour_triangles() -> tuple[Triangle, ...]:
    roots = [p.root for p in FS.family_roots(FAMILIES[0], COLOURED)]
    return tuple(_triangles(roots, "colour", None))


def colour_triangles() -> list[Triangle]:
    """Family 1's coloured left roots, each a triangle y + mu_c over the three colour slots."""
    return list(_colour_triangles())


# ---- Brannen's invariants of a triple --------------------------------------------------------------------------------

@dataclass(frozen=True)
class Wheel:
    """sqrt m_k = A (1 + r cos(delta + k turn/3)): A, r^2, cos^2 3 delta and the sign of cos 3 delta, Q."""
    A: sp.Expr
    r2: sp.Expr | None
    cos2_3delta: sp.Expr | None
    sign: int
    Q: sp.Expr | None


def wheel(g: Sequence) -> Wheel:
    """Brannen's invariants of three readings (exact for exact readings): A the mean, d_j = g_j - A,
    r^2 = 2 sum d^2/(3 A^2), cos^2 3 delta = 6 (sum d^3)^2/(sum d^2)^3, sign = sign(A sum d^3); r^2 is None when A = 0
    (no centre), cos^2 3 delta None when sum d^2 = 0 (no wheel)."""
    g = [sp.sympify(x) for x in g]
    n = len(g)
    A = _s(sum(g) / n)
    d = [_s(x - A) for x in g]
    s2, s3 = _s(sum(x ** 2 for x in d)), _s(sum(x ** 3 for x in d))
    r2 = None if A == 0 else _s(2 * s2 / (n * A ** 2))
    c2 = None if s2 == 0 else _s(6 * s3 ** 2 / s2 ** 3)
    sign = int(sp.sign(_s(A * s3)))
    Q = None if A == 0 else _s((1 + r2 / 2) / n)
    return Wheel(A, r2, c2, sign, Q)


def cos3delta(w: Wheel) -> float:
    return w.sign * math.sqrt(float(w.cos2_3delta))


def folded_phase(w: Wheel) -> float:
    """delta folded into [0, turn/6] (delta -> -delta and delta -> delta + turn/3 relabel the three): acos(cos 3 delta)/3."""
    return math.acos(max(-1.0, min(1.0, cos3delta(w)))) / len(FAMILIES)


def cos2_to_the_diagonal(g: Sequence) -> sp.Expr:
    """cos^2 of the triple's angle to (1, 1, 1): (sum g)^2/(3 sum g^2) = 1/(3Q)."""
    g = [sp.sympify(x) for x in g]
    return _s(sum(g) ** 2 / (len(g) * sum(x ** 2 for x in g)))


# ---- the axes and the readings ---------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _axes() -> tuple[tuple[str, sp.Matrix], ...]:
    th = sp.Matrix(THETA)
    b = TR.dual_direction(lambda p: p.Y)
    Ps = FS.planes()
    return (("theta", th), ("hypercharge", b),
            ("screen theta", (Ps[FS.SCREEN] * th).applyfunc(_s)), ("window theta", (Ps[FS.WINDOW] * th).applyfunc(_s)))


def hypercharge_pieces() -> dict[str, sp.Expr]:
    """|P_X b|^2 on the five planes: b lies wholly on the steady line, so its screen and window parts are nothing (the
    steady direction has no side to be seen from)."""
    b = TR.dual_direction(lambda p: p.Y)
    return {X_: norm(Pm * b) for X_, Pm in FS.planes().items()}


def axes() -> dict[str, sp.Matrix]:
    return dict(_axes())


def readings(t: Triangle, a: sp.Matrix) -> tuple[sp.Expr, ...]:
    """<corner, a> for the three corners."""
    return tuple(inner(r, a) for r in t.roots)


def seesaw_readings(t: Triangle) -> tuple[Fraction, ...]:
    """The day's energy E = E_even + E_odd of each corner (momentum.seesaw's B; FS.sides)."""
    return tuple(sum(FS.sides(r), Fraction(0)) for r in t.roots)


def day_sums(t: Triangle) -> tuple[Fraction, ...]:
    """sum over the day of <w^t v, theta>, t = 1 .. DAY, for each corner."""
    w = T.tick()
    row = np.array(THETA, dtype=np.int64) @ np.array(GRAM.tolist(), dtype=np.int64)
    out = []
    for r in t.roots:
        x, s = np.array(r, dtype=np.int64), 0
        for _ in range(DAY):
            x = w @ x
            s += int(row @ x)
        out.append(Fraction(s))
    return tuple(out)


def screen_wheel_over_the_day(kind: str) -> list[tuple[sp.Expr, sp.Expr]]:
    """(r^2, cos^2 3 delta) of the kind's family triangle read at tick t = 1 .. DAY: <w^t v, P_s theta>."""
    (t,) = [x for x in family_triangles() if x.name == kind]
    w = T.tick()
    dual = (axes()["screen theta"].T * GRAM).applyfunc(_s)
    xs = [np.array(r, dtype=np.int64) for r in t.roots]
    out = []
    for _ in range(DAY):
        xs = [w @ x for x in xs]
        wh = wheel([_s(sum(dual[k] * int(x[k]) for k in range(len(x)))) for x in xs])
        out.append((wh.r2, wh.cos2_3delta))
    return out


# ---- the measured wheels and one round against them ------------------------------------------------------------------

@dataclass(frozen=True)
class MeasuredWheel:
    r2: float
    cos3delta: float
    delta: float
    ratios: tuple[float, float]


def measured_wheel(sector: str) -> MeasuredWheel:
    """Brannen's invariants of a measured triple, sqrt m from particles.measured (PDG), lightest first."""
    m = [PM.mass(i).value for i in SECTORS[sector]]
    w = wheel([math.sqrt(x) for x in m])
    return MeasuredWheel(float(w.r2), cos3delta(w), folded_phase(w), (m[1] / m[0], m[2] / m[1]))


def predicted_ratios(w: Wheel) -> tuple[float, float]:
    """(m_2/m_1, m_3/m_2) of the masses m_k = (1 + r cos(delta + k turn/3))^2, sorted, delta the folded phase."""
    full_turn, d, r = alphabet.turn(), folded_phase(w), math.sqrt(float(w.r2))
    m = sorted((1 + r * math.cos(d + full_turn * k / len(FAMILIES))) ** 2 for k in range(len(FAMILIES)))
    return (m[1] / m[0] if m[0] else math.inf, m[2] / m[1] if m[1] else math.inf)


def candidate_wheels() -> list[tuple[str, str, Wheel]]:
    """(axis, kind, wheel) for every axis and family triangle that gives a wheel (A != 0, r != 0)."""
    out = []
    for name, a in axes().items():
        for t in family_triangles():
            w = wheel(readings(t, a))
            if w.r2 is not None and w.r2 != 0:
                out.append((name, t.name, w))
    return out


def hits_against_the_measured(rel: Fraction) -> list[tuple[str, str, str]]:
    """(axis, kind, sector) whose two predicted ratios both lie within rel of the measured ones."""
    meas = {s: measured_wheel(s).ratios for s in SECTORS}
    out = []
    for name, kind, w in candidate_wheels():
        p = predicted_ratios(w)
        for s, m in meas.items():
            if all(abs(x / y - 1) < rel for x, y in zip(p, m)):
                out.append((name, kind, s))
    return out
