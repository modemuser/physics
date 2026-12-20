"""The families from the side (run 2602): the two triangles of E8, colour and family, read through the modem.

Inside E8 the three families are the same three as the three colours: the family A2 and the colour A2 are two of the
four orthogonal A2 the fused hour c*^10 = w* turns, and elements of W(E8) commuting with w* exchange them
(modem.translation.trinification, run 2600). Seen through the modem they part:

The modulation. The tick w splits E8 into its carriers (modem.modulation): the steady line P_1, the carrier of two P_2,
the carrier of three P_3 and the carrier of five P_5; the carrier of five is two planes, told apart by S = w + w^-1:

    S = phi - 1 on the plane w turns by a fifth (P_(5:1)),   S = -phi on the plane it turns by two fifths (P_(5:2)),
    phi^2 = phi + 1, phi the larger root of the factor x^2 - x - 1 read off S's characteristic polynomial (golden),

    P_(5:1) = P_5 (S + phi)/(2 phi - 1),   P_(5:2) = P_5 (phi - 1 - S)/(2 phi - 1)       (2 phi - 1 = sqrt 5).

An A2's plane A has the share tr(P_X P_A) on each plane X; the five shares add to 2 (plane_shares). Under the fused
clock c* the carriers are the Ramanujan averages of c*'s powers (fused_shares): one carrier, the whole day, holds all
four A2 alike.

From the side. A vector's day of bits g_t = <w^t v, theta>, t = 1 .. DAY, split by the tick's parity into the squared
bits on even and odd ticks, is the projection's two counts (momentum.seesaw for a root; sides, through_the_projection
for any vector): E = E_even + E_odd, u = (E_even - E_odd)/E = sin theta = tanh phi. By the planes (the cross terms of
two planes average out over a day; an invariant form on a turning plane is a multiple of the identity):

    E(v)                 = DAY sum_X |P_X theta|^2 |P_X v|^2 / rank_X                        (energy_by_planes)
    E_even(v) - E_odd(v) = 2 DAY <P_1 v, theta> <P_2 v, theta>,  up to one sign for all v     (beat_by_planes)

so a vector with no steady part or no part on the carrier of two stands at rest, u = 0.

What the tests hold (tests/modem/translation/test_families_from_the_side.py):
  - shares (P_1, P_2, P_3, screen + window): colour (0, 0, 2, 0), family (0, 0, 0, 2) with screen (2/15)(9 - phi^2) and
    window (2/15)(9 - phi^-2), weak (1/5, 1, 0, 4/5), right (4/5, 0, 0, 6/5); under c* each A2 has 2 on the one carrier
    of the whole day. The planes of five are modem.screen's screen (P5_plus) and window (P5_minus).
  - the exchange colour <-> family commuting with w* never commutes with w: it carries P_3 onto the family plane,
    tr(P_3 g P_3 g^-1) = 0; the quad's symmetries commuting with w are +-w^(5k) alone.
  - theta's pieces (1/DAY, 1/2, 2/3, 2/5, 2/5): the day weighs screen and window alike, so E(lambda_j) = 4 for all
    three families and the seesaw of every family root is the same for j = 1, 2, 3; the colours have E = 20/3.
  - from the side: on the screen the places 1, 2, 3 are three corners of a pentagon (legs (2/5)(3 - phi), base phi^2
    times that); |P_screen lambda_j|^2 = (2/45)(6 + phi^2) for j = 1, 3 and (2/9) phi^-2 for j = 2: two and one.

Nothing is put in beyond the tick (standard order), E8's roots, the labels (particles) and the quad of run 2600.
"""
from __future__ import annotations

import itertools
from collections.abc import Mapping
from fractions import Fraction
from typing import Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.modem import kind as P
from physics.cache import disk_cache, freeze
from physics.math.e8 import ROOTS, THETA, Root
from physics.modem.translation import trinification as TR
from physics.modem.modulation import two_ticks as T
from physics.machine.tick import DAY
from physics.modem import modulation as Mo
from physics.modem.translation import momentum as Mm
from physics.modem import projection as PR

PLANES: tuple[str, ...] = ("1", "2", "3", "5:1", "5:2")
SCREEN, WINDOW = "5:1", "5:2"          # modem.screen: P5_plus, the 72-degree screen plane; P5_minus, the 144-degree window
GRAM = TR.GRAM
X = sp.symbols("x")


def _exact(x) -> Fraction | sp.Expr:
    """A sympy number simplified; a Fraction when it is rational."""
    x = sp.nsimplify(sp.simplify(sp.sympify(x)))
    return Fraction(int(x.p), int(x.q)) if x.is_Rational else x


def in_phi(x) -> tuple[Fraction, Fraction]:
    """(a, b) with x = a + b phi exactly (x in Q(sqrt 5))."""
    root = sp.simplify(2 * golden() - 1)                  # the square root phi brings: 2 phi - 1
    x = sp.expand(sp.radsimp(sp.simplify(sp.sympify(x))))
    q = x.coeff(root)
    p = sp.simplify(x - q * root)
    assert p.is_Rational and q.is_Rational, x
    return Fraction(str(p - q)), Fraction(str(2 * q))


# ---- the modulation's planes -----------------------------------------------------------------------------------------

@disk_cache(maxsize=1)
def tick_matrix() -> sp.ImmutableMatrix:
    return freeze(sp.Matrix(T.tick().tolist()))


@disk_cache(maxsize=1)
def tick_sum() -> sp.ImmutableMatrix:
    """S = w + w^-1 (w^-1 = w^(DAY - 1))."""
    w = tick_matrix()
    return freeze(w + w ** (DAY - 1))


@disk_cache(maxsize=1)
def golden() -> sp.Expr:
    """phi: minus the smaller root of the one irreducible quadratic factor of S's characteristic polynomial that has
    irrational roots (the carrier of five; the other factors are linear: 2, -2, -1)."""
    factors = sp.factor_list(tick_sum().charpoly(X).as_expr())[1]
    (q,) = [f for f, _ in factors if sp.degree(f, X) == 2]
    lo = min(sp.solve(q, X), key=lambda r: float(r))
    return sp.simplify(-lo)


def carrier(d: int) -> sp.Matrix:
    """P_d, exact (momentum.clock_projectors, from modulation.form)."""
    return Mm.clock_projectors()[d]


@disk_cache(maxsize=1)
def planes() -> Mapping[str, sp.ImmutableMatrix]:
    """The five pieces: P_1, P_2, P_3, and P_5 split by S into the plane of a fifth (S = phi - 1) and of two fifths
    (S = -phi)."""
    phi, S, P5 = golden(), tick_sum(), carrier(Mo.CARRIERS[-1])
    hi, lo = phi - 1, -phi
    one = sp.eye(S.shape[0])
    a = (P5 * (S - lo * one) / (hi - lo)).applyfunc(sp.simplify)
    b = (P5 * (S - hi * one) / (lo - hi)).applyfunc(sp.simplify)
    return freeze({"1": carrier(1), "2": carrier(2), "3": carrier(3), "5:1": a, "5:2": b})


def plane_rank(X_: str) -> int:
    return int(sp.simplify(planes()[X_].trace()))


def plane_shares(roots: Sequence[Root]) -> dict[str, Fraction | sp.Expr]:
    """tr(P_X P_A) for each plane X, A the plane the roots span; the five add to the rank of A."""
    Pa = TR.projector(list(roots))
    return {X_: _exact((Pm * Pa).trace()) for X_, Pm in planes().items()}


def quad_shares() -> dict[str, dict[str, Fraction | sp.Expr]]:
    return {n: plane_shares(TR.quad_part(n)) for n in TR.NAMES}


def divisors_of_the_day() -> list[int]:
    return [d for d in range(1, DAY + 1) if DAY % d == 0]


@disk_cache(maxsize=1)
def fused_carriers() -> Mapping[int, sp.ImmutableMatrix]:
    """P_d(c*) = (1/DAY) sum_t c_d(t) c*^t for d | DAY, the fused clock's carriers (the nonzero ones)."""
    c = sp.Matrix(TR.fused_clock().tolist())
    pw = [sp.eye(c.shape[0])]
    for _ in range(DAY - 1):
        pw.append(c * pw[-1])
    out = {}
    for d in divisors_of_the_day():
        Pd = sum((Mo.ramanujan(d, t) * M for t, M in enumerate(pw)), sp.zeros(*c.shape)) / DAY
        if not Pd.is_zero_matrix:
            out[d] = Pd
    return freeze(out)


def fused_shares(roots: Sequence[Root]) -> dict[int, Fraction | sp.Expr]:
    """tr(P_d(c*) P_A) for the fused clock's carriers d, the nonzero ones."""
    Pa = TR.projector(list(roots))
    out = {d: _exact((Pd * Pa).trace()) for d, Pd in fused_carriers().items()}
    return {d: s for d, s in out.items() if s != 0}


# ---- the exchange colour <-> family ----------------------------------------------------------------------------------

def exchanges() -> list[NDArray[np.int64]]:
    """The whole-number isometries swapping colour and family, keeping right and weak, commuting with the hour w*."""
    return TR.quad_symmetries(TR.SWAP_COLOUR_FAMILY, commuting_with=TR.fused_hour())


def _conj(g: NDArray[np.int64], Pm: sp.Matrix) -> sp.Matrix:
    gi = np.rint(np.linalg.inv(g.astype(float))).astype(np.int64)
    assert (g @ gi == np.eye(len(g), dtype=np.int64)).all()
    return sp.Matrix(g.tolist()) * Pm * sp.Matrix(gi.tolist())


def carried_overlap(g: NDArray[np.int64]) -> Fraction | sp.Expr:
    """tr(P_3 g P_3 g^-1): how much of the carrier of three g leaves on it."""
    return _exact((carrier(3) * _conj(g, carrier(3))).trace())


def carries_carrier_of_three_onto_family(g: NDArray[np.int64]) -> bool:
    return (_conj(g, carrier(3)) - TR.projector(TR.quad_part("family"))).is_zero_matrix


def tick_commuting_quad_permutations() -> dict[tuple[int, ...], int]:
    """perm -> the number of the quad's whole-number symmetries realising it that commute with w (nonzero only)."""
    w = T.tick()
    out = {}
    for perm in TR.permutations_of_the_quad():
        n = len(TR.quad_symmetries(perm, commuting_with=w))
        if n:
            out[perm] = n
    return out


# ---- the places ------------------------------------------------------------------------------------------------------

def place_cycle() -> tuple[int, ...]:
    """The ring places in the order w carries them, from place 0 (read on the e^c roots, one at each place)."""
    w = T.tick()
    r = next(p.root for p in P.with_kind(P.KIND_10_WEAK) if p.places == (0,))
    out = [0]
    x = np.array(r)
    while True:
        x = w @ x
        p = P.particle(Root(tuple(int(v) for v in x)))
        assert p.kind == P.KIND_10_WEAK and len(p.places) == 1
        if p.places[0] == 0:
            return tuple(out)
        out.append(p.places[0])


# ---- from the side: a day of bits, the projection --------------------------------------------------------------------

def sides(v: Sequence) -> tuple[Fraction, Fraction]:
    """(E_even, E_odd): the squared bits g_t = <w^t v, theta> on even and odd ticks, t = 1 .. DAY (as modem.screen.reflect
    .sides for a root; exact for any vector)."""
    w = T.tick()
    row = [sum((Fraction(int(THETA[i])) * int(GRAM[i, k]) for i in range(len(THETA))), Fraction(0))
           for k in range(len(THETA))]
    x = [Fraction(c) for c in v]
    ev, od = Fraction(0), Fraction(0)
    for t in range(1, DAY + 1):
        x = [sum((int(w[i][k]) * x[k] for k in range(len(x))), Fraction(0)) for i in range(len(x))]
        g = sum((row[k] * x[k] for k in range(len(x))), Fraction(0))
        if t % 2 == 0:
            ev += g * g
        else:
            od += g * g
    return ev, od


def through_the_projection(v: Sequence) -> PR.Hinge:
    """The projection's reading of a vector's day: from_counts(E_odd, E_even), as momentum.seesaw reads a root."""
    ev, od = sides(v)
    return PR.from_counts(od, ev)


@disk_cache(maxsize=1)
def _energy_form() -> sp.ImmutableMatrix:
    """DAY sum_X |P_X theta|^2 / rank_X  G P_X: the form whose value on v is E(v) by the planes (rational)."""
    th = sp.Matrix(THETA)
    M = sp.zeros(*GRAM.shape)
    for X_, Pm in planes().items():
        t = Pm * th
        M += DAY * (t.T * GRAM * t)[0] / plane_rank(X_) * GRAM * Pm
    M = M.applyfunc(sp.simplify)
    return freeze((M + M.T) / 2)


def energy_by_planes(v: Sequence) -> Fraction:
    x = sp.Matrix([sp.Rational(str(c)) for c in v])
    return _exact((x.T * _energy_form() * x)[0])


def beat_by_planes(v: Sequence) -> Fraction:
    """2 DAY <P_1 v, theta><P_2 v, theta>."""
    x, th = sp.Matrix([sp.Rational(str(c)) for c in v]), sp.Matrix(THETA)
    a = (th.T * GRAM * carrier(1) * x)[0]
    b = (th.T * GRAM * carrier(2) * x)[0]
    return _exact(2 * DAY * a * b)


def piece_norms(v: Sequence) -> dict[str, Fraction | sp.Expr]:
    """|P_X v|^2 for each plane."""
    x = sp.Matrix([sp.Rational(str(c)) for c in v])
    out = {}
    for X_, Pm in planes().items():
        y = Pm * x
        out[X_] = _exact((y.T * GRAM * y)[0])
    return out


# ---- the two triangles -----------------------------------------------------------------------------------------------

def family_weights() -> dict[int, tuple[Fraction, ...]]:
    """j -> lambda_j, family j's weight of the 3 of the family A2 (trinification.family_weight)."""
    return {j: TR.family_weight(j) for j in (1, 2, 3)}


def colour_weights() -> dict[int, tuple[Fraction, ...]]:
    """c -> the projection onto the colour plane shared by the Q roots of colour slot c: the colour 3's weights."""
    Pc = TR.projector(TR.quad_part("colour"))
    out: dict[int, set] = {}
    for p in P.with_kind(P.KIND_10_MIXED):
        (c,) = [i for i, v in enumerate(p.colour) if v]
        out.setdefault(c, set()).add(tuple(Fraction(str(x)) for x in Pc * sp.Matrix(p.root)))
    assert all(len(s) == 1 for s in out.values())
    return {c: next(iter(s)) for c, s in sorted(out.items())}


def family_energies() -> dict[int, Fraction]:
    return {j: sum(sides(v), Fraction(0)) for j, v in family_weights().items()}


def tick_permutes(vs: list[tuple[Fraction, ...]]) -> bool:
    """w maps the set of vectors onto itself."""
    w = T.tick()
    img = {tuple(sum((int(w[i][k]) * v[k] for k in range(len(v))), Fraction(0)) for i in range(len(v))) for v in vs}
    return img == set(vs)


def side_lengths() -> dict[tuple[int, int], dict[str, Fraction | sp.Expr]]:
    """The family triangle's sides: the ring roots between places i < j of {1, 2, 3} (lambda_i - lambda_j), their
    squared lengths on each plane."""
    out = {}
    for p in P.all_particles():
        if p.kind == P.KIND_RING and set(p.places) <= {1, 2, 3} and p.ring[min(p.places)] > 0:
            out[p.places] = piece_norms(p.root)
    return dict(sorted(out.items()))


def theta_pieces() -> dict[str, Fraction | sp.Expr]:
    """|P_X theta|^2: how E9's node (the direction the bits are read along) lies on the five planes."""
    return piece_norms(THETA)


def a2_triangles(name: str) -> list[list[tuple[Fraction, ...]]]:
    """The 3 and the 3bar of one A2 of the quad: the six shortest nonzero projections of the roots onto its plane,
    as the two triples that add to nothing."""
    Pm = TR.projector(TR.quad_part(name))
    proj = {tuple(Fraction(str(x)) for x in Pm * sp.Matrix(r)) for r in ROOTS}
    proj.discard(tuple(Fraction(0) for _ in THETA))
    n = {v: (sp.Matrix([sp.Rational(str(c)) for c in v]).T * GRAM * sp.Matrix([sp.Rational(str(c)) for c in v]))[0]
         for v in proj}
    short = sorted(v for v in proj if n[v] == min(n.values()))
    tris = [list(t) for t in itertools.combinations(short, 3) if not any(sum(c) for c in zip(*t))]
    assert len(tris) == 2 and len(short) == 6, (name, len(short), len(tris))
    return tris


def triangle_energies(name: str) -> list[list[Fraction]]:
    """The day's energy E = E_even + E_odd of each weight of the A2's 3 and 3bar, sorted."""
    return [sorted(sum(sides(v), Fraction(0)) for v in t) for t in a2_triangles(name)]


def tick_commuting_quad_symmetries() -> list[NDArray[np.int64]]:
    """The quad's whole-number symmetries that commute with w (all of them keep each A2, tick_commuting_quad_permutations)."""
    w = T.tick()
    return [g for perm in TR.permutations_of_the_quad() for g in TR.quad_symmetries(perm, commuting_with=w)]


def family_roots(j: int, kinds: Sequence[P.Kind]) -> list[P.Particle]:
    """The left roots of family j of these kinds (physics.math.kind.KINDS): at place j, or on the pair {0, j}."""
    return [p for p in P.all_particles() if p.kind in kinds and p.hand == 1
            and (p.places == (j,) or set(p.places) == {0, j})]


def seesaw_multiset(j: int, kinds: Sequence[P.Kind]) -> list[tuple[P.Kind, int, Fraction]]:
    """(kind, E, |u|) of family j's roots through the seesaw (momentum.seesaw), sorted."""
    out = []
    for p in family_roots(j, kinds):
        h = Mm.seesaw(p.root)
        out.append((p.kind, h.B, abs(h.u)))
    return sorted(out)
