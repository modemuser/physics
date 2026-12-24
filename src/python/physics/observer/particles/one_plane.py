"""The weak bracket's plane and the coil's plane are one (run 2929).

Two planes, each with what half a day does to it. On the weak bracket's two ends that is J, read off the lifted day
(body_matrix). On the coil's plane (q, p) of E9 call it R; it keeps areas, because Weyl's relation holds before and after.
R is not taken from J but found, twice.

(1) A state that is back is back with its shift. From any place x its shifts in two days are alpha x, omega R x,
    alpha R^2 x, omega R^3 x, so (alpha + omega R)(1 + R^2) = 0. R's two eigenvalues have the product one and are among
    i, -i, -alpha/omega. With alpha and omega unequal the last can be neither twice nor beside +-i, so they are i and -i:
    R^2 = -1.
(2) Half a day takes a state to its weak partner, whose two shares are exchanged, so R(alpha x + omega R x) is
    +-omega x +- alpha R x. With R^2 = t R - 1 that leaves t = 0 or t = -2 alpha/omega, and one R serves all bodies:
    t = 0, again R^2 = -1.

A map phi from the one plane to the other that takes half a day to half a day, phi J = R phi, is then one map up to a size
and a turn. A root's length sets the size, the turn is where on the coil one starts, and delta is an area and sees neither.
So that the body's matrix acts on the coil's plane is no choice.

E9 has such an R: going along the coil, t to e^(i phi) t, a quarter of the way or three. The mirrors are not enough: they
leave the generations' step still. So a tick also goes along the coil, an odd number of sixtieths of a round, and that is
what the lifted day does to the weak doublets, and to nothing else. One quarter or three is the hand, delta or -delta.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np
import sympy as sp

from physics.observer.particles.mass_choices import mass_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _bm():
    from physics.observer.particles import body_matrix as BM
    return BM


def ends(sector: str) -> tuple[Fraction, Fraction]:
    """alpha, omega"""
    table = _bm().rho(sector)
    return table[0][0], table[1][1]


def _exact(x: Fraction) -> sp.Rational:
    x = Fraction(x)
    return sp.Rational(x.numerator, x.denominator)


# ------------------------------------------------------------------------------------------------ half a day on the coil

def _shifts_added(R: sp.Matrix, one, other) -> sp.Matrix:
    """two days' shifts, from any place"""
    return (_exact(one) * sp.eye(2) + _exact(other) * R) * (sp.eye(2) + R ** 2)


def returns(R: sp.Matrix, one, other) -> bool:
    return sp.simplify(_shifts_added(R, one, other)) == sp.zeros(2)


def return_forces_a_quarter(one, other) -> bool:
    """no R of area one that brings the shift back has a trace other than nought; R^2 = trace R - 1, so R^2 = -1. The
    equations with y trace = 1 beside them have no solution, not even in complex numbers: their basis is 1"""
    a, b, c, d, y = sp.symbols("a b c d y")
    R = sp.Matrix([[a, b], [c, d]])
    equations = [*_shifts_added(R, one, other), R.det() - 1, y * R.trace() - 1]
    return sp.groebner(equations, y, a, b, c, d, order="grevlex").exprs == [1]


def traces_that_carry_to_the_partner() -> set[Fraction]:
    """t for which R takes every body's shift to its partner's. In x and R x: R x = (0, 1), R R x = (-1, t)"""
    BM, sets = _bm(), []
    for s in BM._sectors():
        for v in BM._ht()._bodies(s):
            (own, _), (_, far) = BM.matrix(v)
            (partners, _), (_, partners_far) = BM.matrix(BM._partner(v))
            if (partners, partners_far) != (far, own):
                raise ValueError("the partner's ends are not exchanged")
            # R(own x + far R x) = -far x + (own + far t) R x must be +-partners x +- partners_far R x
            sets.append({Fraction(sign * partners_far - own, far) for sign in (1, -1)})
    return set.intersection(*sets)


# ------------------------------------------------------------------------------------------------ E9's own motion

@mass_cache()
def along_the_coil(angle) -> sp.ImmutableMatrix:
    """t to e^(i angle) t on q = t + 1/t, p = (t - 1/t)/i: columns are what q and p become"""
    t, c, s = sp.symbols("t"), sp.cos(angle), sp.sin(angle)
    i = alphabet.i_exact()
    up, down = c + i * s, c - i * s
    columns = []
    for of_t, of_back in ((1, 1), (1 / i, -1 / i)):
        x, y = sp.symbols("x y")
        moved = of_t * up * t + of_back * down / t
        made = x * (t + 1 / t) + y * (t - 1 / t) / i
        out = sp.solve(sp.Poly(sp.expand((moved - made) * t), t).coeffs(), (x, y), dict=True)[0]
        columns.append([sp.simplify(out[x]), sp.simplify(out[y])])
    return sp.Matrix(columns).T


def _quarters(k: int) -> sp.Matrix:
    return along_the_coil(k * alphabet.half_turn_exact() / 2)


def along_the_coil_keeps_areas() -> bool:
    return sp.simplify(along_the_coil(sp.symbols("phi", real=True)).det()) == 1


def places_with_square_minus_one() -> set[int]:
    return {k for k in range(4) if _quarters(k) ** 2 == -sp.eye(2)}         # number: quarters in a round


def mirrors_alone_leave_the_step() -> bool:
    from physics.observer.particles import shift_order as SO
    return all(_bm()._partner(r) == tuple(r) for s in _bm()._sectors() for h in (0, 1) for r in SO.steps(s, h))


def mirrors_alone() -> sp.Matrix:
    """half a day of mirrors on q and p along a step they leave still, t untouched"""
    if not mirrors_alone_leave_the_step():
        raise ValueError("the step moves")
    return sp.eye(2)


# ------------------------------------------------------------------------------------------------ the rate

def _round() -> int:
    """ticks until every state is back, sign and all"""
    return _bm()._oe().lifted_ticks()["day"]


@mass_cache()
def sixtieths_a_tick(which: str) -> frozenset[int]:
    """the parts j of a round by which one lifted tick turns the parts of these states"""
    from physics.observer.particles import lifted_wheel as LW
    BM, n = _bm(), _round()
    doublets = [LW._idx(r) for r in BM._roots() if BM._is_a_doublets(r)]
    here = doublets if which == "doublets" else sorted(set(range(len(BM._lifted(1)))) - set(doublets))
    tick, now, traces = BM._lifted(1).astype(float), np.eye(len(BM._lifted(1))), []
    for _ in range(n):                                                      # entries stay 0 and +-1: floats are exact
        traces.append(np.trace(now[np.ix_(here, here)]))
        now = now @ tick
    many = np.fft.fft(traces).real / n
    if np.abs(many - np.round(many)).max() > 1e-9:
        raise ValueError("no whole number of parts")
    return frozenset(j for j, m in enumerate(many) if round(m))


def rates_that_return() -> frozenset[int]:
    """sixtieths of a round a tick for which half a day is a map R with R^2 = -1"""
    n, half = _round(), _bm()._day_ticks() // 2
    out = set()
    for j in range(n):
        quarters = Fraction(4 * j * half, n)                               # number: quarters in a round
        if quarters.denominator == 1 and int(quarters) % 4 in places_with_square_minus_one():
            out.add(j)
    return frozenset(out)


# ------------------------------------------------------------------------------------------------ between the planes

def _J() -> sp.Matrix:
    return sp.Matrix(_bm()._quarter().tolist())


def _R(hand: int = 1) -> sp.Matrix:
    """of the two places the one that goes round as J does, or the other"""
    (same,) = [_quarters(k) for k in places_with_square_minus_one() if _quarters(k)[1, 0] == _J()[1, 0]]
    return same if hand == 1 else -same


def fits(phi: sp.Matrix, hand: int = 1) -> bool:
    return phi * _J() == _R(hand) * phi


def _maps(hand: int = 1) -> list[sp.Matrix]:
    """a basis of all phi with phi J = R phi"""
    unknown = sp.Matrix(2, 2, sp.symbols("a b c d"))
    rows, _ = sp.linear_eq_to_matrix(list(unknown * _J() - _R(hand) * unknown), list(unknown))
    return [sp.Matrix(2, 2, list(v)) for v in rows.nullspace()]


def free_numbers_of_the_map() -> int:
    return len(_maps())


def they_are_turns_and_sizes() -> bool:
    x, y = sp.symbols("x y", real=True)
    for hand in (1, -1):
        one, two = _maps(hand)
        phi = x * one + y * two
        square = sp.expand(phi.T * phi)
        if square != square[0, 0] * sp.eye(2) or sp.expand(phi.det() - hand * square[0, 0]) != 0:
            return False
    return True


def a_skew_map() -> sp.Matrix:
    return sp.Matrix([[1, 1], [0, 1]])


def _of_one_root(hand: int) -> list[sp.Matrix]:
    """maps that fit and leave a root's shift as long as it is, in fractions"""
    one, two = _maps(hand)
    return [_exact(e[0]) * one + _exact(e[1]) * two for e, _ in _bm()._frames()]


def _carried(phi: sp.Matrix, sector: str):
    """the shift by a generations' step through the body's matrix, carried over by phi"""
    BM = _bm()
    table = phi * sp.Matrix(2, 2, [_exact(x) for row in BM.rho(sector) for x in row]) * phi.inv()
    first = phi * sp.Matrix([1, 0])
    second = phi * _J() * sp.Matrix([1, 0])

    def plain(M):
        return tuple(Fraction(int(x.p), int(x.q)) for x in M)
    rows = (plain(table.row(0)), plain(table.row(1)))
    return BM.step(BM._ht()._step(sector), rows, (plain(first), plain(second)))


def turns_through_every_map(sector: str, hand: int = 1) -> set[Fraction]:
    return {_carried(phi, sector)[2] for phi in _of_one_root(hand)}


def is_the_equations_shift(sector: str) -> bool:
    """the four places of a day (day_of_sixty): the matrix, carried over, on the two ends and on the two ends back"""
    from physics.observer.particles import day_of_sixty as DS
    rho = sp.Matrix(2, 2, [_exact(x) for row in _bm().rho(sector) for x in row])
    end = sp.Matrix([1, 0])
    used = [_exact(u) * sp.Matrix(at) for u, at in zip(DS.places(sector), DS._directions(4, 1))]    # number: quarters
    return fits(sp.eye(2)) and used == [rho * _R() ** k * end / 2 for k in range(4)]        # number: quarters in a round
