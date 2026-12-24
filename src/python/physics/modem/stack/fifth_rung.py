"""The fifth rung (run 2862): a left electron's three switches read by the clock of five.

The clock of five is A = w^6 (physics.machine.tick.tick_matrix; order 5, CRY-1014). On E8 it splits every vector,
exactly over Q(sqrt 5), into
    P_0 = (1/5) sum_j A^j                       the still part (rank 4: the still A4's span, CRY-1078)
    P_k = (1/5) sum_j 2 cos(2 pi k j / 5) A^j   k = 1, 2: the turning planes, one or two corners per six ticks
with P_0 + P_1 + P_2 = 1, orthogonal in E8's form because A keeps it. A left electron's switch to a right partner
goes through the joining neutrino frame nu = b - a (modem.stack.both_hands, ONE-580); its reading at this rung is
(<P_0 nu, P_0 nu>, <P_1 nu, P_1 nu>, <P_2 nu, P_2 nu>), adding to <nu, nu> = 2.
Put in: nothing here.
"""
from __future__ import annotations

from collections import Counter

import numpy as np
import sympy

from collections.abc import Mapping
from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _cartan() -> sympy.Matrix:
    from physics.math.e8 import CARTAN
    return sympy.Matrix(np.asarray(CARTAN, dtype=int).tolist())


def fifths_cosine(m: int):
    """the cosine of m fifths of a full turn, exact: 1, (phi - 1)/2 or -phi/2 (the golden ratio; no turn is read)"""
    phi = alphabet.phi_exact()
    return {0: sympy.Integer(1), 1: (phi - 1) / 2, 2: -phi / 2}[min(m % 5, -m % 5)]


@tick_cache()
def projectors() -> tuple[sympy.ImmutableMatrix, sympy.ImmutableMatrix, sympy.ImmutableMatrix]:
    from physics.machine.tick import tick_matrix
    w = np.asarray(tick_matrix(), dtype=np.int64)
    a = sympy.Matrix(np.linalg.matrix_power(w, 6).tolist())
    powers = [a ** j for j in range(5)]
    assert powers[0] == sympy.eye(8) and a ** 5 == sympy.eye(8)
    p0 = sum(powers, sympy.zeros(8)) / 5
    out = [p0]
    for k in (1, 2):
        pk = sum((2 * fifths_cosine(k * j) * powers[j] for j in range(5)), sympy.zeros(8)) / 5
        out.append(pk.applyfunc(sympy.nsimplify).applyfunc(sympy.radsimp))
    return tuple(out)


def projectors_add_up() -> bool:
    p = projectors()
    c = _cartan()
    whole = (p[0] + p[1] + p[2]).applyfunc(sympy.simplify) == sympy.eye(8)
    orthogonal = all((p[i].T * c * p[j]).applyfunc(sympy.simplify) == sympy.zeros(8)
                     for i in range(3) for j in range(3) if i != j)
    idempotent = all((q * q - q).applyfunc(sympy.simplify) == sympy.zeros(8) for q in p)
    return whole and orthogonal and idempotent


def ranks() -> tuple[int, int, int]:
    return tuple(int(sympy.simplify(q.trace())) for q in projectors())


def _length(v: sympy.Matrix, q: sympy.Matrix) -> sympy.Expr:
    pv = q * v
    return sympy.nsimplify(sympy.radsimp(sympy.expand((pv.T * _cartan() * pv)[0, 0])))


@tick_cache()
def readings() -> Mapping:
    """(left, right partner) -> (still, frequency 1, frequency 2) of the joining neutrino frame"""
    from physics.modem.stack import both_hands as BH
    out = {}
    for a, b in BH.joins():
        nu = sympy.Matrix(BH.joining_frame(a, b))
        out[tuple(a), tuple(b)] = tuple(_length(nu, q) for q in projectors())
    return out


def distinct_per_electron() -> set[int]:
    """how many different readings each left electron's three switches give"""
    from physics.modem.stack import both_hands as BH
    by_left: dict = {}
    for (a, b), r in readings().items():
        by_left.setdefault(a, set()).add(r)
    return {len(v) for v in by_left.values()}


def by_role() -> dict:
    """(role shape, role) -> the set of readings switches of that role give"""
    from physics.modem.stack import both_hands as BH
    out: dict = {}
    for (a, b), r in readings().items():
        out.setdefault(BH.role(a, b), set()).add(r)
    return out


def per_electron_summary() -> str:
    from physics.modem.stack import both_hands as BH
    shapes = Counter()
    for a in {a for a, _ in readings()}:
        rows = sorted((BH.role(a, b)[1], " ".join(in_phi(r))) for (x, b), r in readings().items() if x == a)
        shapes[tuple(rows)] += 1
    return "; ".join(f"{n} electrons: {list(k)}" for k, n in shapes.items())


PHI = alphabet.phi_exact()


def in_phi(reading) -> tuple:
    """a reading (still, frequency 1, frequency 2) written in phi: 4/5 and 2 phi^(+-2)/5"""
    out = []
    for x in reading:
        for name, value in (("4/5", sympy.Rational(4, 5)), ("2 phi^2/5", 2 * PHI ** 2 / 5), ("2 phi^-2/5", 2 / (5 * PHI ** 2))):
            if sympy.simplify(x - value) == 0:
                out.append(name)
                break
        else:
            out.append(str(x))
    return tuple(out)


def heavy_at_one_matches_the_lead() -> bool:
    """every switch is heavy at frequency 1 (2 phi^2/5) exactly when its mean lead (both_hands.mean_lead, ONE-584) is 2/5"""
    from fractions import Fraction
    from physics.modem.stack import both_hands as BH
    return all((in_phi(r)[1] == "2 phi^2/5") == (BH.mean_lead(a, b) == Fraction(2, 5)) for (a, b), r in readings().items())  # number: the lead two fifths, compared
