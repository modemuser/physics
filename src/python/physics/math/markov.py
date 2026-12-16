"""The machine's quadratic irrationals on the Markov ladder (run 2549).

How well a number x is approximated by fractions p/q is its Lagrange value L(x): the supremum of c with
|x - p/q| < 1/(c q^2) for infinitely many p/q. With x = [a0; a1, a2, ...],

    L(x) = limsup_n ( [a_n; a_(n+1), ...] + [0; a_(n-1), ..., a_1] ).

The quadratic irrationals are exactly the eventually periodic continued fractions (Lagrange), and for them the
limsup is a maximum over the period, exact in the quadratic field. Below 3 the values form a discrete ladder,
sqrt(9 m^2 - 4)/m over the Markov numbers m (x^2 + y^2 + z^2 = 3xyz): sqrt5, sqrt8, sqrt221/5, ... -> 3 (Markov 1879,
Hurwitz 1891). A continued fraction is a path down the Stern-Brocot tree; L depends only on the tail.

MACHINE lists the quadratic irrationals the package states as physics, each with its source; normalisations of
basis vectors are left out.
"""
from __future__ import annotations

import sympy as sp

from physics.math import alphabet

MACHINE: dict[str, tuple[sp.Expr, str]] = {
    "phi": (alphabet.phi_exact(), "the families' golden split; the screen's golden radii (modem.screen.PHI)"),
    "sqrt2": (sp.sqrt(2), "CHSH 2 sqrt2; the constants' index 2 over the units (links)"),
    "sqrt3": (sp.sqrt(3), "a body on a link at sqrt3/2; omega_L = sqrt3 omega"),
    "sqrt5": (2 * alphabet.phi_exact() - 1, "Q(sqrt5) values written in sqrt5 = 2 phi - 1"),
    "sqrt6": (sp.sqrt(6), "the four at rest, m = 24 sqrt6"),
    "tanh 5/243": (sp.sqrt(15) / 27, "a matter root's rapidity, tanh^2 = 5/243 (CRY-1744)"),
    "tanh 5/147": (sp.sqrt(15) / 21, "tanh^2 = 5/147 (CRY-1744)"),
    "tanh 5/75": (1 / sp.sqrt(15), "tanh^2 = 5/75 (CRY-1744)"),
    "tanh 5/27": (sp.sqrt(15) / 9, "tanh^2 = 5/27 (CRY-1744)"),
}


def continued_fraction(x) -> tuple[list[int], list[int]]:
    """(pre-period, period) of a quadratic irrational, exact"""
    x = sp.nsimplify(x)
    seen, terms = {}, []
    while True:
        key = sp.radsimp(x)
        if key in seen:
            k = seen[key]
            return terms[:k], terms[k:]
        seen[key] = len(terms)
        a = int(sp.floor(x))
        terms.append(a)
        x = sp.radsimp(1 / (x - a))


def _purely_periodic(period: list[int]) -> sp.Expr:
    """the value of [b0; b1, ..., b_(p-1), b0, ...] (all b >= 1): the larger fixed point of the period's matrix"""
    m = sp.eye(2)
    for b in period:
        m = m * sp.Matrix([[b, 1], [1, 0]])
    (a, b), (c, d) = m.tolist()
    t = sp.symbols("t", positive=True)
    roots = [r for r in sp.solve(sp.Eq(t * (c * t + d), a * t + b), t) if r.is_positive]
    return sp.radsimp(max(roots, key=lambda r: float(r)))


def value(pre: list[int], period: list[int]) -> sp.Expr:
    """the number [pre; period, period, ...]"""
    x = _purely_periodic(period)
    for a in reversed(pre):
        x = a + 1 / x
    return sp.radsimp(x)


def lagrange(x) -> sp.Expr:
    """L(x) for a quadratic irrational: the maximum over the period's shifts of [a_k; a_(k+1), ...] + [0; a_(k-1), ...]"""
    _, period = continued_fraction(x)
    p, best = len(period), None
    for k in range(p):
        fwd = _purely_periodic(period[k:] + period[:k])
        back_period = [period[(k - 1 - j) % p] for j in range(p)]
        back = 1 / _purely_periodic(back_period)
        s = sp.radsimp(sp.nsimplify(fwd + back))
        if best is None or float(s) > float(best):
            best = s
    return sp.simplify(best)


def markov_numbers(n: int) -> list[int]:
    """the first n Markov numbers, from the tree of triples (1, 1, 1) -> (x, y, 3xy - z)"""
    found, todo = {1, 2}, [(1, 1, 2), (1, 2, 5)]
    while todo:
        x, y, z = todo.pop()
        found.add(z)
        if z > 10 ** 6:
            continue
        for a, b in ((x, z), (y, z)):
            c = 3 * a * b - (y if a == x else x)
            if c > max(a, b):
                todo.append((a, b, c))
    return sorted(found)[:n]


def ladder(n: int) -> list[sp.Expr]:
    return [sp.sqrt(9 * m * m - 4) / m for m in markov_numbers(n)]


def step(lam) -> int | None:
    """the step of the Markov ladder that lam is (1 for sqrt5), or None if it is none of the first 12"""
    for i, v in enumerate(ladder(12), start=1):
        if sp.simplify(lam - v) == 0:
            return i
    return None
