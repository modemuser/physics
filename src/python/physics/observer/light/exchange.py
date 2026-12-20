"""Why like charges repel: exchange on E12's four null links (run 2324, CRY-1204 and CRY-1202 put into code).

The link space is E12's four null links with their own form, the Gram matrix I - J (spacetime.link_gram). A body's
source is the average of its four links, s = (1,1,1,1)/4, time-like: <s, s> = -3/4. Two bodies exchanging something of
rank k in the link space (a coupling of degree k in the root) have E = -2 g^2 c_a c_b <s_a, s_b>^k K(r): for like
charges the sign is (-1)^(k+1). Light's coupling (five chronon pairs and the W pair, light_charge) is linear in the root,
rank 1: like charges repel, unlike attract. Rank 2 attracts every pair alike. The strength alpha stays put in.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction

import functools

from physics.math import e8
from physics.observer import spacetime
from physics.math.e8 import Root


BORROWED_LAWS: tuple[str, ...] = ("law_electric_charges",)


def link_form() -> list[list[Fraction]]:
    """E12's four null links' Gram matrix, I - J."""
    return spacetime.link_gram(12)


def body_source() -> tuple[Fraction, ...]:
    """A body's source on the links: the average of its four links."""
    n = len(link_form())
    return (Fraction(1, n),) * n


def pair_form(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    g = link_form()
    n = len(g)
    return sum((u[i] * g[i][j] * v[j] for i in range(n) for j in range(n)), Fraction(0))


@functools.cache
def exchange_factor(k: int) -> Fraction:
    """-2 <s, s>^k for two bodies at rest: the factor of g^2 c_a c_b K(r) in the energy of a rank-k exchange (one fraction
    per rank, derived once from E12's links and remembered)."""
    s = body_source()
    return -2 * pair_form(s, s) ** k


def coupling_rank(coupling: Callable[[Root], Fraction]) -> int:
    """The degree of a coupling in the root: 1 if it adds at every corner a + b = c of E8, 2 if its corners add as
    squares do (Q(a + b) + Q(a - b) = 2 Q(a) + 2 Q(b) where both are roots), else 0."""
    roots: list[Root] = [tuple(int(x) for x in r) for r in e8.ROOTS]
    rset = set(roots)

    def add(a: Root, b: Root) -> Root:
        return Root(a) + b

    def sub(a: Root, b: Root) -> Root:
        return tuple(x - y for x, y in zip(a, b))

    if all(coupling(add(a, b)) == coupling(a) + coupling(b) for a in roots for b in roots if add(a, b) in rset):
        return 1
    if all(coupling(add(a, b)) + coupling(sub(a, b)) == 2 * coupling(a) + 2 * coupling(b)
           for a in roots for b in roots if add(a, b) in rset and sub(a, b) in rset):
        return 2
    return 0


@functools.cache
def sign(k: int = 1) -> Fraction:
    """The sign of a rank-k exchange between like sources: +1 repel (odd k), -1 attract (even k)."""
    f = exchange_factor(k)
    return Fraction(1) if f > 0 else Fraction(-1)


def interaction(c_a: float, c_b: float, k: int = 1) -> float:
    """The pair's coefficient of alpha K(r) for sources c_a, c_b of a rank-k coupling (its values on the two bodies:
    the charges q for light, rank 1; values of a quadratic coupling such as q^2, never negative, for rank 2), times the
    sign of the rank-k exchange; the strength and |exchange_factor(1)| go into alpha. Rank 1 gives +q_a q_b: like
    charges repel, unlike attract; rank 2 attracts every pair."""
    size = abs(exchange_factor(k)) / abs(exchange_factor(1))
    return float(sign(k) * size) * c_a * c_b


# -- Why the average (run 2326): a body's source as shares of its steps over the four links ------------------------

LINK_DIRECTIONS: tuple[tuple[Fraction, Fraction, Fraction], ...] = tuple(
    tuple(Fraction(c, 2) for c in d) for d in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)))
"""Each link's step in space (hydrogen.bcc_to_minimal_link: a step along link j moves a place by s_j)."""


def source(shares: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    """A body's source: the shares of its steps taken along each link (not below nothing, adding to one)."""
    assert all(p >= 0 for p in shares) and sum(shares) == 1, "shares are counts: not below nothing, adding to one"
    return tuple(Fraction(p) for p in shares)


def velocity(shares: tuple[Fraction, ...]) -> tuple[Fraction, Fraction, Fraction]:
    """The place change per step, x = sum_j p_j s_j."""
    p = source(shares)
    return tuple(sum((p[j] * LINK_DIRECTIONS[j][i] for j in range(4)), Fraction(0)) for i in range(3))  # type: ignore[return-value]


def speed_squared(shares: tuple[Fraction, ...]) -> Fraction:
    """v^2 in units of one link's speed (|s_j|^2 = 3/4): one link alone is 1, light."""
    x = velocity(shares)
    return sum((c * c for c in x), Fraction(0)) / Fraction(3, 4)


def at_rest_shares() -> tuple[Fraction, ...]:
    """The one share with no place change: solve sum p_j s_j = 0, sum p_j = 1 (the s_j are affinely independent)."""
    import sympy
    p = sympy.symbols("p0:4")
    eqs = [sum(p[j] * sympy.Rational(LINK_DIRECTIONS[j][i].numerator, LINK_DIRECTIONS[j][i].denominator)
               for j in range(4)) for i in range(3)] + [sum(p) - 1]
    sol = sympy.solve(eqs, p, dict=True)
    assert len(sol) == 1
    return tuple(Fraction(str(sol[0][q])) for q in p)
