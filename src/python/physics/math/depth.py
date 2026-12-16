"""The depth of the numbers (run 2555): how well a number is approximated by fractions.

A finite continued fraction is a fraction (BOT-116: the machine reaches every one); a repeating one is a square-root
number, a fixed point of the modular group that acts on the Stern-Brocot tree; the rest are infinite and do not repeat.
Hurwitz: every irrational x has infinitely many p/q with |x - p/q| < 1/(L q^2) for every L below its Lagrange value
L(x) = limsup_n ([a_n; a_n+1, ...] + [0; a_n-1, ..., a_1]). The smallest values form Markov's ladder
sqrt(9 m^2 - 4)/m for the Markov numbers m = 1, 2, 5, 13, ...: sqrt5 (phi, the most irrational number), sqrt8
(sqrt2), sqrt221/5, ..., below 3.

pi and ln 2 show no pattern in the plain continued fraction; with whole-number squares as numerators both are regular:
pi = 3 + 1^2/(6 + 3^2/(6 + 5^2/(6 + ...))) (Lange 1999), ln 2 = 1/(1 + 1^2/(1 + 2^2/(1 + 3^2/(1 + ...)))) (Euler's
transform of 1 - 1/2 + 1/3 - ..., as slow as the series: error 1/2n). Fast, and in the modem's own form:
ln 2 = 2 artanh(1/3), the Mercator at u = 1/3, by Gauss's continued fraction with squares (artanh_squares). e is regular in the plain one: [2; 1, 2, 1, 1, 4, 1, 1, 6, ...].
Pure mathematics: nothing is put in.
"""
from __future__ import annotations

import sympy as sp


def plain(x, n: int) -> list[int]:
    """the first n terms of the simple continued fraction of an exact sympy number"""
    out, y = [], sp.nsimplify(x) if not isinstance(x, sp.Basic) else x
    for _ in range(n):
        a = int(sp.floor(y))
        out.append(a)
        frac = y - a
        if frac == 0:
            break
        y = 1 / frac
    return out


def _periodic_value(period: list[int]):
    """[b0; b1, ..., b_{p-1}, b0, b1, ...] exactly"""
    y = sp.symbols("y", positive=True)
    v = y
    for b in reversed(period):
        v = b + 1 / v
    sols = [s for s in sp.solve(sp.Eq(y, v), y) if s.is_positive]
    return sp.nsimplify(sp.simplify(sols[0]))


def lagrange_periodic(period: list[int]):
    """the Lagrange value of a purely periodic continued fraction: the largest over the shifts k of
    [a_k; a_k+1, ...] + [0; a_k-1, a_k-2, ...], both sides repeating"""
    p, best = len(period), None
    for k in range(p):
        fwd = period[k:] + period[:k]                    # a_k, a_k+1, ...
        back = [period[(k - 1 - i) % p] for i in range(p)]  # a_k-1, a_k-2, ...
        val = sp.simplify(_periodic_value(fwd) + 1 / _periodic_value(back))
        if best is None or sp.N(val - best) > 0:
            best = val
    return sp.nsimplify(sp.simplify(best))


def markov_ladder(n: int) -> list:
    """the first n steps of Markov's ladder, sqrt(9 m^2 - 4)/m for m = 1, 2, 5, 13, 29, 34, ..."""
    ms, seen, triples = [], set(), [(1, 1, 1)]
    while triples and len(ms) < 4 * n:
        x, y, z = triples.pop(0)
        for m in (x, y, z):
            if m not in seen:
                seen.add(m)
                ms.append(m)
        for t in ((3 * y * z - x, y, z), (x, 3 * x * z - y, z), (x, y, 3 * x * y - z)):
            t = tuple(sorted(t))
            if t not in [tuple(sorted(u)) for u in triples] and max(t) > max(x, y, z):
                triples.append(t)
    return [sp.sqrt(9 * m * m - 4) / m for m in sorted(ms)[:n]]


def e_pattern(n: int) -> list[int]:
    """[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]: after the 2, the blocks 1, 2k, 1"""
    out, k = [2], 1
    while len(out) < n:
        out += [1, 2 * k, 1]
        k += 1
    return out[:n]


def e_value(terms: list[int]) -> float:
    v = float(terms[-1])
    for a in reversed(terms[:-1]):
        v = a + 1 / v
    return v


def pi_odd_squares(n: int) -> float:
    """3 + 1^2/(6 + 3^2/(6 + 5^2/(6 + ...))), n levels"""
    v = 6.0
    for k in range(n, 0, -1):
        v = 6 + (2 * k + 1) ** 2 / v if k < n else 6.0
    return 3 + 1 / v


def artanh_squares(x: float, n: int) -> float:
    """Gauss: artanh x = x/(1 - 1^2 x^2/(3 - 2^2 x^2/(5 - 3^2 x^2/(7 - ...)))), n levels"""
    v = 2 * n + 1.0
    for k in range(n, 0, -1):
        v = (2 * k - 1) - k * k * x * x / v
    return x / v


def ln2_squares(n: int) -> float:
    """1/(1 + 1^2/(1 + 2^2/(1 + 3^2/(1 + ...)))), n levels"""
    v = 1.0
    for k in range(n, 0, -1):
        v = 1 + k * k / v
    return 1 / v
