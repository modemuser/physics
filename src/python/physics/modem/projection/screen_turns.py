"""The screen's turns (run 2734, CRY-NEW-530): which turns keep the layered screen's module, and Sigma on its plane.

The layered screen (physics.modem.screen.layers, run 2729) is sum_j n_j s_j, s_j the screen shadows of the day's five
chronons; in the basis (s_0, s_1) its points have coordinates in Q(phi) (layers._grams, exact). A turn R by turn/m is
cos I + sin J with J = sqrt(det g) g^-1 eps (g the Gram in that basis, eps = [[0, -1], [1, 0]]); it maps a nonzero
point's coordinates into Q(phi)^2 only if sin^2(turn/m) det g is a square in Q(phi). cos(turn/m) = c^2/2 - 1 with
c = 2 cos(pi/m) in Z[phi] (physics.math.e8.bulk's minimal polynomials): no turn is read. Set against the {3,5,3}
honeycomb's boundary (physics.math.e8.honeycomb), whose seed icosahedron's group keeps every ring.
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt
from typing import Any

import numpy as np

from physics.math.e8.honeycomb import Gold, _two_cos, gdiv, gmul, gnorm, gtrace
from physics.modem.screen import layers
from physics.modem import screen


def _G(x: Any) -> Gold:
    return (Fraction(x.a), Fraction(x.b))


def _screen_gram() -> list[list[Gold]]:
    """<s_i, s_j>, i, j in {0, 1}: the screen's Gram in the basis (s_0, s_1), exact (modem.screen.layers)"""
    g = layers._grams()[0]
    return [[_G(g[(j - i) % layers.FIVE]) for j in range(2)] for i in range(2)]


def _qsqrt(x: Fraction) -> Fraction | None:
    if x < 0:
        return None
    a, b = x.numerator, x.denominator
    ra, rb = isqrt(a), isqrt(b)
    return Fraction(ra, rb) if ra * ra == a and rb * rb == b else None


def _gsqrt(x: Gold) -> Gold | None:
    """a square root in Q(phi), or None: N(y) = +-sqrt(N(x)), Tr(y)^2 = Tr(x) + 2 N(y), y = (x + N(y))/Tr(y)"""
    if x == (0, 0):
        return (Fraction(0), Fraction(0))
    r = _qsqrt(gnorm(x))
    if r is None:
        return None
    for s in (r, -r):
        t = _qsqrt(gtrace(x) + 2 * s)
        if not t:
            continue
        y = gdiv((x[0] + s, x[1]), (t, Fraction(0)))
        if gmul(y, y) == x:
            return y
    return None


def _cos(m: int) -> Gold:
    """cos(turn/m) = c^2/2 - 1, c = 2 cos(pi/m) in Z[phi]: no turn read"""
    c2 = gmul(_two_cos(m), _two_cos(m))
    return (c2[0] / 2 - 1, c2[1] / 2)


def _sin2(m: int) -> Gold:
    cc = gmul(_cos(m), _cos(m))
    return (1 - cc[0], -cc[1])


def _screen_det() -> Gold:
    g = _screen_gram()
    a, b = gmul(g[0][0], g[1][1]), gmul(g[0][1], g[1][0])
    return (a[0] - b[0], a[1] - b[1])


def screen_admits_turn(m: int) -> bool:
    """a turn by turn/m maps a nonzero vector of the screen's module (coordinates in Q(phi) in the basis (s_0, s_1))
    into it only if sin^2(turn/m) det g is a square in Q(phi)"""
    return _gsqrt(gmul(_sin2(m), _screen_det())) is not None


def screen_turn_matrix(m: int) -> list[list[Gold]] | None:
    """R = cos I + sin J, J = sqrt(det g) g^-1 eps (eps = [[0, -1], [1, 0]]), in the basis (s_0, s_1); None when its
    entries are not in Q(phi)"""
    g, dg = _screen_gram(), _screen_det()
    s = _gsqrt(gmul(_sin2(m), dg))
    if s is None:
        return None
    adj = [[g[1][1], (-g[0][1][0], -g[0][1][1])], [(-g[1][0][0], -g[1][0][1]), g[0][0]]]
    ginv = [[gdiv(adj[i][j], dg) for j in range(2)] for i in range(2)]
    J = [[ginv[i][1], (-ginv[i][0][0], -ginv[i][0][1])] for i in range(2)]
    c = _cos(m)
    return [[(c[0] * (i == j) + gmul(s, J[i][j])[0], c[1] * (i == j) + gmul(s, J[i][j])[1]) for j in range(2)]
            for i in range(2)]


def screen_turn_permutes_shadows(R: list[list[Gold]]) -> bool:
    """R maps the five screen shadows s_j (in the basis (s_0, s_1)) onto themselves"""
    pts = [(_G(p[0]), _G(p[1])) for p in layers._in_basis(layers._grams()[0])]

    def act(p: tuple[Gold, Gold]) -> tuple[Gold, Gold]:
        rows = []
        for i in range(2):
            a, b = gmul(R[i][0], p[0]), gmul(R[i][1], p[1])
            rows.append((a[0] + b[0], a[1] + b[1]))
        return rows[0], rows[1]
    return {act(p) for p in pts} == set(pts)


def sigma_on_screen() -> float:
    """Sigma = I + w + w^-1 (modem.screen.sigma_matrix) on the screen plane V(5,1): its eigenvalue there"""
    S = np.array(screen.sigma_matrix(), dtype=np.float64)
    P = screen.P5_plus()
    return float(np.trace(S @ P) / np.trace(P))
