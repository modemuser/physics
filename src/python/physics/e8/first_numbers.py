"""Where each number is first built, from the bottom (run 2556).

A storey E_n is n reflections with whole numbers only: its Cartan matrix has 2 on the diagonal and -1 or 0 off it, its
diagram ones on its links. A number is built at E_n when it comes out of that algebra, the storeys below counting as
parts (E_n holds them as sub-diagrams).

Two reflections of E8 meet at 90 or 60 degrees, so a pair turns by order 2 or 3 and brings only whole numbers and
cos(2 pi/3) = -1/2. A five-fold turn needs the hub's four reflections in turn (E4, the diagram A4): its clock Phi_5
gives 2 cos(2 pi/5) = phi - 1, and the diagram with ones on its links has largest eigenvalue 2 cos(pi/5) = phi.

The numbers each storey makes with its parts are the cyclotomic field Q(zeta_L), L the least common multiple of every
clock (order of a Coxeter eigenvalue) of E1..E_n: 2, 2, 6, 30, 120, 120, 360, 360. A real quadratic sqrt q lies in
Q(zeta_L) exactly when its conductor (|q| for q = 1 mod 4, else 4|q|) divides L (Kronecker-Weber, the quadratic case).

pi, e and ln 2 are not algebraic (Lindemann), so no storey builds them; they enter where the projection (E9) reads a
fraction u as an angle and a rapidity: light at theta = asin 1 = pi/2; u = 1/3, a value of the holon's u, at
phi = artanh(1/3) = (ln 2)/2; e as the projection's base, e^(2 phi) = (1 + u)/(1 - u), a value only at phi = 1/2,
which no fraction u gives.
"""
from __future__ import annotations

from math import gcd

import sympy as sp

from physics import alphabet
from physics.e8 import series as S


def _lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def pair_orders() -> set[int]:
    """the orders of s_i s_j over all pairs of E8's simple reflections, i != j: 2 (unlinked) or 3 (linked)"""
    c = S._cartan_exact(8)
    out = set()
    for i in range(8):
        for j in range(i + 1, 8):
            si = sp.eye(8)
            sj = sp.eye(8)
            for k in range(8):
                si[i, k] -= c[i][k]
                sj[j, k] -= c[j][k]
            m, p, o = si * sj, si * sj, 1
            while p != sp.eye(8):
                p, o = p * m, o + 1
            out.add(o)
    return out


def clock_lcm(n: int) -> int:
    """L(n): the least common multiple of the clocks of E1..E_n"""
    out = 1
    for m in range(1, n + 1):
        for d in S.clocks(m):
            out = _lcm(out, d)
    return out


def conductor(q: int) -> int:
    """the conductor of Q(sqrt q), q squarefree: |q| if q = 1 mod 4, else 4|q|"""
    return abs(q) if q % 4 == 1 else 4 * abs(q)


def first_storey(q: int, top: int = 8) -> int | None:
    """the first E_n whose algebra with its parts holds sqrt q (None up to E_top)"""
    for n in range(1, top + 1):
        if clock_lcm(n) % conductor(q) == 0:
            return n
    return None


def own_storey(q: int, top: int = 8) -> int | None:
    """the first E_n whose own clocks hold the real sqrt q (q > 0; run 2521's reading, parts not counted)"""
    for n in range(1, top + 1):
        if q in S.real_quadratics(n):
            return n
    return None


def adjacency(n: int) -> sp.Matrix:
    """the diagram of E_n with ones on its links"""
    a = sp.zeros(n, n)
    for i, j in S.diagram(n):
        if i < n and j < n:
            a[i, j] = a[j, i] = 1
    return a


def largest_eigenvalue(n: int) -> sp.Expr:
    """the largest eigenvalue of E_n's diagram, exact: 2 cos(pi/h) of its largest component (h its Coxeter number);
    pi/h is the turn over 2h, the half turn of the Coxeter element's angle turn/h"""
    x = sp.symbols("x")
    p = sp.Poly(adjacency(n).charpoly(x).as_expr(), x)
    best = None
    for f, _ in sp.factor_list(p.as_expr())[1]:
        r = max(sp.Poly(f, x).nroots(), key=lambda z: sp.re(z))
        if best is None or sp.re(r) > sp.re(best[0]):
            best = (r, f)
    r, f = best
    half = alphabet.half_turn_exact()
    for h in range(2, 61):
        cand = 2 * sp.cos(half / h)
        if abs(float(cand) - float(sp.re(r))) < 1e-12 and sp.rem(f, sp.minimal_polynomial(cand, x), x) == 0:
            return sp.nsimplify(sp.radsimp(sp.cos(half / h).rewrite(sp.sqrt)) * 2) if h in (3, 4, 5, 6, 8, 10, 12) else cand
    return sp.re(r)


# Each number: (the storey where it is first built, how; with its parts counted)
NUMBERS: dict[str, tuple[str, str]] = {
    "1/2": ("E3", "two linked reflections turn by a third: cos(2 pi/3) = -1/2"),
    "sqrt-3": ("E3", "the same third: 2 cos(2 pi/3) + 1 = i sqrt3"),
    "phi": ("E4", "the hub's four reflections in turn, clock 5: 2 cos(2 pi/5) = phi - 1; the diagram's ones: phi"),
    "sqrt5": ("E4", "2 phi - 1"),
    "i": ("E5", "clock 8: zeta_8^2"),
    "sqrt2": ("E5", "clock 8: 2 cos(2 pi/8)"),
    "sqrt3": ("E5", "i times E3's sqrt-3 (its own clock first at E6, 2 cos(2 pi/12))"),
    "sqrt6": ("E5", "sqrt2 sqrt3; E6's diagram: 2 cos(pi/12) = (sqrt2 + sqrt6)/2"),
    "sqrt15": ("E5", "sqrt3 sqrt5"),
    "pi": ("E9", "the projection: light at asin 1 = pi/2"),
    "ln2": ("E9", "the projection at the holon's u = 1/3: 2 artanh(1/3)"),
    "e": ("E9", "the projection's base: e^(2 phi) = (1 + u)/(1 - u); never a value at a fraction"),
}
