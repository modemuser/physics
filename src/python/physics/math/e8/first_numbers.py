"""Where each number is first built, from the bottom (run 2556).

A storey E_n is n reflections with whole numbers only: its Cartan matrix has 2 on the diagonal and -1 or 0 off it, its
diagram ones on its links. The rule: a number is born at the storey that first builds it, each storey read alone,
from its own clocks and its own diagram (birth, the one function every sheet reads). Counted with its parts (E_n holds
the storeys below as sub-diagrams) a number comes at the same storey or earlier (with_parts, CRY-NEW-369): sqrt3 is
born at E6, its own clock of twelve, while E5 with its parts already holds it as i times E3's sqrt-3. The count with
parts is kept beside the rule, never read as the birth.

Two reflections of E8 meet at 90 or 60 degrees, so a pair turns by order 2 or 3 and brings only whole numbers and
cos(2 pi/3) = -1/2. A five-fold turn needs the hub's four reflections in turn (E4, the diagram A4): its clock Phi_5
gives 2 cos(2 pi/5) = phi - 1, and the diagram with ones on its links has largest eigenvalue 2 cos(pi/5) = phi.

The numbers a storey makes alone are the cyclotomic field Q(zeta_l), l the least common multiple of its own clocks
(orders of its Coxeter eigenvalues) and, up to E8, of 2h for its diagram's eigenvalues 2 cos(pi m/h); with its
parts, Q(zeta_L), L the least common multiple of every clock of E1..E_n: 2, 2, 6, 30, 120, 120, 360, 360. A
quadratic sqrt q lies in Q(zeta_m) exactly when its conductor (|q| for q = 1 mod 4, else 4|q|) divides m
(Kronecker-Weber, the quadratic case).

pi, e and ln 2 are not algebraic (Lindemann), so no storey builds them; they enter where the projection (E9) reads a
fraction u as an angle and a rapidity: light at theta = asin 1 = pi/2; u = 1/3, a value of the holon's u, at
phi = artanh(1/3) = (ln 2)/2; e as the projection's base, e^(2 phi) = (1 + u)/(1 - u), a value only at phi = 1/2,
which no fraction u gives.
"""
from __future__ import annotations

from functools import lru_cache
from math import gcd

import sympy as sp

from physics.math.e8 import series as S
from physics.math.counts import RANK


LAST_STOREY = 16                     # number: the series' last storey (run 2521's table E0..E16)


def _lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def pair_orders() -> set[int]:
    """the orders of s_i s_j over all pairs of E8's simple reflections, i != j: 2 (unlinked) or 3 (linked)"""
    c = S._cartan_exact(RANK)
    out = set()
    for i in range(RANK):
        for j in range(i + 1, RANK):
            si = sp.eye(RANK)
            sj = sp.eye(RANK)
            for k in range(RANK):
                si[i, k] -= c[i][k]
                sj[j, k] -= c[j][k]
            m, p, o = si * sj, si * sj, 1
            while p != sp.eye(RANK):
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


@lru_cache(maxsize=None)
def own_conductor(n: int) -> int:
    """the storey alone: the least common multiple of E_n's own clocks and, up to E8, of its diagram's clock 2h (the
    diagram's eigenvalues 2 cos(pi m/h) lie in Q(zeta_2h); a rational largest eigenvalue, E1 to E3, adds nothing).
    The clocks' field is not real, so with the diagram's real field it makes all of Q(zeta_lcm)."""
    out = 1
    for d in S.clocks(n):
        out = _lcm(out, d)
    if n <= RANK and not largest_eigenvalue(n).is_rational:
        out = _lcm(out, 2 * S.coxeter_order(n))
    return out


def birth_of_conductor(m: int, top: int = LAST_STOREY) -> int | None:
    """the storey where a number of conductor m (the least m with the number in Q(zeta_m)) is born: the first E_n that
    holds Q(zeta_m) alone, its own clocks and diagram (None up to E_top). The rule every sheet reads."""
    return next((n for n in range(1, top + 1) if own_conductor(n) % m == 0), None)


def birth(q: int, top: int = LAST_STOREY) -> int | None:
    """the storey where sqrt q (q squarefree, either sign) is born, each storey alone: sqrt-3 at E3, sqrt5 at E4, i and
    sqrt2 at E5, sqrt3 (its clock of twelve, CRY-NEW-351) and sqrt6 (its diagram) at E6, sqrt15 at E8 (its diagram,
    2 cos(pi/30)); sqrt10 and sqrt7 at no storey up to E16"""
    return birth_of_conductor(conductor(q), top)


def with_parts(q: int, top: int = RANK) -> int | None:
    """the first E_n whose algebra with its parts (the sub-storeys) holds sqrt q (None up to E_top): the count of
    CRY-NEW-369, kept beside the rule, not the birth (sqrt3 at E5 here, born at E6)"""
    for n in range(1, top + 1):
        if clock_lcm(n) % conductor(q) == 0:
            return n
    return None


def adjacency(n: int) -> sp.Matrix:
    """the diagram of E_n with ones on its links"""
    a = sp.zeros(n, n)
    for i, j in S.diagram(n):
        if i < n and j < n:
            a[i, j] = a[j, i] = 1
    return a


@lru_cache(maxsize=None)
def real_cyclotomic(m: int) -> sp.Poly:
    """Psi_m(x), the minimal polynomial of zeta_m + 1/zeta_m (= 2 cos(turn/m) through the modem), from the clock's own
    cyclotomic polynomial: z^(phi(m)/2) Psi_m(z + 1/z) = Phi_m(z), so the resultant of Phi_m(z) and z^2 - x z + 1 is
    Psi_m(x)^2 (each value twice, from zeta^k and zeta^-k). No turn is read: a clock's numbers are algebraic."""
    x, z = sp.symbols("x z")
    if m <= 2:
        return sp.Poly(x - 2 if m == 1 else x + 2, x)
    return sp.Poly(sp.resultant(sp.cyclotomic_poly(m, z), z ** 2 - x * z + 1, z), x).sqf_part().monic()


@lru_cache(maxsize=None)
def clock_cosine(k: int, d: int) -> sp.Expr:
    """zeta_d^k + zeta_d^-k, the clock of d's number at its k-th tick (2 cos(turn k/d) through the modem), exact: a root
    of Psi_m, m = d/gcd(k, d). Its values fall as k runs from 0 to m/2, so the j-th root from the top is the j-th tick
    prime to m; radicals up to degree two, sympy's exact root (CRootOf) above. A number of the field Q(zeta_d)."""
    g = gcd(k, d)
    m = d // g
    j = (k // g) % m
    j = min(j, m - j)
    p = real_cyclotomic(m)
    if m <= 2:
        return -p.nth(0)
    ticks = [t for t in range(1, (m + 1) // 2) if gcd(t, m) == 1]
    x = p.gens[0]
    roots = sp.solve(p.as_expr(), x) if p.degree() <= 2 else p.real_roots()
    roots = sorted(roots, key=lambda r: -float(r))
    assert len(roots) == len(ticks), (k, d)
    return roots[ticks.index(j)]


def largest_eigenvalue(n: int) -> sp.Expr:
    """the largest eigenvalue of E_n's diagram, exact: zeta_2h + 1/zeta_2h of its largest component (h its Coxeter
    number), the clock of 2h's first number (2 cos(pi/h) through the modem); found where its irreducible factor is the
    clock's Psi_2h, with no turn read"""
    x = sp.symbols("x")
    p = sp.Poly(adjacency(n).charpoly(x).as_expr(), x)
    best = None
    for f, _ in sp.factor_list(p.as_expr())[1]:
        r = max(sp.Poly(f, x).nroots(), key=lambda z: sp.re(z))
        if best is None or sp.re(r) > sp.re(best[0]):
            best = (r, f)
    r, f = best
    for h in range(2, 61):
        psi = real_cyclotomic(2 * h).as_expr().subs(sp.Symbol("x"), x)
        if sp.rem(f, psi, x) == 0:
            cand = clock_cosine(1, 2 * h)
            assert abs(float(cand) - float(sp.re(r))) < 1e-12, (n, h)
            return cand
    return sp.re(r)


# Each number: (the storey where it is born, each storey alone; how)
NUMBERS: dict[str, tuple[str, str]] = {
    "1/2": ("E3", "two linked reflections turn by a third: cos(2 pi/3) = -1/2"),
    "sqrt-3": ("E3", "the same third: 2 cos(2 pi/3) + 1 = i sqrt3"),
    "phi": ("E4", "the hub's four reflections in turn, clock 5: 2 cos(2 pi/5) = phi - 1; the diagram's ones: phi"),
    "sqrt5": ("E4", "2 phi - 1"),
    "i": ("E5", "clock 8: zeta_8^2"),
    "sqrt2": ("E5", "clock 8: 2 cos(2 pi/8)"),
    "sqrt3": ("E6", "its own clock of twelve: 2 cos(2 pi/12); with the parts E5 holds it as i times E3's sqrt-3"),
    "sqrt6": ("E6", "E6's diagram: 2 cos(pi/12) = (sqrt2 + sqrt6)/2; with the parts E5, sqrt2 sqrt3"),
    "sqrt15": ("E8", "E8's diagram: 2 cos(pi/30) generates the real field of Q(zeta_60), which holds sqrt15; "
                     "with the parts E5, sqrt3 sqrt5"),
    "pi": ("E9", "the projection: light at asin 1 = pi/2"),
    "ln2": ("E9", "the projection at the holon's u = 1/3: 2 artanh(1/3)"),
    "e": ("E9", "the projection's base: e^(2 phi) = (1 + u)/(1 - u); never a value at a fraction"),
}
