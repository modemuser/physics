"""E_n's numbers continued through E9: the diagram T(2, 3, n-3), one formula for every storey.

- the triangle number 12 (n - 3) / (9 - n): the rotation group of the solid (12, 24, 60), infinite at E9 (a flat
  tiling), negative above (a hyperbolic tiling; E10 gives Hurwitz's 84);
- the Coxeter element (the n reflections in diagram order): a rotation by 2 pi / h up to E8, a shear at E9, a boost
  of stretch lambda_n > 1 from E10;
- the group's size: |W| up to E8 from the Poincare polynomial, and from E10 the growth rate gamma_n of the number
  of elements of length L (radius of convergence of the Poincare series, Steinberg's formula over finite parabolics).
Pure mathematics of the diagrams; no physics read in.
"""
from __future__ import annotations

import itertools
from collections import Counter
from fractions import Fraction

import numpy as np
from numpy.polynomial import polynomial as P  # type: ignore[import-untyped]
from numpy.typing import NDArray

from physics import alphabet
from physics.counts import REFLECTIONS

FloatArray = NDArray[np.float64]


def diagram(n: int) -> list[tuple[int, int]]:
    """Edges of E_n = T(2,3,n-3): node 0 the short arm, 1-2 the arm of two, 3 the branch node, 4.. the long arm.
    Nodes: 0 - 3, 1 - 2 - 3, 3 - 4 - 5 - ... - (n-1)."""
    edges = [(0, 3), (1, 2), (2, 3)]
    edges += [(i, i + 1) for i in range(3, n - 1)]
    return edges


def cartan(n: int) -> FloatArray:
    a_mat = 2.0 * np.eye(n, dtype=np.float64)
    for i, j in diagram(n):
        a_mat[i, j] = -1.0
        a_mat[j, i] = -1.0
    return a_mat


def coxeter_element(n: int) -> FloatArray:
    a_mat = cartan(n)
    c_mat = np.eye(n, dtype=np.float64)
    for i in range(n):
        s_mat = np.eye(n, dtype=np.float64)
        s_mat[i, :] -= a_mat[i, :]   # s_i(a_j) = a_j - A_ij a_i, acting on row vectors of root coefficients
        c_mat = c_mat @ s_mat
    return c_mat


def spectral(n: int) -> tuple[float, float]:
    """(largest |eigenvalue|, smallest nonzero angle of the unit-circle eigenvalues as a fraction of the turn) of the
    Coxeter element. The smallest angle is the eigenvalue with the largest real part. When one of the storey's clocks
    returns it (z^d = 1, d in clocks(n)) its angle is 1/d, a fraction of the day's kind and no turn is read: the
    integer polynomial holds every conjugate of z, so z is the clock's first root. Above E9 a Salem conjugate on the
    circle can lie nearer to 1 than any clock's root; its angle is a real number (_continuum_angle)."""
    ev = np.linalg.eigvals(coxeter_element(n))
    rho = float(max(abs(ev)))
    unit = [z for z in ev if abs(abs(z) - 1) < 1e-6 and abs(z - 1) > 1e-6]
    if not unit:
        return rho, 0.0
    z = max(unit, key=lambda w: w.real)
    d = next((d for d in sorted(clocks(n)) if d > 1 and abs(z ** d - 1) < 1e-9), None)
    return rho, (float(Fraction(1, d)) if d else _continuum_angle(z))


def _continuum_angle(z: complex) -> float:
    """The angle of a unit-circle eigenvalue that no clock returns (a Salem conjugate, from E10), as a fraction of the
    turn: a real number, read through the turn (the storeys' allowlist, tests/test_turn.py)."""
    return float(abs(np.angle(z)) / alphabet.turn())


def triangle_number(n: int) -> Fraction | None:
    return None if n == 9 else Fraction(12 * (n - 3), 9 - n)


def _degrees(nodes: tuple[int, ...], n: int) -> list[int] | None:
    """Degrees of the finite Coxeter group on a connected subset of the diagram, or None if infinite."""
    s = set(nodes)
    m = len(s)
    if 3 not in s or sum(1 for v in (0, 2, 4) if v in s) < 3:
        return list(range(2, m + 2))                      # a path: A_m
    a = 1                                                  # arm through node 0
    b = 1 + (1 in s)                                       # arm through 2 (and 1)
    c = 0
    while 4 + c in s:
        c += 1
    arms = sorted((a, b, c))
    if arms[0] == 1 and arms[1] == 1:
        return [2 * k for k in range(1, m)] + [m]          # D_m
    table: dict[tuple[int, int, int], list[int]] = {
        (1, 2, 2): [2, 5, 6, 8, 9, 12],
        (1, 2, 3): [2, 6, 8, 10, 12, 14, 18],
        (1, 2, 4): [2, 8, 12, 14, 18, 20, 24, 30],  # number: the degrees of E8's invariants listed by value, the last the Coxeter number (counts.COXETER_NUMBER)
    }
    return table.get((arms[0], arms[1], arms[2]))


def _components(T: tuple[int, ...], n: int) -> list[tuple[int, ...]]:
    adj: dict[int, set[int]] = {v: set() for v in T}
    for i, j in diagram(n):
        if i in adj and j in adj:
            adj[i].add(j)
            adj[j].add(i)
    seen: set[int] = set()
    out: list[tuple[int, ...]] = []
    for v in T:
        if v in seen:
            continue
        stack: list[int] = [v]
        comp: list[int] = []
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            stack.extend(adj[x] - seen)
        out.append(tuple(sorted(comp)))
    return out


def _poincare(degs: list[int]) -> FloatArray:
    p: FloatArray = np.array([1.0], dtype=np.float64)
    for d in degs:
        p = np.asarray(P.polymul(p, np.ones(d, dtype=np.float64)), dtype=np.float64)
    return p


def parabolic_degrees(T: tuple[int, ...], n: int) -> list[int] | None:
    out: list[int] = []
    for comp in _components(T, n):
        d = _degrees(comp, n)
        if d is None:
            return None
        out += d
    return out


def group_order(n: int) -> int | None:
    d = parabolic_degrees(tuple(range(n)), n)
    return None if d is None else int(np.prod(d))


def growth_rate(n: int) -> float:
    """gamma_n: 1 / (smallest positive zero of 1/W(x)), with 1/W(1/t) = sum over finite parabolics (-1)^|T| / W_T(t)."""
    terms: Counter[tuple[int, ...]] = Counter()
    for k in range(n + 1):
        for T in itertools.combinations(range(n), k):
            d = parabolic_degrees(T, n)
            if d is not None:
                terms[tuple(sorted(d))] += (-1) ** k
    polys: list[tuple[int, FloatArray]] = [(c, _poincare(list(d))) for d, c in terms.items() if c]

    def inv_W(x: FloatArray) -> FloatArray:
        t = 1.0 / x
        acc = np.zeros_like(x, dtype=np.float64)
        for c, p in polys:
            acc = acc + float(c) / np.asarray(P.polyval(t, p), dtype=np.float64)
        return acc

    xs = np.linspace(0.5, 0.99999, 20001, dtype=np.float64)
    v = inv_W(xs)
    idx = [i for i, flag in enumerate(np.sign(v[:-1]) != np.sign(v[1:])) if bool(flag)]
    if not idx:
        return 1.0
    lo, hi = float(xs[idx[0]]), float(xs[idx[0] + 1])
    for _ in range(100):
        mid = (lo + hi) / 2.0
        if float(inv_W(np.array([lo], dtype=np.float64))[0]) * float(inv_W(np.array([mid], dtype=np.float64))[0]) <= 0.0:
            hi = mid
        else:
            lo = mid
    return 1.0 / ((lo + hi) / 2.0)


# ---- the series as one table, E0..E16 (run 2521) -------------------------------------------------------------------
# Exact, in the Bourbaki numbering of physics.e8.en (E8's nodes 1..8, then the chain 8 - 9 - 10 - ... - n), which holds
# for every n >= 0 (E1 = A1, E2 = A1 x A1, E3 = A2 x A1, E4 = A4, E5 = D5, ...). Index i of a vector is node i + 1.

def _cartan_exact(n: int) -> list[list[int]]:
    from physics.e8.en import cartan as en_cartan
    return en_cartan(n) if n else []


def det_exact(n: int) -> int:
    """det of E_n's Cartan matrix, exact (Fractions); the empty E0 has det 1."""
    mat = [[Fraction(x) for x in row] for row in _cartan_exact(n)]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if mat[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            mat[c], mat[p] = mat[p], mat[c]
            d = -d
        d *= mat[c][c]
        for r in range(c + 1, n):
            f = mat[r][c] / mat[c][c]
            for k in range(c, n):
                mat[r][k] -= f * mat[c][k]
    assert d.denominator == 1
    return int(d)


def inertia(n: int) -> tuple[int, int, int]:
    """(positive, negative, zero) of E_n's form, by exact congruence over Fractions (Sylvester's law of inertia)."""
    A = [[Fraction(x) for x in row] for row in _cartan_exact(n)]
    pos = neg = 0
    while A:
        m = len(A)
        i = next((k for k in range(m) if A[k][k] != 0), None)
        if i is None:
            pair = next(((k, j) for k in range(m) for j in range(m) if A[k][j] != 0), None)
            if pair is None:
                break
            k, j = pair                                   # add row and column j to k: A_kk becomes 2 A_kj != 0
            A[k] = [a + b for a, b in zip(A[k], A[j])]
            for row in A:
                row[k] += row[j]
            i = k
        piv = A[i][i]
        pos, neg = pos + (piv > 0), neg + (piv < 0)
        A = [[A[r][c] - A[r][i] * A[i][c] / piv for c in range(m) if c != i] for r in range(m) if r != i]
    return pos, neg, n - pos - neg


def kind_of_form(n: int) -> str:
    p, q, z = inertia(n)
    return "degenerate" if z else ("positive" if q == 0 else ("Lorentzian" if q == 1 else "indefinite"))


def norm(n: int, v: tuple[int, ...]) -> int:
    C = _cartan_exact(n)
    return sum(v[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def delta(n: int) -> tuple[int, ...]:
    """delta = theta + a_9, the null vector E9 adds (n >= 9)."""
    from physics.e8 import THETA
    return tuple(THETA) + (1,) + (0,) * (n - REFLECTIONS)


def in_fundamental_set(n: int, v: tuple[int, ...]) -> bool:
    """Kac's fundamental set: v a nonzero vector of whole numbers >= 0 with connected support and <v, a_i> <= 0 for every
    node i; its Weyl orbit holds the positive imaginary roots."""
    C = _cartan_exact(n)
    supp = [i for i in range(n) if v[i]]
    if not supp or any(x < 0 for x in v):
        return False
    seen, stack = {supp[0]}, [supp[0]]
    while stack:
        i = stack.pop()
        for j in supp:
            if j not in seen and C[i][j]:
                seen.add(j)
                stack.append(j)
    return len(seen) == len(supp) and all(sum(v[j] * C[j][i] for j in range(n)) <= 0 for i in range(n))


def positive_real_roots(n: int, max_height: int) -> int:
    """The number of positive real roots of E_n of height (sum of coefficients) at most max_height: the orbit of the
    simple roots under the simple reflections, cut at that height."""
    C = _cartan_exact(n)
    simple = [tuple(int(i == k) for i in range(n)) for k in range(n)]
    seen = set(simple)
    frontier = list(simple)
    while frontier:
        new = []
        for v in frontier:
            for k in range(n):
                p = sum(v[j] * C[j][k] for j in range(n))
                w = tuple(x - p * int(i == k) for i, x in enumerate(v))
                if all(x >= 0 for x in w) and any(w) and sum(w) <= max_height and w not in seen:
                    seen.add(w)
                    new.append(w)
        frontier = new
    return len(seen)


def root_count(n: int) -> int:
    """E_n's roots for n <= 8: E8's roots on the first n simple roots (e8.storey_roots)"""
    from physics import e8
    return len(e8.storey_roots(n))


def positive_roots(n: int) -> int:
    """E_n's positive roots for n <= 8: half its roots, one for each line through a root and its opposite"""
    return root_count(n) // 2


def coxeter_exact(n: int):
    """The product of the n simple reflections s_1 .. s_n (first applied on the right), a sympy integer matrix on simple-
    root coordinates. On a tree all orders are conjugate, so its polynomial and order do not depend on the order."""
    import sympy as sp
    C = sp.Matrix(_cartan_exact(n)) if n else sp.zeros(0, 0)
    T = sp.eye(n)
    for i in range(n):
        s = sp.eye(n)
        s[i, :] = s[i, :] - C[i, :]
        T = T * s
    return T


def coxeter_polynomial(n: int):
    import sympy as sp
    return coxeter_exact(n).charpoly(sp.Symbol("x"))


def coxeter_order(n: int, cap: int = 60) -> int | None:
    import sympy as sp
    T = coxeter_exact(n)
    M = sp.eye(n)
    for k in range(1, cap + 1):
        M = M * T
        if M == sp.eye(n):
            return k
    return None


def _factors(n: int):
    import sympy as sp
    x = sp.Symbol("x")
    _, fl = sp.factor_list(coxeter_polynomial(n).as_expr(), x)
    out = []
    for f, m in fl:
        f = sp.Poly(f, x)
        d = next((d for d in range(1, 200) if sp.totient(d) == f.degree() and f == sp.Poly(sp.cyclotomic_poly(d, x), x)), None)
        out.append((d, f, m))
    return out


def clocks(n: int) -> dict[int, int]:
    """{d: multiplicity} of the cyclotomic factors Phi_d of the Coxeter polynomial: the storey's clocks."""
    return {d: m for d, f, m in _factors(n) if d is not None}


def clock_orders(n: int) -> list[int]:
    """the orders d > 1 of E_n's clocks Phi_d, each as often as it divides the Coxeter polynomial, in order"""
    return sorted(d for d, m in clocks(n).items() if d > 1 for _ in range(m))


def salem_factor(n: int):
    """The factor of the Coxeter polynomial that is not cyclotomic (from E10), or None."""
    rest = [f for d, f, m in _factors(n) if d is None]
    assert len(rest) <= 1
    return rest[0] if rest else None


def is_salem(f) -> bool:
    """Reciprocal, irreducible, one root > 1, every other root on or inside the unit circle (digits of exact roots)."""
    c = f.all_coeffs()
    roots = [complex(r) for r in f.nroots(n=30)]  # number: 30 digits for sympy's nroots
    outside = [r for r in roots if abs(r) > 1 + 1e-12]
    return (c == c[::-1] and f.is_irreducible and len(outside) == 1 and abs(outside[0].imag) < 1e-12
            and outside[0].real > 1)


def stretch_exact(n: int) -> float:
    """lambda_n: the largest root of the Salem factor (n >= 10), from the exact polynomial."""
    f = salem_factor(n)
    assert f is not None
    return max(complex(r).real for r in f.nroots(n=30) if abs(complex(r).imag) < 1e-20)  # number: 30 digits for sympy's nroots


def salem_degree(n: int) -> int:
    """the degree of lambda_n: the degree of the Salem factor (n >= 10)"""
    f = salem_factor(n)
    assert f is not None
    return int(f.degree())


def stretch_limit() -> float:
    """lim lambda_n: (x - 1) P_n(x) = x^(n-2) (x^3 - x - 1) + x^3 + x^2 - 1 (n >= 3), so past the unit circle the
    stretches tend to the real root of x^3 = x + 1, the plastic number."""
    import sympy as sp
    x = sp.Symbol("x")
    roots = sp.Poly(x ** 3 - x - 1, x).nroots(n=30)  # number: 30 digits for sympy's nroots
    return max(complex(r).real for r in roots if abs(complex(r).imag) < 1e-20)


def quadratic_subfields(h: int) -> set[int]:
    """The quadratic subfields Q(sqrt q) of Q(zeta_h), as squarefree q: for each subgroup H of index 2 of (Z/h)^*, the
    period eta = sum_{k in H} zeta^(m k) and its conjugate eta' satisfy x^2 - s x + p with s, p whole (reduced exactly
    mod Phi_h); for the first m with s^2 - 4p != 0 (a period of a character of smaller conductor can vanish at m = 1),
    q is the squarefree part of s^2 - 4p."""
    import itertools
    import math
    import sympy as sp
    x = sp.Symbol("x")
    G = [k for k in range(1, h + 1) if math.gcd(k, h) == 1]
    Phi = sp.Poly(sp.cyclotomic_poly(h, x), x)
    out: set[int] = set()
    for signs in itertools.product((1, -1), repeat=len(G)):
        chi = dict(zip(G, signs))
        if all(s == 1 for s in signs) or any(chi[a * b % h] != chi[a] * chi[b] for a in G for b in G):
            continue
        disc = 0
        for m in range(1, h + 1):                      # the first period that is not 0 = its conjugate generates
            eta = sp.Poly(sum(x ** (k * m % h) for k in G if chi[k] == 1), x)
            eta2 = sp.Poly(sum(x ** (k * m % h) for k in G if chi[k] == -1), x)
            s, p = (eta + eta2).rem(Phi), (eta * eta2).rem(Phi)
            assert s.degree() <= 0 and p.degree() <= 0
            disc = int(s.as_expr()) ** 2 - 4 * int(p.as_expr())
            if disc:
                break
        sq = sp.factorint(abs(disc))
        out.add((1 if disc > 0 else -1) * int(sp.prod(q for q, e in sq.items() if e % 2)))
    return out


def real_quadratics(n: int) -> set[int]:
    """The real quadratic irrationals sqrt q (q > 1) inside the fields of E_n's clocks."""
    return {q for d in clocks(n) if d > 2 for q in quadratic_subfields(d) if q > 1}


def real_degree(n: int) -> int:
    """The largest degree of Q(cos 2 pi/d) over E_n's clocks d: phi(d)/2 for d > 2, 1 for d = 1, 2."""
    import sympy as sp
    return max(1 if d <= 2 else int(sp.totient(d)) // 2 for d in clocks(n))


def first_fraction(nmax: int = 9) -> int:
    """The first storey whose clocks have a value cos(2 pi k/d) that is a fraction and not whole: the rational clocks
    are d = 1, 2, 3, 4, 6, and of these only d = 3 (cos = -1/2) and d = 6 (cos = 1/2) give a fraction."""
    return next(n for n in range(1, nmax + 1) if any(d in (3, 6) for d in clocks(n)))
