"""Space-time above the hinge: the complement of E8 in E_n.  Paper, Part III section 1.

Coordinates: simple roots of E_n (n >= 8), nodes 1..8 as E8, node 9 on node 8, node 10 on 9, ...
    delta = a_9 + theta (null, level), complement of E8 in E_n = U + A_(n-10), signature (n-9, 1)
    null links n_1 = -delta, n_j = n_(j-1) - a_(8+j), j = 2..n-8: n - 8 of them, mutual product -1
    observer's time w = sum of the links, <w,w> = -(n-8)(n-9)  (-12 at E12)
    the angle 2/9: ((w - omega_4)/9)^2 = (30 - 12)/81 = 2/9 at E12, (14 - n)/(n - 3) in general
    a step needs k = n - 8 links with k - 1 turns that square to -1 and anticommute: k = 1, 2, 4, 8.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Sequence

from physics.e8 import THETA, hub_weight


def cartan(n: int) -> list[list[int]]:
    """Cartan matrix of E_n: E8's diagram for nodes 1..8, then a chain 8-9-10-...-n (n >= 3 as the E_n series)."""
    edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)] + [(k, k + 1) for k in range(8, n)]
    mat = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for a, b in edges:
        if a <= n and b <= n:
            mat[a - 1][b - 1] = mat[b - 1][a - 1] = -1
    return mat


def det(M: Sequence[Sequence[int | Fraction]]) -> Fraction:
    """Exact determinant (Gaussian elimination over Fractions)."""
    mat = [[Fraction(x) for x in row] for row in M]
    n, d = len(mat), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if mat[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            mat[c], mat[p] = mat[p], mat[c]
            d = -d
        d *= mat[c][c]
        for r in range(c + 1, n):
            f = mat[r][c] / mat[c][c]
            for k in range(c, n):
                mat[r][k] -= f * mat[c][k]
    return d


def det_En(n: int) -> int:
    """det of E_n's form = 9 - n [L CRY-1346, CRY-1437]."""
    return int(det(cartan(n)))


def form(n: int, u: Sequence[int | Fraction], v: Sequence[int | Fraction]) -> Fraction:
    """<u, v> in E_n, simple-root coordinates (length n)."""
    mat = cartan(n)
    return sum((Fraction(u[i]) * mat[i][j] * Fraction(v[j]) for i in range(n) for j in range(n) if mat[i][j]), Fraction(0))


def delta(n: int) -> tuple[int, ...]:
    """delta = a_9 + theta in E_n coordinates (null, orthogonal to E8)."""
    return tuple(list(THETA) + [1] + [0] * (n - 9))


def complement_gram(n: int) -> list[list[int]]:
    """Gram of the complement in the basis (delta, a_10, ..., a_n): r = n - 8 vectors [C CRY-1511]."""
    r = n - 8
    gram = [[0] * r for _ in range(r)]
    for i in range(1, r):
        gram[i][i] = 2
    for i in range(r - 1):
        gram[i][i + 1] = gram[i + 1][i] = -1
    return gram


def complement_gram_UA(n: int) -> list[list[int]]:
    """Gram in the basis (delta, delta' = a_10 + delta, e_1 = a_11 - delta, a_12, ...): U + A_(n-10),
    with <delta, delta'> = -1 and the A part the Cartan matrix of A_(n-10) [C CRY-1511]."""
    r = n - 8
    b_mat = [[0] * r for _ in range(r)]
    b_mat[0][0] = 1
    b_mat[1][0] = b_mat[1][1] = 1
    if r > 2:
        b_mat[2][2] = 1
        b_mat[2][0] = -1
    for j in range(3, r):
        b_mat[j][j] = 1
    gram = complement_gram(n)
    bg = [[sum(b_mat[i][k] * gram[k][j] for k in range(r)) for j in range(r)] for i in range(r)]
    return [[sum(bg[i][k] * b_mat[j][k] for k in range(r)) for j in range(r)] for i in range(r)]


def is_U_plus_A(n: int) -> bool:
    """True if complement_gram_UA(n) is U (<delta,delta'> = -1, both null) orthogonal to the Cartan matrix of A_(n-10)."""
    h_mat, r = complement_gram_UA(n), n - 8
    if h_mat[0][0] or h_mat[1][1] or h_mat[0][1] != -1:
        return False
    if any(h_mat[i][j] for i in range(2) for j in range(2, r)):
        return False
    m = r - 2
    return all(h_mat[2 + i][2 + j] == (2 if i == j else -1 if abs(i - j) == 1 else 0) for i in range(m) for j in range(m))


def signature(n: int) -> tuple[int, int]:
    """(positive, negative) of the complement of E8 in E_n: (n-9, 1), exact.
    The A part is positive definite (leading minors), U adds (1,1)."""
    h_mat, r = complement_gram_UA(n), n - 8
    a_mat = [row[2:] for row in h_mat[2:]]
    for k in range(1, len(a_mat) + 1):
        assert det([row[:k] for row in a_mat[:k]]) > 0
    return (r - 2) + 1, 1


def null_links(n: int) -> list[tuple[int, ...]]:
    """The n - 8 null links n_1 = -delta, n_j = n_(j-1) - a_(8+j), as integer vectors in E_n coordinates."""
    links: list[tuple[int, ...]] = [tuple(-x for x in delta(n))]
    for j in range(2, n - 7):
        prev = list(links[-1])
        prev[8 + j - 1] -= 1
        links.append(tuple(prev))
    return links


def link_gram(n: int) -> list[list[Fraction]]:
    links = null_links(n)
    return [[form(n, a, b) for b in links] for a in links]


def observer_time(n: int) -> tuple[tuple[int, ...], Fraction]:
    """w = sum of the null links and <w,w> = -(n-8)(n-9): -12 at E12 [C CRY-1512]."""
    links = null_links(n)
    w = tuple(sum(v[i] for v in links) for i in range(n))
    return w, form(n, w, w)


def weights_e(n: int = 12) -> dict[int, tuple[Fraction, ...]]:
    """The weights e_1..e_7 of the chain A6 on nodes 7..12 at E12 (coordinates in E12 simple roots, Fractions):
    e_1 = (0,0,0,0,0,0,6,5,4,3,2,1)/7, e_(a+1) = e_a - a_(6+a); Gram = delta_ij - 1/7 [L CRY-867, CRY-868; C CRY-1512]."""
    assert n == 12
    e: dict[int, tuple[Fraction, ...]] = {
        1: tuple(Fraction(x, 7) for x in (0, 0, 0, 0, 0, 0, 6, 5, 4, 3, 2, 1))
    }
    for a in range(1, 7):
        v = list(e[a])
        v[6 + a - 1] -= 1
        e[a + 1] = tuple(v)
    return e


def kappa(n: int = 12) -> tuple[Fraction, ...]:
    """kappa = n_j - e_(3+j), the same for every j: links are the weights e_4..e_7 plus one common null vector."""
    e = weights_e(n)
    n1 = null_links(n)[0]
    return tuple(Fraction(n1[i]) - e[4][i] for i in range(n))


def two_ninths_vector(n: int = 12) -> tuple[tuple[Fraction, ...], Fraction]:
    """((w - omega_4)/(n - 3)) and its squared length (14 - n)/(n - 3); 2/9 at E12 [C CRY-1513].
    omega_4 is E8's hub weight (squared length 30), orthogonal to w."""
    w, _ = observer_time(n)
    om = [Fraction(x) for x in hub_weight()] + [Fraction(0)] * (n - 8)
    v = tuple((Fraction(w[i]) - om[i]) / (n - 3) for i in range(n))
    return v, form(n, v, v)


# ---- which storeys carry a step ----------------------------------------------------------------
def hurwitz_radon(k: int) -> int:
    """rho(k): write k = 2^e * odd, e = 4a + b, rho = 8a + 2^b."""
    e = 0
    while k % 2 == 0:
        k //= 2
        e += 1
    a, b = divmod(e, 4)
    return 8 * a + 2 ** b


def turns_available(k: int) -> int:
    """Turns that square to -1 and anticommute among k links: rho(k) - 1.  k = 1..8: 0,1,0,3,0,1,0,7 [C CRY-1516, CRY-908]."""
    return hurwitz_radon(k) - 1


def has_step(k: int) -> bool:
    """A step needs k - 1 such turns: true exactly for k = 1, 2, 4, 8 (up to 4096)."""
    return turns_available(k) >= k - 1


def stage_table(nmax: int = 17) -> list[dict[str, Any]]:
    """Rows for E9..E_nmax: links k = n - 8, space + time = (n - 9) + 1, whether the step is one step."""
    return [dict(n=n, links=n - 8, space=n - 9, time=1, step=has_step(n - 8), turns=turns_available(n - 8))
            for n in range(9, nmax + 1)]


def stages_of_our_kind(k: int = 8, m: int = 4) -> int:
    """Stages of our kind (m links) among k links: one for each choice of m of them, C(8,4) = 70 at E16 [C CRY-899]."""
    from math import comb
    return comb(k, m)


# -- One E8 and four: light and body as two readings of one complement (run 2321) -------------------------------------

def link_stacks(n: int = 12) -> list[list[list[Fraction]]]:
    """Each null link carries its own stack over the one E8: with delta_j = -n_j (null, orthogonal to E8) and
    a_0 = delta_j - theta, the roots a_0, a_1..a_8 have the Cartan matrix of affine E8 (E9). Returns the n - 8 matrices."""
    theta = tuple(d - (1 if i == 8 else 0) for i, d in enumerate(delta(n)))
    simple = [tuple(1 if k == i else 0 for k in range(n)) for i in range(8)]
    out: list[list[list[Fraction]]] = []
    for link in null_links(n):
        a0 = tuple(-x - t for x, t in zip(link, theta))
        basis = [a0] + simple
        out.append([[form(n, u, v) for v in basis] for u in basis])
    return out


def link_reading(counts: Sequence[int | Fraction], n: int = 12) -> tuple[str, Fraction]:
    """How a thing that uses the links with the given counts reads: <v, v> for v = sum a_j n_j (= -2 sum_(i<j) a_i a_j),
    'light' when zero, 'body' when negative, 'space' when positive. One link: light (one E8 at the place); all four
    alike: a body at rest along the observer's time (four E8s at the place, one a link)."""
    links = null_links(n)
    v = [sum((Fraction(a) * x[k] for a, x in zip(counts, links)), Fraction(0)) for k in range(n)]
    q = form(n, v, v)
    return ("light" if q == 0 else "body" if q < 0 else "space"), q


def point_reading(x: Sequence[float], tol: float = 1e-9) -> tuple[str, float]:
    """A point of R^(3,1) (t; x, y, z) read by the form -t^2 + x^2 + y^2 + z^2: 'nothing' at the origin, 'light' when
    the form is zero, 'body' when negative, 'space' when positive (run 2414). The screen's links make this the same
    reading as link_reading on the four bits."""
    q = -x[0] ** 2 + x[1] ** 2 + x[2] ** 2 + x[3] ** 2
    if max(abs(v) for v in x) < tol:
        return "nothing", 0.0
    return ("light" if abs(q) < tol else "body" if q < 0 else "space"), q
