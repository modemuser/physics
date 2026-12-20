"""E8 from its diagram, exact integers.

Convention (stated once, for the whole package):
  * nodes 1..8 are E8's diagram, Bourbaki: edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8; the hub is node 4.
  * node 0 is the affine node E9 adds, joined to node 8; its reflection acts on E8 as the reflection
    in the highest root theta = (2,3,4,6,5,4,3,2), so s_0 = s_theta on E8.
  * a vector is a tuple/array of eight integers: its coefficients on the simple roots (column).
  * a reflection is an 8x8 integer matrix acting on such columns; words are matrix products
    with the FIRST applied factor on the RIGHT (word((a, b, c)) = s_c s_b s_a).
  * p_k = <alpha, a_k> is the pairing with the simple root of node k (a root's "label" p_k).
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
from functools import lru_cache
from types import MappingProxyType
from typing import Any, Iterable, Sequence

import numpy as np
from numpy.typing import NDArray

EDGES = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
CARTAN = 2 * np.eye(8, dtype=np.int64)
for _a, _b in EDGES:
    CARTAN[_a - 1, _b - 1] = CARTAN[_b - 1, _a - 1] = -1
I8 = np.eye(8, dtype=np.int64)



class Root(tuple):
    """A root of E8, or any vector of its root lattice: eight whole numbers, its coefficients on the simple roots.

    It is a tuple (hashes, compares and indexes as one), and it adds as a vector:

        -r          the opposite root (the other end of the seesaw)
        a + b, a - b, k * a     sums, differences and whole multiples, coordinate by coordinate
        a @ b       the inner product <a, b> through the Cartan matrix (2 for a root with itself)

    and reads its kind: r.particle (the one label set, math.kind) and r.charge. Its name is the observer's
    (observer.dictionary.name) and its thirty bits a day the modem's (modem.readout.bits)."""

    __slots__ = ()

    def __new__(cls, v: Iterable[Any]) -> "Root":
        xs = tuple(v)
        ints = tuple(int(x) for x in xs)
        if any(i != x for i, x in zip(ints, xs)):
            raise ValueError(f"a Root has whole-number entries, got {xs}")
        return super().__new__(cls, ints)

    def __neg__(self) -> "Root":
        return Root(-x for x in self)

    def __pos__(self) -> "Root":
        return self

    def __add__(self, other: Sequence[int]) -> "Root":           # type: ignore[override]
        return Root(x + y for x, y in zip(self, other, strict=True))

    __radd__ = __add__

    def __sub__(self, other: Sequence[int]) -> "Root":
        return Root(x - y for x, y in zip(self, other, strict=True))

    def __rsub__(self, other: Sequence[int]) -> "Root":
        return Root(y - x for x, y in zip(self, other, strict=True))

    def __mul__(self, k: int) -> "Root":                         # type: ignore[override]
        if not isinstance(k, (int, np.integer)):
            return NotImplemented
        return Root(k * x for x in self)

    __rmul__ = __mul__

    def __matmul__(self, other: Sequence[int]) -> int:
        return inner(self, other)

    def __rmatmul__(self, other: Sequence[int]) -> int:
        return inner(other, self)

    @property
    def particle(self) -> Any:
        from physics.math import kind as particles
        return particles.particle(self)

    @property
    def charge(self) -> Fraction:
        return self.particle.charge





def _whole(v: Sequence[Any] | NDArray[Any]) -> NDArray[np.int64]:
    """v as whole numbers; raises if any entry is not a whole number (casting would silently truncate a fraction)."""
    a = np.asarray(v)
    if a.dtype.kind in "iub":
        return a.astype(np.int64, copy=False)
    out = a.astype(np.int64)
    if not all(x == y for x, y in zip(a.ravel(), out.ravel())):
        raise ValueError(f"not whole numbers: {tuple(a.ravel())}")
    return out

def inner(u: Sequence[int] | NDArray[Any], v: Sequence[int] | NDArray[Any]) -> int:
    """<u, v> = u^T C v in simple-root coordinates (integers). A fractional entry is an error, never truncated:
    for parts with fractions (modem.modulation.piece) use an exact form."""
    return int(_whole(u) @ CARTAN @ _whole(v))


def reflection(v: Sequence[int] | NDArray[Any]) -> NDArray[np.int64]:
    """Reflection in the root v (norm 2): x -> x - <x, v> v."""
    vec = np.asarray(v, dtype=np.int64)
    return I8 - np.outer(vec, vec @ CARTAN)


_SIMPLE: list[NDArray[np.int64]] = [reflection(I8[k]) for k in range(8)]      # s_1..s_8, from the Cartan matrix


def _closure() -> list[Root]:
    """The roots: the simple roots and every image of them under s_1..s_8 (no root is typed)."""
    roots: set[Root] = {tuple(int(x) for x in I8[k]) for k in range(8)}
    frontier = list(roots)
    while frontier:
        new: list[Root] = []
        for r in frontier:
            for s_k in _SIMPLE:
                q = tuple(int(x) for x in s_k @ np.array(r, dtype=np.int64))
                if q not in roots:
                    roots.add(q)
                    new.append(q)
        frontier = new
    return sorted(roots)


ROOTS: list[Root] = [Root(r) for r in _closure()]           # 240 of them: counts.ROOT_COUNT, tests/math/test_counts.py
INDEX: dict[Root, int] = {r: i for i, r in enumerate(ROOTS)}
ROOT_ARRAY: NDArray[np.int64] = np.array(ROOTS, dtype=np.int64)
# theta, the highest root: the one root of greatest height (sum of coefficients 29 = h - 1), found, not typed (run 2771);
# it comes out (2, 3, 4, 6, 5, 4, 3, 2)
THETA: tuple[int, ...] = tuple(max(ROOTS, key=sum))

# S[0] = s_theta (node 0), S[1..8] = s_1..s_8.
S: list[NDArray[np.int64]] = [reflection(THETA)] + _SIMPLE


def word(order: Iterable[int]) -> NDArray[np.int64]:
    """Matrix of the reflections applied in the given order (first listed applied first)."""
    mat = I8.copy()
    for k in order:
        mat = S[k] @ mat
    return mat


def matrix_order(M: NDArray[np.int64], cap: int = 2000) -> int:
    """Order of an integer matrix (smallest n > 0 with M^n = 1)."""
    x_mat = M.copy()
    for n in range(1, cap + 1):
        if (x_mat == I8).all():
            return n
        x_mat = M @ x_mat
    raise ValueError("order above cap")

# ---- E9's eight joins, the orientations of its tree, and the isometry that carries one tick to another ----------
# (here since 18 Dec: math.kind reads a root off the frames of any order and needs the conjugator; math.e8.orders,
# which reads math.kind, builds on these)
Order = tuple[int, ...]
# E8's seven joins, and node 0 joined to the node theta pairs with (<theta, a_k> != 0)
JOINS: tuple[tuple[int, int], ...] = (tuple((0, k) for k in range(1, len(CARTAN) + 1) if inner(THETA, I8[k - 1]) != 0)
                                      + tuple(EDGES))


def join_signs(order: Sequence[int]) -> tuple[int, ...]:
    """For each join (u, v): +1 if u is applied before v, -1 if after."""
    pos = {n: i for i, n in enumerate(order)}
    return tuple(1 if pos[u] < pos[v] else -1 for u, v in JOINS)


def order_of_signs(signs: Sequence[int]) -> Order:
    """The order (smallest node first among those ready) with the given join signs."""
    succ: dict[int, list[int]] = {n: [] for n in range(len(S))}
    indeg = {n: 0 for n in range(len(S))}
    for (u, v), s in zip(JOINS, signs):
        a, b = (u, v) if s == 1 else (v, u)
        succ[a].append(b)
        indeg[b] += 1
    out: list[int] = []
    ready = sorted(n for n in indeg if indeg[n] == 0)
    while ready:
        n = ready.pop(0)
        out.append(n)
        for m in succ[n]:
            indeg[m] -= 1
            if indeg[m] == 0:
                ready.append(m)
        ready.sort()
    return tuple(out)


def canonical(order: Sequence[int]) -> Order:
    """The listed representative of an order's orientation."""
    return order_of_signs(join_signs(order))


def reverse(order: Sequence[int]) -> Order:
    """The reverse order: the inverse tick."""
    return canonical(tuple(reversed(tuple(order))))


def sources(order: Sequence[int]) -> tuple[int, ...]:
    """The nodes applied before all their neighbours."""
    s = join_signs(order)
    out = []
    for n in range(len(S)):
        if all((s[i] == 1) == (u == n) for i, (u, v) in enumerate(JOINS) if n in (u, v)):
            out.append(n)
    return tuple(out)


def sinks(order: Sequence[int]) -> tuple[int, ...]:
    return sources(reverse(order))


@lru_cache(maxsize=None)
def conjugators(start: tuple[int, ...]) -> MappingProxyType[tuple[int, ...], NDArray[np.int64]]:
    """For every orientation, g with w_o = g w_base g^-1, g theta = theta: flipping a source or a sink k != 8 is
    conjugation by s_k (s_1 .. s_7 fix theta; for k = 0 by -s_theta, which also fixes theta)."""
    step = {k: (-S[0] if k == 0 else S[k]) for k in range(len(S)) if k == 0 or inner(THETA, I8[k - 1]) == 0}

    out = {start: I8.copy()}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        o = order_of_signs(s)
        for k in set(sources(o)) | set(sinks(o)):
            if k not in step:
                continue
            new = tuple(-x if k in JOINS[i] else x for i, x in enumerate(s))
            if new not in out:
                out[new] = step[k] @ out[s]
                todo.append(new)
    for g in out.values():
        g.flags.writeable = False
    return MappingProxyType(out)


def neg(r: Sequence[int]) -> Root:
    return -Root(r)


def act(M: NDArray[np.int64], r: Root) -> Root:
    """Image of a root under an integer matrix (whole coordinates only; a fraction is an error)."""
    return Root(M @ _whole(r))


def labels_p(r: Root) -> tuple[int, ...]:
    """p_k = <r, a_k>, k = 1..8 (CRY-1435)."""
    return tuple(int(x) for x in _whole(r) @ CARTAN)


def orbits(M: NDArray[np.int64]) -> list[list[Root]]:
    """Orbits (rings) of the 240 roots under M, each listed in order of M's action."""
    seen: set[Root] = set()
    out: list[list[Root]] = []
    for r in ROOTS:
        if r in seen:
            continue
        ring: list[Root] = []
        x = r
        while x not in seen:
            seen.add(x)
            ring.append(x)
            x = act(M, x)
        out.append(ring)
    return out


# ---- the Weyl groups of the storeys E1..E8, from orbits of fundamental weights -----------------
def _storey_orbit_size(n: int) -> int:
    """Size of the orbit of the node-n fundamental weight under the first n reflections.
    By orbit-stabiliser |W(E_n)| = this orbit size times |W(E_(n-1))| (CRY-1471)."""
    Cn = CARTAN[:n, :n]
    start = tuple(1 if i == n - 1 else 0 for i in range(n))   # Dynkin labels of omega_n
    seen: set[tuple[int, ...]] = {start}
    frontier = [start]
    while frontier:
        new: list[tuple[int, ...]] = []
        for lam in frontier:
            for k in range(n):
                mu = tuple(lam[j] - lam[k] * int(Cn[k, j]) for j in range(n))
                if mu not in seen:
                    seen.add(mu)
                    new.append(mu)
        frontier = new
    return len(seen)


def storey_orbit_sizes() -> dict[int, int]:
    """{n: orbit size of omega_n under W(E_n)}: 2, 2, 3, 10, 16, 27, 56, 240 for n = 1..8."""
    return {n: _storey_orbit_size(n) for n in range(1, 9)}


def weyl_order(n: int) -> int:
    """|W(E_n)| for the storey of the first n nodes: 2, 4, 12, 120, 1920, 51840, 2903040, 696729600."""
    out = 1
    for m in range(1, n + 1):
        out *= _storey_orbit_size(m)
    return out


def generated_group(gens: Sequence[NDArray[np.int64]]) -> list[NDArray[np.int64]]:
    """The finite group the integer matrices `gens` generate, every element once (closure from the identity)."""
    seen: dict[bytes, NDArray[np.int64]] = {I8.tobytes(): I8}
    frontier = [I8]
    while frontier:
        new: list[NDArray[np.int64]] = []
        for M in frontier:
            for g in gens:
                P = g @ M
                if P.tobytes() not in seen:
                    seen[P.tobytes()] = P
                    new.append(P)
        frontier = new
    return list(seen.values())


def parabolic_group(nodes: Iterable[int]) -> list[NDArray[np.int64]]:
    """The group of E8's reflections of the given nodes, as 8x8 matrices; (1, 2, 3, 4, 5) gives W(E5) = W(D5), 1920
    elements, the order weyl_order(5) counts by orbits (run 2762)."""
    return generated_group([S[k] for k in nodes])


def storey_roots(n: int) -> list[Root]:
    """Roots that use only the first n nodes (E1: 2, E2: 4, E3: 8, E4: 20, E5: 40, E6: 72, E7: 126, E8: 240)."""
    return [r for r in ROOTS if all(r[k] == 0 for k in range(n, 8))]


def exact_inverse(M: Sequence[Sequence[int | Fraction]]) -> list[list[Fraction]]:
    """Exact inverse by Gauss-Jordan over Fractions."""
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def hub_weight() -> tuple[Fraction, ...]:
    """omega_4, the hub's fundamental weight, in simple-root coordinates: (10,15,20,30,24,18,12,6), norm 30."""
    inv = exact_inverse(CARTAN.tolist())
    return tuple(inv[i][3] for i in range(8))


def e8_mass_ratios() -> list[float]:
    """Ratios of the Perron-Frobenius eigenvector of E8's Cartan matrix (its lowest eigenvalue), sorted, over the smallest:
    1, 1.618, 1.989, 2.405, 2.956, 3.218, 3.891, 4.783 [D CRY-563].  Floats (digits)."""
    _, v = np.linalg.eigh(CARTAN.astype(float))
    x = sorted(float(abs(t)) for t in v[:, 0])
    xmin = x[0]
    return [t / xmin for t in x]


# ---- longest Weyl element w_0 and -1 in W(E_n) for Bourbaki nodes 1..n --------------------------
def longest_word_matrix(n: int) -> tuple[NDArray[np.int64], int]:
    """Unique longest element w_0 of W(E_n) on Bourbaki nodes 1..n and its reflection length |Phi_n^+|.

    Computed directly from CARTAN[:n, :n] by right-multiplying simple reflections that invert a
    still-positive simple root until all positive roots map to negative roots.
    """
    if not 1 <= n <= 8:
        raise ValueError(f"Storey n must satisfy 1 <= n <= 8, got {n}")
    Cn = CARTAN[:n, :n]
    In = np.eye(n, dtype=np.int64)
    Sn = [In - np.outer(In[k], In[k] @ Cn) for k in range(n)]
    mat = In.copy()
    steps = 0
    while True:
        advanced = False
        for k in range(n):
            col = mat[:, k]
            if bool((col >= 0).all() and (col > 0).any()):
                mat = mat @ Sn[k]
                steps += 1
                advanced = True
                break
        if not advanced:
            break
    return mat, steps


def minus_one_in_weyl(n: int) -> bool:
    """True iff -1 belongs to W(E_n) (True for E1, E2, E7, E8; False for chiral storeys E3..E6)."""
    w0, _ = longest_word_matrix(n)
    return bool((w0 == -np.eye(n, dtype=np.int64)).all())


def chiral_storeys() -> dict[int, bool]:
    """{n: (-1 in W(E_n))} for n = 1..8: True for {1, 2, 7, 8}, False for middle storeys {3, 4, 5, 6}."""
    return {n: minus_one_in_weyl(n) for n in range(1, 9)}


def dynkin_involution(n: int) -> tuple[int, ...]:
    """1-indexed permutation of simple roots 1..n induced by -w_0 (identity iff -1 in W(E_n))."""
    w0, _ = longest_word_matrix(n)
    neg_w0 = -w0
    perm: list[int] = []
    for j in range(n):
        col = neg_w0[:, j]
        ones = [i + 1 for i in range(n) if int(col[i]) == 1 and all(int(col[k]) == (1 if k == i else 0) for k in range(n))]
        if len(ones) != 1:
            raise ValueError(f"Expected permutation column from -w_0 in E_{n}, got {col.tolist()}")
        perm.append(ones[0])
    return tuple(perm)

