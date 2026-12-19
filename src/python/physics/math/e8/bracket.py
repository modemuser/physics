"""E8's and E9's Lie bracket, exact integers (run 2727; Kac 1990 sec. 7.8; Frenkel and Kac 1980).

The basis of g = E8: E_a for the 240 roots a of e8.ROOTS (index = e8.INDEX[a]) and H_i, i = 1..8, the simple coroots
(index ROOT_COUNT + i - 1). With the cocycle

    eps(a, b) = (-1)^(a^T B b),   B = the upper half of E8's Cartan matrix with ones on the diagonal,
    eps(a, a) = (-1)^(|a|^2/2),   eps(a, b) eps(b, a) = (-1)^<a, b>      (bimultiplicative on the root lattice)

the bracket is
    [H_i, H_j] = 0,   [H_i, E_a] = <alpha_i, a> E_a,
    [E_a, E_b] = eps(a, b) E_(a+b)  if a + b is a root,   [E_a, E_-a] = eps(a, -a) H_a = -H_a,   else 0.
B's choice of which of each off-diagonal pair carries the bit is a representative of the cocycle's class: any two of the
2^28 representatives differ by a coboundary and give one algebra under E_a -> f(a) E_a (coboundary, rescaled_structure_equals);
nothing that reads roots only sees it (a gauge, not a put-in).

E9 = affine E8 (the loop algebra with its central K): [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x|y) K, with the
invariant form (x|y) = Killing(x, y)/(2 h^v): (H_i|H_j) = C_ij, (E_a|E_-a) = -1.

The two-body meeting the bracket defines, built from it and nothing else: the split Casimir
    Omega = sum_(mu nu) (K^-1)_(mu nu) ad b_mu (x) ad b_nu   on g (x) g,     U(theta) = exp(i theta Omega),
which keeps the weight and commutes with every automorphism. Its one-step terms on E_a (x) E_b are (a + c, b - c) for the
roots c with a + c and b - c roots or nought (nought: a Cartan state), and (a, b) itself when <a, b> != 0.

Math side: reads physics.math.e8, physics.math.counts and physics.cache only. The raster's rules, the tick's order and the screen
are passed in by the caller (tests/machine/test_bracket.py).
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable, Iterable, Sequence

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics.cache import freeze
from physics.math.counts import RANK, ROOT_COUNT

DIM: int = ROOT_COUNT + RANK
_I: complex = alphabet.i()
_C: NDArray[np.int64] = e8.CARTAN
_R: NDArray[np.int64] = e8.ROOT_ARRAY
_PROD: NDArray[np.int64] = _R @ _C @ _R.T
_NEG: NDArray[np.int64] = np.array([e8.INDEX[e8.Root(-r)] for r in _R], dtype=np.int64)
_ZERO = e8.Root((0,) * RANK)


def dimension() -> int:
    return DIM


# --------------------------------------------------------------------------------------------------- the cocycle
@lru_cache(maxsize=None)
def cocycle_matrix() -> NDArray[np.int64]:
    """B mod 2: ones on the diagonal, C_ij mod 2 above it, nought below (the representative used throughout)."""
    b = np.triu(_C % 2, 1) + np.eye(RANK, dtype=np.int64)
    return freeze(b)


def cocycle_conditions_hold(b: NDArray[np.int64]) -> bool:
    """eps(a, a) = (-1)^(|a|^2/2) and eps(a, b) eps(b, a) = (-1)^<a, b> on the simple roots (bimultiplicative, so on all)."""
    return bool(((b + b.T - _C) % 2 == 0).all() and (np.diag(b) % 2 == 1).all())


def cocycle_free_bits() -> int:
    """The bits a representative may choose: one of each off-diagonal pair (i < j); the rest are forced."""
    return RANK * (RANK - 1) // 2


def random_cocycle_matrix(rng: np.random.Generator) -> NDArray[np.int64]:
    b = np.eye(RANK, dtype=np.int64)
    for i in range(RANK):
        for j in range(i + 1, RANK):
            b[i, j] = int(rng.integers(0, 2))
            b[j, i] = (int(_C[i, j]) - b[i, j]) % 2
    return b


def cocycle(a: Sequence[int], b: Sequence[int], bm: NDArray[np.int64] | None = None) -> int:
    m = cocycle_matrix() if bm is None else bm
    return -1 if int(np.asarray(a, dtype=np.int64) @ m @ np.asarray(b, dtype=np.int64)) % 2 else 1


def coboundary(b1: NDArray[np.int64], b2: NDArray[np.int64]) -> NDArray[np.int64]:
    """f on the roots (f(a) = (-1)^(a^T U a), U the upper half of (b2 - b1) mod 2) with eps2(a, b) = eps1(a, b) f(a) f(b)/f(a + b)."""
    n = (np.asarray(b2) - np.asarray(b1)) % 2
    u = np.triu(n, 1)
    return np.array([-1 if int(r @ u @ r) % 2 else 1 for r in _R], dtype=np.int64)


def classes_mod_two() -> list[e8.Root]:
    """One lattice vector per class of Q/2Q: sum s_i alpha_i, s in {0, 1}^8."""
    out = []
    for k in range(1 << RANK):
        out.append(e8.Root(tuple((k >> i) & 1 for i in range(RANK))))
    return out


# ------------------------------------------------------------------------------------------- the structure constants
def _structure(bm: NDArray[np.int64]) -> NDArray[np.int8]:
    """F[i, j, k]: the coefficient of basis k in [b_i, b_j]."""
    f = np.zeros((DIM, DIM, DIM), dtype=np.int8)
    for i in range(ROOT_COUNT):
        a = _R[i]
        for j in range(ROOT_COUNT):
            p = int(_PROD[i, j])
            if p == -1:
                k = e8.INDEX[e8.Root(a + _R[j])]
                f[i, j, k] = cocycle(a, _R[j], bm)
            elif p == -2:
                f[i, j, ROOT_COUNT:] = cocycle(a, _R[j], bm) * a           # eps(a, -a) H_a, H_a = sum a_i H_i
        for h in range(RANK):
            pa = int((_C[h] @ a))                                          # <alpha_h, a>
            f[ROOT_COUNT + h, i, i] = pa
            f[i, ROOT_COUNT + h, i] = -pa
    return f


@lru_cache(maxsize=None)
def structure_constants() -> NDArray[np.int8]:
    return freeze(_structure(cocycle_matrix()))


def ad_matrices() -> NDArray[np.int8]:
    """A[i] = ad b_i as a matrix on columns: A[i][k, j] = F[i, j, k]."""
    return structure_constants().transpose(0, 2, 1)


def _sparse_ad() -> tuple[Any, ...]:
    a = ad_matrices()
    return tuple(sp.csr_matrix(a[i].astype(np.int64)) for i in range(DIM))


def bracket(x: NDArray[Any], y: NDArray[Any]) -> NDArray[Any]:
    f = structure_constants().astype(np.int64)
    return np.einsum('i,j,ijk->k', x, y, f)


def bracket_of_roots(a: Sequence[int], b: Sequence[int]) -> tuple[int, e8.Root] | None:
    """[E_a, E_b] = (coefficient, root) for a + b a root, else None."""
    i, j = e8.INDEX[e8.Root(a)], e8.INDEX[e8.Root(b)]
    row = structure_constants()[i, j, :ROOT_COUNT]
    k = np.nonzero(row)[0]
    return (int(row[k[0]]), e8.ROOTS[int(k[0])]) if len(k) else None


def antisymmetry_defect() -> int:
    f = structure_constants().astype(np.int64)
    return int(np.abs(f + f.transpose(1, 0, 2)).sum())


def jacobi_defect() -> int:
    """Exhaustive: every ad b_i is a derivation, ad_i [b_j, b_l] = [ad_i b_j, b_l] + [b_j, ad_i b_l], on all 248^3 triples."""
    f = structure_constants().astype(np.int64)
    f2 = sp.csr_matrix(f.reshape(DIM * DIM, DIM))                         # ((j, l), k)
    f1 = sp.csr_matrix(f.reshape(DIM, DIM * DIM))                         # (j, (l, k))
    f3 = sp.csr_matrix(f.transpose(1, 0, 2).reshape(DIM, DIM * DIM))      # (l, (j, k))
    worst = 0
    for i, adi in enumerate(_sparse_ad()):
        lhs = (f2 @ adi.T).tocsr()                                        # ((j, l), m)
        r1 = (adi.T @ f1).tocoo()                                         # (j, (l, m))
        r1 = sp.csr_matrix((r1.data, (r1.row * DIM + r1.col // DIM, r1.col % DIM)), shape=(DIM * DIM, DIM))
        r2 = (adi.T @ f3).tocoo()                                         # (l, (j, m))
        r2 = sp.csr_matrix((r2.data, ((r2.col // DIM) * DIM + r2.row, r2.col % DIM)), shape=(DIM * DIM, DIM))
        d = lhs - r1 - r2
        if d.nnz:
            worst = max(worst, int(np.abs(d.data).max()))
    return worst


def cartan_weights() -> tuple[tuple[int, ...], ...]:
    """The weight of each root vector: the a with [H_i, E_a] = <alpha_i, a> E_a, solved back through the Cartan matrix."""
    f = structure_constants()
    inv = np.linalg.inv(_C.astype(float))
    out = []
    for i in range(ROOT_COUNT):
        p = np.array([int(f[ROOT_COUNT + h, i, i]) for h in range(RANK)], dtype=float)
        assert all(f[ROOT_COUNT + h, i, k] == 0 for h in range(RANK) for k in range(DIM) if k != i)
        out.append(tuple(int(round(x)) for x in inv @ p))
    assert all(not f[ROOT_COUNT + h, ROOT_COUNT + g].any() for h in range(RANK) for g in range(RANK))
    return tuple(out)


# ----------------------------------------------------------------------------------------------- the Killing form
@lru_cache(maxsize=None)
def killing_form() -> NDArray[np.int64]:
    """K_ij = tr(ad b_i ad b_j), exact."""
    a = ad_matrices().astype(np.int64)
    s1 = sp.csr_matrix(a.reshape(DIM, DIM * DIM))
    s2 = sp.csr_matrix(a.transpose(0, 2, 1).reshape(DIM, DIM * DIM))
    return freeze(np.asarray((s1 @ s2.T).todense(), dtype=np.int64))


def dual_coxeter_number() -> int:
    """h^v from K(H_i, H_i) = 2 h^v (H_i|H_i) = 4 h^v."""
    k = killing_form()
    hv = Fraction(int(k[ROOT_COUNT, ROOT_COUNT]), 2 * int(_C[0, 0]))
    assert hv.denominator == 1 and (k == hv * 2 * invariant_form()).all()
    return int(hv)


@lru_cache(maxsize=None)
def invariant_form() -> NDArray[np.int64]:
    """(.|.): (H_i|H_j) = C_ij, (E_a|E_-a) = -1, the rest nought."""
    phi = np.zeros((DIM, DIM), dtype=np.int64)
    phi[ROOT_COUNT:, ROOT_COUNT:] = _C
    phi[np.arange(ROOT_COUNT), _NEG] = -1
    return freeze(phi)


def split_signature() -> tuple[int, int]:
    ev = np.linalg.eigvalsh(killing_form().astype(float))
    return int((ev > 0).sum()), int((ev < 0).sum())


def _heights() -> NDArray[np.int64]:
    return _R.sum(axis=1)


@lru_cache(maxsize=None)
def compact_basis() -> NDArray[np.complex128]:
    """Columns: i H_j, then for each root a with ht(a) > 0: E_a + E_-a and i (E_a - E_-a)."""
    cols = []
    for h in range(RANK):
        v = np.zeros(DIM, dtype=complex)
        v[ROOT_COUNT + h] = _I
        cols.append(v)
    for i in np.nonzero(_heights() > 0)[0]:
        x, y = np.zeros(DIM, dtype=complex), np.zeros(DIM, dtype=complex)
        x[i], x[_NEG[i]] = 1, 1
        y[i], y[_NEG[i]] = _I, -_I
        cols += [x, y]
    return freeze(np.array(cols).T)


def compact_form_closes(samples: int = 3) -> bool:
    """[P x, P y] = P z with z real for random real x, y (bilinear: a nought imaginary part on generic pairs is nought)."""
    p = compact_basis()
    rng = np.random.default_rng(0)
    pinv = np.linalg.inv(p)
    f = structure_constants().astype(float)
    for _ in range(samples):
        x, y = rng.normal(size=DIM), rng.normal(size=DIM)
        z = pinv @ np.einsum('i,j,ijk->k', p @ x, p @ y, f)
        if np.abs(z.imag).max() > 1e-9 * max(1.0, float(np.abs(z.real).max())):
            return False
    return True


def compact_killing_is_negative_definite() -> bool:
    p = compact_basis()
    k = p.T @ killing_form().astype(float) @ p
    if np.abs(k.imag).max() > 1e-9:
        return False
    return bool(np.linalg.eigvalsh((k.real + k.real.T) / 2).max() < 0)


# ----------------------------------------------------------------------------------------------- the three cases
def case(a: Sequence[int], b: Sequence[int]) -> str:
    p = e8.inner(a, b)
    return 'fuse' if p == -1 else 'annihilate' if p == -2 else 'commute'


def case_counts() -> dict[str, int]:
    out: Counter[str] = Counter()
    for p in _PROD.ravel():
        out['fuse' if p == -1 else 'annihilate' if p == -2 else 'commute'] += 1
    return dict(out)


def _in_roots_or_nought(v: e8.Root) -> bool:
    return v == _ZERO or v in e8.INDEX


def meeting_step(a: e8.Root, b: e8.Root) -> set[tuple[e8.Root, e8.Root]]:
    """The one-step terms of Omega on E_a (x) E_b (nought: a Cartan state of generic direction)."""
    out = set()
    if a != _ZERO and b != _ZERO and e8.inner(a, b) != 0:
        out.add((a, b))
    for c in e8.ROOTS:
        u, v = a + c, b - c
        if _in_roots_or_nought(u) and _in_roots_or_nought(v):
            out.add((u, v))
    return out


def is_one_step_term(a: e8.Root, b: e8.Root, u: e8.Root, v: e8.Root) -> bool:
    """(u, v) is a one-step term of Omega on E_a (x) E_b (roots a, b): u + v = a + b, and u = a + c with c a root,
    <a, c> <= -1 and <b, c> >= 1 (then a + c and b - c are roots or nought), or (u, v) = (a, b) with <a, b> != 0."""
    if u + v != a + b:
        return False
    c = u - a
    if c == _ZERO:
        return e8.inner(a, b) != 0
    return c in e8.INDEX and e8.inner(a, c) <= -1 and e8.inner(b, c) >= 1


def meeting_reaches(a: e8.Root, b: e8.Root, out_a: e8.Root, out_b: e8.Root, depth: int = 4) -> bool:
    """Whether (out_a, out_b) is reached from (a, b) by up to `depth` steps of Omega (support only; a cancellation of
    amplitudes is not looked for)."""
    a, b, out_a, out_b = e8.Root(a), e8.Root(b), e8.Root(out_a), e8.Root(out_b)
    if a + b != out_a + out_b:
        return False
    seen, frontier = {(a, b)}, {(a, b)}
    for _ in range(depth):
        nxt = set()
        for x, y in frontier:
            nxt |= meeting_step(x, y)
        if (out_a, out_b) in nxt:
            return True
        frontier = nxt - seen
        seen |= nxt
    return False


def agreement(rule: Callable[[e8.Root, e8.Root], tuple[e8.Root, e8.Root]]) -> Counter[tuple[str, bool, bool | None]]:
    """For every ordered root pair: (the bracket's case, the rule acts, its output is a one-step term of Omega)."""
    out: Counter[tuple[str, bool, bool | None]] = Counter()
    roots = [e8.Root(r) for r in e8.ROOTS]
    for i, a in enumerate(roots):
        for j, b in enumerate(roots):
            p = int(_PROD[i, j])
            cs = 'fuse' if p == -1 else 'annihilate' if p == -2 else 'commute'
            o = rule(a, b)
            acts = o != (a, b)
            term: bool | None = None
            if acts:
                term = is_one_step_term(a, b, e8.Root(o[0]), e8.Root(o[1]))
            out[(cs, acts, term)] += 1
    return out


# ---------------------------------------------------------------------------------- the two-body meeting at weight 0
@lru_cache(maxsize=None)
def _zero_block() -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """The basis pairs (p, q) of weight nought in g (x) g: (E_a, E_-a) for every root, then (H_i, H_j)."""
    p = list(range(ROOT_COUNT)) + [ROOT_COUNT + i for i in range(RANK) for _ in range(RANK)]
    q = list(_NEG) + [ROOT_COUNT + j for _ in range(RANK) for j in range(RANK)]
    return freeze((np.array(p, dtype=np.int64), np.array(q, dtype=np.int64)))


@lru_cache(maxsize=None)
def meeting_matrix_times_two_hv() -> NDArray[np.int64]:
    """2 h^v Omega on the weight-nought pairs: sum (.|.)^-1_(mu nu) ad_mu (x) ad_nu (integers: E8's Cartan matrix is unimodular)."""
    p, q = _zero_block()
    phi = invariant_form().astype(float)
    pinv = np.rint(np.linalg.inv(phi)).astype(np.int64)
    assert (pinv @ invariant_form() == np.eye(DIM, dtype=np.int64)).all()
    a = ad_matrices().astype(np.int64)
    out = np.zeros((len(p), len(p)), dtype=np.int64)
    for mu, nu in zip(*np.nonzero(pinv)):
        out += pinv[mu, nu] * a[mu][np.ix_(p, p)] * a[nu][np.ix_(q, q)]
    return freeze(out)


def _block_gram() -> NDArray[np.float64]:
    """The Hermitian form -K(theta_c x*, y) on the block, over (2 h^v)^2: 1 on each (E_a, E_-a), C (x) C on the Cartan pairs."""
    g = np.zeros((ROOT_COUNT + RANK * RANK,) * 2)
    g[:ROOT_COUNT, :ROOT_COUNT] = np.eye(ROOT_COUNT)
    g[ROOT_COUNT:, ROOT_COUNT:] = np.kron(_C, _C)
    return g


@lru_cache(maxsize=None)
def _meeting_eigen() -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """Omega made symmetric by the Gram's Cholesky factor: (eigenvalues, eigenvectors, L) with Omega = L^-T S L^T."""
    om = meeting_matrix_times_two_hv() / (2 * dual_coxeter_number())
    lc = np.linalg.cholesky(_block_gram())
    s = lc.T @ om @ np.linalg.inv(lc.T)
    assert np.abs(s - s.T).max() < 1e-9
    ev, vec = np.linalg.eigh((s + s.T) / 2)
    return freeze((ev, vec, lc))


def meeting_unitary(theta: float) -> NDArray[np.complex128]:
    ev, vec, lc = _meeting_eigen()
    return np.linalg.inv(lc.T) @ (vec * np.exp(_I * theta * ev)) @ vec.T @ lc.T


def meeting_unitarity_defect(theta: float) -> float:
    u, g = meeting_unitary(theta), _block_gram()
    return float(np.abs(u.conj().T @ g @ u - g).max())


def meeting_spectrum() -> dict[Fraction, int]:
    ev = _meeting_eigen()[0]
    two_hv = 2 * dual_coxeter_number()
    out: Counter[Fraction] = Counter()
    for x in ev:
        k = int(round(x * two_hv))
        assert abs(x * two_hv - k) < 1e-6
        out[Fraction(k, two_hv)] += 1
    return dict(out)


def meeting_period() -> int:
    """The least t > 0 with exp(2 pi i t Omega) = 1: the lcm of the eigenvalues' denominators."""
    return math.lcm(*(x.denominator for x in meeting_spectrum()))


def meeting_is_real() -> bool:
    """Omega has integer entries in the Chevalley basis (over 2 h^v), so its complex conjugate is itself."""
    return meeting_matrix_times_two_hv().dtype.kind == 'i'


def _block_of(m: NDArray[Any]) -> NDArray[Any]:
    p, q = _zero_block()
    return m[np.ix_(p, p)] * m[np.ix_(q, q)]


def _commutes(m: NDArray[Any]) -> bool:
    om = meeting_matrix_times_two_hv().astype(float)
    t = _block_of(m.astype(float))
    return bool(np.abs(t @ om - om @ t).max() < 1e-9)


def lifted_reflection(root_index: int) -> NDArray[np.int64]:
    """Tits: n_a = exp(ad E_a) exp(ad E_-a) exp(ad E_a) ((ad E_a)^3 = 0 on g; exact integers)."""
    a = ad_matrices().astype(np.int64)

    def ex(x: NDArray[np.int64]) -> NDArray[np.int64]:
        x2 = x @ x
        assert (x2 % 2 == 0).all()
        return np.eye(DIM, dtype=np.int64) + x + x2 // 2
    e, f = a[root_index], a[_NEG[root_index]]
    return ex(e) @ ex(f) @ ex(e)


def node_root_index(k: int) -> int:
    """The root of node k of E9's diagram as it acts on E8: alpha_k for k = 1..8, -theta for node 0 (alpha_0 = delta - theta)."""
    if k == 0:
        return int(e8.INDEX[e8.Root(tuple(-x for x in e8.THETA))])
    return int(e8.INDEX[e8.Root(tuple(int(i == k - 1) for i in range(RANK)))])


def meeting_commutes_with_lifted_reflections() -> bool:
    return all(_commutes(lifted_reflection(node_root_index(k))) for k in range(RANK + 1))


def charge_conjugation() -> NDArray[np.int64]:
    """theta_c: E_a -> E_-a, H -> -H (an automorphism for this cocycle: eps(-a, -b) = eps(a, b))."""
    c = np.zeros((DIM, DIM), dtype=np.int64)
    c[_NEG, np.arange(ROOT_COUNT)] = 1
    c[ROOT_COUNT:, ROOT_COUNT:] = -np.eye(RANK, dtype=np.int64)
    return c


def meeting_commutes_with_charge_conjugation() -> bool:
    return is_automorphism(charge_conjugation()) and _commutes(charge_conjugation())


def cartan_part_of_meeting(a: int) -> NDArray[np.float64]:
    """The (H_i, H_j) part of Omega (E_a (x) E_-a), as an 8 x 8 matrix (coefficients on H_i (x) H_j)."""
    om = meeting_matrix_times_two_hv()
    return om[ROOT_COUNT:, a].reshape(RANK, RANK).astype(float)


def annihilation_share(a: int, thetas: NDArray[np.float64]) -> NDArray[np.float64]:
    """The share of E_a (x) E_-a in the Cartan pairs after U(theta), in the Hermitian form."""
    ev, vec, lc = _meeting_eigen()
    psi = np.zeros(len(ev))
    psi[a] = 1.0
    y = vec.T @ (lc.T @ psi)                                             # in the symmetric frame
    levels = sorted(set(np.round(ev, 9)))
    parts = [vec[:, np.isclose(ev, lv)] @ y[np.isclose(ev, lv)] for lv in levels]
    cart = slice(ROOT_COUNT, None)
    out = np.zeros(len(thetas))
    amp = np.zeros((len(thetas), len(ev) - ROOT_COUNT), dtype=complex)
    for lv, part in zip(levels, parts):
        amp += np.exp(_I * np.outer(thetas, [lv])) * part[cart][None, :]
    out = (np.abs(amp) ** 2).sum(axis=1) / float(y @ y)
    return out


def clock_index(z: complex, n: int) -> int:
    """The k with z = zeta_n^k (|z| = 1 up to scale): zeta_n is read off the n-cycle's permutation matrix, the
    eigenvalue with the largest real part above the axis, so no turn is read."""
    ev = np.linalg.eigvals(np.roll(np.eye(n), 1, axis=0))
    zeta = max((v for v in ev if v.imag > 1e-12), key=lambda v: v.real) if n > 2 else complex(-1.0)
    z = z / abs(z)
    return min(range(n), key=lambda k: abs(z - zeta ** k))


def best_annihilation(a: int, grid: int = 20000) -> float:
    """The largest share in the Cartan pairs over one period of U (theta in [0, 2 pi . period))."""
    th = np.linspace(0.0, alphabet.turn() * meeting_period(), grid, endpoint=False)
    return float(annihilation_share(a, th).max())


# ---------------------------------------------------------------------------------------------- automorphisms, lifts
def is_automorphism(w: NDArray[Any]) -> bool:
    """g [x, y] = [g x, g y] on every basis pair: g ad(b_i) g^-1 = ad(g b_i)."""
    wf = w.astype(float)
    winv = np.linalg.inv(wf)
    a = ad_matrices().astype(float)
    lhs = np.einsum('kl,ilm,mj->ikj', wf, a, winv, optimize=True)
    rhs = np.tensordot(wf.T, a, axes=(1, 0))                             # sum_m W[m, i] ad_m
    return bool(np.abs(lhs - rhs).max() < 1e-9)


def tick_lift(order: Sequence[int], node_zero: str = '-theta') -> NDArray[np.int64]:
    """The tick as an automorphism of g: the lifted reflections of the nine nodes in the application order given; node 0
    by -theta (alpha_0 = delta - theta at t = 1) or, to show the choice is not read, by theta."""
    w = np.eye(DIM, dtype=np.int64)
    for k in order:
        idx = int(e8.INDEX[e8.Root(e8.THETA)]) if (k == 0 and node_zero == 'theta') else node_root_index(k)
        w = lifted_reflection(idx) @ w
    return w


def tick_lift_at(order: Sequence[int], z: complex) -> NDArray[np.complex128]:
    """The tick on E9's loop algebra at the spectral parameter z (t = z): node 0 lifted as
    exp(z ad E_-theta) exp(z^-1 ad E_theta) exp(z ad E_-theta), the eight others as in tick_lift."""
    a = ad_matrices().astype(complex)
    i0 = node_root_index(0)

    def ex(x: NDArray[np.complex128]) -> NDArray[np.complex128]:
        return np.eye(DIM) + x + x @ x / 2
    n0 = ex(z * a[i0]) @ ex(a[_NEG[i0]] / z) @ ex(z * a[i0])
    w = np.eye(DIM, dtype=complex)
    for k in order:
        w = (n0 if k == 0 else lifted_reflection(node_root_index(k)).astype(complex)) @ w
    return w


def ring_modes(w: NDArray[Any], a: int) -> set[Fraction]:
    """The frequencies (turns a tick, in [0, 1)) of the modes w carries on the root line of a: L the length of a's ring,
    s the sign of w^L on E_a; e^(2 pi i nu L) = s."""
    wf = np.asarray(w)
    x, n = a, 0
    while True:
        col = wf[:ROOT_COUNT, x]
        nz = np.nonzero(np.abs(col) > 1e-9)[0]
        assert len(nz) == 1
        x, n = int(nz[0]), n + 1
        if x == a:
            break
    s = np.linalg.matrix_power(wf, n)[a, a]
    if abs(s - 1) < 1e-9:
        return {Fraction(k, n) for k in range(n)}
    assert abs(s + 1) < 1e-9
    return {Fraction(2 * k + 1, 2 * n) for k in range(n)}


def ring_modes_at(order: Sequence[int], z: complex, a: int) -> set[Fraction]:
    """ring_modes of the tick at the spectral parameter z, where w(z)^L is a sign on E_a (a with no steady part)."""
    return ring_modes(tick_lift_at(order, z), a)


def fuses_to_one_root(roots: Sequence[e8.Root]) -> e8.Root | None:
    """The root the bracket makes of the given roots when, in some order, each step [.., E_q] is a fusion (<x, q> = -1),
    so that the nested bracket is a root vector; None when no order does."""
    from itertools import permutations
    for p in permutations([e8.Root(r) for r in roots]):
        cur = p[0]
        if all(e8.inner(cur, q) == -1 and (cur := cur + q) is not None for q in p[1:]):
            return cur
    return None


def order(w: NDArray[Any], cap: int = 1000) -> int:
    x = w.astype(float)
    p = x.copy()
    for n in range(1, cap + 1):
        if np.abs(p - np.eye(DIM)).max() < 1e-9:
            return n
        p = x @ p
    raise ValueError('order above cap')


def ring_signs(w: NDArray[Any], rings: Iterable[Sequence[Sequence[int]]]) -> dict[tuple[int, int], int]:
    """{(ring length, sign of w^length on the ring's root vectors): number of rings}."""
    out: Counter[tuple[int, int]] = Counter()
    wf = w.astype(float)
    for ring in rings:
        n = len(ring)
        p = np.linalg.matrix_power(wf, n)
        signs = {int(round(p[e8.INDEX[e8.Root(r)], e8.INDEX[e8.Root(r)]])) for r in ring}
        assert len(signs) == 1
        out[(n, signs.pop())] += 1
    return dict(out)


def orbit(m: NDArray[Any], r: Sequence[int]) -> list[e8.Root]:
    out, x = [], e8.Root(r)
    while x not in out:
        out.append(x)
        x = e8.Root(np.asarray(m, dtype=np.int64) @ np.asarray(x, dtype=np.int64))
    return out


def _ramanujan(d: int, t: int) -> int:
    """c_d(t), the sum of the t-th powers of the primitive d-th roots of unity."""
    def mobius(n: int) -> int:
        out, k = 1, 2
        while k * k <= n:
            if n % k == 0:
                n //= k
                if n % k == 0:
                    return 0
                out = -out
            k += 1
        return -out if n > 1 else out

    def phi(n: int) -> int:
        return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)
    g = math.gcd(d, t)
    return mobius(d // g) * phi(d) // phi(d // g)


def ring_length_from_clocks(w: NDArray[Any], r: Sequence[int]) -> int:
    """lcm of the periods d of the clocks V_d (eigenvalues of exact order d) in which the root has a part:
    N P_d = sum_t c_d(t) w^t, N the order of w."""
    wm = np.asarray(w, dtype=np.int64)
    n = e8.matrix_order(wm)
    pw = [np.eye(RANK, dtype=np.int64)]
    for _ in range(n - 1):
        pw.append(wm @ pw[-1])
    v = np.asarray(r, dtype=np.int64)
    periods = [d for d in range(1, n + 1) if n % d == 0
               and (sum(_ramanujan(d, t) * pw[t] for t in range(n)) @ v != 0).any()]
    return math.lcm(*periods)


# ------------------------------------------------------------------------------------------------------- E9's levels
def central_term(a: int, m: int, n: int) -> int:
    """The coefficient of K in [E_a t^m, E_-a t^n]: m delta_(m+n,0) (E_a|E_-a)."""
    return m * int(m + n == 0) * int(invariant_form()[a, _NEG[a]])


def invariance_defect() -> int:
    """([b_i, b_j]|b_l) - (b_i|[b_j, b_l]) over every basis triple (exhaustive)."""
    f = structure_constants().astype(np.int64)
    phi = invariant_form()
    t1 = (sp.csr_matrix(f.reshape(DIM * DIM, DIM)) @ phi).reshape(DIM, DIM, DIM)
    t2 = (phi @ sp.csr_matrix(f.reshape(DIM * DIM, DIM)).T.toarray()).reshape(DIM, DIM, DIM)
    return int(np.abs(np.asarray(t1) - t2).max())


def affine_bracket(i: int, m: int, j: int, n: int) -> tuple[NDArray[np.int64], int, int]:
    """[b_i t^m, b_j t^n] = (vector, level m + n, coefficient of K)."""
    f = structure_constants()
    return f[i, j].astype(np.int64), m + n, m * int(m + n == 0) * int(invariant_form()[i, j])


def affine_jacobi_defect(rng: np.random.Generator, samples: int) -> int:
    f = structure_constants().astype(np.int64)
    phi = invariant_form()
    worst = 0
    for _ in range(samples):
        (i, j, l), (m, n, p) = rng.integers(0, DIM, 3), rng.integers(-2, 3, 3)
        vec = np.zeros(DIM, dtype=np.int64)
        cen = 0
        for (x, mx), (y, my), (z, mz) in (((i, m), (j, n), (l, p)), ((j, n), (l, p), (i, m)), ((l, p), (i, m), (j, n))):
            yz = f[y, z]                                                  # [y t^my, z t^mz] (its K is central)
            vec += yz @ f[x]                                              # [b_x, yz] = sum_k yz_k [b_x, b_k]
            cen += mx * int(mx + my + mz == 0) * int(phi[x] @ yz)
        worst = max(worst, int(np.abs(vec).max()), abs(cen))
    return worst


# ------------------------------------------------------------------------------------------ edges and the level-1 module
def edge_step(r: Sequence[int], x: Sequence[int]) -> tuple[int, e8.Root] | str | None:
    """The zero mode of E_r on the holon e^x in the level-1 module (Frenkel and Kac 1980): eps(r, x) e^(x + r) with no
    oscillator when <r, x> = -1; nought when <r, x> >= 0; with oscillators ('oscillators') when <r, x> <= -2."""
    p = e8.inner(r, x)
    if p >= 0:
        return None
    if p == -1:
        return cocycle(r, x), e8.Root(r) + e8.Root(x)
    return 'oscillators'


def lattice_shell_counts(nmax: int) -> tuple[int, ...]:
    """The lattice vectors of norm 2n, n = 0..nmax, among the sums of at most nmax roots."""
    pts = {_ZERO}
    for _ in range(nmax):
        pts |= {p + e8.Root(r) for p in pts for r in e8.ROOTS}
    c: Counter[int] = Counter(e8.inner(p, p) // 2 for p in pts)
    return tuple(c[n] for n in range(nmax + 1))


def level_one_dimensions(nmax: int) -> tuple[int, ...]:
    """dim of grade n of E9's basic module: Theta_E8 / eta^RANK, Theta_E8 = 1 + ROOT_COUNT sum sigma_3(n) q^n."""
    theta = [1] + [ROOT_COUNT * sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in range(1, nmax + 1)]
    osc = [1] + [0] * nmax                                                # prod (1 - q^k)^-RANK
    for k in range(1, nmax + 1):
        for _ in range(RANK):
            for n in range(k, nmax + 1):
                osc[n] += osc[n - k]
    return tuple(sum(theta[j] * osc[n - j] for j in range(n + 1)) for n in range(nmax + 1))


def sugawara_central_charge(level: int) -> Fraction:
    return Fraction(level * DIM, level + dual_coxeter_number())


def cardy_ratio(n: int) -> float:
    """d_n over Rademacher's leading term Delta^(1/4) exp(4 pi sqrt(Delta (n - Delta))) / (sqrt2 (n - Delta)^(3/4)),
    Delta = c/24 (Cardy 1986)."""
    delta = float(sugawara_central_charge(1)) / 24                     # number: Cardy's c/24, the vacuum's Casimir energy
    d = level_one_dimensions(n)[n]
    x = n - delta
    lead = math.log(delta) / 4 - math.log(math.sqrt(2)) - 3 * math.log(x) / 4 + 2 * alphabet.turn() * math.sqrt(delta * x)
    return math.exp(math.log(d) - lead)


@lru_cache(maxsize=None)
def ball_counts(n: int) -> tuple[int, int]:
    """(holons with |x|^2 <= 2n, links from them to holons outside) on E8's lattice."""
    p = np.zeros((1, RANK), dtype=np.int64)
    while True:
        q = (p[:, None, :] + _R[None, :, :]).reshape(-1, RANK)
        q = q[np.einsum('ij,jk,ik->i', q, _C, q) <= 2 * n]
        new = np.unique(np.vstack([p, q]), axis=0)
        if len(new) == len(p):
            break
        p = new
    norms = np.einsum('ij,jk,ik->i', p, _C, p)
    xr = p @ _C @ _R.T
    return len(p), int((norms[:, None] + 2 * xr + 2 > 2 * n).sum())


@lru_cache(maxsize=None)
def _ball_counts_by_shells(n_max: int) -> tuple[tuple[int, int], ...]:
    """Exact (inside, crossing) for E8 balls |x|^2 <= 2n, n = 1..n_max, via E8 = D8 union (D8 + s) and one fixed root
    r0 = (1, 1, 0..0) (all 240 roots lie in one W(E8) orbit, so each root sees the same <x, r> distribution on |x|^2 = 2k)."""
    m2 = 2 * n_max
    e, o = np.zeros(m2 + 1, dtype=np.int64), np.zeros(m2 + 1, dtype=np.int64)
    for m in range(math.isqrt(m2) + 1):
        (e if m % 2 == 0 else o)[m * m] += 1 if m == 0 else 2
    e6, o6 = np.zeros(m2 + 1, dtype=np.int64), np.zeros(m2 + 1, dtype=np.int64)
    e6[0] = 1
    for _ in range(6):
        e6, o6 = (np.convolve(e6, e)[:m2 + 1] + np.convolve(o6, o)[:m2 + 1],
                  np.convolve(e6, o)[:m2 + 1] + np.convolve(o6, e)[:m2 + 1])

    te, to = np.zeros(n_max + 1, dtype=np.int64), np.zeros(n_max + 1, dtype=np.int64)
    m_bound = math.isqrt(2 * n_max) + 2
    for m in range(-m_bound, m_bound + 1):
        t = ((2 * m + 1) ** 2 - 1) // 8
        if t <= n_max:
            (te if m % 2 == 0 else to)[t] += 1
    he6, ho6 = np.zeros(n_max + 1, dtype=np.int64), np.zeros(n_max + 1, dtype=np.int64)
    he6[0] = 1
    for _ in range(6):
        he6, ho6 = (np.convolve(he6, te)[:n_max + 1] + np.convolve(ho6, to)[:n_max + 1],
                    np.convolve(he6, to)[:n_max + 1] + np.convolve(ho6, te)[:n_max + 1])

    umax = int(math.ceil(2 * math.sqrt(n_max))) + 2
    dist = np.zeros((n_max + 1, 2 * umax + 1), dtype=object)
    dist[:] = 0
    lim = int(math.isqrt(m2)) + 1
    for x1 in range(-lim, lim + 1):
        for x2 in range(-lim, lim + 1):
            n12 = x1 * x1 + x2 * x2
            if n12 > m2:
                continue
            src6 = e6 if (x1 + x2) % 2 == 0 else o6
            u = x1 + x2
            for k in range(n_max + 1):
                rem = 2 * k - n12
                if 0 <= rem <= m2:
                    dist[k, u + umax] += int(src6[rem])
    for m1 in range(-lim - 1, lim + 1):
        for m2_ in range(-lim - 1, lim + 1):
            s = ((2 * m1 + 1) ** 2 + (2 * m2_ + 1) ** 2 - 2) // 8
            if 1 + s > n_max:
                continue
            src6 = he6 if (m1 + m2_) % 2 == 0 else ho6
            u = m1 + m2_ + 1
            for k in range(1 + s, n_max + 1):
                dist[k, u + umax] += int(src6[k - 1 - s])

    out = []
    for n in range(1, n_max + 1):
        inside = int(dist[:n + 1, :].sum())
        crossing = sum(ROOT_COUNT * int(dist[k, max(0, n - k + umax):].sum())
                       for k in range(n + 1) if n - k <= umax)
        out.append((inside, crossing))
    return tuple(out)


def ball_counts_by_shells(n_max: int) -> list[tuple[int, int]]:
    """(holons inside, links crossing) for every ball |x|^2 <= 2n, n = 1..n_max, counted by shells; ball_counts(n)
    walks the ball itself and agrees on the small balls."""
    return list(_ball_counts_by_shells(n_max))


AREA_BOUND_SEARCH = 256          # number: the largest ball searched for the crossover (numerics; S/(A/4) grows as n^(1/2))


def area_bound_fails_from() -> int:
    """The first ball n at which S = inside * ln(dimension) exceeds A/4 = crossing/4 (the volume law, inside ~ n^4,
    overtakes the area, crossing ~ n^(7/2))."""
    log_dim = math.log(dimension())
    for n, (inside, crossing) in enumerate(_ball_counts_by_shells(AREA_BOUND_SEARCH), start=1):
        if inside * log_dim > crossing / 4:
            return n
    raise ValueError(f"the area bound holds through n = {AREA_BOUND_SEARCH}")


def area_bound_holds_to() -> int:
    """The last ball at which the area bound S <= A/4 still holds."""
    return area_bound_fails_from() - 1


# ------------------------------------------------------------------------------ the bracket as a tensor (holography)
@lru_cache(maxsize=None)
def compact_structure_coo() -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64], NDArray[np.float64]]:
    """The structure constants in an orthonormal basis T of the compact form (-K(T_a, T_b) = delta_ab):
    [T_a, T_b] = sum_c f[a, b, c] T_c, as coordinates (a, b, c, f) of its nonzero entries (real)."""
    p = compact_basis()
    k = -(p.T @ killing_form().astype(float) @ p).real
    w, v = np.linalg.eigh(k)
    t = p @ (v / np.sqrt(w)) @ v.T                                        # columns orthonormal under -K
    t[np.abs(t) < 1e-12] = 0
    ts = sp.csr_matrix(t)
    f2 = sp.csr_matrix(structure_constants().astype(np.int64).reshape(DIM * DIM, DIM)).astype(complex)
    x = (sp.kron(ts, ts).T @ f2).tocsr()                                  # ((a, b), k): [T_a, T_b] in the old basis
    y = sp.coo_matrix(x @ np.linalg.inv(t).T)                             # ((a, b), c)
    keep = np.abs(y.data) > 1e-12
    assert np.abs(y.data.imag).max() < 1e-9
    rows, cols, vals = y.row[keep], y.col[keep], y.data[keep].real
    return freeze((rows // DIM, rows % DIM, cols, vals))


def _leg_matrix(legs: tuple[int, int, int]) -> Any:
    idx = compact_structure_coo()
    a, b, c = (idx[i] for i in legs)
    return sp.csr_matrix((idx[3], (a, b * DIM + c)), shape=(DIM, DIM * DIM))


def leg_isometry_defect() -> float:
    """max over the three legs of |sum f f - delta| (sum_bc f_abc f_a'bc = 1 in this basis), and of f's antisymmetry."""
    worst = 0.0
    for legs in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        g = _leg_matrix(legs)
        worst = max(worst, float(np.abs((g @ g.T).toarray() - np.eye(DIM)).max()))
    base = _leg_matrix((0, 1, 2))
    for legs in ((1, 0, 2), (0, 2, 1)):
        d = base + _leg_matrix(legs)
        worst = max(worst, float(np.abs(d.data).max()) if d.nnz else 0.0)
    return worst


def _boundary_state(x: NDArray[np.float64]) -> NDArray[np.float64]:
    """psi_bc = sum_a x_a f_abc, normalised: the boundary legs' state for the bulk leg in the state x."""
    a, b, c, f = compact_structure_coo()
    m = np.zeros((DIM, DIM))
    np.add.at(m, (b, c), np.asarray(x, dtype=float)[a] * f)
    return m / np.linalg.norm(m)


def recoverable_from_one_leg() -> bool:
    """The bulk leg is recoverable from leg b alone iff the reduced state on leg c does not depend on the bulk state."""
    e1, e2 = np.zeros(DIM), np.zeros(DIM)
    e1[0], e2[RANK] = 1.0, 1.0
    r1 = _boundary_state(e1).T @ _boundary_state(e1)
    r2 = _boundary_state(e2).T @ _boundary_state(e2)
    return bool(np.abs(r1 - r2).max() < 1e-9)


def boundary_leg_entropy(x: NDArray[np.float64]) -> float:
    s = np.linalg.svd(_boundary_state(x), compute_uv=False) ** 2
    s = s[s > 1e-15]
    return float(-(s * np.log(s)).sum())


def rescaled_structure_equals(f: NDArray[np.int64], bm: NDArray[np.int64]) -> bool:
    """The algebra with representative bm is the default's under E_a -> f(a) E_a: F'[i, j, k] = F[i, j, k] f_i f_j / f_k."""
    s = np.concatenate([np.asarray(f, dtype=np.int64), np.ones(RANK, dtype=np.int64)])
    base = structure_constants().astype(np.int64)
    scaled = base * s[:, None, None] * s[None, :, None] * s[None, None, :]       # f_k = 1/f_k for signs
    return bool((scaled == _structure(np.asarray(bm, dtype=np.int64)).astype(np.int64)).all())


def lattice_vectors_up_to(norm: int | float, gram: NDArray[Any] | None = None) -> list[e8.Root]:
    """Every coefficient vector x with x^T G x <= norm, G E8's Cartan matrix by default (Fincke and Pohst's enumeration
    on the Cholesky factor; for E8 each norm is checked exactly)."""
    gm = _C if gram is None else np.asarray(gram)
    n = len(gm)
    g = np.linalg.cholesky(gm.astype(float)).T                            # G = g^T g, g upper
    out: list[e8.Root] = []
    x = [0] * n

    def rec(i: int, rest: float) -> None:
        if i < 0:
            v = e8.Root(x)
            if gram is not None or e8.inner(v, v) <= norm:
                out.append(v)
            return
        c = -sum(g[i, j] * x[j] for j in range(i + 1, n)) / g[i, i]
        r = math.sqrt(max(rest, 0.0)) / g[i, i]
        for k in range(math.ceil(c - r - 1e-9), math.floor(c + r + 1e-9) + 1):
            x[i] = k
            t = g[i, i] * (k - c)
            rec(i - 1, rest - t * t)
        x[i] = 0
    rec(n - 1, float(norm) + 1e-9)
    return out


def screen_patterns(pts: NDArray[Any], xy: NDArray[np.float64], shown: NDArray[np.bool_]) -> tuple[set[float], set[int], set[tuple[int, ...]]]:
    """Local patterns of a shown point set on a plane: (the distances at which the inner points have their neighbours of
    the edge length, the numbers of neighbours at the edge length, the vertex stars as sorted directions in tenths of a
    turn, up to a turn by a tenth). The edge length: the most common nearest-neighbour distance. Inner: within half the
    set's radius, so every neighbour is in the set."""
    p = np.asarray(xy)[np.asarray(shown)]
    rad = np.linalg.norm(p, axis=1)
    inner = p[rad < rad.max() / 2]
    d = np.linalg.norm(inner[:, None, :] - p[None, :, :], axis=2)
    d[d < 1e-9] = np.inf
    nearest = np.round(d.min(axis=1), 6)
    vals, counts = np.unique(nearest, return_counts=True)
    dmin = float(vals[np.argmax(counts)])
    lengths = {round(float(v), 6) for v in nearest}
    degrees, stars = set(), set()
    for i, q in enumerate(inner):
        nb = p[np.abs(d[i] - dmin) < 1e-6] - q
        degrees.add(len(nb))
        tenths = sorted(clock_index(v[0] + alphabet.i() * v[1], 10) for v in nb)
        stars.add(min(tuple(sorted((t + k) % 10 for t in tenths)) for k in range(10)))
    return lengths, degrees, stars


def crystallographic_psi(m: int) -> int:
    """Hiller's psi (Acta Cryst. A 41 (1985) 541): the least dimension of a lattice with a symmetry of order m, the sum
    of Euler's phi(p^k) over the prime powers p^k exactly dividing m, less one when m = 2 mod 4."""
    total, n, p = 0, m, 2
    while p * p <= n:
        if n % p == 0:
            q = 1
            while n % p == 0:
                n, q = n // p, q * p
            total += q - q // p
        p += 1
    if n > 1:
        total += n - 1
    return total - 1 if m % 4 == 2 else total


def _tensor_symmetriser(rank: int) -> NDArray[np.float64]:
    """Projector on plane tensors of the given rank with the symmetries of a material tensor: symmetric for rank 2;
    C_ijkl = C_jikl = C_ijlk = C_klij for rank 4 (elasticity)."""
    from itertools import product
    n = 2 ** rank
    idx = list(product(range(2), repeat=rank))
    pos = {t: i for i, t in enumerate(idx)}
    perms = [(0, 1), (1, 0)] if rank == 2 else [
        (0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 0, 1), (2, 3, 1, 0), (3, 2, 1, 0)]
    S = np.zeros((n, n))
    for t in idx:
        for p in perms:
            S[pos[tuple(t[k] for k in p)], pos[t]] += 1 / len(perms)
    return S


def invariant_tensor_dimension(rot: NDArray[Any], rank: int) -> int:
    """The dimension of the material tensors of the given rank (rank 2 symmetric, rank 4 elastic) kept by the plane map
    rot: the rank of S (R^(x rank) - 1)-kernel, by the projector average over rot's cyclic group."""
    R = np.asarray(rot, dtype=float)
    T = R
    for _ in range(rank - 1):
        T = np.kron(T, R)
    S = _tensor_symmetriser(rank)
    m = next(k for k in range(1, DIM) if np.allclose(np.linalg.matrix_power(R, k), np.eye(2)))
    avg = sum(np.linalg.matrix_power(T, k) for k in range(m)) / m
    return int(round(np.trace(avg @ S)))


def isotropic_tensor_dimension(rank: int) -> int:
    """The dimension of the material tensors of the given rank kept by every turn of the plane: the kernel of the turn's
    generator J acting on rank-fold tensors, inside the symmetric (elastic) ones."""
    J = np.array([[0.0, -1.0], [1.0, 0.0]])
    G = np.zeros((2 ** rank, 2 ** rank))
    for k in range(rank):
        term = np.eye(1)
        for j in range(rank):
            term = np.kron(term, J if j == k else np.eye(2))
        G += term
    S = _tensor_symmetriser(rank)
    basis = np.linalg.svd(S)[0][:, :int(round(np.trace(S)))]
    return int(basis.shape[1] - np.linalg.matrix_rank(G @ basis, tol=1e-9))
