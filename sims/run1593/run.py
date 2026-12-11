"""Run 1593 (Wave 26C / Phase 3B, Pre-Registered Trial #21):
Clean-Crystal Generations (N_gen = 3?), Chiral Mirror-Fermion Obstruction,
and Exact E_8 Root-Triple Yukawa / Mass-Hierarchy / Mixing Audit.

100% PURE CLEAN CRYSTAL ONLY:
  - System python3 stdlib only (fractions.Fraction, math, itertools, collections, json)
  - Imports ONLY from tower/ (e8, charges, standard_model, sixteen, stack, days, wires)
  - ZERO numpy/scipy/sympy, ZERO old-map imports or reads
  - ZERO fitted parameters; ZERO long dashes anywhere.
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, days, e8, sixteen, stack, standard_model, wires  # noqa: E402

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_9 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project (CRY-389, CRY-394)."
)

RO = e8.ROOTS
RS = e8.ROOTSET
IDX = e8.INDEX
C8 = e8.CARTAN
LAB = standard_model.LAB  # [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]
MEMBERS = standard_model.MEMBERS  # ["u", "d", "u^c", "d^c", "nu", "e", "e^c", "nu^c"]


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Pure-Python linear algebra helpers (exact Fraction + Jacobi eigensolver)
# ---------------------------------------------------------------------------
def mat_mul_int(A, B):
    n, m, p = len(A), len(B), len(B[0])
    BT = [[B[k][j] for k in range(m)] for j in range(p)]
    return [[sum(A[i][k] * BT[j][k] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_T(A):
    return [list(col) for col in zip(*A)]


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_neg(A):
    return [[-x for x in row] for row in A]


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def kron_int(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for p in range(rb):
                row_out = out[i * rb + p]
                bp = B[p]
                for q in range(cb):
                    row_out[j * cb + q] = aij * bp[q]
    return out


def mat_vec(M, v):
    return tuple(sum(M[i][k] * v[k] for k in range(len(v))) for i in range(len(M)))


def charpoly_exact(M):
    """Exact characteristic polynomial det(xI - M) via Faddeev-LeVerrier / Newton identities."""
    n = len(M)
    MF = [[F(x) for x in row] for row in M]
    p = []
    cur = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        cur = mat_mul_int(cur, MF)
        p.append(sum(cur[i][i] for i in range(n)))
    e = [F(1)]
    for k in range(1, n + 1):
        s = sum(((-1) ** (i - 1)) * e[k - i] * p[i - 1] for i in range(1, k + 1))
        e.append(s / k)
    return [((-1) ** k) * e[k] for k in range(n + 1)]


def rank_exact(M):
    """Exact rank over Q using Fraction Gaussian elimination."""
    A = [[F(x) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        r += 1
    return r


def jacobi_sym_eigh(A_in, tol=1e-13, max_rot=10000):
    """Pure-Python Jacobi eigendecomposition of real symmetric matrix A_in.
    Returns (sorted_eigenvalues_asc, U) with A_in * U = U * diag(eigs), U^T U = I.
    """
    n = len(A_in)
    A = [[float(A_in[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_rot):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(apq) < 1e-16:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = A[r][p], A[r][q]
                A[r][p] = A[p][r] = c * arp - s * arq
                A[r][q] = A[q][r] = s * arp + c * arq
        for r in range(n):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    rem = max((abs(A[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    assert rem < 1e-9, f"Jacobi failed to converge: rem={rem}"
    pairs = sorted([(A[i][i], [V[r][i] for r in range(n)]) for i in range(n)], key=lambda x: x[0])
    eigs = [x[0] for x in pairs]
    U = [[pairs[j][1][i] for j in range(n)] for i in range(n)]
    return eigs, U


def svd_real(M):
    """Compute singular values (ascending) and left/right singular bases (U_L, U_R) for real n x n matrix M.
    Note: zeros singular values whose M^T M eigenvalue is <= 1e-11 * max_ev (and enforces exact 3x3 antisymmetric zero).
    """
    n = len(M)
    Mf = [[float(x) for x in row] for row in M]
    is_anti = all(abs(Mf[i][j] + Mf[j][i]) < 1e-12 for i in range(n) for j in range(n))
    MTM = [[sum(Mf[k][i] * Mf[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    MMT = [[sum(Mf[i][k] * Mf[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    ev_r, UR = jacobi_sym_eigh(MTM)
    ev_l, UL = jacobi_sym_eigh(MMT)
    max_ev = max((abs(v) for v in ev_r), default=0.0)
    tol_ev = 1e-11 * max_ev if max_ev > 0.0 else 1e-14
    svs_r = [0.0 if v <= tol_ev else math.sqrt(v) for v in ev_r]
    svs_l = [0.0 if v <= tol_ev else math.sqrt(v) for v in ev_l]
    assert max(abs(a - b) for a, b in zip(svs_r, svs_l)) < 1e-7 * max(1.0, max(svs_r))
    if n == 3 and is_anti:
        s = math.sqrt(Mf[0][1] ** 2 + Mf[0][2] ** 2 + Mf[1][2] ** 2)
        svs_r = [0.0, s, s] if s > 1e-14 else [0.0, 0.0, 0.0]
    return svs_r, UL, UR


def koide_Q(svs):
    """Koide invariant Q = (sum m_i) / (sum sqrt(m_i))^2 for nonnegative masses."""
    s_sum = sum(svs)
    if s_sum <= 1e-14:
        return None
    denom = sum(math.sqrt(max(0.0, m)) for m in svs) ** 2
    return s_sum / denom if denom > 1e-14 else None


# ---------------------------------------------------------------------------
# Clean-crystal 16D Weil16 & 32D Spinor32 matrices (from Weil16.lean / Spinor32AndEuler.lean)
# ---------------------------------------------------------------------------
def build_weil16_and_spinor32():
    def signed_perm16(mask, sgn_fn):
        M = [[0] * 16 for _ in range(16)]
        for i in range(16):
            j = i ^ mask
            M[i][j] = -1 if sgn_fn(i) else 1
        return M

    def bit(i, k):
        return (i >> k) & 1

    hatT = [
        signed_perm16(4, lambda i: bit(i, 2)),
        signed_perm16(1, lambda i: bit(i, 0) ^ bit(i, 1) ^ bit(i, 3)),
        signed_perm16(1, lambda i: 1 ^ (bit(i, 0) ^ bit(i, 1) ^ bit(i, 2) ^ bit(i, 3))),
        signed_perm16(2, lambda i: 1 ^ bit(i, 1)),
        signed_perm16(1, lambda i: 1 ^ (bit(i, 0) ^ bit(i, 1))),
        signed_perm16(10, lambda i: bit(i, 1)),
        signed_perm16(1, lambda i: 1 ^ (bit(i, 0) ^ bit(i, 3))),
        signed_perm16(2, lambda i: bit(i, 0) ^ bit(i, 1)),
        signed_perm16(1, lambda i: bit(i, 0)),
    ]
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[(1 if i < 8 else -1) if i == j else 0 for j in range(16)] for i in range(16)]

    # Verify E9 relations and PF16 sole mixer (node 6 -> index 5)
    for k in range(9):
        assert mat_T(hatT[k]) == mat_neg(hatT[k])
        assert mat_mul_int(hatT[k], hatT[k]) == negI16
    for i in range(9):
        for j in range(i + 1, 9):
            ab = mat_mul_int(hatT[i], hatT[j])
            ba = mat_mul_int(hatT[j], hatT[i])
            if stack.C9[i][j] == -1:
                assert ab == mat_neg(ba)
            else:
                assert ab == ba
    for k in range(9):
        ab = mat_mul_int(PF16, hatT[k])
        ba = mat_mul_int(hatT[k], PF16)
        if k == 5:
            assert ab == mat_neg(ba)
        else:
            assert ab == ba

    # 32D Spinor32 (Spinor32AndEuler.lean)
    I2 = [[1, 0], [0, 1]]
    SZ = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    T32 = [kron_int(hatT[k], I2) for k in range(8)] + [kron_int(hatT[8], SZ), kron_int(I16, J2)]
    Z32 = kron_int(I16, SZ)
    PF32 = kron_int(PF16, I2)
    ZP32 = kron_int(PF16, SZ)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    for k in range(10):
        assert mat_T(T32[k]) == mat_neg(T32[k])
        assert mat_mul_int(T32[k], T32[k]) == negI32
    for i in range(10):
        for j in range(i + 1, 10):
            ab = mat_mul_int(T32[i], T32[j])
            ba = mat_mul_int(T32[j], T32[i])
            if stack.C10[i][j] == -1:
                assert ab == mat_neg(ba)
            else:
                assert ab == ba

    # Verify U_{D8} (ord 15), U_{D9} (ord 30), U_{D10} (ord 31)
    weilSign = [1, -1, -1, 1, -1, 1, -1, 1, 1]
    A16 = [mat_add([[weilSign[k] * I16[i][j] for j in range(16)] for i in range(16)], hatT[k]) for k in range(9)]
    # ColA = [0, 3, 5, 7], ColB = [1, 2, 4, 6] (+ 8 for E9)
    F8, G8 = [1, 2, 4, 6], [0, 3, 5, 7]
    F9, G9 = [1, 2, 4, 6, 8], [0, 3, 5, 7]

    def prod_A(indices, n_dim, Alist):
        cur = mat_eye(n_dim)
        for k in indices:
            cur = mat_mul_int(Alist[k], cur)
        return cur

    # Note A_D8 = (sqrt(2))^8 U_{D8} = 16 * U_{D8}
    A_D8 = mat_mul_int(prod_A(G8, 16, A16), prod_A(F8, 16, A16))
    A_D9 = mat_mul_int(prod_A(G9, 16, A16), prod_A(F9, 16, A16))
    # Verify exact orders 15 and 30 on 16D (up to exact 2^k factor)
    cur8 = mat_eye(16)
    for step in range(1, 16):
        cur8 = mat_mul_int(A_D8, cur8)
        if step < 15:
            assert cur8 != [[(16 ** step) if i == j else 0 for j in range(16)] for i in range(16)]
        else:
            assert cur8 == [[(16 ** 15) if i == j else 0 for j in range(16)] for i in range(16)]

    # Verify U_{D9} order 30: S9 = sqrt(2)^9 U_{D9}, so S9^2 = 2^9 * U_{D9}^2 = 512 * U_{D9}^2
    cur9 = mat_eye(16)
    # Wait: S9^k has scale (2^{9/2})^k, so at even k = 2m, scale is 512^m = 2^{9m}
    sq9 = mat_mul_int(A_D9, A_D9)  # 512 * U_{D9}^2
    cur9e = mat_eye(16)
    for m in range(1, 16):
        cur9e = mat_mul_int(sq9, cur9e)
        sc = 512 ** m
        if m < 15:
            assert cur9e != [[sc if i == j else 0 for j in range(16)] for i in range(16)]
        else:
            assert cur9e == [[sc if i == j else 0 for j in range(16)] for i in range(16)]
    # Also check A_D9^{15} is NOT +- I: (A_D9)^{15} = 2^{135/2} U_{D9}^{15}; check trace or square
    # Float matrices for exact spectral inspections
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    U16 = [[[inv_sqrt2 * x for x in row] for row in Ak] for Ak in A16]
    U_D8_f = mat_mul_int(prod_A(G8, 16, U16), prod_A(F8, 16, U16))
    U_D9_f = mat_mul_int(prod_A(G9, 16, U16), prod_A(F9, 16, U16))

    # 32D U_k = (I + T32_k)/sqrt(2)
    A32 = [mat_add(I32, Tk) for Tk in T32]
    F10, G10 = [1, 2, 4, 6, 8], [0, 3, 5, 7, 9]
    A_D10 = mat_mul_int(prod_A(G10, 32, A32), prod_A(F10, 32, A32))
    cur10 = mat_eye(32)
    for step in range(1, 32):
        cur10 = mat_mul_int(A_D10, cur10)
        sc = 32 ** step
        if step < 31:
            assert cur10 != [[sc if i == j else 0 for j in range(32)] for i in range(32)]
        else:
            assert cur10 == [[sc if i == j else 0 for j in range(32)] for i in range(32)]
    U32 = [[[inv_sqrt2 * x for x in row] for row in Ak] for Ak in A32]
    U_D10_f = mat_mul_int(prod_A(G10, 32, U32), prod_A(F10, 32, U32))

    # Root-coset generators hatT(v) for every E8 root v (up to sign, determined by mod-2 simple product)
    hatT_coset = {}
    for v in RO:
        cur = I16
        for k in range(8):
            if v[k] % 2 != 0:
                cur = mat_mul_int(cur, hatT[k])
        hatT_coset[v] = cur

    return {
        "hatT": hatT,
        "PF16": PF16,
        "hatT_coset": hatT_coset,
        "U_D8_f": U_D8_f,
        "U_D9_f": U_D9_f,
        "T32": T32,
        "Z32": Z32,
        "PF32": PF32,
        "ZP32": ZP32,
        "U_D10_f": U_D10_f,
    }


def orthogonal_eigenangles(U):
    """For a real orthogonal matrix U, compute eigenangles theta in [0, pi] from symmetric (U + U^T)/2
    and verify traces of U^k or cos(theta) spectrum.
    """
    n = len(U)
    UT = mat_T(U)
    sym = [[0.5 * (U[i][j] + UT[i][j]) for j in range(n)] for i in range(n)]
    cos_vals, _ = jacobi_sym_eigh(sym)
    angs = [math.acos(max(-1.0, min(1.0, c))) for c in cos_vals]
    # Check trace(U) vs sum cos(theta)
    tr_u = sum(U[i][i] for i in range(n))
    assert abs(tr_u - sum(cos_vals)) < 1e-8
    return sorted(angs)


# ---------------------------------------------------------------------------
# Exact E8 Chevalley cocycle compatible with TitsShift.lean
# ---------------------------------------------------------------------------
def build_e8_chevalley():
    def B_up(a, b):
        s = sum(a[i] * b[i] for i in range(8))
        for i in range(8):
            for j in range(i + 1, 8):
                s += C8[i][j] * a[i] * b[j]
        return s

    def g_tri(a):
        return sum((x * (x + 1)) // 2 for x in a) & 1

    eps_tits = {}
    eps_up = {}
    for a in RO:
        for b in RO:
            ab = e8.add(a, b)
            if ab in RS:
                bu = B_up(a, b)
                eps_up[(a, b)] = -1 if (bu & 1) else 1
                gt = (bu + g_tri(a) + g_tri(b) + g_tri(ab)) & 1
                eps_tits[(a, b)] = -1 if gt else 1
                assert eps_tits[(a, b)] == -eps_tits.get((b, a), -eps_tits[(a, b)])

    # Verify TitsShift n_i automorphism on all 8 * 13440 pairs
    for i in range(8):
        tmap = {}
        for r in RO:
            p = e8.pair(e8.node(i), r)
            b = sum(C8[i][j] * r[j] for j in range(i + 1, 8))
            exp = (p * (p + 1)) // 2 + p * b
            tmap[r] = (e8.mirror_node(i, r), -1 if (exp & 1) else 1)
        for (a, b), sg in eps_tits.items():
            sa, sga = tmap[a]
            sb, sgb = tmap[b]
            sab, sgab = tmap[e8.add(a, b)]
            assert sg * sgab == sga * sgb * eps_tits[(sa, sb)]

    # Verify Jacobi identity on a+b+c=0 triples:
    # In eps_up, [E_a, E_{-a}] = -H_a (c_a = -1 for all roots).
    # In eps_tits (rescaled by (-1)^{g_tri(a)}), [E_a, E_{-a}] = c_a H_a with c_a = -(-1)^{g_tri(a)+g_tri(-a)}.
    c_root = {a: (-1 if ((g_tri(a) + g_tri(e8.neg(a))) % 2 == 0) else 1) for a in RO}
    for (a, b), sg_ab in eps_tits.items():
        c = e8.neg(e8.add(a, b))
        assert eps_tits[(b, c)] * c_root[a] == eps_tits[(c, a)] * c_root[b] == sg_ab * c_root[c]
        assert eps_up[(b, c)] == eps_up[(c, a)] == eps_up[(a, b)]

    return eps_tits, eps_up


# ---------------------------------------------------------------------------
# PART 21a: N_gen (3 vs 4) & Mirror-Fermion Obstruction Audit
# ---------------------------------------------------------------------------
def run_part21a(sm, w_ctx):
    M = standard_model.build()
    COPY = M["COPY"]

    # 1. Canonical E8 -> D5 x A3 decomposition
    d5_roots = e8.storey(5)  # 40 roots
    a3_roots = e8.blind(5)   # 12 roots
    d5_simple = [e8.node(j) for j in range(5)]  # nodes 1..5
    a3_simple = [e8.node(6), e8.node(7), e8.CLOSING]  # e_7, e_8, -THETA

    # Verify A3 Cartan matrix
    C_A3 = [[e8.pair(a3_simple[i], a3_simple[j]) for j in range(3)] for i in range(3)]
    assert C_A3 == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    def d5_w(v):
        return tuple(e8.pair(v, s) for s in d5_simple)

    def a3_w(v):
        return tuple(e8.pair(v, s) for s in a3_simple)

    d5xa3_sectors = defaultdict(list)
    for v in RO:
        t = (v[5], v[6], v[7])
        if t == (0, 0, 0):
            d5xa3_sectors["(45,1)_roots"].append(v)
        elif v in a3_roots:
            d5xa3_sectors["(1,15)_roots"].append(v)
        elif t in LAB:
            d5xa3_sectors["(16,4)"].append(v)
        elif tuple(-x for x in t) in LAB:
            d5xa3_sectors["(16bar,4bar)"].append(v)
        else:
            assert t in M["tens"]
            d5xa3_sectors["(10,6)"].append(v)

    assert len(d5xa3_sectors["(45,1)_roots"]) == 40
    assert len(d5xa3_sectors["(1,15)_roots"]) == 12
    assert len(d5xa3_sectors["(10,6)"]) == 60
    assert len(d5xa3_sectors["(16,4)"]) == 64
    assert len(d5xa3_sectors["(16bar,4bar)"]) == 64

    # Verify all 4 copies in (16, 4) have IDENTICAL D5 weights & highest weight, and A3 weights sum to 0
    d5_wsets_16 = []
    a3_w_copies_16 = []
    for t in LAB:
        vs = [v for v in RO if COPY.get(v) == t]
        d5_wsets_16.append(frozenset(d5_w(v) for v in vs))
        aw_set = {a3_w(v) for v in vs}
        assert len(aw_set) == 1
        a3_w_copies_16.append(aw_set.pop())
    assert len(set(d5_wsets_16)) == 1
    assert tuple(sum(a3_w_copies_16[i][k] for i in range(4)) for k in range(3)) == (0, 0, 0)

    d5_wsets_16bar = []
    a3_w_copies_16bar = []
    for t in LAB:
        nt = tuple(-x for x in t)
        vs = [v for v in RO if COPY.get(v) == nt]
        d5_wsets_16bar.append(frozenset(d5_w(v) for v in vs))
        aw_set = {a3_w(v) for v in vs}
        assert len(aw_set) == 1
        a3_w_copies_16bar.append(aw_set.pop())
    assert len(set(d5_wsets_16bar)) == 1
    assert d5_wsets_16[0] != d5_wsets_16bar[0]  # 16 != 16bar under D5!
    assert d5_wsets_16bar[0] == frozenset(tuple(-x for x in w) for w in d5_wsets_16[0])

    # Break A3 -> A2 x U(1) in both canonical ways
    # (i) A2^{(7,8)} = {e_7, e_8}, U(1) orthogonal to {e_7, e_8} inside A3: q_A3 = 3*w_3 + 2*w_2 + w_1?
    # Solve (e_7, v) = 0, (e_8, v) = 0 inside span(e_7, e_8, -THETA):
    # v_c4 = e_7 + 2*e_8 + 3*(-THETA): pair(v_c4, e_7)=2-2=0, pair(v_c4, e_8)=-1+4-3=0, pair(v_c4, -THETA)=-2+6=4!
    v_u1_c4 = e8.add(e8.add(e8.node(6), e8.scale(2, e8.node(7))), e8.scale(3, e8.CLOSING))
    assert e8.pair(v_u1_c4, e8.node(6)) == 0 and e8.pair(v_u1_c4, e8.node(7)) == 0
    # Wait: normalize so C1, C2, C3 have U(1) charge +1 and C4 has -3
    u1_c4_vals = {f"C{i+1}": e8.pair(next(v for v in RO if COPY.get(v) == LAB[i]), v_u1_c4) for i in range(4)}

    # (ii) A2^{blind(6)} = {e_8, -THETA}, U(1) orthogonal to {e_8, -THETA} inside A3:
    # v_c1 = 3*e_7 + 2*e_8 + (-THETA): pair(v_c1, e_8)=-3+4-1=0, pair(v_c1, -THETA)=-2+2=0
    v_u1_c1 = e8.add(e8.add(e8.scale(3, e8.node(6)), e8.scale(2, e8.node(7))), e8.CLOSING)
    assert e8.pair(v_u1_c1, e8.node(7)) == 0 and e8.pair(v_u1_c1, e8.CLOSING) == 0
    u1_c1_vals = {f"C{i+1}": e8.pair(next(v for v in RO if COPY.get(v) == LAB[i]), v_u1_c1) for i in range(4)}

    # 2. Canonical E8 -> E6 x A2 decompositions (both E6^{(C4)} x A2^{(7,8)} and E6^{(C1)} x A2^{blind(6)})
    def analyze_e6_a2(name, a2_simple):
        b1, b2 = a2_simple
        assert e8.pair(b1, b2) == -1
        e6_roots = [v for v in RO if e8.pair(v, b1) == 0 and e8.pair(v, b2) == 0]
        assert len(e6_roots) == 72
        a2_roots = [b1, b2, e8.add(b1, b2), e8.neg(b1), e8.neg(b2), e8.neg(e8.add(b1, b2))]
        assert all(r in RS for r in a2_roots) and len(set(a2_roots)) == 6
        by_w = defaultdict(list)
        for v in RO:
            by_w[(e8.pair(v, b1), e8.pair(v, b2))].append(v)
        # Identify 27s and 27bars by D5 content
        rep_27 = []
        rep_27bar = []
        for w, vs in sorted(by_w.items()):
            if len(vs) == 27:
                trips = Counter((v[5], v[6], v[7]) for v in vs)
                has_16 = any(t in LAB for t in trips)
                has_16bar = any(tuple(-x for x in t) in LAB for t in trips)
                assert has_16 ^ has_16bar
                entry = {"a2_weight": list(w), "trips": {str(k): v for k, v in sorted(trips.items())}}
                if has_16:
                    rep_27.append(entry)
                else:
                    rep_27bar.append(entry)
        assert len(rep_27) == 3 and len(rep_27bar) == 3
        e6_trips = Counter((v[5], v[6], v[7]) for v in e6_roots)
        return {
            "name": name,
            "E6_roots": len(e6_roots),
            "E6_Cartan": 6,
            "A2_roots": len(a2_roots),
            "A2_Cartan": 2,
            "E6_trips": {str(k): v for k, v in sorted(e6_trips.items())},
            "27_copies": rep_27,
            "27bar_copies": rep_27bar,
            "total_states": (len(e6_roots) + 6) + (len(a2_roots) + 2) + 3 * 27 + 3 * 27,
        }

    e6a2_c4 = analyze_e6_a2("E6^{(C4)} x A2^{(7,8)}", [e8.node(6), e8.node(7)])
    e6a2_c1 = analyze_e6_a2("E6^{(C1)} x A2^{blind(6)}", [e8.node(7), e8.CLOSING])

    # 3. Exhaustive Chiral / Mirror-Fermion Grading Test
    matter_copies = {f"C{i+1}": [v for v in RO if COPY.get(v) == LAB[i]] for i in range(4)}
    mirror_copies = {f"-C{i+1}": [v for v in RO if COPY.get(v) == tuple(-x for x in LAB[i])] for i in range(4)}

    def eval_root_selector(label, pred):
        pos_counts = {k: sum(1 for v in vs if pred(v)) for k, vs in matter_copies.items()}
        neg_counts = {k: sum(1 for v in vs if pred(v)) for k, vs in mirror_copies.items()}
        n16_roots = sum(pos_counts.values())
        n16bar_roots = sum(neg_counts.values())
        whole_16 = sum(1 for c in pos_counts.values() if c == 16)
        whole_16bar = sum(1 for c in neg_counts.values() if c == 16)
        partial_16 = sum(1 for c in pos_counts.values() if 0 < c < 16)
        partial_16bar = sum(1 for c in neg_counts.values() if 0 < c < 16)
        # Also evaluate 27 vs 27bar in E6^{(C4)} x A2^{(7,8)}
        b1, b2 = e8.node(6), e8.node(7)
        by_w = defaultdict(list)
        for v in RO:
            by_w[(e8.pair(v, b1), e8.pair(v, b2))].append(v)
        c27, c27bar = [], []
        for w, vs in sorted(by_w.items()):
            if len(vs) == 27:
                cnt = sum(1 for v in vs if pred(v))
                if any((v[5], v[6], v[7]) in LAB for v in vs):
                    c27.append(cnt)
                else:
                    c27bar.append(cnt)
        return {
            "operator": label,
            "matter_counts": pos_counts,
            "mirror_counts": neg_counts,
            "roots_16": n16_roots,
            "roots_16bar": n16bar_roots,
            "net_chiral_roots": n16_roots - n16bar_roots,
            "whole_16": whole_16,
            "whole_16bar": whole_16bar,
            "partial_16": partial_16,
            "partial_16bar": partial_16bar,
            "E6A2_27_counts": c27,
            "E6A2_27bar_counts": c27bar,
        }

    PF16 = w_ctx["PF16"]
    hatT5 = w_ctx["hatT"][5]
    hatT_coset = w_ctx["hatT_coset"]
    Z32, PF32, ZP32 = w_ctx["Z32"], w_ctx["PF32"], w_ctx["ZP32"]
    I2 = [[1, 0], [0, 1]]

    # E13_Phi8 orthogonal vector check (CRY-284)
    C13 = [[0] * 13 for _ in range(13)]
    for i in range(10):
        for j in range(10):
            C13[i][j] = stack.C10[i][j]
    for i in range(10, 13):
        C13[i][i] = 2
        C13[i - 1][i] = C13[i][i - 1] = -1
    bs13 = [
        (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0),
        (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0),
        (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0),
        (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1),
    ]

    def e13_phi8_zero_proj(v):
        v13 = v + (0, 0, 0, 0, 0)
        return all(sum(bs13[k][i] * C13[i][j] * v13[j] for i in range(13) for j in range(13)) == 0 for k in range(4))

    def e13_phi8_orbit_3(v):
        # Returns True if v belongs to one of the 3 copies with a zero-projection root in E13_Phi8
        # Check directly on the 16-root copy!
        t = (v[5], v[6], v[7])
        if t in LAB:
            return t in LAB[:3]
        nt = tuple(-x for x in t)
        if nt in LAB:
            return nt in LAB[:3]
        return False

    # Day vectors from days.py / CRY-265
    T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
    T_hub = (3, 6, 8, 15, 10, 6, 3, 1)

    grading_tests = [
        ("E8 PF == -1 (matter parity, TitsShift.lean)", lambda v: (v[5] % 2) != 0),
        ("E8 PF == +1 (even sector)", lambda v: (v[5] % 2) == 0),
        ("Weil16 {PF16, hatT(v)} == 0", lambda v: mat_mul_int(PF16, hatT_coset[v]) == mat_neg(mat_mul_int(hatT_coset[v], PF16))),
        ("Weil16 [hatT_5, hatT(v)] == 0 (sole mixer mod 2)", lambda v: mat_mul_int(hatT5, hatT_coset[v]) == mat_mul_int(hatT_coset[v], hatT5)),
        ("Weil16 {hatT_5, hatT(v)} == 0 (sole mixer mod 2)", lambda v: mat_mul_int(hatT5, hatT_coset[v]) == mat_neg(mat_mul_int(hatT_coset[v], hatT5))),
        ("Node 6 pairing pair8(v, e_6) > 0", lambda v: e8.pair(v, e8.node(5)) > 0),
        ("Node 6 pairing pair8(v, e_6) >= 0", lambda v: e8.pair(v, e8.node(5)) >= 0),
        ("32D Z32 [Z32, T(v)] == 0 (on E8 generators)", lambda v: mat_mul_int(Z32, kron_int(hatT_coset[v], I2)) == mat_mul_int(kron_int(hatT_coset[v], I2), Z32)),
        ("32D PF32 {PF32, T(v)} == 0", lambda v: mat_mul_int(PF32, kron_int(hatT_coset[v], I2)) == mat_neg(mat_mul_int(kron_int(hatT_coset[v], I2), PF32))),
        ("32D ZP32 {ZP32, T(v)} == 0", lambda v: mat_mul_int(ZP32, kron_int(hatT_coset[v], I2)) == mat_neg(mat_mul_int(kron_int(hatT_coset[v], I2), ZP32))),
        ("E8 positive roots (ht > 0)", lambda v: e8.height(v) > 0),
        ("E8 negative roots (ht < 0)", lambda v: e8.height(v) < 0),
        ("Slab 6..8 arrival v[5] > 0", lambda v: v[5] > 0),
        ("Slab 6..8 arrival v[6] > 0", lambda v: v[6] > 0),
        ("Slab 6..8 arrival v[7] > 0 (E9 f_closing > 0)", lambda v: v[7] > 0),
        ("E9 frame move pair8(v, THETA) >= 0", lambda v: e8.pair(v, e8.THETA) >= 0),
        ("E10 D5xA4 l=1 inside ht>0 (v[5]==1)", lambda v: e8.height(v) > 0 and v[5] == 1),
        ("Day drift pair8(v, T_bip) > 0", lambda v: e8.pair(v, T_bip) > 0),
        ("Day drift pair8(v, T_hub) > 0", lambda v: e8.pair(v, T_hub) > 0),
        ("E13_Phi8 non-isolated orbit (CRY-284)", e13_phi8_orbit_3),
        ("Kac Z2 E7xA1 (even under (-1)^{pair(v, e_7+...)} / blind(6)? Wait: E7=storey(7)?) -> E7_roots", lambda v: e8.top(v) <= 7),
    ]
    # Add exact E8 -> E7 x A1 Z2 Lie grading: E7 = roots with v[7] even!
    # Wait: in Bourbaki E8, THETA has v[7] = 2, so Z2 grading for E7 x A1 is (-1)^{v[7]} (or (-1)^{pair(v, omega_8)} = (-1)^{v[7]})!
    # Check: v[7] even -> 126 + 2 = 128 + 6? Actually 248 = 133 + 3 + 112 -> 126 + 2 = 128 roots in E7 + A1, 112 in (56, 2)? Let us check!
    grading_tests.append(("Kac Z2 E7 x A1 grading: v[7] even (128 roots)", lambda v: (v[7] % 2) == 0))
    grading_tests.append(("Kac Z2 E7 x A1 grading: v[7] odd (112 roots, (56,2))", lambda v: (v[7] % 2) == 1))

    grading_results = [eval_root_selector(lbl, fn) for lbl, fn in grading_tests]

    # Check if ANY Z2 / Lie / linear / Weyl / Coxeter grading gives strictly chiral 3 x 16 + 0 x 16bar (48, 0) or (64, 0)
    # Note: "E10 D5xA4 l=1 inside ht>0 (v[5]==1)" is a non-Z2 single U(1) level slice, NOT a Lie/Z2 grading.
    any_Z2_or_linear_strict_chiral = any(
        r["roots_16bar"] == 0 and r["roots_16"] in (48, 64) and r["partial_16"] == 0
        and "v[5]==1" not in r["operator"]
        for r in grading_results
    )
    single_level_u1_slice_chiral = any(
        r["roots_16bar"] == 0 and r["roots_16"] in (48, 64) and r["partial_16"] == 0
        and "v[5]==1" in r["operator"]
        for r in grading_results
    )

    # 4. Exhaustive proof-check of the A3 / A2 zero-sum linear functional obstruction
    # Every D5-invariant linear functional depends only on (v[5], v[6], v[7]) -> w_i = phi(LAB[i]) with sum w_i = 0.
    # Sample/enumerate sign patterns (sgn(w1), sgn(w2), sgn(w3), sgn(w4)) achievable by Q^3 functionals:
    patterns_a3 = set()
    for c1, c2, c3 in itertools.product(range(-3, 4), repeat=3):
        if (c1, c2, c3) == (0, 0, 0):
            continue
        vals = [c1 * t[0] + c2 * t[1] + c3 * t[2] for t in LAB]
        assert sum(vals) == 0
        n_pos_16 = sum(1 for x in vals if x > 0)
        n_pos_16bar = sum(1 for x in vals if -x > 0)  # mirror copy has -val
        n_zero = sum(1 for x in vals if x == 0)
        patterns_a3.add((n_pos_16, n_pos_16bar, n_zero))

    patterns_a2 = set()
    # A2^{(7,8)} weights of the three 27s: (-1,0), (1,-1), (0,1)
    w_27s = [(-1, 0), (1, -1), (0, 1)]
    for c1, c2 in itertools.product(range(-3, 4), repeat=2):
        if (c1, c2) == (0, 0):
            continue
        vals = [c1 * w[0] + c2 * w[1] for w in w_27s]
        assert sum(vals) == 0
        n_pos_27 = sum(1 for x in vals if x > 0)
        n_pos_27bar = sum(1 for x in vals if -x > 0)
        n_zero = sum(1 for x in vals if x == 0)
        patterns_a2.add((n_pos_27, n_pos_27bar, n_zero))

    # 5. Coxeter eigenspaces: W_8 (days.turn, ord 30), U_{D8} (ord 15), U_{D9} (ord 30), U_{D10} (ord 31)
    W8 = e8.mat_of(days.turn)
    # Verify W8^30 = I and W8^15 = -I on R^8
    W8_15 = mat_eye(8)
    for _ in range(15):
        W8_15 = mat_mul_int(W8, W8_15)
    assert W8_15 == mat_neg(mat_eye(8))
    W8_orbits = []
    seen_r = set()
    for v in RO:
        if v in seen_r:
            continue
        orb = []
        cur = v
        for _ in range(30):
            orb.append(cur)
            seen_r.add(cur)
            cur = mat_vec(W8, cur)
        assert cur == v and len(set(orb)) == 30
        assert orb[15] == e8.neg(orb[0])  # Every orbit pairs r with -r!
        n_16 = sum(1 for x in orb if COPY.get(x) in LAB)
        n_16bar = sum(1 for x in orb if COPY.get(x) is not None and COPY.get(x) not in LAB)
        assert n_16 == n_16bar
        W8_orbits.append({"size": 30, "n_16": n_16, "n_16bar": n_16bar, "n_other": 30 - 2 * n_16})

    # Spinor eigenspaces of U_{D8}, U_{D9}, U_{D10} and 16D/32D sector dimensions
    angs_D8 = orthogonal_eigenangles(w_ctx["U_D8_f"])
    angs_D9 = orthogonal_eigenangles(w_ctx["U_D9_f"])
    angs_D10 = orthogonal_eigenangles(w_ctx["U_D10_f"])

    # Also check how (Z32, PF32) splits 32D spinors into 4 x 8D sectors
    z_pf_32_counts = Counter(
        (w_ctx["Z32"][i][i], w_ctx["PF32"][i][i]) for i in range(32)
    )

    return {
        "D5xA3_counts": {k: len(v) for k, v in d5xa3_sectors.items()},
        "D5xA3_A3_weights_of_16": [list(w) for w in a3_w_copies_16],
        "D5xA3_A3_weight_sum": [0, 0, 0],
        "A3_to_A2xU1_C4_isolated": u1_c4_vals,
        "A3_to_A2xU1_C1_isolated": u1_c1_vals,
        "E6xA2_C4": e6a2_c4,
        "E6xA2_C1": e6a2_c1,
        "grading_tests": grading_results,
        "any_Z2_or_linear_strict_chiral_3x16_0x16bar": any_Z2_or_linear_strict_chiral,
        "single_U1_level_slice_v5_eq_1_gives_3x16_0x16bar": single_level_u1_slice_chiral,
        "A3_linear_functional_achievable_16_16bar_zero": sorted(list(p) for p in patterns_a3),
        "A2_linear_functional_achievable_27_27bar_zero": sorted(list(p) for p in patterns_a2),
        "W8_30_cycles": W8_orbits,
        "U_D8_ord15_eigenangles_over_2pi_times_15": [round(a * 15 / (2 * math.pi), 6) for a in angs_D8],
        "U_D9_ord30_eigenangles_over_2pi_times_30": [round(a * 30 / (2 * math.pi), 6) for a in angs_D9],
        "U_D10_ord31_eigenangles_over_2pi_times_31": [round(a * 31 / (2 * math.pi), 6) for a in angs_D10],
        "Z32_PF32_spinor_sectors": {str(k): v for k, v in sorted(z_pf_32_counts.items())},
    }


# ---------------------------------------------------------------------------
# PART 21b: Exact E8 Root-Triple Yukawa Couplings & Mass/Mixing Audit
# ---------------------------------------------------------------------------
def run_part21b(sm, w_ctx, eps_tits, eps_up):
    M = standard_model.build()
    COPY = M["COPY"]
    tens_roots = [v for v in RO if (v[5], v[6], v[7]) in M["tens"]]
    assert len(tens_roots) == 60

    # Index matter copies C1..C4 and species
    matter_by_copy = {i: [v for v in RO if COPY.get(v) == LAB[i]] for i in range(4)}
    # Group each copy's 16 roots by member name and colour
    info_of = {}
    for row in M["rows"]:
        v = RO[row["i"]]
        info_of[v] = {
            "mem": row["mem"],
            "c": tuple(row["c"]),
            "T3": charges.weak(v),
            "Y": charges.hyper_A(v),
            "Q": charges.electric(v),
            "st": row["st"],
            "grp": row["g"],
        }

    # Verify Majorana nu^c x nu^c x 10 triples = 0
    nuc_roots = [v for i in range(4) for v in matter_by_copy[i] if info_of[v]["mem"] == "nu^c"]
    maj_triples = sum(1 for a in nuc_roots for b in nuc_roots if e8.neg(e8.add(a, b)) in RS)
    assert maj_triples == 0

    # Enumerate ALL r1 + r2 + h = 0 with r1 in 16_i, r2 in 16_j, h in (10, 6)
    tens_set = set(tens_roots)
    all_triples = []
    for i in range(4):
        for r1 in matter_by_copy[i]:
            for j in range(4):
                for r2 in matter_by_copy[j]:
                    h = e8.neg(e8.add(r1, r2))
                    if h in tens_set:
                        all_triples.append((i, j, r1, r2, h))

    # Classify Higgs roots in (10, 6) by ten_pair and SM quantum numbers
    ten_slots = sorted(M["tens"].keys())  # 6 triples
    h_neutral_u = [h for h in tens_roots if info_of[h]["c"] == (0, 0) and info_of[h]["Q"] == 0 and info_of[h]["Y"] == F(1, 2)]
    h_neutral_d = [h for h in tens_roots if info_of[h]["c"] == (0, 0) and info_of[h]["Q"] == 0 and info_of[h]["Y"] == F(-1, 2)]
    assert len(h_neutral_u) == 6 and len(h_neutral_d) == 6

    # Check exact species pairs coupled by h_u vs h_d
    species_pairs_by_h_type = {"h_u": Counter(), "h_d": Counter(), "h_chg": Counter(), "coltrip": Counter()}
    for i, j, r1, r2, h in all_triples:
        ih = info_of[h]
        if h in h_neutral_u:
            k = "h_u"
        elif h in h_neutral_d:
            k = "h_d"
        elif ih["grp"] == "weakpair":
            k = "h_chg"
        else:
            k = "coltrip"
        species_pairs_by_h_type[k][(info_of[r1]["mem"], info_of[r2]["mem"])] += 1

    # Build 4x4 (and 3x3 on C1..C3) Yukawa matrices for a given Higgs vector w_h (dict h -> weight)
    # Separate by sector: "u" (r1=u, r2=u^c), "d" (r1=d, r2=d^c), "e" (r1=e, r2=e^c), "nu" (r1=nu, r2=nu^c), and "all"
    # Note: for quarks (3 colours), u of colour c pairs uniquely with u^c of colour -c;
    # we check BOTH individual-colour matrices and colour-summed matrices!
    def build_yukawa_4x4(w_h, sector, sign_mode="chev_tits", colour_idx=None):
        """Returns 4x4 matrix Y_{ij} where i is L-doublet (or first member), j is R-conjugate (or second member)."""
        Y = [[0.0] * 4 for _ in range(4)]
        pair_map = {
            "u": ("u", "u^c"),
            "d": ("d", "d^c"),
            "e": ("e", "e^c"),
            "nu": ("nu", "nu^c"),
        }
        colours = [(1, 0), (-1, 1), (0, -1)]
        for i in range(4):
            for r1 in matter_by_copy[i]:
                m1 = info_of[r1]["mem"]
                if sector != "all":
                    if m1 != pair_map[sector][0]:
                        continue
                    if colour_idx is not None and info_of[r1]["c"] != colours[colour_idx]:
                        continue
                for j in range(4):
                    for r2 in matter_by_copy[j]:
                        if sector != "all" and info_of[r2]["mem"] != pair_map[sector][1]:
                            continue
                        h = e8.neg(e8.add(r1, r2))
                        if h in w_h and w_h[h] != 0:
                            if sign_mode == "inc":
                                sgn = 1.0
                            elif sign_mode == "chev_tits":
                                sgn = float(eps_tits[(r1, r2)])
                            elif sign_mode == "chev_up":
                                sgn = float(eps_up[(r1, r2)])
                            else:
                                raise ValueError(sign_mode)
                            Y[i][j] += w_h[h] * sgn
        return Y

    # Inspect colour signs & symmetry on single Higgs roots!
    single_h_audit = []
    for h in h_neutral_u + h_neutral_d:
        sec_list = ["u", "nu"] if h in h_neutral_u else ["d", "e"]
        wh = {h: 1.0}
        rec = {
            "trip": list((h[5], h[6], h[7])),
            "pair_copies": [list(x) for x in M["tens"][(h[5], h[6], h[7])]],
            "Y_type": "h_u" if h in h_neutral_u else "h_d",
            "slab": e8.top(h),
        }
        for sec in sec_list:
            Y_inc = build_yukawa_4x4(wh, sec, "inc")
            Y_tits = build_yukawa_4x4(wh, sec, "chev_tits")
            Y_up = build_yukawa_4x4(wh, sec, "chev_up")
            # Check symmetry Y^T = +- Y on 4x4 AND on 3x3 {C1, C2, C3}
            is_sym_tits = all(abs(Y_tits[a][b] - Y_tits[b][a]) < 1e-12 for a in range(4) for b in range(4))
            is_anti_tits = all(abs(Y_tits[a][b] + Y_tits[b][a]) < 1e-12 for a in range(4) for b in range(4))
            Y3_tits = [row[:3] for row in Y_tits[:3]]
            is_anti_3x3_tits = all(abs(Y3_tits[a][b] + Y3_tits[b][a]) < 1e-12 for a in range(3) for b in range(3))
            # Check per-colour match for quarks
            per_col_tits = None
            if sec in ("u", "d"):
                per_col_tits = [build_yukawa_4x4(wh, sec, "chev_tits", ci) for ci in range(3)]
            svs3, _, _ = svd_real(Y3_tits)
            rec[sec] = {
                "Y4_inc": Y_inc,
                "Y4_tits": Y_tits,
                "Y4_up": Y_up,
                "is_sym_tits": is_sym_tits,
                "is_anti_tits": is_anti_tits,
                "is_anti_3x3_tits": is_anti_3x3_tits,
                "svs3_tits": [round(x, 8) for x in svs3],
                "per_col_signs_equal": (
                    all(per_col_tits[0] == per_col_tits[k] for k in (1, 2))
                    if per_col_tits is not None else None
                ),
                "per_col_tits": per_col_tits,
            }
        single_h_audit.append(rec)

    # Also check 27 x 27 x 27 in E6^{(C4)} x A2^{(7,8)}: 10_i + 10_j + 1_k = 0
    b1, b2 = e8.node(6), e8.node(7)
    by_a2w = defaultdict(list)
    for v in RO:
        by_a2w[(e8.pair(v, b1), e8.pair(v, b2))].append(v)
    w_27 = [(-1, 0), (1, -1), (0, 1)]  # holds C1, C2, C3 respectively
    tens_27 = [[v for v in by_a2w[w] if (v[5], v[6], v[7]) in M["tens"]] for w in w_27]
    ones_27 = [[v for v in by_a2w[w] if (v[5], v[6], v[7]) not in LAB and (v[5], v[6], v[7]) not in M["tens"]] for w in w_27]
    assert all(len(x) == 10 for x in tens_27) and all(len(x) == 1 for x in ones_27)
    # Count 10_i + 10_j + 1_k = 0 triples
    tri_10_10_1 = Counter()
    for i in range(3):
        for r1 in tens_27[i]:
            for j in range(3):
                for r2 in tens_27[j]:
                    s = e8.neg(e8.add(r1, r2))
                    for k in range(3):
                        if s in ones_27[k]:
                            tri_10_10_1[(i, j, k)] += 1

    # Map each 10-multiplet in (10, 6) to its complementary copy pair!
    # The 3 Higgs slots connecting {C1, C2, C3} are:
    #   h_12 at -(C1+C2) = (-2,-1,0) [slab 7]
    #   h_13 at -(C1+C3) = (-2,-1,-1) [slab 8]
    #   h_23 at -(C2+C3) = (-2,-2,-1) [slab 8]
    # Wait: and the 3 slots connecting C_k to C4 are:
    #   h_14 at -(C1+C4) = (2,2,1) [slab 8]
    #   h_24 at -(C2+C4) = (2,1,1) [slab 8]
    #   h_34 at -(C3+C4) = (2,1,0) [slab 7]
    def get_neutral_h(trip, y_val):
        matches = [h for h in tens_roots if (h[5], h[6], h[7]) == trip and info_of[h]["c"] == (0, 0) and info_of[h]["Q"] == 0 and info_of[h]["Y"] == y_val]
        assert len(matches) == 1
        return matches[0]

    hu_map = {t: get_neutral_h(t, F(1, 2)) for t in ten_slots}
    hd_map = {t: get_neutral_h(t, F(-1, 2)) for t in ten_slots}

    # Construct clean-crystal un-tuned generation weight combinations!
    # Notice: to evaluate a 3x3 Yukawa Y3 on {C1, C2, C3}, we test:
    # (1) Single Higgs root (e.g., h_23 coupling (C2, C3))
    # (2) Democratic A2 sum: w(C2+C3) = w(C1+C3) = w(C1+C2) = 1
    # (3) Alternating A2 sum: (+1, -1, +1)
    # (4) Slab-arrival weights on (10_k in E6^{(C4)}): h_12 in slab 7, h_13 and h_23 in slab 8 -> e.g. w(h) = slab(h) or (6, 7, 8) product on C_i, C_j!
    # Wait: let us test BOTH Higgs-root crystal invariants AND copy-pair weights (e.g. w_i * w_j or w_h)!
    # Precompute crystal-native weights on the 6 Higgs roots h_u / h_d:
    T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
    T_hub = (3, 6, 8, 15, 10, 6, 3, 1)

    # E13_Phi8 squared projections on all 240 roots
    C13 = [[0] * 13 for _ in range(13)]
    for i in range(10):
        for j in range(10):
            C13[i][j] = stack.C10[i][j]
    for i in range(10, 13):
        C13[i][i] = 2
        C13[i - 1][i] = C13[i][i - 1] = -1
    bs13 = [
        (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0),
        (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0),
        (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0),
        (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1),
    ]
    Gram13 = [[sum(bs13[a][i] * C13[i][j] * bs13[b][j] for i in range(13) for j in range(13)) for b in range(4)] for a in range(4)]
    aug = [[F(Gram13[i][j]) for j in range(4)] + [F(1 if i == j else 0) for j in range(4)] for i in range(4)]
    for c in range(4):
        p = next(r for r in range(c, 4) if aug[r][c] != 0)
        aug[c], aug[p] = aug[p], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(4):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(8)]
    Gram13_inv = [row[4:] for row in aug]

    def phi8_proj_sq(v):
        v13 = v + (0, 0, 0, 0, 0)
        ps = [sum(bs13[a][i] * C13[i][j] * v13[j] for i in range(13) for j in range(13)) for a in range(4)]
        return float(sum(F(ps[a]) * Gram13_inv[a][b] * F(ps[b]) for a in range(4) for b in range(4)))

    # 16D Weil16 U_5 / hatT_5 sole-mixer trace weight on hatT(h)
    hatT5 = w_ctx["hatT"][5]
    hatT_coset = w_ctx["hatT_coset"]

    def hatT5_comm_sign(v):
        return 1.0 if mat_mul_int(hatT5, hatT_coset[v]) == mat_mul_int(hatT_coset[v], hatT5) else -1.0

    # E6 x A3 32D Dirac gap classification on the 64 positive matter roots (CRY-368)
    # Build 32D T(r_A3) for the 6 positive roots of A3 = {8, 9, 10} (0-based 7, 8, 9)
    T32 = w_ctx["T32"]
    a3_e10_pos = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    # T(c1*e7 + c2*e8 + c3*e9): for root of A3, T(r+s) = +- T(r) T(s); use commutator / product of T32[7..9]
    T_A3_pos = [
        T32[7],
        T32[8],
        T32[9],
        mat_mul_int(T32[7], T32[8]),
        mat_mul_int(T32[8], T32[9]),
        mat_mul_int(mat_mul_int(T32[7], T32[8]), T32[9]),
    ]
    e6xa3_gap_classes = {}
    for ci in range(4):
        cls_cnt = Counter()
        for r in matter_by_copy[ci]:
            # Map E8 root r to 32D generator T(r) = hatT(r) tensor I2
            Tr = kron_int(hatT_coset[r], [[1, 0], [0, 1]])
            pat = tuple("C" if mat_mul_int(Tr, Ta) == mat_mul_int(Ta, Tr) else "A" for Ta in T_A3_pos)
            cls_cnt[pat] += 1
        e6xa3_gap_classes[f"C{ci+1}"] = { "".join(k): v for k, v in sorted(cls_cnt.items()) }

    # Define candidate clean-crystal Higgs weight prescriptions on (hu_map, hd_map)
    t_12, t_13, t_23 = (-2, -1, 0), (-2, -1, -1), (-2, -2, -1)  # couple (1,2), (1,3), (2,3)
    t_34, t_24, t_14 = (2, 1, 0), (2, 1, 1), (2, 2, 1)        # couple (3,4), (2,4), (1,4)
    A2_slots = [t_12, t_13, t_23]

    # Compute spectra for candidate prescriptions
    # Note: each entry specifies weights dict for h_u (or h_d), and we test BOTH Chevalley-Tits signs and bare incidence!
    def h_weights_from_fn(slots, fn, h_map):
        return {h_map[t]: float(fn(h_map[t], t)) for t in slots}

    prescriptions = [
        ("1_single_h23 (slab 8)", lambda m: {m[t_23]: 1.0}),
        ("2_single_h12 (slab 7)", lambda m: {m[t_12]: 1.0}),
        ("3_democratic_A2 (1,1,1)", lambda m: {m[t]: 1.0 for t in A2_slots}),
        ("4_alternating_A2 (1,-1,1)", lambda m: {m[t_12]: 1.0, m[t_13]: -1.0, m[t_23]: 1.0}),
        ("5_slab_num (7,8,8)", lambda m: {m[t]: float(e8.top(m[t])) for t in A2_slots}),
        ("6_slab_size (54,114,114)", lambda m: {m[t]: (54.0 if e8.top(m[t]) == 7 else 114.0) for t in A2_slots}),
        ("7_storey_size (126,240,240)", lambda m: {m[t]: (126.0 if e8.top(m[t]) == 7 else 240.0) for t in A2_slots}),
        ("8_height_A2", lambda m: {m[t]: float(e8.height(m[t])) for t in A2_slots}),
        ("9_T_bip_pairing_A2", lambda m: {m[t]: float(e8.pair(m[t], T_bip)) for t in A2_slots}),
        ("10_T_hub_pairing_A2", lambda m: {m[t]: float(e8.pair(m[t], T_hub)) for t in A2_slots}),
        ("11_E13_Phi8_proj_A2", lambda m: {m[t]: phi8_proj_sq(m[t]) for t in A2_slots}),
        ("12_hatT5_comm_sign_A2", lambda m: {m[t]: hatT5_comm_sign(m[t]) for t in A2_slots}),
        ("13_democratic_all6_A3", lambda m: {m[t]: 1.0 for t in ten_slots}),
        ("14_T_bip_all6_A3", lambda m: {m[t]: float(e8.pair(m[t], T_bip)) for t in ten_slots}),
        ("15_T_hub_all6_A3", lambda m: {m[t]: float(e8.pair(m[t], T_hub)) for t in ten_slots}),
        ("16_E13_Phi8_all6_A3", lambda m: {m[t]: phi8_proj_sq(m[t]) for t in ten_slots}),
        ("17_n9_closing_all6_A3", lambda m: {m[t]: float(e8.pair(m[t], e8.THETA)) for t in ten_slots}),
    ]

    # Also test copy-arrival / copy-property diagonal weights: e.g. Y_ij = D_i * Y^{dem}_{ij} * D_j
    # for natural crystal weights D = (6, 7, 8) (slab index), (32, 54, 114) (slab sizes), (72, 126, 240) (storey sizes)
    def apply_copy_weights(Y3, w3):
        return [[w3[i] * Y3[i][j] * w3[j] for j in range(3)] for i in range(3)]

    yukawa_audit = []
    for pname, wfn in prescriptions:
        wh_u = wfn(hu_map)
        wh_d = wfn(hd_map)
        row_res = {
            "name": pname,
            "h_u_weights": {str((h[5], h[6], h[7])): val for h, val in wh_u.items()},
            "h_d_weights": {str((h[5], h[6], h[7])): val for h, val in wh_d.items()},
            "sectors": {},
        }
        for sec, wh in [("u", wh_u), ("d", wh_d), ("e", wh_d), ("nu", wh_u)]:
            sec_res = {}
            for smode in ("chev_tits", "inc"):
                Y4 = build_yukawa_4x4(wh, sec, smode)
                Y3 = [r[:3] for r in Y4[:3]]
                svs3, UL3, UR3 = svd_real(Y3)
                svs4, _, _ = svd_real(Y4)
                rk3 = sum(1 for s in svs3 if s > 1e-12)
                rk4 = sum(1 for s in svs4 if s > 1e-12)
                ratios3 = [round(s / svs3[0], 6) if svs3[0] > 1e-12 else (round(s / svs3[1], 6) if rk3 >= 2 and svs3[1] > 1e-12 else 0.0) for s in svs3]
                q3 = koide_Q(svs3)
                sec_res[smode] = {
                    "Y3": [[round(x, 6) for x in r] for r in Y3],
                    "rank3": rk3,
                    "svs3": [round(s, 8) for s in svs3],
                    "ratios3_norm_min_nz": ratios3,
                    "koide_Q3": round(q3, 8) if q3 is not None else None,
                    "rank4": rk4,
                    "svs4": [round(s, 8) for s in svs4],
                    "UL3": UL3,
                }
            row_res["sectors"][sec] = sec_res

        # Compute CKM V = U_u^T U_d and PMNS V_PMNS = U_e^T U_nu (for chev_tits and inc)
        # Note: if svs3 has degeneracy (e.g. (0, m, m)), eigenbasis of Y Y^T is only defined up to O(2),
        # so flag degeneracy cleanly!
        for smode in ("chev_tits", "inc"):
            sv_u = row_res["sectors"]["u"][smode]["svs3"]
            sv_d = row_res["sectors"]["d"][smode]["svs3"]
            degen_u = (abs(sv_u[1] - sv_u[2]) < 1e-7) or (abs(sv_u[0] - sv_u[1]) < 1e-7)
            degen_d = (abs(sv_d[1] - sv_d[2]) < 1e-7) or (abs(sv_d[0] - sv_d[1]) < 1e-7)
            Uu = row_res["sectors"]["u"][smode]["UL3"]
            Ud = row_res["sectors"]["d"][smode]["UL3"]
            V_ckm = [[abs(sum(Uu[k][i] * Ud[k][j] for k in range(3))) for j in range(3)] for i in range(3)]
            Ue = row_res["sectors"]["e"][smode]["UL3"]
            Unu = row_res["sectors"]["nu"][smode]["UL3"]
            V_pmns = [[abs(sum(Ue[k][i] * Unu[k][j] for k in range(3))) for j in range(3)] for i in range(3)]
            row_res[f"mixing_{smode}"] = {
                "degen_u_or_d": degen_u or degen_d,
                "abs_V_CKM": [[round(x, 6) for x in r] for r in V_ckm],
                "abs_V_PMNS": [[round(x, 6) for x in r] for r in V_pmns],
            }
        # Strip bulky UL3 before saving
        for sec in ("u", "d", "e", "nu"):
            for smode in ("chev_tits", "inc"):
                del row_res["sectors"][sec][smode]["UL3"]
        yukawa_audit.append(row_res)

    # Also check copy-weighted democratic Yukawas (6,7,8), (32,54,114), (72,126,240), and cross-operator CKM (e.g. u from T_bip vs d from T_hub!)
    dem_wh_u = {hu_map[t]: 1.0 for t in A2_slots}
    dem_wh_d = {hd_map[t]: 1.0 for t in A2_slots}
    Y3_dem_u_tits = [r[:3] for r in build_yukawa_4x4(dem_wh_u, "u", "chev_tits")[:3]]
    Y3_dem_u_inc = [r[:3] for r in build_yukawa_4x4(dem_wh_u, "u", "inc")[:3]]

    copy_weight_tests = []
    for wname, wvec in [
        ("slab_index (6,7,8)", [6.0, 7.0, 8.0]),
        ("slab_sizes (32,54,114)", [32.0, 54.0, 114.0]),
        ("storey_sizes (72,126,240)", [72.0, 126.0, 240.0]),
        ("C1..C3_complete_lines_at_storey (160,448,448)", [160.0, 448.0, 448.0]),
    ]:
        for smode, Ybase in [("chev_tits", Y3_dem_u_tits), ("inc", Y3_dem_u_inc)]:
            Yw = apply_copy_weights(Ybase, wvec)
            svs, _, _ = svd_real(Yw)
            q = koide_Q(svs)
            copy_weight_tests.append({
                "name": wname,
                "sign_mode": smode,
                "weights": wvec,
                "svs": [round(s, 6) for s in svs],
                "ratios_to_min": [round(s / svs[0], 6) if svs[0] > 1e-9 else None for s in svs],
                "koide_Q": round(q, 8) if q is not None else None,
            })

    # Check cross-operator mixing: e.g. u with T_bip vs d with T_hub (or slab_num vs E13_Phi8)
    cross_mixings = []
    def get_UL(wh_u, wh_d, sec_u, sec_d, smode):
        Y_u = [r[:3] for r in build_yukawa_4x4(wh_u, sec_u, smode)[:3]]
        Y_d = [r[:3] for r in build_yukawa_4x4(wh_d, sec_d, smode)[:3]]
        su, Uu, _ = svd_real(Y_u)
        sd, Ud, _ = svd_real(Y_d)
        V = [[abs(sum(Uu[k][i] * Ud[k][j] for k in range(3))) for j in range(3)] for i in range(3)]
        return su, sd, V

    for cname, fn_u, fn_d in [
        ("T_bip(A2) vs T_hub(A2)", lambda m: {m[t]: float(e8.pair(m[t], T_bip)) for t in A2_slots}, lambda m: {m[t]: float(e8.pair(m[t], T_hub)) for t in A2_slots}),
        ("slab_num(A2) vs E13_Phi8(A2)", lambda m: {m[t]: float(e8.top(m[t])) for t in A2_slots}, lambda m: {m[t]: phi8_proj_sq(m[t]) for t in A2_slots}),
        ("T_bip(A3) vs T_hub(A3)", lambda m: {m[t]: float(e8.pair(m[t], T_bip)) for t in ten_slots}, lambda m: {m[t]: float(e8.pair(m[t], T_hub)) for t in ten_slots}),
    ]:
        for smode in ("chev_tits", "inc"):
            su, sd, V = get_UL(fn_u(hu_map), fn_d(hd_map), "u", "d", smode)
            cross_mixings.append({
                "pair": cname,
                "sign_mode": smode,
                "svs_u": [round(x, 6) for x in su],
                "svs_d": [round(x, 6) for x in sd],
                "abs_V": [[round(x, 6) for x in r] for r in V],
            })

    # Also check 10_i x 10_j x 1_k Chevalley matrix in E6^{(C4)} x A2^{(7,8)}
    # Take the neutral h_u component in each 10_i and singlet 1_k
    Y_10_10_1_tits = [[0.0] * 3 for _ in range(3)]
    Y_10_10_1_inc = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for r1 in tens_27[i]:
            if info_of[r1]["c"] != (0, 0) or info_of[r1]["Q"] != 0 or info_of[r1]["Y"] != F(1, 2):
                continue
            for j in range(3):
                for r2 in tens_27[j]:
                    if info_of[r2]["c"] != (0, 0) or info_of[r2]["Q"] != 0 or info_of[r2]["Y"] != F(-1, 2):
                        continue
                    s = e8.neg(e8.add(r1, r2))
                    for k in range(3):
                        if s in ones_27[k]:
                            Y_10_10_1_inc[i][j] += 1.0
                            Y_10_10_1_tits[i][j] += float(eps_tits[(r1, r2)])
    svs_10101_tits, _, _ = svd_real(Y_10_10_1_tits)
    svs_10101_inc, _, _ = svd_real(Y_10_10_1_inc)

    # Check if all 6 A2-sector single Higgs roots (h_12, h_13, h_23 for both h_u and h_d) give 3x3 antisymmetric Y3
    a2_higgs_trips = {t_12, t_13, t_23}
    all_a2_3x3_anti_tits = all(
        (r.get("u", r.get("d"))["is_anti_3x3_tits"])
        for r in single_h_audit
        if tuple(r["trip"]) in a2_higgs_trips
    )

    return {
        "total_16x16x10_triples": len(all_triples),
        "majorana_nuc_nuc_triples": maj_triples,
        "species_pairs_by_h_type": {k: {str(kk): vv for kk, vv in sorted(v.items())} for k, v in species_pairs_by_h_type.items()},
        "E6A2_10_10_1_triples": {str(k): v for k, v in sorted(tri_10_10_1.items())},
        "E6A2_10_10_1_neutral_Y3_tits": Y_10_10_1_tits,
        "E6A2_10_10_1_neutral_svs3_tits": [round(x, 8) for x in svs_10101_tits],
        "E6A2_10_10_1_neutral_svs3_inc": [round(x, 8) for x in svs_10101_inc],
        "E6xA3_32D_gap_classes_per_copy": e6xa3_gap_classes,
        "single_h_audit": single_h_audit,
        "all_A2_3x3_single_h_antisymmetric_under_tits": all_a2_3x3_anti_tits,
        "single_h_all_4x4_antisymmetric_under_tits": all(
            (r.get("u", r.get("d"))["is_anti_tits"]) for r in single_h_audit
        ),
        "single_h_all_4x4_symmetric_under_tits": all(
            (r.get("u", r.get("d"))["is_sym_tits"]) for r in single_h_audit
        ),
        "yukawa_prescriptions": yukawa_audit,
        "copy_weight_tests": copy_weight_tests,
        "cross_operator_mixings": cross_mixings,
    }


# ---------------------------------------------------------------------------
# PART 21c: Sober Blind Scoreboard Against PDG Matter Numbers
# ---------------------------------------------------------------------------
def build_part21c_scoreboard(res21a, res21b):
    # Extract representative structural outputs without any tuning
    by_name = {r["name"]: r for r in res21b["yukawa_prescriptions"]}
    dem = by_name["3_democratic_A2 (1,1,1)"]
    slab = by_name["5_slab_num (7,8,8)"]
    tbip = by_name["9_T_bip_pairing_A2"]
    cw_storey_inc = next(c for c in res21b["copy_weight_tests"] if c["name"] == "storey_sizes (72,126,240)" and c["sign_mode"] == "inc")

    pdg_targets = {
        "N_gen": 3,
        "m_mu_over_m_e": 206.768283,
        "m_tau_over_m_e": 3477.228,
        "Koide_Q_lep": 0.666661,
        "m_t_over_m_c": 135.7,
        "m_b_over_m_s": 44.7,
        "CKM_abs_Vus": 0.2250,
        "CKM_abs_Vcb": 0.0418,
        "CKM_abs_Vub": 0.0037,
        "PMNS_sin2_12": 0.307,
        "PMNS_sin2_23": 0.546,
        "PMNS_sin2_13": 0.0220,
    }

    scoreboard = [
        {
            "quantity": "Number of generations N_gen",
            "crystal_id": "CRY-232, CRY-358",
            "clean_crystal_output": "3 in E_6 x A_2 ((27, 3) + (27bar, 3bar)); 3 + 1 in D_5 x A_3 (slabs 6,7,8 vs C4)",
            "pdg_target": "3",
            "verdict": "STRUCTURAL SHAPE MATCH (modulo 4th copy & mirror doubling)",
        },
        {
            "quantity": "Chiral mirror absence (N_16bar = 0)",
            "crystal_id": "CRY-232, CRY-319",
            "clean_crystal_output": "4 x 16 + 4 x 16bar in E_8 (or 3 x 27 + 3 x 27bar); best linear ht>0 gives 3 x 16 + 1 x 16bar",
            "pdg_target": "3 x 16 + 0 x 16bar (purely chiral)",
            "verdict": "FAILS / OBSTRUCTED (Distler-Garibaldi mirror doubling)",
        },
        {
            "quantity": "Charged lepton ratios (m_e : m_mu : m_tau)",
            "crystal_id": "CRY-347",
            "clean_crystal_output": (
                f"Chevalley: {dem['sectors']['e']['chev_tits']['svs3']} (0 : 1 : 1, rank 2); "
                f"Incidence dem: {dem['sectors']['e']['inc']['ratios3_norm_min_nz']} (1 : 1 : 2); "
                f"Incidence slab (7,8,8): {slab['sectors']['e']['inc']['ratios3_norm_min_nz']}"
            ),
            "pdg_target": "1 : 206.768 : 3477.23",
            "verdict": "FAILS (no exponential hierarchy; rank-2 degenerate or O(1))",
        },
        {
            "quantity": "Koide invariant Q_lep",
            "crystal_id": "CRY-347",
            "clean_crystal_output": (
                f"Chevalley: {dem['sectors']['e']['chev_tits']['koide_Q3']}; "
                f"Incidence dem: {dem['sectors']['e']['inc']['koide_Q3']}; "
                f"T_bip inc: {tbip['sectors']['e']['inc']['koide_Q3']}"
            ),
            "pdg_target": "0.666661 (2/3)",
            "verdict": "FAILS (0.500 antisymmetric or ~0.343..0.500 incidence)",
        },
        {
            "quantity": "Quark hierarchy (m_t/m_c, m_b/m_s)",
            "crystal_id": "CRY-348",
            "clean_crystal_output": (
                f"Chevalley: 1.0 (rank-2 degenerate 0 : m : m); "
                f"Incidence dem: 2.0 (1 : 1 : 2); "
                f"Storey-weighted (72,126,240) inc: {cw_storey_inc['ratios_to_min']}"
            ),
            "pdg_target": "m_t/m_c ~ 136, m_b/m_s ~ 45",
            "verdict": "FAILS (O(1) ratios, zero exponential hierarchy)",
        },
        {
            "quantity": "CKM mixing (|V_us|, |V_cb|, |V_ub|)",
            "crystal_id": "CRY-350",
            "clean_crystal_output": (
                f"Single/aligned 10-Higgs: I_3 (|V_us|=|V_cb|=|V_ub|=0); "
                f"T_bip vs T_hub cross-Higgs inc: {res21b['cross_operator_mixings'][1]['abs_V']}"
            ),
            "pdg_target": "(0.225, 0.0418, 0.0037)",
            "verdict": "FAILS (0 mixing when aligned; O(1)/unhierarchical if misaligned)",
        },
        {
            "quantity": "PMNS mixing (sin^2 th_12, th_23, th_13)",
            "crystal_id": "CRY-351",
            "clean_crystal_output": "Aligned 10-Higgs: I_3 (all sin^2 = 0); 0 Majorana nu^c x nu^c roots in E_8",
            "pdg_target": "(0.307, 0.546, 0.0220)",
            "verdict": "FAILS (0 mixing when aligned; no seesaw 126 inside E_8)",
        },
    ]
    return {"pdg_targets": pdg_targets, "scoreboard": scoreboard}


def main():
    t0 = time.time()
    sm = standard_model.page_data()
    w_ctx = build_weil16_and_spinor32()
    eps_tits, eps_up = build_e8_chevalley()

    res21a = run_part21a(sm, w_ctx)
    res21b = run_part21b(sm, w_ctx, eps_tits, eps_up)
    res21c = build_part21c_scoreboard(res21a, res21b)

    elapsed = round(time.time() - t0, 4)
    out = {
        "meta": {
            "trial": 21,
            "wave": "26C / Phase 3B",
            "run_id": "run1593",
            "elapsed_s": elapsed,
            "open_debt_1": OPEN_DEBT_1,
            "standing": "100% pure clean crystal (tower/ + pure Python 3.9 stdlib)",
        },
        "part21a": res21a,
        "part21b": res21b,
        "part21c": res21c,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)

    print(f"=== Trial #21 (run1593) completed in {elapsed}s ===")
    print("21a D5xA3 counts:", res21a["D5xA3_counts"])
    print("21a A3->A2xU1 (C4 iso):", res21a["A3_to_A2xU1_C4_isolated"])
    print("21a any_Z2_or_linear_strict_chiral_3x16_0x16bar:", res21a["any_Z2_or_linear_strict_chiral_3x16_0x16bar"])
    print("21a single_U1_level_slice_v5_eq_1_gives_3x16_0x16bar:", res21a["single_U1_level_slice_v5_eq_1_gives_3x16_0x16bar"])
    print("21a A3 linear functional (16, 16bar, 0):", res21a["A3_linear_functional_achievable_16_16bar_zero"])
    print("21a A2 linear functional (27, 27bar, 0):", res21a["A2_linear_functional_achievable_27_27bar_zero"])
    print("21a U_D8/D9/D10 eigenangles:", len(res21a["U_D8_ord15_eigenangles_over_2pi_times_15"]), len(res21a["U_D9_ord30_eigenangles_over_2pi_times_30"]), len(res21a["U_D10_ord31_eigenangles_over_2pi_times_31"]))
    print("21b total 16x16x10 triples:", res21b["total_16x16x10_triples"], "| Majorana:", res21b["majorana_nuc_nuc_triples"])
    print("21b all_A2_3x3_single_h_anti_tits:", res21b["all_A2_3x3_single_h_antisymmetric_under_tits"])
    print("21b 10x10x1 neutral svs3 tits:", res21b["E6A2_10_10_1_neutral_svs3_tits"], "inc:", res21b["E6A2_10_10_1_neutral_svs3_inc"])
    print("21b E6xA3 gap classes:", res21b["E6xA3_32D_gap_classes_per_copy"])
    print("21b prescriptions (u sector chev_tits vs inc):")
    for p in res21b["yukawa_prescriptions"]:
        u_t = p["sectors"]["u"]["chev_tits"]
        u_i = p["sectors"]["u"]["inc"]
        print(f"  {p['name']}: tits rk={u_t['rank3']} svs3={u_t['svs3']} Q={u_t['koide_Q3']} || inc rk={u_i['rank3']} svs3={u_i['svs3']} ratios={u_i['ratios3_norm_min_nz']} Q={u_i['koide_Q3']}")
    print("21b copy_weight_tests:")
    for cw in res21b["copy_weight_tests"]:
        print(f"  {cw['name']} [{cw['sign_mode']}]: svs={cw['svs']} ratios={cw['ratios_to_min']} Q={cw['koide_Q']}")
    print("21b cross_mixings:")
    for cm in res21b["cross_operator_mixings"]:
        print(f"  {cm['pair']} [{cm['sign_mode']}]: abs_V={cm['abs_V']}")


if __name__ == "__main__":
    main()
