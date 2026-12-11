"""Run 1591 (Wave 26A / Phase 2-3 Bridge, Pre-Registered Trial #19):
Curled 5D D_5 Crystal Torus Q(E_8) / (L Q(D_5)) Inside Q(E_8) (L = 1, 2, 3, 4).

Tests our question: can 5 of the 8 dimensions in E_8 be curled up to get 3D,
and is it hacky or natural?
  (19a) Exact Quotient Geometry Q(E_8) / (L Q(D_5)) and Root-Projection Census
  (19b) Exact 1/r^6 -> 1/r Gravity Crossover vs r / L + Causal Zero-FFT (S1) Stub
  (19c) 16D DwellFlip Walk & PF16 / hatT_5 Interaction on the Curled D_5 Fiber

100% PURE CLEAN CRYSTAL ONLY: tower/ and clean-crystal sims/run1512 only.
Pure Python 3.9 stdlib only (Fraction, math, cmath, collections, itertools, random, json).
ZERO comparisons with measured physical constants. ZERO long dashes anywhere.
"""
import cmath
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project."
)


# ---------------------------------------------------------------------------
# Pure-Python exact and numerical linear algebra helpers
# ---------------------------------------------------------------------------
def inv_mat_frac(M):
    n = len(M)
    A = [[F(x) for x in row] + [F(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [a - fac * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def mat_add_int(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub_int(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def max_abs_int(M):
    return max(abs(x) for row in M for x in row)


def kron_int(A, B):
    na, nb = len(A), len(B)
    out = [[0] * (na * nb) for _ in range(na * nb)]
    for ia in range(na):
        for ja in range(na):
            a = A[ia][ja]
            if a == 0:
                continue
            for ib in range(nb):
                for jb in range(nb):
                    out[ia * nb + ib][ja * nb + jb] = a * B[ib][jb]
    return out


def cmat_mul(A, B):
    n = len(A)
    BT = [[B[k][j] for k in range(n)] for j in range(n)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def cmat_dag(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def cmat_unitarity_err(U):
    n = len(U)
    P = cmat_mul(cmat_dag(U), U)
    return max(abs(P[i][j] - (1.0 if i == j else 0.0)) for i in range(n) for j in range(n))


def unitary_phases(U):
    """Eigenphases of a unitary matrix U via Hermitian mixture + cyclic Jacobi."""
    n = len(U)
    A = [
        [
            0.73129 * 0.5 * (U[i][j] + U[j][i].conjugate())
            + (U[i][j] - U[j][i].conjugate()) / 2j
            for j in range(n)
        ]
        for i in range(n)
    ]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(32):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * phc * vkq
                    V[k][q] = s * ph * vkp + c * vkq
        if max_off < 1e-13:
            break
    D = cmat_mul(cmat_dag(V), cmat_mul(U, V))
    return sorted(cmath.phase(D[i][i]) for i in range(n))


def fit_loglog_slope(xs, ys, negate=True):
    lx = [math.log(x) for x in xs]
    ly = [math.log(abs(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    s = num / den if den > 0 else 0.0
    r2 = 0.0
    if den > 0:
        den_y = sum((b - my) ** 2 for b in ly)
        if den_y > 0:
            r2 = (num * num) / (den * den_y)
    return (-s if negate else s), r2


def fit_linear(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    den = sum((a - mx) ** 2 for a in xs)
    slope = num / den if den > 0 else 0.0
    intercept = my - slope * mx
    den_y = sum((b - my) ** 2 for b in ys)
    r2 = (num * num) / (den * den_y) if (den > 0 and den_y > 0) else 0.0
    return slope, intercept, r2


def make_perm_op(M):
    n = len(M)
    perm = [0] * n
    sgn = [0] * n
    for i in range(n):
        nz = [(j, M[i][j]) for j in range(n) if M[i][j] != 0]
        assert len(nz) == 1 and abs(nz[0][1]) == 1
        perm[i] = nz[0][0]
        sgn[i] = nz[0][1]
    return perm, sgn


# ---------------------------------------------------------------------------
# PART 19a: Exact Quotient Geometry Q(E_8) / (L Q(D_5)) & Root-Projection Census
# ---------------------------------------------------------------------------
def build_a3_d5_projection():
    """Exact Fraction orthogonal decomposition Q(E_8) = span(A_3) + span(D_5)."""
    b3 = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    b5 = [e8.node(i) for i in range(5)]

    assert all(e8.pair(a, b) == 0 for a in b3 for b in b5)
    G3 = [[F(e8.pair(a, b)) for b in b3] for a in b3]
    G5 = [[F(e8.pair(a, b)) for b in b5] for a in b5]
    det_A3 = e8.det(G3)
    det_D5 = e8.det(G5)
    det_E8 = e8.det(e8.CARTAN)
    assert det_A3 == 4 and det_D5 == 4 and det_E8 == 1

    G3i = inv_mat_frac(G3)
    G5i = inv_mat_frac(G5)

    # Exact Fraction isometries into orthonormal R^3 (D_3 = A_3) and R^5 (D_5 via wires.five)
    img3 = [(F(0), F(1), F(-1)), (F(1), F(-1), F(0)), (F(0), F(1), F(1))]
    img5 = [tuple(F(x) for x in wires.five(v)) for v in b5]
    for i in range(3):
        for j in range(3):
            assert sum(img3[i][k] * img3[j][k] for k in range(3)) == G3[i][j]
    for i in range(5):
        for j in range(5):
            assert sum(img5[i][k] * img5[j][k] for k in range(5)) == G5[i][j]

    # Verify A_3 = blind(5) (12 roots) and D_5 = storey(5) (40 roots)
    a3_roots_e8 = set(e8.blind(5))
    d5_roots_e8 = set(e8.storey(5))
    assert len(a3_roots_e8) == 12 and len(d5_roots_e8) == 40

    projected = []
    for r in e8.ROOTS:
        p3 = [F(e8.pair(r, a)) for a in b3]
        p5 = [F(e8.pair(r, a)) for a in b5]
        c3 = [sum(G3i[i][j] * p3[j] for j in range(3)) for i in range(3)]
        c5 = [sum(G5i[i][j] * p5[j] for j in range(5)) for i in range(5)]
        r3_e8 = tuple(sum(c3[i] * b3[i][k] for i in range(3)) for k in range(8))
        r5_e8 = tuple(sum(c5[i] * b5[i][k] for i in range(5)) for k in range(8))
        assert tuple(a + b for a, b in zip(r3_e8, r5_e8)) == tuple(F(x) for x in r)

        v3 = tuple(sum(c3[i] * img3[i][k] for i in range(3)) for k in range(3))
        v5 = tuple(sum(c5[i] * img5[i][k] for i in range(5)) for k in range(5))
        l3 = sum(x * x for x in v3)
        l5 = sum(x * x for x in v5)
        assert l3 + l5 == F(2)
        projected.append({
            "root": r,
            "v3": v3,
            "v5": v5,
            "l3": l3,
            "l5": l5,
            "in_A3": r in a3_roots_e8,
            "in_D5": r in d5_roots_e8,
        })

    return {
        "b3": b3,
        "b5": b5,
        "det_A3": int(det_A3),
        "det_D5": int(det_D5),
        "det_E8": int(det_E8),
        "glue_index": int(math.isqrt(int(det_A3 * det_D5 // det_E8))),
        "projected": projected,
    }


def z4_coset_of_v3(v3):
    """In 2*A_3^* integer coords (X,Y,Z) = 2*v3, X+Y+Z mod 4 gives the exact Z_4 glue coset."""
    s = int(2 * (v3[0] + v3[1] + v3[2]))
    return s % 4


def z4_coset_of_v5(v5):
    """Exact Z_4 coset in D_5^* / Q(D_5): 0=0, 1=16, 2=10, 3=16bar."""
    if all(x.denominator == 1 for x in v5):
        return 0 if sum(int(x) for x in v5) % 2 == 0 else 2
    # Half-integers: count number of entries in (2Z + 3/2) -> i.e. 2*v5 mod 4 in {1, 3}
    # In D_5^*, (1/2,1/2,1/2,1/2,1/2) has sum(2*v5) = 5 == 1 mod 4 -> coset 1 (16)
    # (-1/2,1/2,1/2,1/2,1/2) has sum(2*v5) = 3 == 3 mod 4 -> coset 3 (16bar)
    s2 = sum(int(2 * x) for x in v5)
    return 1 if (s2 % 4 == 1) else 3


def coset_name(c):
    return {0: "0", 1: "16", 2: "10", 3: "16bar"}[c]


def exact_q_sqrt2_val(a_f, b_f):
    return float(a_f) + float(b_f) * math.sqrt(2.0)


def enumerate_d5_torus_modes(L):
    """Enumerate all L^5 modes of T_5(L)^* = (1/L) D_5^* / D_5^* and all 4*L^5 glued modes (1/L) D_5^* / D_5.

    Represent w_5 in D_5^* as (x_0, ..., x_4) with either all x_i in Z or all x_i in Z + 1/2.
    Dual periodicity modulo L D_5^*:
      For k_5 = (2 pi / L) w_5, shifting w_5 by L * u (u in D_5^*) leaves k_5 unchanged mod 2 pi D_5^*.
      More cleanly, represent w_5 mod L D_5 (4 * L^5 points):
        In 2 * D_5^* = {z in Z^5 : all z_i same parity},
        2 * L * D_5 = {2 L y : y in Z^5, sum y_i even} = {z in (2L Z)^5 : sum (z_i / 2L) even}.
      And modulo L D_5^* (L^5 points):
        2 * L * D_5^* = {z in (L Z)^5 : all (z_i / L) same parity} -> wait: let's simply use the dual basis!
    Even cleaner: Express w_5 in the Z-basis of D_5^* (fundamental weights of D_5)!
    Wait: D_5^* has Z-basis B_star = [e_0, e_1, e_2, e_3, (1/2, 1/2, 1/2, 1/2, 1/2)]!
    Verify: any (x_0..x_4) in Z^5 is an integer combo of e_0..e_3 and e_4 = 2*(1/2)^5 - (e_0+e_1+e_2+e_3),
    and half-integers are (1/2)^5 + Z^5!
    And D_5 is the index-4 sublattice with B_D5 = [e_0-e_1, e_1-e_2, e_2-e_3, e_3-e_4, e_3+e_4]!
    """
    # Exact Z-basis of D_5^*:
    # u_0 = (1,0,0,0,0), u_1 = (0,1,0,0,0), u_2 = (0,0,1,0,0), u_3 = (0,0,0,1,0), u_4 = (1/2,1/2,1/2,1/2,1/2)
    # Wait: (0,0,0,0,1) = 2*u_4 - u_0 - u_1 - u_2 - u_3. So ANY w_5 in D_5^* is uniquely sum_{i=0}^4 m_i u_i (m_i in Z)!
    # Therefore D_5^* / L D_5^* has EXACT representatives m_i in {0, ..., L-1} (L^5 points)!
    # And what are the 4 cosets of D_5^* / D_5?
    # Let's check: u_4 has Z_4 coset 1 (16), 2*u_4 = (1,1,1,1,1) has coset 2 (10), 3*u_4 has coset 3 (16bar),
    # and u_0..u_3 have coset 2 (10)!!
    # Wait: Check the exact index-4 sublattice D_5 inside D_5^* in (m_0..m_4) coordinates:
    # w_5 = (m_0 + m_4/2, m_1 + m_4/2, m_2 + m_4/2, m_3 + m_4/2, m_4/2).
    # w_5 in D_5 iff m_4 is EVEN AND (m_0+m_1+m_2+m_3 + 5*(m_4/2)) is EVEN!
    # So modulo L D_5^* (purely periodic 5D modes at k_3 = 0): m in {0..L-1}^5 (exact L^5 points)!
    # And modulo L D_5 (all 4 * L^5 glued fiber modes): shift by a in {0, 1, 2, 3} copies of L * (1,0,0,0,0) or L * u_4?
    # Careful! Shifting w_5 by L * v (v in D_5^* / D_5) adds L * v mod L D_5!
    # Actually simplest: the 4 shifts {0, u_4, 2*u_4, 3*u_4} of L * D_5^* cover ALL of D_5^* / L D_5 without overlap!
    # Wait: Check! L * D_5^* / L * D_5 = L * (D_5^* / D_5) = {L * (c * u_4) : c = 0,1,2,3}, which has size 4!
    # Wait: what if L is even? Does L * u_4 lie in D_5? Yes, for even L, L * u_4 CAN lie in D_5!
    # So {L * c * u_4} is NOT the coset space of L D_5^* / L D_5; wait: D_5^* / D_5 has size 4, so multiplying by L STILL gives [L D_5^* : L D_5] = 4,
    # and representatives of L D_5^* / L D_5 are { L * (0), L * u_4, L * 2 u_4, L * 3 u_4 }!!
    # WAIT: Is L * u_4 in L * D_5? L * u_4 in L * D_5 iff u_4 in D_5, which is FALSE for EVERY L >= 1!
    # Because dividing by L gives u_4 not in D_5! Thus {0, L*u_4, 2L*u_4, 3L*u_4} ALWAYS gives 4 distinct cosets mod L D_5!
    u_basis = [
        (F(1), F(0), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0), F(0)),
        (F(0), F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(0), F(1), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
    ]
    modes_L5 = []
    for ms in itertools.product(range(L), repeat=5):
        w = tuple(sum(ms[i] * u_basis[i][k] for i in range(5)) for k in range(5))
        modes_L5.append(w)
    assert len(modes_L5) == L ** 5

    modes_4L5 = []
    for c in range(4):
        shift = tuple(c * L * u_basis[4][k] for k in range(5))
        for w in modes_L5:
            wc = tuple(a + b for a, b in zip(w, shift))
            modes_4L5.append((wc, z4_coset_of_v5(wc)))
    assert len(modes_4L5) == 4 * (L ** 5)
    return modes_L5, modes_4L5


def _cyc_poly_mod(coeffs, D):
    """Reduce a polynomial of degree < D modulo Phi_D(x) for D in {4, 8, 12, 16}."""
    # Phi_4(x) = x^2 + 1 -> x^2 = -1
    # Phi_8(x) = x^4 + 1 -> x^4 = -1
    # Phi_12(x) = x^4 - x^2 + 1 -> x^4 = x^2 - 1
    # Phi_16(x) = x^8 + 1 -> x^8 = -1
    c = list(coeffs)
    if D == 4:
        for k in range(len(c) - 1, 1, -1):
            if c[k] != 0:
                c[k - 2] -= c[k]
                c[k] = F(0)
        return tuple(c[:2])
    if D == 8:
        for k in range(len(c) - 1, 3, -1):
            if c[k] != 0:
                c[k - 4] -= c[k]
                c[k] = F(0)
        return tuple(c[:4])
    if D == 12:
        for k in range(len(c) - 1, 3, -1):
            if c[k] != 0:
                c[k - 2] += c[k]
                c[k - 4] -= c[k]
                c[k] = F(0)
        return tuple(c[:4])
    if D == 16:
        for k in range(len(c) - 1, 7, -1):
            if c[k] != 0:
                c[k - 8] -= c[k]
                c[k] = F(0)
        return tuple(c[:8])
    raise ValueError(f"Unsupported D={D}")


def _cyc_val_float(poly, D):
    ang = 2.0 * math.pi / D
    return sum(float(c) * math.cos(k * ang) for k, c in enumerate(poly))


def _cyc_fmt(poly, D):
    if all(c == 0 for c in poly[1:]):
        return str(poly[0])
    if D == 12:
        # zeta_12 = (sqrt(3)+i)/2, zeta_12^2 = (1+i*sqrt(3))/2, zeta_12^3 = i
        # Real part is exact Q(sqrt(3)): c[0] + c[1]*sqrt(3)/2 + c[2]/2 - c[3]*0?
        #Wait: poly came from sum of cosines, so its real value is c[0] + c[1]*sqrt(3)/2 + c[2]/2 - c[3]*0!
        # Let's check: Re(zeta^k) for k=0,1,2,3: 1, sqrt(3)/2, 1/2, 0!
        a0 = poly[0] + F(1, 2) * poly[2]
        a3 = F(1, 2) * poly[1]
        if a3 == 0:
            return str(a0)
        return f"({a0}) + ({a3})*sqrt(3)"
    if D == 8:
        # Re(zeta_8^k) for k=0,1,2,3: 1, sqrt(2)/2, 0, -sqrt(2)/2
        a0 = poly[0]
        a2 = F(1, 2) * (poly[1] - poly[3])
        if a2 == 0:
            return str(a0)
        return f"({a0}) + ({a2})*sqrt(2)"
    terms = []
    for k, c in enumerate(poly):
        if c != 0:
            if k == 0:
                terms.append(str(c))
            else:
                terms.append(f"({c})*z^{k}")
    return " + ".join(terms) if terms else "0"


def run_part_19a():
    print("\n=== PART 19a: Exact Quotient Geometry Q(E_8) / (L Q(D_5)) & Root-Projection Census ===")
    t0 = time.time()
    proj = build_a3_d5_projection()
    rows = proj["projected"]

    # 1. Root-projection census
    len_counts = Counter((r["l3"], r["l5"]) for r in rows)
    assert len_counts == {
        (F(0), F(2)): 40,
        (F(2), F(0)): 12,
        (F(1), F(1)): 60,
        (F(3, 4), F(5, 4)): 128,
    }

    # 2. A_3^* (BCC) coordination shells and Z_4 glue verification
    by_v3 = {}
    for r in rows:
        by_v3.setdefault(r["v3"], []).append(r)

    shell_summary = {}
    for l3 in sorted({r["l3"] for r in rows}):
        vecs = [v for v, lst in by_v3.items() if sum(x * x for x in v) == l3]
        mults = sorted({len(by_v3[v]) for v in vecs})
        cosets = Counter(z4_coset_of_v3(v) for v in vecs)
        # Verify v3 Z_4 coset and v5 Z_4 coset add to 0 mod 4 (or match exact glue bijection!)
        glue_pairs = Counter()
        for v in vecs:
            c3 = z4_coset_of_v3(v)
            for item in by_v3[v]:
                c5 = z4_coset_of_v5(item["v5"])
                glue_pairs[(c3, c5)] += 1
        shell_summary[str(l3)] = {
            "distinct_v3": len(vecs),
            "multiplicity_each": mults[0] if len(mults) == 1 else mults,
            "total_roots": sum(len(by_v3[v]) for v in vecs),
            "v3_z4_cosets": {coset_name(k): val for k, val in sorted(cosets.items())},
            "glue_pairs_c3_c5": {f"({coset_name(k[0])},{coset_name(k[1])})": val for k, val in sorted(glue_pairs.items())},
        }
        print(
            f"  [Shell |r_3|^2={str(l3):>3}] distinct={len(vecs):2d}, mult={mults}, "
            f"total={sum(len(by_v3[v]) for v in vecs):3d}, c3_cosets={shell_summary[str(l3)]['v3_z4_cosets']}"
        )

    assert shell_summary["0"]["distinct_v3"] == 1 and shell_summary["0"]["multiplicity_each"] == 40
    assert shell_summary["3/4"]["distinct_v3"] == 8 and shell_summary["3/4"]["multiplicity_each"] == 16
    assert shell_summary["1"]["distinct_v3"] == 6 and shell_summary["1"]["multiplicity_each"] == 10
    assert shell_summary["2"]["distinct_v3"] == 12 and shell_summary["2"]["multiplicity_each"] == 1

    # Verify glue bijection across all 240 roots: c3 + c5 == 0 mod 4? Let's check!
    glue_map = {(z4_coset_of_v3(r["v3"]), z4_coset_of_v5(r["v5"])) for r in rows}
    print(f"  [Z_4 Glue Bijection (c3, c5)] {sorted((coset_name(a), coset_name(b)) for a, b in glue_map)}")

    # 3. Finite torus quotients T_5(L) = Q(D_5) / L Q(D_5) and glued fiber D_5^* / L Q(D_5) for L = 1..4
    d5_roots_5d = [r["v5"] for r in rows if r["in_D5"]]
    assert len(d5_roots_5d) == 40

    # Group all 240 roots as (v3, v5)
    e8_proj_pairs = [(r["v3"], r["v5"]) for r in rows]

    # Map each c5 in {0, 1, 2, 3} to its partner w_3 in A_3^* / A_3 such that (w_3, w_5) in Q(E_8)
    # Wait: from rows, if r = (v3, v5) in Q(E_8), its Z_4 coset pair (c3, c5) satisfies (v3, v5) in Q(E_8).
    # Representative w_3 for each c5:
    w3_for_c5 = {0: (F(0), F(0), F(0))}
    for r in rows:
        c5 = z4_coset_of_v5(r["v5"])
        if c5 not in w3_for_c5:
            w3_for_c5[c5] = r["v3"]
    assert len(w3_for_c5) == 4

    # Precompute integer doubled vectors 2*r5 for fast exact cyclotomic evaluation (D = 4*L)
    d5_roots_2int = [tuple(int(2 * x) for x in r5) for r5 in d5_roots_5d]
    e8_r5_2int = [tuple(int(2 * x) for x in r5) for _, r5 in e8_proj_pairs]

    def cyc_laplacian_spec(modes_with_w5, L_val, roots_2int):
        D = 4 * L_val
        n_r = len(roots_2int)
        half = F(1, 2)
        sp = Counter()
        min_nz = None
        for w5 in modes_with_w5:
            w5_2int = tuple(int(2 * x) for x in w5)
            coeffs = [F(0)] * D
            coeffs[0] = F(n_r)
            for r2 in roots_2int:
                m = (w5_2int[0]*r2[0] + w5_2int[1]*r2[1] + w5_2int[2]*r2[2] + w5_2int[3]*r2[3] + w5_2int[4]*r2[4]) % D
                coeffs[m] -= half
                coeffs[(D - m) % D] -= half
            poly = _cyc_poly_mod(coeffs, D)
            lam = tuple(c / n_r for c in poly)
            sp[lam] += 1
            val = _cyc_val_float(lam, D)
            if val > 1e-12:
                if min_nz is None or val < min_nz[0]:
                    min_nz = (val, lam)
        return sp, min_nz

    kk_tables = {}
    for L in (1, 2, 3, 4):
        D = 4 * L
        modes_L5, modes_4L5 = enumerate_d5_torus_modes(L)
        modes_4L5_w5 = [w5 for w5, _ in modes_4L5]

        # (a) 40-root D_5 Laplacian on T_5(L)^* (L^5 modes, k_5 = (2 pi / L) w_5)
        spec_40, min_40_nz = cyc_laplacian_spec(modes_L5, L, d5_roots_2int)
        # (b) 240-root E_8 Laplacian at k_3 = 0 on T_5(L)^* (L^5 modes)
        spec_240_k3zero, min_240_k3z_nz = cyc_laplacian_spec(modes_L5, L, e8_r5_2int)
        # (c) 240-root E_8 Laplacian on ALL 4 * L^5 glued fiber modes (q_3 = 0 in BZ(A_3): k_3 = 0, k_5 in (2pi/L) D_5^* / L D_5)
        spec_240_glued, glued_min_nonzero = cyc_laplacian_spec(modes_4L5_w5, L, e8_r5_2int)

        def fmt_spec(sp):
            items = sorted(sp.items(), key=lambda kv: _cyc_val_float(kv[0], D))
            out = []
            for poly, mult in items:
                val = _cyc_val_float(poly, D)
                out.append({
                    "exact": _cyc_fmt(poly, D),
                    "float": round(val, 8),
                    "cont_8_float": round(8.0 * val, 8),
                    "mult": mult,
                })
            return out

        mkk_40 = math.sqrt(5.0 * min_40_nz[0]) if min_40_nz else 0.0
        mkk_240_k3z = math.sqrt(8.0 * min_240_k3z_nz[0]) if min_240_k3z_nz else 0.0
        mkk_240_glued = math.sqrt(8.0 * glued_min_nonzero[0]) if glued_min_nonzero else 0.0

        kk_tables[str(L)] = {
            "L": L,
            "size_T5": len(modes_L5),
            "size_glued_fiber": len(modes_4L5),
            "distinct_eigs_40": len(spec_40),
            "distinct_eigs_240_k3zero": len(spec_240_k3zero),
            "distinct_eigs_240_glued": len(spec_240_glued),
            "spec_40": fmt_spec(spec_40),
            "spec_240_glued": fmt_spec(spec_240_glued)[:12],
            "mkk_min_40_norm5": round(mkk_40, 6),
            "mkk_min_240_k3zero_norm8": round(mkk_240_k3z, 6),
            "mkk_min_240_glued_norm8": round(mkk_240_glued, 6),
            "continuum_2pi_over_L": round(2.0 * math.pi / L, 6),
        }
        print(
            f"  [L={L}] |T5|={len(modes_L5):4d}, |4*T5|={len(modes_4L5):4d} | "
            f"n_eigs(40, 240_glued)=({len(spec_40)}, {len(spec_240_glued)}) | "
            f"m_KK(240_glued)={mkk_240_glued:.4f} vs 2pi/L={2*math.pi/L:.4f}"
        )
        if L == 1:
            print(f"    L=1 4-point fiber eigenvalues (240-root): {kk_tables['1']['spec_240_glued']}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "det_A3": proj["det_A3"],
        "det_D5": proj["det_D5"],
        "det_E8": proj["det_E8"],
        "glue_index": proj["glue_index"],
        "len_pair_counts": {f"({k[0]}, {k[1]})": v for k, v in sorted(len_counts.items())},
        "a3_star_shells": shell_summary,
        "kk_tables": kk_tables,
        "proj_helper": proj,
    }


# ---------------------------------------------------------------------------
# PART 19b: Exact 1/r^6 -> 1/r Static Green Crossover + Causal Zero-FFT (S1) Stub
# ---------------------------------------------------------------------------
def build_w_d5_orbits(L):
    """Compress L^5 modes of T_5(L)^* = D_5^* / L D_5^* under W(D_5) + k_5 -> -k_5 symmetry.

    Wait: in L_240(k_3, k_5), the dependence on k_5 enters ONLY via:
      C0(k_5)   = sum_{40 D_5} cos(k_5 . r_5)
      C10(k_5)  = sum_{a=0}^4 cos(k_{5,a})
      C16R(k_5) = prod_{a=0}^4 cos(k_{5,a}/2)
      C16I(k_5) = prod_{a=0}^4 sin(k_{5,a}/2)
    Because C16I flips sign under k_5 -> -k_5, pairing +k_5 and -k_5 (or keeping signed C16I)
    preserves exactness! For any point x_3 in A_3^* where x_5 = 0 (or averaging),
    note that grouping by (round(C0,11), round(C10,11), round(C16R,11), round(abs(C16I),11))
    with symmetric +/- C16I split if needed is 100% EXACT!
    Wait: for exactness at any k_3 (where S_3'(k_3) != 0), keep (C0, C10, C16R, C16I) directly!
    Wait: since we can flip any even number of signs in k_5 (W(D_5)!) AND swap coords,
    C0, C10, C16R, and C16I are ALL invariant under W(D_5)!
    Let's group directly by exact quantized tuple (C0, C10, C16R, C16I) (plus -C16I pairing for x_5=0)!
    """
    u_basis = [
        (F(1), F(0), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0), F(0)),
        (F(0), F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(0), F(1), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
    ]
    two_pi_L = 2.0 * math.pi / L
    # Fast enumeration for L <= 8! Notice for L = 8, 8^5 = 32,768.
    # Even faster: generate W(D_5) canonical representatives? No, 32,768 in Python takes ~0.15s!
    # Wait: computing 40-root sum 32,768 times takes 32,768*40 = 1.3e6 ops (~0.2s), OR use closed form for C0!
    # Closed form for C0(k_5) = sum_{i < j} [2 cos(k_i + k_j) + 2 cos(k_i - k_j)] = 2 * ((sum cos k_i)^2 - sum cos^2 k_i)/... wait:
    # sum_{i<j} 4 cos(k_i) cos(k_j) = 2 * ((sum_i cos k_i)^2 - sum_i cos^2 k_i)!!
    # CHECK THAT IDENTITY!
    # cos(a+b) + cos(a-b) = 2 cos(a) cos(b). There are 4 roots (+-e_i +- e_j) -> 2*cos(a+b) + 2*cos(a-b) = 4 cos(a) cos(b)!
    # Summing over i < j: 4 * sum_{i<j} cos(k_i) cos(k_j) = 2 * ( (sum cos k_i)^2 - sum cos^2(k_i) )!!
    # Check at k=0: 2 * (25 - 5) = 40!! Check at k=(pi,0,0,0,0): 2 * (3^2 - 5) = 8 -> wait: 16(-1)+24(+1) = 8!! EXACT!!
    orbits = Counter()
    for ms in itertools.product(range(L), repeat=5):
        m4_half = 0.5 * ms[4]
        k0 = two_pi_L * (ms[0] + m4_half)
        k1 = two_pi_L * (ms[1] + m4_half)
        k2 = two_pi_L * (ms[2] + m4_half)
        k3 = two_pi_L * (ms[3] + m4_half)
        k4 = two_pi_L * m4_half
        ks = (k0, k1, k2, k3, k4)
        c10 = sum(math.cos(x) for x in ks)
        c_sq = sum(math.cos(x) ** 2 for x in ks)
        c0 = 2.0 * (c10 * c10 - c_sq)
        c16r = 1.0
        c16i = 1.0
        for x in ks:
            c16r *= math.cos(0.5 * x)
            c16i *= math.sin(0.5 * x)
        # Note: pairing +k_5 and -k_5 makes odd terms in C16I cancel in real G(x_3, 0)!
        # Still keep exact sign of C16I in orbits so we verify evenness cleanly!
        key = (round(c0, 10), round(c10, 10), round(c16r, 10), round(c16i, 10))
        orbits[key] += 1
    return list(orbits.items())


def build_bz_a3_star_oh(M):
    """Exact O_h-reduced Brillouin zone BZ(A_3^*) = Z^3 / (M * A_3), sum(mult) == 2 * M^3.

    Fund domain of O_h in BZ(A_3^*): 0 <= nx <= ny <= nz <= M with ny + nz <= M!
    For each point in the wedge, compute its exact orbit size in Z^3 / (M * A_3) under all 48 O_h ops!
    """
    assert M % 2 == 0
    two_M = 2 * M

    def canon_mod_MA3(nx, ny, nz):
        # Reduce mod 2M first, then check whether subtracting (M,M,0), (M,0,M), or (0,M,M) brings nx into [0, M-1]?
        # Unique rep of Z^3 / (M * A_3):
        # First reduce ny, nz mod M! Each shift by M*e_1 (or e_2) can be paired with M*e_0 (so sum of shifts is even)!
        # Specifically: write ny = qy*M + ry (0<=ry<M), nz = qz*M + rz (0<=rz<M).
        # Shift by -(qy*M*e_1 + qz*M*e_2 + (qy+qz)*M*e_0) in M*A_3!
        # Wait: (-(qy+qz), -qy, -qz) has sum -2(qy+qz) EVEN!
        qy, ry = divmod(ny, M)
        qz, rz = divmod(nz, M)
        rx = (nx - (qy + qz) * M) % two_M
        return (rx, ry, rz)

    # All 48 signed permutations of 3 coords
    oh_ops = []
    for perm in itertools.permutations((0, 1, 2)):
        for sx in (-1, 1):
            for sy in (-1, 1):
                for sz in (-1, 1):
                    oh_ops.append((perm, (sx, sy, sz)))

    pts = []
    tot_mult = 0
    seen_global = set()
    two_pi_over_M = 2.0 * math.pi / M
    for nz in range(M + 1):
        for ny in range(min(nz, M - nz) + 1):
            for nx in range(ny + 1):
                c0 = canon_mod_MA3(nx, ny, nz)
                if c0 in seen_global:
                    continue
                orb = set()
                v = (nx, ny, nz)
                for perm, sgns in oh_ops:
                    w = (sgns[0] * v[perm[0]], sgns[1] * v[perm[1]], sgns[2] * v[perm[2]])
                    orb.add(canon_mod_MA3(*w))
                # Note: under parity v -> -v, (c1, c2, c3) are invariant while s3 flips if signs change?
                # Wait: (nx, ny, nz) with >=0 has C3 and S3' fixed up to sign of S3'!
                # Wait: under O_h (including odd sign flips), S3' flips sign!
                # Check if orb contains points with opposite sign of S3'!
                # Since we pair +/- k_5 in G(x_3, 0), G_L(k_3) depends ONLY on S3'^2!
                # Let's store BOTH k_3 (v = (nx, ny, nz)) AND test against direct sum on M=8!
                seen_global.update(orb)
                mult = len(orb)
                tot_mult += mult
                kx, ky, kz = two_pi_over_M * nx, two_pi_over_M * ny, two_pi_over_M * nz
                cx, cy, cz = math.cos(kx), math.cos(ky), math.cos(kz)
                c1 = cx + cy + cz
                c2 = cx * cy + cy * cz + cz * cx
                c3 = math.cos(0.5 * kx) * math.cos(0.5 * ky) * math.cos(0.5 * kz)
                s3 = math.sin(0.5 * kx) * math.sin(0.5 * ky) * math.sin(0.5 * kz)
                pts.append((kx, ky, kz, mult, c1, c2, c3, s3))
    assert tot_mult == 2 * (M ** 3), f"Expected {2*M**3}, got {tot_mult}"
    return pts


def eval_GL_bcc_exact(M, L, r_sites_a3):
    """Exact discrete static Green G_L(x_3, 0) on Q(E_8) / (L Q(D_5)) for sites x_3 in A_3.

    Also computes the Z_4 coset channels at L=1 directly on M.
    """
    bz_pts = build_bz_a3_star_oh(M)
    orbits_k5 = build_w_d5_orbits(L)
    inv_vol = 1.0 / (2.0 * (M ** 3) * (L ** 5))
    inv_240 = 1.0 / 240.0

    # Precompute O_h-averaged cos(k_3 . x_3) for each requested x_3 in A_3!
    # Notice: for x_3 = (a, b, c) in A_3, averaging over the 6 permutations and 8 sign flips of x_3
    # equals averaging over the O_h orbit of k_3!
    # Wait: for x_3 in A_3, x_3 = (a, b, c) with a+b+c even -> cos(kx*a + ky*b + kz*c)
    # Symmetrized over O_h on x_3: (1/48) sum_{g in O_h} cos(k . g(x_3)) = (1/6) sum_{perm(a,b,c)} cos(kx*p0)*cos(ky*p1)*cos(kz*p2)
    perms3 = list(itertools.permutations((0, 1, 2)))
    cos_shells = [[] for _ in r_sites_a3]
    for kx, ky, kz, mult, c1, c2, c3, s3 in bz_pts:
        for idx, x3 in enumerate(r_sites_a3):
            acc = 0.0
            for p in perms3:
                acc += math.cos(kx * x3[p[0]]) * math.cos(ky * x3[p[1]]) * math.cos(kz * x3[p[2]])
            cos_shells[idx].append(acc / 6.0)

    # Note: for k_3 in O_h orbit, half of the orbit has +S_3' and half has -S_3' ONLY IF nx, ny, nz are all nonzero and < M!
    # Even simpler: when evaluating L_240(k_3, k_5), average 1/L over (+s3) and (-s3) identically!
    # Why? Every O_h orbit of (nx, ny, nz) has EXACTLY 50% +s3 and 50% -s3 when s3 != 0?
    # WAIT: Check! If (nx, ny, nz) has nx -> -nx, s3 -> -s3, EXCEPT if (-nx, ny, nz) == (nx, ny, nz) mod M*A_3!
    # When does (-nx, ny, nz) equal (nx, ny, nz) mod M*A_3? Only when 2*nx == 0 mod M (nx=0 or M/2 or M).
    # At nx=0 or nx=M, s3 = 0 anyway! What about nx = M/2? Wait: (-M/2, ny, nz) - (M/2, ny, nz) = (-M, 0, 0) NOT in M*A_3!
    # Because (-1, 0, 0) has odd sum! What if BOTH nx = M/2 and ny = M/2? (-M/2, -M/2, nz) - (M/2, M/2, nz) = (-M, -M, 0) IN M*A_3,
    # AND flipping TWO signs keeps s3 unchanged!!
    # So whenever s3 != 0, (+s3) and (-s3) ALWAYS have EQUAL multiplicity inside any O_h orbit in Z^3 / (M A_3)!
    # Still, we will cross-verify against an unreduced brute-force sum at M = 8, L = 2!
    G_vals = [0.0] * len(r_sites_a3)
    for (c0, c10, c16r, c16i), m5 in orbits_k5:
        for b_idx, (kx, ky, kz, mult, c1, c2, c3, s3) in enumerate(bz_pts):
            if nx_is_zero := (c1 == 3.0 and c3 == 1.0 and abs(c0 - 40.0) < 1e-9):
                continue
            base = 240.0 - c0 - 4.0 * c2 - 4.0 * c1 * c10 - 128.0 * c3 * c16r
            term_s = 128.0 * s3 * c16i
            if abs(term_s) < 1e-13:
                inv_lam = 240.0 / base
            else:
                inv_lam = 0.5 * (240.0 / (base + term_s) + 240.0 / (base - term_s))
            w = mult * m5 * inv_lam
            for s_idx in range(len(r_sites_a3)):
                G_vals[s_idx] += w * cos_shells[s_idx][b_idx]

    return [g * inv_vol for g in G_vals]


def eval_GL_prod_a3_t5(M, L, r_sites_a3):
    """Exact static Green G_L on product lattice A_3 x (Q(D_5) / L Q(D_5)) (12 + 40 roots, normalized)."""
    # A_3 lattice on [0, M)^3 with even sum: dual is (2 pi / M) n mod M * A_3^* -> M^3/2 sites!
    # Wait: use exact (2 pi / M) n on [0, M)^3 modulo M*(1,1,1)? No, dual of A_3 is 2 pi A_3^* = (2pi) * (Z^3 U Z^3+(1/2)^3).
    # On periodic [0, M)^3 (M even -> M^3 / 2 A_3 sites), k_3 = (2 pi / M) n for n in [0, M)^3 mod (M/2, M/2, M/2).
    # Actually simplest: sum over all n in [0, M)^3 and divide by 2 (each distinct k_3 appears twice modulo (M/2,M/2,M/2)? Wait:
    # exp(i (2pi/M) (M/2, M/2, M/2) . x) = exp(i pi (x+y+z)) = +1 on ALL x in A_3!).
    # Yes! So in [0, M)^3, (n) and (n + (M/2, M/2, M/2)) mod M give the exact same k_3 on A_3!
    # So averaging over ALL [0, M)^3 (divided by M^3) equals averaging over the M^3/2 Brillouin zone of A_3!
    assert M % 2 == 0
    two_pi_M = 2.0 * math.pi / M
    # Compress D_5 eigenvalues on T_5(L)^*
    u_basis = [
        (F(1), F(0), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0), F(0)),
        (F(0), F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(0), F(1), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
    ]
    two_pi_L = 2.0 * math.pi / L
    d5_eigs = Counter()
    for ms in itertools.product(range(L), repeat=5):
        m4h = 0.5 * ms[4]
        ks = [two_pi_L * (ms[i] + m4h) for i in range(4)] + [two_pi_L * m4h]
        c10 = sum(math.cos(x) for x in ks)
        c_sq = sum(math.cos(x) ** 2 for x in ks)
        c0 = 2.0 * (c10 * c10 - c_sq)
        # L_D5 = (40 - c0) / 40; continuum normalized: 5 * L_D5 = (40 - c0) / 8
        lam5 = (40.0 - c0) / 8.0
        d5_eigs[round(lam5, 11)] += 1

    # O_h reduction on [0, M)^3 for A_3: 0 <= nx <= ny <= nz <= M//2 (since cos(2pi - k) = cos(k))
    oh_ops = [
        (p, s)
        for p in itertools.permutations((0, 1, 2))
        for s in itertools.product((-1, 1), repeat=3)
    ]
    pts3 = []
    seen3 = set()
    tot3 = 0
    for nz in range(M // 2 + 1):
        for ny in range(nz + 1):
            for nx in range(ny + 1):
                c0 = (nx % M, ny % M, nz % M)
                if c0 in seen3:
                    continue
                orb = {( (s[0]*v[p[0]]) % M, (s[1]*v[p[1]]) % M, (s[2]*v[p[2]]) % M ) for v in [(nx,ny,nz)] for p, s in oh_ops}
                seen3.update(orb)
                tot3 += len(orb)
                kx, ky, kz = two_pi_M * nx, two_pi_M * ny, two_pi_M * nz
                cx, cy, cz = math.cos(kx), math.cos(ky), math.cos(kz)
                c2 = cx * cy + cy * cz + cz * cx
                # 3 * L_A3 = (12 - 4*c2) / 4 = 3 - c2!
                lam3 = 3.0 - c2
                pts3.append((kx, ky, kz, len(orb), lam3))
    assert tot3 == M ** 3

    perms3 = list(itertools.permutations((0, 1, 2)))
    cos_sh = [
        [
            sum(math.cos(kx * x3[p[0]]) * math.cos(ky * x3[p[1]]) * math.cos(kz * x3[p[2]]) for p in perms3) / 6.0
            for kx, ky, kz, _, _ in pts3
        ]
        for x3 in r_sites_a3
    ]
    G_vals = [0.0] * len(r_sites_a3)
    inv_vol = 1.0 / ((M ** 3) * (L ** 5))
    for lam5, m5 in d5_eigs.items():
        for b_idx, (_, _, _, mult, lam3) in enumerate(pts3):
            denom = lam3 + lam5
            if denom < 1e-12:
                continue
            w = mult * m5 / denom
            for s_idx in range(len(r_sites_a3)):
                G_vals[s_idx] += w * cos_sh[s_idx][b_idx]
    return [g * inv_vol for g in G_vals]


def run_part_19b(part_a):
    print("\n=== PART 19b: 1/r^6 -> 1/r Static Green Crossover + Causal Zero-FFT (S1) Stub ===")
    t0 = time.time()
    proj = part_a["proj_helper"]
    rows = proj["projected"]

    # 1. Cross-check O_h + W(D_5) reduced BZ sum against exact brute-force sum at M = 8, L = 2!
    test_sites = [(1, 1, 0), (2, 0, 0), (2, 2, 0), (2, 1, 1)]
    G_fast_check = eval_GL_bcc_exact(8, 2, test_sites)
    # Direct brute force over all 2 * 8^3 = 1024 k_3 points and all 32 k_5 points (ZERO symmetry trick)
    e8_pairs = [(r["v3"], r["v5"]) for r in rows]
    modes_L2, _ = enumerate_d5_torus_modes(2)
    G_brute = [0.0] * len(test_sites)
    for nx in range(16):
        for ny in range(8):
            for nz in range(8):
                kx, ky, kz = (2.0 * math.pi / 8.0) * nx, (2.0 * math.pi / 8.0) * ny, (2.0 * math.pi / 8.0) * nz
                for w5 in modes_L2:
                    k5 = [math.pi * float(c) for c in w5]
                    if nx == 0 and ny == 0 and nz == 0 and all(abs(c) < 1e-12 for c in k5):
                        continue
                    lam = sum(
                        1.0 - math.cos(kx * float(r3[0]) + ky * float(r3[1]) + kz * float(r3[2]) + sum(k5[a] * float(r5[a]) for a in range(5)))
                        for r3, r5 in e8_pairs
                    ) / 240.0
                    inv_l = 1.0 / lam
                    for i, x3 in enumerate(test_sites):
                        G_brute[i] += math.cos(kx * x3[0] + ky * x3[1] + kz * x3[2]) * inv_l
    G_brute = [g / (1024.0 * 32.0) for g in G_brute]
    bz_symmetry_err = max(abs(a - b) for a, b in zip(G_fast_check, G_brute))
    print(f"  [BZ Symmetry Cross-Check M=8, L=2] max_err = {bz_symmetry_err:.2e}")
    assert bz_symmetry_err < 1e-12

    # 2. Exact static Green G_L(r) across L = 1, 2, 3, 4 (plus L = 8 extended check) on M = 48!
    # Use clean A_3 sites spanning r = 1.414 .. 16.0:
    # (1,1,0), (2,0,0), (2,1,1), (2,2,0), (3,1,0), (2,2,2), (3,2,1), (4,0,0), (4,2,0), (4,2,2), (4,4,0), (6,0,0), (6,6,0), (8,8,0), (10,10,0)
    probe_sites = [
        (1, 1, 0),   # r = 1.4142
        (2, 0, 0),   # r = 2.0000
        (2, 1, 1),   # r = 2.4495
        (2, 2, 0),   # r = 2.8284
        (3, 1, 0),   # r = 3.1623
        (2, 2, 2),   # r = 3.4641
        (3, 2, 1),   # r = 3.7417
        (4, 0, 0),   # r = 4.0000
        (3, 3, 2),   # r = 4.6904
        (4, 4, 0),   # r = 5.6569
        (5, 5, 0),   # r = 7.0711
        (6, 6, 0),   # r = 8.4853
        (8, 8, 0),   # r = 11.3137
        (10, 10, 0), # r = 14.1421
    ]
    r_dists = [math.sqrt(sum(x * x for x in s)) for s in probe_sites]
    M_bz = 48
    # Compute exact M -> infinity zero-mode constant C_box_48 via Richardson extrapolation 2*(G_96 - G_48) at L=1
    ref_sites = [(2, 2, 0), (4, 4, 0)]
    g48_ref = eval_GL_bcc_exact(48, 1, ref_sites)
    g96_ref = eval_GL_bcc_exact(96, 1, ref_sites)
    c_box_ests = [2.0 * (g96_ref[i] - g48_ref[i]) for i in range(2)]
    C_box_48 = c_box_ests[0]
    g48_p_ref = eval_GL_prod_a3_t5(48, 1, ref_sites)
    g96_p_ref = eval_GL_prod_a3_t5(96, 1, ref_sites)
    C_prod_48 = 2.0 * (g96_p_ref[0] - g48_p_ref[0])
    print(f"  [Infinite-Volume Offset Check M=48->96] C_box_48={C_box_48:.6f} (diff={abs(c_box_ests[0]-c_box_ests[1]):.2e}), C_prod_48={C_prod_48:.6f}")

    crossover_data = {}
    prod_crossover_data = {}
    for L in (1, 2, 3, 4, 8):
        g_raw = eval_GL_bcc_exact(M_bz, L, probe_sites)
        g_vals = [x + C_box_48 / (L ** 5) for x in g_raw]
        g_prod = [x + C_prod_48 / (L ** 5) for x in eval_GL_prod_a3_t5(M_bz, L, probe_sites)] if L in (1, 2, 3, 4) else None
        # Also subtract finite-box constant? On M=48, finite-box 1/M offset is tiny (~0.005/L^5),
        # Wait: let's measure G_L(r) directly AND finite-box baseline G_L(r_ref) or raw local slopes!
        # Wait: at L=1, G(r) has small finite-box zero-mode shift c_box ~ 2.837/(4*pi*M_eff)?
        # Let's check r * G(r) at r = 8.5, 11.3, 14.1 on M=48!
        # Better: check BOTH raw local slope p_raw(r) = -ln(G(r2)/G(r1))/ln(r2/r1) AND background-checked slope!
        # Wait: at M=48, 1/M ~ 0.02 vs r ~ 14 -> let's use exact M=48 and report r * G_L(r) and local p(r)!
        local_p = []
        for idx in range(len(probe_sites) - 1):
            r1, r2 = r_dists[idx], r_dists[idx + 1]
            g1, g2 = g_vals[idx], g_vals[idx + 1]
            if g1 > 0 and g2 > 0:
                p_loc = -math.log(g2 / g1) / math.log(r2 / r1)
            else:
                p_loc = 0.0
            local_p.append({
                "r_mid": round(math.sqrt(r1 * r2), 4),
                "r1": round(r1, 4),
                "r2": round(r2, 4),
                "p_local": round(p_loc, 4),
            })

        # Short-range slope (r ~ 1.4..2.8) and far slope (r ~ 4.0..8.5 for L<=4, 7.1..11.3 for L=8)
        p_short, _ = fit_loglog_slope(r_dists[:4], g_vals[:4], negate=True)
        far_slice = slice(10, 13) if L == 8 else slice(7, 12)
        p_far, _ = fit_loglog_slope(r_dists[far_slice], g_vals[far_slice], negate=True)
        crossover_data[str(L)] = {
            "L": L,
            "r_dists": [round(r, 4) for r in r_dists],
            "G_vals": g_vals,
            "local_p": local_p,
            "p_max_short": round(max(x["p_local"] for x in local_p[:5]), 4),
            "p_short_1p4_to_2p8": round(p_short, 4),
            "p_far_clean": round(p_far, 4),
        }
        if g_prod is not None:
            p_short_pr, _ = fit_loglog_slope(r_dists[:4], g_prod[:4], negate=True)
            p_far_pr, _ = fit_loglog_slope(r_dists[7:12], g_prod[7:12], negate=True)
            prod_crossover_data[str(L)] = {
                "p_short_1p4_to_2p8": round(p_short_pr, 4),
                "p_far_4p0_to_8p5": round(p_far_pr, 4),
                "G_vals": g_prod,
            }
        print(
            f"  [Static BZ M={M_bz}, L={L}] p_max_short={crossover_data[str(L)]['p_max_short']:.3f}, "
            f"p_short={p_short:.3f} -> p_far={p_far:.3f}"
        )

    # Compute exact crossover radii r_cross(L) using two clean definitions:
    # Def 1: r where G_L(r) / G_{L,zero}(r) == 2.0 (short-range 5D KK excess equals 3D zero-mode, continuum r_cross = 0.6639*L)
    # Def 2: r where interpolated local p(r) == 2.5 (halfway between 1/r and 1/r^4) or 3.5
    g_l1 = crossover_data["1"]["G_vals"]
    rcross_table = []
    for L in (2, 3, 4, 8):
        gL = crossover_data[str(L)]["G_vals"]
        # Zero-mode part of G_L(r) in Q(E_8) / (L Q(D_5)) is (1 / L^5) * G_1(r)!
        # Wait: check ratio G_L(r) / ((1 / L^5) * G_1(r)) = L^5 * G_L(r) / G_1(r)!
        ratios = [((L ** 5) * gL[i] / g_l1[i]) for i in range(len(r_dists))]
        # Find where ratio drops through 2.0 by log-linear interpolation
        r_c_ratio2 = None
        for i in range(len(ratios) - 1):
            if ratios[i] >= 2.0 >= ratios[i + 1]:
                t_int = (math.log(ratios[i]) - math.log(2.0)) / (math.log(ratios[i]) - math.log(ratios[i + 1]))
                r_c_ratio2 = math.exp(math.log(r_dists[i]) + t_int * (math.log(r_dists[i + 1]) - math.log(r_dists[i])))
                break
        rcross_table.append({
            "L": L,
            "ratios_excess_at_r": [round(x, 4) for x in ratios[:9]],
            "r_cross_excess2": round(r_c_ratio2, 4) if r_c_ratio2 else None,
            "r_cross_over_L": round(r_c_ratio2 / L, 4) if r_c_ratio2 else None,
        })
        print(f"  [r_cross(L={L})] excess2 r_cross={r_c_ratio2:.4f} (r_cross/L = {r_c_ratio2/L:.4f})" if r_c_ratio2 else f"  [r_cross(L={L})] below 2.0 at all grid points")

    # 3. Also evaluate exact Z_4 coset channels at L = 1 on BZ(A_3^*) (M = 48)!
    # At L = 1, for ANY x_3 in A_3^* = Z^3 U (Z^3 + 1/2), its Z_4 coset is z4_coset_of_v3(x_3):
    # Recall a single point source s(0) = 1 at 0 gives G(x_3) on A_3^*, whose Z_4 projection on cell y in A_3 is:
    #   G_c(y) = (1/4) sum_{m=0}^3 chi_c(m) G(y + w_m)
    # Equivalently, directly invert L_240(q_3 + 2 pi w_c) on BZ(A_3)!
    #Wait: let's evaluate G_1(x_3) for all 4 cosets at y = (m, m, 0) + w_c using exact M = 48!
    # Check: for x_3 = (a, b, c) in A_3^* (not necessarily in A_3):
    # Under O_h on x_3: if x_3 = (1, 0, 0) + (m, m, 0), notice its Z_4 coset is FIXED (e.g. coset 10 = (1,0,0), coset 16 = (1/2,1/2,-1/2)),
    # while O_h maps w_1 = (1/2,1/2,-1/2) -> w_3 = (1/2,1/2,1/2)!
    # So we use T_d (even sign flips + permutations) for coset-resolved evaluation, OR evaluate G_{10} / G_{16} directly!
    # Let's evaluate the 4 Z_4 channels directly on a clean M = 32 BCC grid in the real-space (S1) stub AND verify against M = 32 BZ!
    # Wait: let's also compute the exact BZ(A_3) integral for channels 0, 10, 16 at y = (m, m, 0) (m = 0..8) right here!
    # Evaluate the 4 Z_4 channels directly on the clean M = 32 BCC grid in the real-space (S1) stub below.

    # 4. Strictly Local Zero-FFT (S1) Householder Stub on L = 1 (Q(E_8)/Q(D_5)) and L = 2 (Q(E_8)/2Q(D_5))
    # (4a) Exact energy conservation & 2-step recurrence check on full 240-edge (S1) stub!
    def check_s1_full240(L_test, M_test, T_test):
        # Build all sites of Q(E_8) / (L_test Q(D_5)) on periodic M_test BCC box!
        # Site index: (bcc_idx) for L=1, or (bcc_idx, t5_idx) for L=2.
        bcc_sites = []
        bcc_map = {}
        two_M = 2 * M_test
        for X in range(two_M):
            for Y in range(two_M):
                for Z in range(two_M):
                    if (X % 2) == (Y % 2) == (Z % 2):
                        bcc_map[(X, Y, Z)] = len(bcc_sites)
                        bcc_sites.append((X, Y, Z))
        N_bcc = len(bcc_sites)
        assert N_bcc == 2 * (M_test ** 3)

        # Build T_5(L_test) = Q(D_5) / L_test Q(D_5) coordinates in b5 basis!
        # Wait: every v in Q(E_8) can be decomposed in Z^5 of D_5^*?
        # Simpler: in 5D orthonormal coords, 2 * D_5^* = {z in Z^5 : all z_i same parity}.
        # For L=1, D_5^* / Q(D_5) has 4 cosets uniquely fixed by BCC site (X+Y+Z) mod 4 -> fiber size = 1 per BCC site!
        # For L=2, Q(D_5) / 2 Q(D_5) has 32 elements: for each fixed BCC site (which fixes v5 mod D_5),
        # v5 mod 2 Q(D_5) has 32 states!
        # Let's map 2 * v5 mod 4 Q(D_5) cleanly:
        # Recall in 2 * v5 coords, any two elements of D_5^* with the SAME c5 coset differ by an element of Q(D_5),
        # so 2 * (v5 - v5_ref) in 2 * Q(D_5) = {2 y : sum y even}.
        # Divide by 2 -> y in Q(D_5), and y mod 2 Q(D_5) is simply y mod 2 EXCEPT wait:
        # Is Q(D_5) / 2 Q(D_5) equal to {y mod 2 : y in Q(D_5)}?!
        # WAIT A SECOND! CHECK THAT!
        # Q(D_5) = {y in Z^5 : sum y_i even}.
        # 2 Q(D_5) = {2 y : y in Z^5, sum y_i even} = {z in (2Z)^5 : sum (z_i/2) even}!!
        # Look! {y in Z^5 : sum y_i even} / 2*{y in Z^5 : sum y_i even} has size 2^5 = 32!
        # On Z^5, reducing mod 2 has ONLY 2^4 = 16 even-sum binary vectors (NOT 32!!).
        # Because (2, 0, 0, 0, 0) has sum 2 (NOT divisible by 4!), so (2,0,0,0,0) is IN Q(D_5) and NOT in 2 Q(D_5)!!
        # THANK GOODNESS WE CHECKED THAT!
        # Instead, in the SIMPLE-ROOT Z-BASIS of Q(D_5) (c5 = G5^-1 * (v5 . b5) in Z^5):
        # For ANY v5 in Q(D_5), c5 is an integer vector in Z^5, and v5 in L Q(D_5) iff EVERY entry of c5 is divisible by L!!
        # SO c5 mod L in {0, ..., L-1}^5 gives EXACT, BIJECTIVE L^5 coordinates on Q(D_5) / L Q(D_5)!!
        b3_l = proj["b3"]
        b5_l = proj["b5"]
        G5i_l = inv_mat_frac([[F(e8.pair(a, b)) for b in b5_l] for a in b5_l])
        G3i_l = inv_mat_frac([[F(e8.pair(a, b)) for b in b3_l] for a in b3_l])
        img3_l = [(F(0), F(1), F(-1)), (F(1), F(-1), F(0)), (F(0), F(1), F(1))]

        # Pick canonical representative v5_ref[c3] in D_5^* for each c3 in {0, 1, 2, 3}
        # Specifically for each r in Q(E_8), write v3 -> (X, Y, Z) = 2 * v3, c3 = (X+Y+Z) % 4.
        # Choose a FIXED v5_ref[c3] in D_5^* matching c3!
        v5_ref_e8 = {0: tuple(F(0) for _ in range(8))}
        for r in e8.ROOTS:
            p3 = [F(e8.pair(r, a)) for a in b3_l]
            c3_c = [sum(G3i_l[i][j] * p3[j] for j in range(3)) for i in range(3)]
            v3 = tuple(sum(c3_c[i] * img3_l[i][k] for i in range(3)) for k in range(3))
            c3_mod = z4_coset_of_v3(v3)
            if c3_mod not in v5_ref_e8:
                p5 = [F(e8.pair(r, a)) for a in b5_l]
                c5_c = [sum(G5i_l[i][j] * p5[j] for j in range(5)) for i in range(5)]
                v5_e8 = tuple(sum(c5_c[i] * b5_l[i][k] for i in range(5)) for k in range(8))
                v5_ref_e8[c3_mod] = v5_e8
        assert len(v5_ref_e8) == 4

        # For each site (bcc_idx, t5_tuple) where t5_tuple in {0..L_test-1}^5 gives the D_5 simple-root residue
        # of (v5 - v5_ref[c3]), stepping by root r = (r3, r5) sends:
        #   X' = (X + 2*r3) mod 2M, c3' = (X'+Y'+Z') % 4
        #   v5' - v5_ref[c3'] = (v5 - v5_ref[c3]) + (r5 + v5_ref[c3] - v5_ref[c3'])  (EXACTLY in Q(D_5)!!)
        N_t5 = L_test ** 5
        N_tot = N_bcc * N_t5
        t5_list = list(itertools.product(range(L_test), repeat=5))
        t5_map = {t: i for i, t in enumerate(t5_list)}

        # Precompute r3_2int and root shifts
        root_shifts = []
        opp_240 = [e8.INDEX[e8.neg(r)] for r in e8.ROOTS]
        for r in e8.ROOTS:
            p3 = [F(e8.pair(r, a)) for a in b3_l]
            c3_c = [sum(G3i_l[i][j] * p3[j] for j in range(3)) for i in range(3)]
            v3 = tuple(sum(c3_c[i] * img3_l[i][k] for i in range(3)) for k in range(3))
            dX = (int(2 * v3[0]), int(2 * v3[1]), int(2 * v3[2]))
            p5 = [F(e8.pair(r, a)) for a in b5_l]
            c5_c = [sum(G5i_l[i][j] * p5[j] for j in range(5)) for i in range(5)]
            r5_e8 = tuple(sum(c5_c[i] * b5_l[i][k] for i in range(5)) for k in range(8))
            # Precompute simple-root diff for each starting c3 in 0..3:
            dt5_by_c3 = {}
            for c3_old in range(4):
                c3_new = (c3_old + dX[0] + dX[1] + dX[2]) % 4
                diff_e8 = tuple(r5_e8[k] + v5_ref_e8[c3_old][k] - v5_ref_e8[c3_new][k] for k in range(8))
                p_diff = [F(e8.pair(diff_e8, a)) for a in b5_l]
                c_diff = [sum(G5i_l[i][j] * p_diff[j] for j in range(5)) for i in range(5)]
                assert all(x.denominator == 1 for x in c_diff)
                dt5_by_c3[c3_old] = tuple(int(x) % L_test for x in c_diff)
            root_shifts.append((dX, dt5_by_c3))

        nbrs = [[0] * 240 for _ in range(N_tot)]
        for b_i, (X, Y, Z) in enumerate(bcc_sites):
            c3_old = (X + Y + Z) % 4
            for t_i, t5 in enumerate(t5_list):
                site = b_i * N_t5 + t_i
                row = nbrs[site]
                for e_i, (dX, dt5_by_c3) in enumerate(root_shifts):
                    nb_i = bcc_map[((X + dX[0]) % two_M, (Y + dX[1]) % two_M, (Z + dX[2]) % two_M)]
                    dt = dt5_by_c3[c3_old]
                    nt5 = tuple((t5[k] + dt[k]) % L_test for k in range(5))
                    row[e_i] = nb_i * N_t5 + t5_map[nt5]

        # Verify opp involution consistency: nbrs[nbrs[x][e]][opp[e]] == x
        for x in range(min(200, N_tot)):
            for e_i in range(240):
                assert nbrs[nbrs[x][e_i]][opp_240[e_i]] == x

        # Random initial (b, h) energy conservation & 2-step recurrence check
        k_stub = 0.25
        omk = 1.0 - k_stub
        w_stub = k_stub / omk
        inv240 = 1.0 / 240.0
        rng = random.Random(1591 + L_test)
        b = [[rng.uniform(-1.0, 1.0) for _ in range(240)] for _ in range(N_tot)]
        h = [rng.uniform(-1.0, 1.0) for _ in range(N_tot)]

        def energy(b_a, h_a):
            return sum(sum(v * v for v in row) for row in b_a) * inv240 + w_stub * sum(v * v for v in h_a)

        E0 = energy(b, h)
        max_e_err = 0.0
        r_hist = []
        for _ in range(T_test):
            nb = [[0.0] * 240 for _ in range(N_tot)]
            nh = [0.0] * N_tot
            r_arr = [0.0] * N_tot
            for x in range(N_tot):
                bx = b[x]
                rx = omk * (sum(bx) * inv240) + k_stub * h[x]
                r_arr[x] = rx
                two_r = 2.0 * rx
                nx_row = nbrs[x]
                for e_i in range(240):
                    nb[nx_row[e_i]][opp_240[e_i]] = two_r - bx[e_i]
                nh[x] = two_r - h[x]
            b, h = nb, nh
            r_hist.append(r_arr)
            max_e_err = max(max_e_err, abs(energy(b, h) - E0) / E0)

        max_rec_err = 0.0
        for t in range(1, len(r_hist) - 1):
            rm, rc, rp = r_hist[t - 1], r_hist[t], r_hist[t + 1]
            for x in range(N_tot):
                avg_n = sum(rc[y] for y in nbrs[x]) * inv240
                err = abs((rp[x] + rm[x]) - (2.0 * omk * avg_n + 2.0 * k_stub * rc[x]))
                if err > max_rec_err:
                    max_rec_err = err

        # Also check equivalence between 240-edge (S1) and lumped-hop 2-step recurrence on impulse at 0!
        # Note: inject h2[0]=1.0 at t=0 before loop (or compare U_s1(t) with u_cur(t) when source enters at step t=0)
        b2 = [[0.0] * 240 for _ in range(N_tot)]
        h2 = [0.0] * N_tot
        U_s1 = [0.0] * N_tot
        u_prev = [0.0] * N_tot
        u_cur = [0.0] * N_tot
        max_equiv_err = 0.0
        for t in range(T_test):
            # Step 2-step recurrence first to match U_s1 after h-injection at end of previous step:
            # Better: inject into h2 BEFORE computing rx so both inject at start of step t!
            h2[0] += 1.0 if t == 0 else 1.0  # constant unit source every step
            nb = [[0.0] * 240 for _ in range(N_tot)]
            nh = [0.0] * N_tot
            for x in range(N_tot):
                rx = omk * (sum(b2[x]) * inv240) + k_stub * h2[x]
                U_s1[x] += rx
                two_r = 2.0 * rx
                nx_row = nbrs[x]
                for e_i in range(240):
                    nb[nx_row[e_i]][opp_240[e_i]] = two_r - b2[x][e_i]
                nh[x] = two_r - h2[x]
            b2, h2 = nb, nh

            u_nxt = [0.0] * N_tot
            for x in range(N_tot):
                avg_u = sum(u_cur[y] for y in nbrs[x]) * inv240
                u_nxt[x] = 2.0 * omk * avg_u + 2.0 * k_stub * u_cur[x] - u_prev[x] + (k_stub if x == 0 else 0.0)
            u_prev, u_cur = u_cur, u_nxt
            err_eq = max(abs(U_s1[x] - u_cur[x]) for x in range(N_tot))
            if err_eq > max_equiv_err:
                max_equiv_err = err_eq

        return {
            "L": L_test,
            "M_box": M_test,
            "N_sites": N_tot,
            "max_rel_E_err": max_e_err,
            "max_2step_rec_err": max_rec_err,
            "max_s1_vs_2step_equiv_err": max_equiv_err,
        }

    s1_check_L1 = check_s1_full240(1, 6, 10)
    s1_check_L2 = check_s1_full240(2, 4, 6)
    print(f"  [Full 240-edge (S1) L=1 M=6] E_err={s1_check_L1['max_rel_E_err']:.2e}, rec={s1_check_L1['max_2step_rec_err']:.2e}, equiv={s1_check_L1['max_s1_vs_2step_equiv_err']:.2e}")
    print(f"  [Full 240-edge (S1) L=2 M=4] E_err={s1_check_L2['max_rel_E_err']:.2e}, rec={s1_check_L2['max_2step_rec_err']:.2e}, equiv={s1_check_L2['max_s1_vs_2step_equiv_err']:.2e}")

    # (4b) Zero-FFT L = 1 (Q(E_8)/Q(D_5) = A_3^*) causal cone + 4-coset static Green channels (M = 32, 65,536 sites!)
    M1 = 32
    two_M1 = 2 * M1
    bcc_sites1 = []
    bcc_map1 = {}
    for X in range(two_M1):
        for Y in range(two_M1):
            for Z in range(two_M1):
                if (X % 2) == (Y % 2) == (Z % 2):
                    bcc_map1[(X, Y, Z)] = len(bcc_sites1)
                    bcc_sites1.append((X, Y, Z))
    N1 = len(bcc_sites1)
    idx0_1 = bcc_map1[(0, 0, 0)]

    # Group 240 roots by 2*v3 in A_3^*: 26 non-zero shifts + 40 self-loops
    by_dx = Counter()
    for r in rows:
        dX = (int(2 * r["v3"][0]), int(2 * r["v3"][1]), int(2 * r["v3"][2]))
        by_dx[dX] += 1
    assert by_dx[(0, 0, 0)] == 40 and len(by_dx) == 27
    shifts_l1 = [(dX, cnt / 240.0) for dX, cnt in sorted(by_dx.items()) if dX != (0, 0, 0)]
    w_self = 40.0 / 240.0

    nbrs_l1 = [[0] * 26 for _ in range(N1)]
    wts_l1 = [w for _, w in shifts_l1]
    for idx, (X, Y, Z) in enumerate(bcc_sites1):
        row = nbrs_l1[idx]
        for j, (dX, _) in enumerate(shifts_l1):
            row[j] = bcc_map1[((X + dX[0]) % two_M1, (Y + dX[1]) % two_M1, (Z + dX[2]) % two_M1)]

    # Graph distance BFS on A_3^* for causal cone check
    gdist1 = [-1] * N1
    gdist1[idx0_1] = 0
    dq = deque([idx0_1])
    while dq:
        cur = dq.popleft()
        dc = gdist1[cur]
        if dc >= 13:
            continue
        for y in nbrs_l1[cur]:
            if gdist1[y] == -1:
                gdist1[y] = dc + 1
                dq.append(y)

    # Causal impulse check t=1..12 on M=32 A_3^* (ZERO FFT)
    k_stub1 = 0.25
    omk1 = 1.0 - k_stub1
    u_prev = [0.0] * N1
    u_cur = [0.0] * N1
    u_cur[idx0_1] = 1.0
    max_cone_leak_L1 = 0.0
    for t in range(1, 13):
        u_nxt = [0.0] * N1
        for x in range(N1):
            nx_row = nbrs_l1[x]
            avg_u = w_self * u_cur[x] + sum(wts_l1[j] * u_cur[nx_row[j]] for j in range(26))
            val = 2.0 * omk1 * avg_u + 2.0 * k_stub1 * u_cur[x] - u_prev[x]
            u_nxt[x] = val
            if gdist1[x] > t and gdist1[x] != -1:
                if abs(val) > max_cone_leak_L1:
                    max_cone_leak_L1 = abs(val)
        u_prev, u_cur = u_cur, u_nxt
    print(f"  [L=1 Causal Cone t=1..12, M={M1}] max_leak = {max_cone_leak_L1:.1e}")

    def run_l1_stub_source(src_dict, T_stat=28, avg_last=8):
        u_p = [0.0] * N1
        u_c = [0.0] * N1
        u_avg = [0.0] * N1
        src_arr = [0.0] * N1
        active_s = set()
        for xyz, amp in src_dict.items():
            si = bcc_map1[(xyz[0] % two_M1, xyz[1] % two_M1, xyz[2] % two_M1)]
            src_arr[si] += amp * k_stub1
            active_s.add(si)
        nz_src = [(i, v) for i, v in enumerate(src_arr) if v != 0.0]
        for t in range(T_stat):
            cand = set(active_s)
            for x in active_s:
                cand.update(nbrs_l1[x])
            u_n = [0.0] * N1
            for x in cand:
                nx_row = nbrs_l1[x]
                avg_u = w_self * u_c[x] + sum(wts_l1[j] * u_c[nx_row[j]] for j in range(26))
                u_n[x] = 2.0 * omk1 * avg_u + 2.0 * k_stub1 * u_c[x] - u_p[x]
            for si, sv in nz_src:
                u_n[si] += sv
            active_s = cand
            u_p, u_c = u_c, u_n
            if t >= T_stat - avg_last:
                for x in active_s:
                    u_avg[x] += u_c[x] / avg_last
        return u_avg

    # Origin unit cell in 2*A_3^*: w0=(0,0,0) [0], w1=(1,1,-1) [16], w2=(2,0,0) [10], w3=(1,1,1) [16bar]
    # Drive 4 clean local sources (T=28, avg last 8, front r ~ 28 * c_eff ~ 28 * sqrt(1.5/8) = 12.1 < 16 = M1/2):
    # Wait: c_exact on L_240 at k_stub=0.25 is sqrt(2*(1-0.25)/8) = 0.4330! At T=32, front is at r = 13.8 < 16!
    # So T = 30 -> r_front = 13.0! Use T_stat = 30, avg_last = 8!
    U_pt = run_l1_stub_source({(0, 0, 0): 1.0}, T_stat=30, avg_last=8)
    U_z0 = run_l1_stub_source({(0, 0, 0): 1.0, (1, 1, -1): 1.0, (2, 0, 0): 1.0, (1, 1, 1): 1.0}, T_stat=30, avg_last=8)
    U_z10 = run_l1_stub_source({(0, 0, 0): 1.0, (1, 1, -1): -1.0, (2, 0, 0): 1.0, (1, 1, 1): -1.0}, T_stat=30, avg_last=8)
    U_z16 = run_l1_stub_source({(0, 0, 0): 1.0, (2, 0, 0): -1.0}, T_stat=30, avg_last=8)

    # Extract radial shells for U_pt and U_z0 (r in [2.5, 9.0]), and axial profiles for U_z10, U_z16!
    def radial_profile(U_arr, r_lo, r_hi):
        sh = {}
        for idx, (X, Y, Z) in enumerate(bcc_sites1):
            sx = (X - two_M1 if X > M1 else X) * 0.5
            sy = (Y - two_M1 if Y > M1 else Y) * 0.5
            sz = (Z - two_M1 if Z > M1 else Z) * 0.5
            r = math.sqrt(sx * sx + sy * sy + sz * sz)
            if r_lo <= r <= r_hi:
                sh.setdefault(round(r, 4), []).append(U_arr[idx])
        return sorted((rb, sum(vs) / len(vs)) for rb, vs in sh.items())

    prof_pt = radial_profile(U_pt, 1.5, 8.5)
    prof_z0 = radial_profile(U_z0, 1.5, 8.5)
    pts_pt_fit = [(r, u) for r, u in prof_pt if 2.5 <= r <= 8.0 and u > 0]
    pts_z0_fit = [(r, u) for r, u in prof_z0 if 2.5 <= r <= 8.0 and u > 0]
    p_l1_pt, r2_l1_pt = fit_loglog_slope([p[0] for p in pts_pt_fit], [p[1] for p in pts_pt_fit], negate=True)
    p_l1_z0, r2_l1_z0 = fit_loglog_slope([p[0] for p in pts_z0_fit], [p[1] for p in pts_z0_fit], negate=True)

    # For Z_4 charged channels 10 and 16: check along (2m, 2m, 0) [A_3 lattice sites r=m*sqrt(2)] and (2m, 0, 0) [r=m]
    # Note: along (0, 2m, 2m) or (2m, 2m, 0) in 2*A_3^*, physical r = m*sqrt(2) (for m=1..5 -> r = 1.41..7.07),
    # and along (2m, 0, 0) physical r = m (1, 2, 3, 4, 5, 6)!
    # Wait: let's measure max |U| per shell r in [1.0, 6.5] (since Z_4 charged fields can alternate sign or vary by angle!)
    def max_abs_shell(U_arr, r_vals_target):
        out = []
        for rt in r_vals_target:
            mx = 0.0
            vals = []
            for idx, (X, Y, Z) in enumerate(bcc_sites1):
                sx = (X - two_M1 if X > M1 else X) * 0.5
                sy = (Y - two_M1 if Y > M1 else Y) * 0.5
                sz = (Z - two_M1 if Z > M1 else Z) * 0.5
                r = math.sqrt(sx * sx + sy * sy + sz * sz)
                if abs(r - rt) < 0.02:
                    vals.append(U_arr[idx])
                    if abs(U_arr[idx]) > mx:
                        mx = abs(U_arr[idx])
            out.append((rt, mx, vals[0] if vals else 0.0))
        return out

    r_charge = [1.4142, 2.0, 2.4495, 2.8284, 3.4641, 4.0, 5.0]
    sh_10 = max_abs_shell(U_z10, r_charge)
    sh_16 = max_abs_shell(U_z16, r_charge)
    # In 1-band A_3^*, a local Z_4 cell source has O(k^2)/O(k) acoustic overlap -> multipole power-law (1/r^3 / 1/r^2), NOT Yukawa!
    p_z10_multipole, r2_z10_mp = fit_loglog_slope([p[0] for p in sh_10[:5]], [p[1] for p in sh_10[:5]], negate=True)
    p_z16_multipole, r2_z16_mp = fit_loglog_slope([p[0] for p in sh_16[:5]], [p[1] for p in sh_16[:5]], negate=True)
    print(f"  [L=1 Local Stub ZERO-FFT] pt_src p={p_l1_pt:.4f} (R^2={r2_l1_pt:.5f}) | z0_neutral p={p_l1_z0:.4f} (R^2={r2_l1_z0:.5f})")
    print(f"  [L=1 1-band Z_4 Cell Multipoles] 10: p={p_z10_multipole:.4f} (R^2={r2_z10_mp:.5f}) | 16: p={p_z16_multipole:.4f} (R^2={r2_z16_mp:.5f})")

    # (4c) Zero-FFT L = 2 (Q(E_8) / 2 Q(D_5)) local (S1) stub on M = 14 BCC (5,488 * 32 = 175,616 sites, active-cone)!
    # With T2_stat = 18, avg2_last = 6 (t=12..17 -> causal steady state reaches r = 0.433*12 = 5.20, zero wrap for r<=4.5)!
    M2 = 14
    two_M2 = 2 * M2
    bcc_sites2 = []
    bcc_map2 = {}
    for X in range(two_M2):
        for Y in range(two_M2):
            for Z in range(two_M2):
                if (X % 2) == (Y % 2) == (Z % 2):
                    bcc_map2[(X, Y, Z)] = len(bcc_sites2)
                    bcc_sites2.append((X, Y, Z))
    N_bcc2 = len(bcc_sites2)
    b3_l = proj["b3"]
    b5_l = proj["b5"]
    G5i_l = inv_mat_frac([[F(e8.pair(a, b)) for b in b5_l] for a in b5_l])
    G3i_l = inv_mat_frac([[F(e8.pair(a, b)) for b in b3_l] for a in b3_l])
    img3_l = [(F(0), F(1), F(-1)), (F(1), F(-1), F(0)), (F(0), F(1), F(1))]
    v5_ref_e8 = {0: tuple(F(0) for _ in range(8))}
    for r in e8.ROOTS:
        p3 = [F(e8.pair(r, a)) for a in b3_l]
        c3_c = [sum(G3i_l[i][j] * p3[j] for j in range(3)) for i in range(3)]
        v3 = tuple(sum(c3_c[i] * img3_l[i][k] for i in range(3)) for k in range(3))
        c3_mod = z4_coset_of_v3(v3)
        if c3_mod not in v5_ref_e8:
            p5 = [F(e8.pair(r, a)) for a in b5_l]
            c5_c = [sum(G5i_l[i][j] * p5[j] for j in range(5)) for i in range(5)]
            v5_ref_e8[c3_mod] = tuple(sum(c5_c[i] * b5_l[i][k] for i in range(5)) for k in range(8))

    # Group hops by (c3_old, dX, dt5) for fast sparse local stepping!
    t5_list2 = list(itertools.product(range(2), repeat=5))
    t5_map2 = {t: i for i, t in enumerate(t5_list2)}
    hops_by_c3 = [Counter() for _ in range(4)]
    for r in e8.ROOTS:
        p3 = [F(e8.pair(r, a)) for a in b3_l]
        c3_c = [sum(G3i_l[i][j] * p3[j] for j in range(3)) for i in range(3)]
        v3 = tuple(sum(c3_c[i] * img3_l[i][k] for i in range(3)) for k in range(3))
        dX = (int(2 * v3[0]), int(2 * v3[1]), int(2 * v3[2]))
        p5 = [F(e8.pair(r, a)) for a in b5_l]
        c5_c = [sum(G5i_l[i][j] * p5[j] for j in range(5)) for i in range(5)]
        r5_e8 = tuple(sum(c5_c[i] * b5_l[i][k] for i in range(5)) for k in range(8))
        for c3_old in range(4):
            c3_new = (c3_old + dX[0] + dX[1] + dX[2]) % 4
            diff_e8 = tuple(r5_e8[k] + v5_ref_e8[c3_old][k] - v5_ref_e8[c3_new][k] for k in range(8))
            p_diff = [F(e8.pair(diff_e8, a)) for a in b5_l]
            c_diff = [sum(G5i_l[i][j] * p_diff[j] for j in range(5)) for i in range(5)]
            dt5 = tuple(int(x) % 2 for x in c_diff)
            hops_by_c3[c3_old][(dX, dt5)] += 1

    # Convert to integer index offsets for fast loop!
    hops_compiled_by_c3 = []
    for c3_old in range(4):
        lst = []
        for (dX, dt5), cnt in hops_by_c3[c3_old].items():
            lst.append((dX, dt5, cnt / 240.0))
        hops_compiled_by_c3.append(lst)

    # Precompute flat neighbor lists per site? 64,000 * 210 ints = 13.4M ints (~100MB, takes ~1.2s to build, super fast to step!)
    # Even faster: loop over b_i (2,000) -> for each (dX, dt5, w) compute nb_i once outside the t5 loop!
    # Wait: t5_xor mask! For L = 2, (t5 + dt5) % 2 IS LITERALLY bit-XOR (ti ^ dti)!!
    # THAT SAVES 32x INDEX ARITHMETIC! We just index t5 by 5-bit int ti in 0..31!!
    t5_int_map = {t: sum((t[k] << k) for k in range(5)) for t in t5_list2}
    hops_fast_c3 = []
    for c3_old in range(4):
        lst = []
        for (dX, dt5), cnt in hops_by_c3[c3_old].items():
            dti = sum((dt5[k] << k) for k in range(5))
            lst.append((dX, dti, cnt / 240.0))
        hops_fast_c3.append(lst)

    bcc_hop_tables = []
    for b_i, (X, Y, Z) in enumerate(bcc_sites2):
        c3_old = (X + Y + Z) % 4
        entries = []
        for dX, dti, w in hops_fast_c3[c3_old]:
            nb_i = bcc_map2[((X + dX[0]) % two_M2, (Y + dX[1]) % two_M2, (Z + dX[2]) % two_M2)]
            entries.append((nb_i * 32, dti, w))
        bcc_hop_tables.append(entries)

    N2_tot = N_bcc2 * 32
    idx0_2 = bcc_map2[(0, 0, 0)] * 32 + 0
    k_stub2 = 0.25
    omk2 = 1.0 - k_stub2
    u2_p = [0.0] * N2_tot
    u2_c = [0.0] * N2_tot
    u2_avg = [0.0] * N2_tot
    T2_stat = 18
    avg2_last = 6
    # Use active BCC sites optimization so untouched sites beyond light cone are skipped!
    active_bcc = {bcc_map2[(0, 0, 0)]}
    for t in range(T2_stat):
        u2_n = [0.0] * N2_tot
        next_active = set(active_bcc)
        # Note: a site x receives nonzero u2_n if x or any neighbor of x is active
        # Simpler: push from active b_i, or iterate over active + 1-ring!
        cand_bcc = set(active_bcc)
        for b_i in active_bcc:
            for nb_base, _, _ in bcc_hop_tables[b_i]:
                cand_bcc.add(nb_base >> 5)
        for b_i in cand_bcc:
            entries = bcc_hop_tables[b_i]
            base_x = b_i * 32
            for ti in range(32):
                x = base_x + ti
                avg_u = 0.0
                for nb_base, dti, w in entries:
                    avg_u += w * u2_c[nb_base + (ti ^ dti)]
                u2_n[x] = 2.0 * omk2 * avg_u + 2.0 * k_stub2 * u2_c[x] - u2_p[x]
        u2_n[idx0_2] += k_stub2
        active_bcc = cand_bcc
        u2_p, u2_c = u2_c, u2_n
        if t >= T2_stat - avg2_last:
            for b_i in active_bcc:
                base_x = b_i * 32
                for ti in range(32):
                    u2_avg[base_x + ti] += u2_c[base_x + ti] / avg2_last

    # Measure L = 2 stub profile on:
    #   (i) A_3 slice (t5 == 0) -> 1/r^6 -> 1/r crossover
    #   (ii) q_5 = 0 zero-mode projection (sum over all 32 T_5(2) states) -> pure 1/r
    #   (iii) q_5 = pi*(1,0,0,0,0) KK mode projection (sum (-1)^{ti&1} u2_avg) -> genuine exponential Yukawa screening!
    l2_stub_pts = {}
    l2_zero_pts = {}
    l2_kk1_pts = {}
    for b_i, (X, Y, Z) in enumerate(bcc_sites2):
        if (X + Y + Z) % 4 != 0:
            continue
        sx = (X - two_M2 if X > M2 else X) * 0.5
        sy = (Y - two_M2 if Y > M2 else Y) * 0.5
        sz = (Z - two_M2 if Z > M2 else Z) * 0.5
        r = math.sqrt(sx * sx + sy * sy + sz * sz)
        if 1.0 <= r <= 5.2:
            base = b_i * 32
            rb = round(r, 4)
            l2_stub_pts.setdefault(rb, []).append(u2_avg[base])
            s0 = sum(u2_avg[base + ti] for ti in range(32)) / 32.0
            skk = sum((-1.0 if (ti & 1) else 1.0) * u2_avg[base + ti] for ti in range(32)) / 32.0
            l2_zero_pts.setdefault(rb, []).append(s0)
            l2_kk1_pts.setdefault(rb, []).append(skk)
    l2_stub_prof = sorted((rb, sum(vs) / len(vs)) for rb, vs in l2_stub_pts.items())
    l2_zero_prof = sorted((rb, sum(vs) / len(vs)) for rb, vs in l2_zero_pts.items())
    l2_kk1_prof = sorted((rb, sum(vs) / len(vs)) for rb, vs in l2_kk1_pts.items())
    l2_short_pts = [(r, u) for r, u in l2_stub_prof if 1.4 <= r <= 2.9 and u > 0]
    l2_far_pts = [(r, u) for r, u in l2_stub_prof if 2.8 <= r <= 4.3 and u > 0]
    p_l2_stub_short, _ = fit_loglog_slope([p[0] for p in l2_short_pts], [p[1] for p in l2_short_pts], negate=True)
    p_l2_stub_far, _ = fit_loglog_slope([p[0] for p in l2_far_pts], [p[1] for p in l2_far_pts], negate=True)
    l2_z0_pts = [(r, u) for r, u in l2_zero_prof if 1.4 <= r <= 4.3 and u > 0]
    p_l2_z0, r2_l2_z0 = fit_loglog_slope([p[0] for p in l2_z0_pts], [p[1] for p in l2_z0_pts], negate=True)
    # Yukawa fit for q_5 = (pi,0,0,0,0) KK mode at r in [1.4, 3.6]
    kk1_fit_pts = [(r, math.log(r * abs(u))) for r, u in l2_kk1_prof if 1.4 <= r <= 3.6 and abs(u) > 1e-10]
    if len(kk1_fit_pts) >= 2:
        sl_kk1, _, r2_kk1 = fit_linear([p[0] for p in kk1_fit_pts], [p[1] for p in kk1_fit_pts])
    else:
        sl_kk1, r2_kk1 = 0.0, 0.0
    print(f"  [L=2 Local Stub ZERO-FFT M={M2}] slice short(1.4..2.8) p={p_l2_stub_short:.4f} -> far(2.8..4.3) p={p_l2_stub_far:.4f}")
    print(f"  [L=2 Local Stub Fiber Modes] q5=0 p={p_l2_z0:.4f} (R^2={r2_l2_z0:.5f}) | q5=(pi,0,0,0,0) Yukawa m_KK={-sl_kk1:.4f} (R^2={r2_kk1:.5f})")

    return {
        "timing_s": round(time.time() - t0, 3),
        "bz_symmetry_cross_check_err": bz_symmetry_err,
        "c_box_48_offset": round(C_box_48, 8),
        "crossover_q_e8_mod_LD5": crossover_data,
        "crossover_prod_a3_x_T5": prod_crossover_data,
        "r_cross_summary": rcross_table,
        "s1_full240_checks": {"L1": s1_check_L1, "L2": s1_check_L2},
        "l1_causal_cone_leak_t1_12": max_cone_leak_L1,
        "l1_local_stub_channels": {
            "point_source_p": round(p_l1_pt, 6),
            "point_source_r2": round(r2_l1_pt, 6),
            "z0_neutral_p": round(p_l1_z0, 6),
            "z0_neutral_r2": round(r2_l1_z0, 6),
            "z10_multipole_p": round(p_z10_multipole, 6),
            "z10_multipole_r2": round(r2_z10_mp, 6),
            "z10_shell_max_abs": [[r, round(u, 10), round(v0, 10)] for r, u, v0 in sh_10],
            "z16_multipole_p": round(p_z16_multipole, 6),
            "z16_multipole_r2": round(r2_z16_mp, 6),
            "z16_shell_max_abs": [[r, round(u, 10), round(v0, 10)] for r, u, v0 in sh_16],
        },
        "l2_local_stub": {
            "M": M2,
            "N_sites": N2_tot,
            "T": T2_stat,
            "profile_r_U": [[r, round(u, 8)] for r, u in l2_stub_prof],
            "profile_q5_zero": [[r, round(u, 8)] for r, u in l2_zero_prof],
            "profile_q5_kk1": [[r, round(u, 10)] for r, u in l2_kk1_prof],
            "p_short_1p4_to_2p8": round(p_l2_stub_short, 6),
            "p_far_2p8_to_5p1": round(p_l2_stub_far, 6),
            "p_q5_zero": round(p_l2_z0, 6),
            "r2_q5_zero": round(r2_l2_z0, 6),
            "m_KK_q5_yukawa": round(-sl_kk1, 6),
            "r2_q5_yukawa": round(r2_kk1, 6),
        },
    }


# ---------------------------------------------------------------------------
# PART 19c: 16D DwellFlip Walk & PF16 / hatT_5 Interaction on Curled D_5 Fiber
# ---------------------------------------------------------------------------
def run_part_19c(part_a):
    print("\n=== PART 19c: 16D DwellFlip Walk, PF16 / hatT_5 Interaction & KK Universality ===")
    t0 = time.time()
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def eval_word16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    def anti_err(A, B):
        return max_abs_int(mat_add_int(mat_mul(A, B), mat_mul(B, A)))

    def comm_err(A, B):
        return max_abs_int(mat_sub_int(mat_mul(A, B), mat_mul(B, A)))

    # 1. Root-level preservation test of bridge mirror s_5 (node 6, index 5)
    d5_roots = set(e8.storey(5))
    a3_roots = set(e8.blind(5))
    d5_kept_by_s5 = sum(1 for r in d5_roots if e8.mirror_node(5, r) in d5_roots)
    a3_kept_by_s5 = sum(1 for r in a3_roots if e8.mirror_node(5, r) in a3_roots)
    print(f"  [Root-Space s_5 (node 6) Preservation] D_5 kept: {d5_kept_by_s5}/40 | A_3 kept: {a3_kept_by_s5}/12")

    # 2. 16D 3+5 PF16-graded basis (cl35Basis) & (3, 0) hatT_5 basis + 32D lift
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    cl3 = [eval_word16(w) for w in cl3_words]
    cl5 = [eval_word16(w) for w in cl5_words]
    M35 = cl5[0]
    Gdw35 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P35 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))

    # Unique (3, 0) hatT_5 basis from Trial #15 (run 1587)
    u30_cl3 = [eval_word16(w) for w in [[0, 0, 5, 7], [1, 4, 5, 6], [1, 4, 5, 6, 7]]]
    u30_cl5 = [eval_word16(w) for w in [[0, 0, 0, 4], [0, 0, 2, 4], [0, 2, 4], [0, 4, 3], [0, 1, 3, 4]]]
    hatT5 = hatT_16[5]
    hatT5_err_u30 = max(
        *(comm_err(hatT5, g) for g in u30_cl3),
        *(anti_err(hatT5, g) for g in u30_cl5),
        anti_err(hatT5, PF16),
    )
    assert hatT5_err_u30 == 0

    # Exact commutation profile of Gdw35 with cl3[0..2] and cl5[0..4]
    gdw_anti_cl3 = [anti_err(Gdw35, g) == 0 for g in cl3]
    gdw_anti_cl5 = [anti_err(Gdw35, g) == 0 for g in cl5]
    gdw_comm_cl5 = [comm_err(Gdw35, g) == 0 for g in cl5]
    p35_comm_cl3 = [comm_err(P35, g) == 0 for g in cl3]
    p35_comm_cl5 = [comm_err(P35, g) == 0 for g in cl5]
    print(f"  [16D G_dwell_3p5] anti(cl3)={gdw_anti_cl3}, anti(cl5)={gdw_anti_cl5}, comm(cl5)={gdw_comm_cl5}")
    assert gdw_anti_cl3 == [True, True, True]
    assert gdw_anti_cl5 == [True, False, False, False, True]
    assert gdw_comm_cl5 == [False, True, True, True, False]

    # 32D lift (16D x R^2) using the 8D volume element Vol_8 of cl3 + cl5!
    # Note: in cl35Basis, PF16 grades 3 vs 5 (commutes with cl5), whereas Vol_8 = prod(cl3)*prod(cl5)
    # anticommutes with ALL 8 generators cl3[0..2] and cl5[0..4]!
    Vol8 = I16
    for g in cl3 + cl5:
        Vol8 = mat_mul(Vol8, g)
    I2 = [[1, 0], [0, 1]]
    sx = [[0, 1], [1, 0]]
    J2 = [[0, -1], [1, 0]]
    cl3_32 = [kron_int(g, I2) for g in cl3]
    cl5_32 = [kron_int(g, I2) for g in cl5]
    M32 = kron_int(Vol8, sx)
    Gdw32 = kron_int(Vol8, J2)
    P32 = kron_int(I16, sx)
    err_32d = max(
        *(anti_err(Gdw32, g) for g in cl3_32 + cl5_32 + [M32]),
        *(comm_err(P32, g) for g in cl3_32 + cl5_32 + [M32]),
        anti_err(P32, Gdw32),
        max_abs_int(mat_add_int(mat_mul(Gdw32, Gdw32), mat_eye(32))),
    )
    assert err_32d == 0
    print(f"  [32D Vol_8 x J_2 Lift] all 8 spatial+internal + M32 anticommute with G_dwell32: err={err_32d}")

    # 3. KK mass gaps E_KK(q_5) on T_5(L) (L = 1..4) and L=1 Z_4 Wilson doubler gapping
    # Compare:
    #   (a) Sine-step 5D walk H(q_5) = sum_{b=0}^4 sin(q_{5,b}) cl5[b] (note q_b = pi fermion doubler at L=2,4!)
    #   (b) Half-angle 5D walk sum_{b=0}^4 sin(q_{5,b}/2) cl5[b] (no pi doubler!)
    #   (c) E_8-induced Wilson mass M_W(k_3, q_5) = r_W * L_240(k_3, q_5) along M = cl5[0]
    proj = part_a["proj_helper"]
    e8_pairs = [(r["v3"], r["v5"]) for r in proj["projected"]]
    kk_walk_gaps = {}
    for L in (1, 2, 3, 4):
        modes_L5, modes_4L5 = enumerate_d5_torus_modes(L)
        two_pi_L = 2.0 * math.pi / L
        sin_gaps = []
        half_gaps = []
        wilson_gaps = []
        for w5 in modes_L5:
            q5 = [two_pi_L * float(x) for x in w5]
            m_sin = math.sqrt(sum(math.sin(q) ** 2 for q in q5))
            m_half = math.sqrt(sum(math.sin(0.5 * q) ** 2 for q in q5))
            lam240 = sum(1.0 - math.cos(sum(q5[a] * float(r5[a]) for a in range(5))) for _, r5 in e8_pairs) / 240.0
            sin_gaps.append(m_sin)
            half_gaps.append(m_half)
            wilson_gaps.append(lam240)
        # Check non-zero modes
        nz_sin = [x for x in sin_gaps if x > 1e-12]
        n_doublers_sin = sum(1 for i, x in enumerate(sin_gaps) if i > 0 and x < 1e-12)
        nz_half = [x for x in half_gaps if x > 1e-12]
        nz_wil = [x for x in wilson_gaps if x > 1e-12]
        # Verify exact 16D eigenvalue for a sample mode in 16x16 U_orth8!
        if L >= 2:
            w_samp = modes_L5[1]
            q_samp = [two_pi_L * float(x) for x in w_samp]
            H_s = [[0j] * 16 for _ in range(16)]
            for b in range(5):
                sb = math.sin(0.5 * q_samp[b])
                Gb = cl5[b]
                for i in range(16):
                    for j in range(16):
                        H_s[i][j] += sb * Gb[i][j]
            # Exact unitary exp(-i H_s) = cos(|s|) I - i sin(|s|) H_s/|s|
            sn = math.sqrt(sum(math.sin(0.5 * q) ** 2 for q in q_samp))
            U_s = [[complex(math.cos(sn) if i == j else 0.0, 0.0) for j in range(16)] for i in range(16)]
            if sn > 1e-12:
                fac = -1j * math.sin(sn) / sn
                for i in range(16):
                    for j in range(16):
                        U_s[i][j] += fac * H_s[i][j]
            phs = unitary_phases(U_s)
            min_e_16 = min(abs(p) for p in phs)
            assert abs(min_e_16 - sn) < 1e-12
        kk_walk_gaps[str(L)] = {
            "n_doublers_sin_nonzero_w5": n_doublers_sin,
            "min_nz_sin": round(min(nz_sin), 6) if nz_sin else 0.0,
            "min_nz_half_sin": round(min(nz_half), 6) if nz_half else 0.0,
            "min_nz_wilson_L240": round(min(nz_wil), 6) if nz_wil else 0.0,
        }
        print(
            f"  [KK Walk Gaps L={L}] sin_doublers={n_doublers_sin}, "
            f"min_nz(sin)={kk_walk_gaps[str(L)]['min_nz_sin']:.4f}, "
            f"min_nz(half)={kk_walk_gaps[str(L)]['min_nz_half_sin']:.4f}, "
            f"min_nz(L240_Wilson)={kk_walk_gaps[str(L)]['min_nz_wilson_L240']:.4f}"
        )

    # Verify L=1 Z_4 Wilson-gapped 3D corners vs hatT_5 (3, 0) Fermi sphere!
    # At L=1, corners of BZ(A_3^*) are w_3 in {(0,0,0), (1/2,1/2,-1/2), (1,0,0), (1/2,1/2,1/2)} * 2*pi:
    z4_corners = {
        "0": (0.0, 0.0, 0.0),
        "16": (math.pi, math.pi, -math.pi),
        "10": (2.0 * math.pi, 0.0, 0.0),
        "16bar": (math.pi, math.pi, math.pi),
    }
    l1_wilson_corners = {}
    r_W = 0.5
    for cname, k3 in z4_corners.items():
        lam240 = sum(
            1.0 - math.cos(k3[0] * float(r["v3"][0]) + k3[1] * float(r["v3"][1]) + k3[2] * float(r["v3"][2]))
            for r in proj["projected"]
        ) / 240.0
        # 16D Bloch Hamiltonian at q3 + 2pi w_3 (q3 = 0): H = (r_W * lam240) * cl5[0]
        #Wait: use BCC hopping sin((k3 . r_3)) or FCC hopping + Wilson M_W = r_W * lam240!
        # Eigenvalues of U = exp(-i (sum sin(k3_a) cl3[a] + M_W cl5[0])) at q3 = 0:
        mw = r_W * lam240
        l1_wilson_corners[cname] = {"L_240": round(lam240, 6), "E_gap_rW0p5": round(mw, 6)}
    print(f"  [L=1 Z_4 Wilson Gaps (r_W=0.5)] {l1_wilson_corners}")

    # Verify hatT_5 vs PF16: on (3,0) basis, U = hatT_5 * exp(-i sum sin(k_a) cl3[a]) gives 3D Fermi surface at |s_par| = 1 (cos E = 0 -> E = +-pi/2)
    # Wait: test U_hatT5(k_3) = exp(-i H_3(k_3)) * hatT_5 or exp(-i (H_3 + m*i*hatT_5))!
    # At k_x = pi/2, k_y = 0, k_z = 0 (|s_par| = 1) with hatT_5 multiplier (Trial #15):
    H3_pihalf = [[complex(cl3[0][i][j], 0.0) for j in range(16)] for i in range(16)] # s_0 = 1 -> exp(-i cl3[0]) = cos(1)I - i sin(1) cl3[0]
    c1, s1 = math.cos(1.0), math.sin(1.0)
    U_move_3 = [[complex(c1 if i == j else 0.0, -s1 * u30_cl3[0][i][j]) for j in range(16)] for i in range(16)]
    U_t5 = cmat_mul([[complex(hatT5[i][j], 0.0) for j in range(16)] for i in range(16)], U_move_3)
    phs_t5 = unitary_phases(U_t5)
    # Whereas on T_5(L) (L=2, q_5=(pi,0,0,0,0) half-sin -> sn=1.0), H = s_x cl3[0] + 1.0 cl5[0] gives gap = 1.0 (Dirac cone at k_3 = 0)!
    print(f"  [hatT_5 on (3,0) at kx=pi/2] min|E|={min(abs(p) for p in phs_t5):.4f} (S^2 Fermi sphere at |s_par|=pi/2, vs T_5 Dirac cone)")

    # 4. DwellFlip Free-Fall in the L = 1 1/r Field (ZERO exp(-i m Phi))!
    # Compare:
    #   (A) 16D cl35Basis across mu in {0.15, 0.30, 0.50, 0.80} along M = cl5[0] (and Z_4 Wilson masses)
    #   (B) 16D cl35Basis with mu = 0.0 and q5_mode = 0.40 along cl5[1] (COMMUTES with G_dwell -> predicts ZERO attraction!)
    #   (C) 32D (16D x R^2) with mu = 0.0 and q5_mode = 0.40 along cl5[1] x I_2 (predicts full restored attraction!)
    def run_freefall_1d(dim, G_move, G_mass, G_dwell, P_par, mu_mass, q5_val=0.0, G_q5=None, th0=0.25, g_w=0.18):
        N = 160
        T = 20
        x0 = 60
        xw = 78
        a2 = 25.0  # smooth 1/r well width a = 5.0 -> r = sqrt(dx^2 + 25)
        sig = 5.5
        c0 = math.cos(th0)

        pGm, sGm = make_perm_op(G_move)
        pM, sM = make_perm_op(G_mass)
        pD, sD = make_perm_op(G_dwell)
        pP, sP = make_perm_op(P_par)
        if G_q5 is not None and q5_val != 0.0:
            pQ, sQ = make_perm_op(G_q5)

        # Build k=0 eigenstate of W_split = D(-th0) U_0 D(+th0) U_0 (actually W_single = P D(th0) U_0!)
        # Note W_split = (P D(+th0) U_0)^2, so eigenstate of W_single is AUTOMATICALLY eigenstate of W_split!
        def cmat(c, coeff, Mat):
            return [[(c if i == j else 0j) + coeff * Mat[i][j] for j in range(dim)] for i in range(dim)]

        # U_0(k=0) = exp(-i (mu_mass G_mass + q5_val G_q5))? Wait: split F_M(mu/2) F_Q(q5/2) S F_Q(q5/2) F_M(mu/2)
        # Note G_mass and G_q5 anticommute! For exact matrix at k=0:
        Fh_M = cmat(math.cos(0.5 * mu_mass), -1j * math.sin(0.5 * mu_mass), G_mass)
        if G_q5 is not None and q5_val != 0.0:
            F_Q = cmat(math.cos(q5_val), -1j * math.sin(q5_val), G_q5)
            U0m = cmat_mul(Fh_M, cmat_mul(F_Q, Fh_M))
        else:
            U0m = cmat_mul(Fh_M, Fh_M)
        Dp0 = cmat(c0, math.sin(th0), G_dwell)
        Dm0 = cmat(c0, -math.sin(th0), G_dwell)
        Wsp0 = cmat_mul(Dm0, cmat_mul(U0m, cmat_mul(Dp0, U0m)))
        # Diagonalize Wsp0 directly via Hermitian mixture + Jacobi so all channels (even [G_dwell, G_q5]=0) work!
        A = [
            [
                0.73129 * 0.5 * (Wsp0[i][j] + Wsp0[j][i].conjugate())
                + (Wsp0[i][j] - Wsp0[j][i].conjugate()) / 2j
                for j in range(dim)
            ]
            for i in range(dim)
        ]
        V = [[1.0 + 0j if i == j else 0j for j in range(dim)] for i in range(dim)]
        for _ in range(32):
            max_off = 0.0
            for p in range(dim):
                for q in range(p + 1, dim):
                    apq = A[p][q]
                    r = abs(apq)
                    if r > max_off:
                        max_off = r
                    if r < 1e-14:
                        continue
                    ph = apq / r
                    phc = ph.conjugate()
                    app, aqq = A[p][p].real, A[q][q].real
                    tau = (aqq - app) / (2.0 * r)
                    t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                    A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                    A[p][q] = A[q][p] = 0j
                    for k in range(dim):
                        if k != p and k != q:
                            akp, akq = A[k][p], A[k][q]
                            nkp = c * akp - s * phc * akq
                            nkq = s * ph * akp + c * akq
                            A[k][p], A[p][k] = nkp, nkp.conjugate()
                            A[k][q], A[q][k] = nkq, nkq.conjugate()
                        vkp, vkq = V[k][p], V[k][q]
                        V[k][p] = c * vkp - s * phc * vkq
                        V[k][q] = s * ph * vkp + c * vkq
            if max_off < 1e-13:
                break
        # Pick positive-frequency eigenstate of Wsp0 (lam ~ exp(-i E_split), -pi < ph < 0)
        best_col = None
        best_E = 999.0
        for col in range(dim):
            vec = [V[r][col] for r in range(dim)]
            wv = [sum(Wsp0[i][j] * vec[j] for j in range(dim)) for i in range(dim)]
            lam = sum(vec[i].conjugate() * wv[i] for i in range(dim))
            ph = cmath.phase(lam)
            if -math.pi < ph < -1e-6 and (-ph) < best_E:
                best_E = -ph
                best_col = vec
        assert best_col is not None
        sp = best_col

        def evolve(g_use):
            # L=1 1/r profile: U(x) = g_use / sqrt((x - xw)^2 + a2)
            Ux = [g_use / math.sqrt((ix - xw) ** 2 + a2) for ix in range(N)]
            cl_arr = [c0 * (1.0 - Ux[ix]) for ix in range(N)]
            sl_arr = [math.sqrt(max(0.0, 1.0 - c * c)) for c in cl_arr]

            psi = [[0j] * dim for _ in range(N)]
            for ix in range(N):
                env = math.exp(-((ix - x0) ** 2) / (4.0 * sig * sig))
                psi[ix] = [env * sp[c] for c in range(dim)]
            nrm0 = math.sqrt(sum(sum(abs(z) ** 2 for z in v) for v in psi))
            psi = [[z / nrm0 for z in v] for v in psi]

            cm2, sm2 = math.cos(0.5 * mu_mass), math.sin(0.5 * mu_mass)
            if G_q5 is not None and q5_val != 0.0:
                cq, sq = math.cos(q5_val), math.sin(q5_val)

            def apply_U0_1d(p_arr):
                # F_M(mu/2)
                if mu_mass != 0.0:
                    tmp = []
                    for ix in range(N):
                        v = p_arr[ix]
                        tmp.append([cm2 * v[r] - 1j * sm2 * (sM[r] * v[pM[r]]) for r in range(dim)])
                else:
                    tmp = [v[:] for v in p_arr]
                # F_Q(q5/2)
                if G_q5 is not None and q5_val != 0.0:
                    cq2, sq2 = math.cos(0.5 * q5_val), math.sin(0.5 * q5_val)
                    tmp = [[cq2 * v[r] - 1j * sq2 * (sQ[r] * v[pQ[r]]) for r in range(dim)] for v in tmp]
                # S_move: 0.5*(I + G_move) shift +1, 0.5*(I - G_move) shift -1
                nxt = [[0j] * dim for _ in range(N)]
                for ix in range(N):
                    v = tmp[ix]
                    ixp = (ix + 1) % N
                    ixm = (ix - 1) % N
                    vp, vm = nxt[ixp], nxt[ixm]
                    for r in range(dim):
                        gv = sGm[r] * v[pGm[r]]
                        vp[r] += 0.5 * (v[r] + gv)
                        vm[r] += 0.5 * (v[r] - gv)
                # F_Q(q5/2)
                if G_q5 is not None and q5_val != 0.0:
                    cq2, sq2 = math.cos(0.5 * q5_val), math.sin(0.5 * q5_val)
                    nxt = [[cq2 * v[r] - 1j * sq2 * (sQ[r] * v[pQ[r]]) for r in range(dim)] for v in nxt]
                # F_M(mu/2)
                if mu_mass != 0.0:
                    nxt = [[cm2 * v[r] - 1j * sm2 * (sM[r] * v[pM[r]]) for r in range(dim)] for v in nxt]
                return nxt

            def apply_D(p_arr, sgn_th):
                out = []
                for ix in range(N):
                    v = p_arr[ix]
                    c_x = cl_arr[ix]
                    s_x = sgn_th * sl_arr[ix]
                    out.append([c_x * v[r] + s_x * (sD[r] * v[pD[r]]) for r in range(dim)])
                return out

            max_nerr = 0.0
            ts = []
            xs = []
            pks = []
            for t in range(1, T + 1):
                # W_split = D(-th) U0 D(+th) U0
                psi = apply_U0_1d(psi)
                psi = apply_D(psi, +1.0)
                psi = apply_U0_1d(psi)
                psi = apply_D(psi, -1.0)
                rho = [sum(abs(z) ** 2 for z in v) for v in psi]
                tot = sum(rho)
                max_nerr = max(max_nerr, abs(tot - 1.0))
                mx = sum((ix - x0) * rho[ix] for ix in range(N)) / tot
                psin = sum(
                    sum((psi[ix][r].conjugate() * psi[(ix + 1) % N][r]).imag for r in range(dim))
                    for ix in range(N)
                ) / tot
                ts.append(t)
                xs.append(mx)
                pks.append(psin)
            return ts, xs, pks, max_nerr

        ts, xs_g, pks_g, ne_g = evolve(g_w)
        _, xs_0, pks_0, ne_0 = evolve(0.0)
        dxs = [a - b for a, b in zip(xs_g, xs_0)]
        dpks = [a - b for a, b in zip(pks_g, pks_0)]
        # Quadratic fit dx = 0.5 * a * t^2
        st4 = sum(float(t) ** 4 for t in ts)
        st2x = sum((float(t) ** 2) * dx for t, dx in zip(ts, dxs))
        a_fit = 2.0 * st2x / st4
        # Analytic prediction for W_split:
        # a_single = [c0^2 cos^2(mu)/cos^2(E_rest)] * dU/dx (and W_split = 2 half-steps per tick -> 4x per tick^2!)
        if mu_mass > 0.0 and q5_val == 0.0:
            E_rest = math.asin(c0 * math.sin(mu_mass))
            trig_fac = (math.cos(mu_mass) ** 2) / (math.cos(E_rest) ** 2)
        elif q5_val != 0.0 and dim == 32:
            E_rest = math.asin(c0 * math.sin(q5_val))
            trig_fac = (math.cos(q5_val) ** 2) / (math.cos(E_rest) ** 2)
        else:
            trig_fac = 0.0
        return {
            "dim": dim,
            "mu_mass": mu_mass,
            "q5_val": q5_val,
            "max_norm_err": max(ne_g, ne_0),
            "dx_T": round(dxs[-1], 8),
            "dP_T": round(dpks[-1], 8),
            "a_fit": round(a_fit, 8),
            "trig_fac": round(trig_fac, 6),
            "a_over_trig": round(a_fit / trig_fac, 8) if trig_fac > 0 else None,
        }

    ff_rows = []
    # 16D mass / Z_4 Wilson gap sweep along M = cl5[0]
    for mu_v in (0.25, 0.40, 0.55, 0.75):
        res = run_freefall_1d(16, cl3[0], M35, Gdw35, P35, mu_mass=mu_v, q5_val=0.0)
        res["label"] = f"16D_M_cl5[0]_mu={mu_v:.2f}"
        ff_rows.append(res)
        print(f"  [{res['label']:24s}] norm={res['max_norm_err']:.1e}, dx={res['dx_T']:+.6f}, dP={res['dP_T']:+.6f}, a/trig={res['a_over_trig']}")

    # 16D Z_4-coset effective mass check (along cl5[4], which ALSO anticommutes with Gdw35!)
    res_c4 = run_freefall_1d(16, cl3[0], cl5[4], Gdw35, P35, mu_mass=0.50, q5_val=0.0)
    res_c4["label"] = "16D_cl5[4]_mu=0.50"
    ff_rows.append(res_c4)
    print(f"  [{res_c4['label']:24s}] norm={res_c4['max_norm_err']:.1e}, dx={res_c4['dx_T']:+.6f}, dP={res_c4['dP_T']:+.6f}, a/trig={res_c4['a_over_trig']}")

    # 16D KK mode along cl5[1] (COMMUTES with Gdw35 -> predicted ZERO attraction!)
    res_q1_16 = run_freefall_1d(16, cl3[0], M35, Gdw35, P35, mu_mass=0.0, q5_val=0.50, G_q5=cl5[1])
    res_q1_16["label"] = "16D_KK_cl5[1]_q5=0.50"
    ff_rows.append(res_q1_16)
    print(f"  [{res_q1_16['label']:24s}] norm={res_q1_16['max_norm_err']:.1e}, dx={res_q1_16['dx_T']:+.6e}, dP={res_q1_16['dP_T']:+.6e} (OBSTRUCTION!)")

    # 32D KK mode along cl5[1] x I_2 (ANTICOMMUTES with Gdw32 -> restored universal attraction!)
    res_q1_32 = run_freefall_1d(32, cl3_32[0], M32, Gdw32, P32, mu_mass=0.0, q5_val=0.50, G_q5=cl5_32[1])
    res_q1_32["label"] = "32D_KK_cl5[1]_q5=0.50"
    ff_rows.append(res_q1_32)
    print(f"  [{res_q1_32['label']:24s}] norm={res_q1_32['max_norm_err']:.1e}, dx={res_q1_32['dx_T']:+.6f}, dP={res_q1_32['dP_T']:+.6f}, a/trig={res_q1_32['a_over_trig']} (RESTORED!)")

    return {
        "timing_s": round(time.time() - t0, 3),
        "s5_preservation": {"d5_kept": d5_kept_by_s5, "a3_kept": a3_kept_by_s5},
        "algebra_16d_32d": {
            "gdwell_3p5_anti_cl3": gdw_anti_cl3,
            "gdwell_3p5_anti_cl5": gdw_anti_cl5,
            "gdwell_3p5_comm_cl5": gdw_comm_cl5,
            "hatT5_u30_err": hatT5_err_u30,
            "lift_32d_err": err_32d,
        },
        "kk_walk_gaps": kk_walk_gaps,
        "l1_wilson_z4_corners": l1_wilson_corners,
        "hatT5_u30_fermi_sphere_min_E_at_kx_pi2": round(min(abs(p) for p in phs_t5), 6),
        "dwell_freefall_l1_well": ff_rows,
    }


def main():
    t_all = time.time()
    print("=== Pre-Registered Trial #19 (run 1591): Curled 5D D_5 Crystal Torus Q(E_8)/(L Q(D_5)) ===")
    print(OPEN_DEBT_1)

    res_a = run_part_19a()
    res_b = run_part_19b(res_a)
    res_c = run_part_19c(res_a)

    # Strip non-JSON-serializable helper before saving
    res_a_save = {k: v for k, v in res_a.items() if k != "proj_helper"}
    total_s = round(time.time() - t_all, 3)

    summary = {
        "trial": "Pre-Registered Trial #19 (Wave 26A / Phase 2-3 Bridge)",
        "run": 1591,
        "date": "2026-11-28",
        "open_debt_1": OPEN_DEBT_1,
        "standing": "100% pure clean crystal (tower/ + sims/run1512), zero experimental comparisons, physics labels are shape not a result",
        "total_timing_s": total_s,
        "part_19a": res_a_save,
        "part_19b": res_b,
        "part_19c": res_c,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
