"""Run 1604: Knot Wave 8 W8-2 - Unifying Z_5 5bar-Anarchy, D-Flat 45+15 DW Escape, 3 Generations, and Proton Stability.

Pure clean-crystal computation (system python3 stdlib + tower/ ONLY).
"""
import cmath
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, standard_model

ROOTS = e8.ROOTS
ROOTSET = e8.ROOTSET
INDEX = e8.INDEX
CARTAN = e8.CARTAN
PAIR = e8.pair


# ---------------------------------------------------------------------------
# Exact linear algebra helpers (Fraction)
# ---------------------------------------------------------------------------

def frac_mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def frac_mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[F(0)] * m for _ in range(n)]
    for i in range(n):
        row = A[i]
        for t in range(k):
            a = row[t]
            if a == 0:
                continue
            bt = B[t]
            for j in range(m):
                if bt[j] != 0:
                    out[i][j] += a * bt[j]
    return out


def frac_inv(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = F(1) / aug[col][col]
        for j in range(2 * n):
            aug[col][j] *= inv_p
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= fac * aug[col][j]
    return [row[n:] for row in aug]


def frac_nullspace(M):
    """Exact rational nullspace basis rows of M (m x n)."""
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[F(M[i][j]) for j in range(n)] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv_p = F(1) / A[r][c]
        for j in range(c, n):
            A[r][j] *= inv_p
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                for j in range(c, n):
                    A[i][j] -= fac * A[r][j]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -A[row_idx][fc]
        basis.append(vec)
    return basis


def block_eigenvalues_real_sym(mat_float):
    """Pure-Python Jacobi eigensolver for small symmetric float matrix."""
    n = len(mat_float)
    A = [[float(mat_float[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(120 * max(1, n * n)):
        p, q, mx = 0, 0, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(A[i][j])
                if val > mx:
                    mx = val
                    p, q = i, j
        if mx < 1e-13:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = A[p][i] = c * aip - s * aiq
                A[i][q] = A[q][i] = s * aip + c * aiq
        A[p][p] = c * c * app - 2.0 * c * s * apq + s * s * aqq
        A[q][q] = s * s * app + 2.0 * c * s * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip - s * viq
            V[i][q] = s * vip + c * viq
    return [A[i][i] for i in range(n)], V


# ---------------------------------------------------------------------------
# E_8 Chevalley algebra & sector decomposition (clean crystal)
# ---------------------------------------------------------------------------

def c_root8(a):
    return -1 if (1 + sum(a)) % 2 else 1


def b8_cocycle(a, b):
    return -(
        a[0] * b[2]
        + a[1] * b[3]
        + a[2] * b[3]
        + a[3] * b[4]
        + a[4] * b[5]
        + a[5] * b[6]
        + a[6] * b[7]
    )


def eps_tits(a, b):
    return -1 if (b8_cocycle(a, b) % 2) else 1


def build_root_sectors():
    """Classify all 240 roots into exact SM & D_5 x A_3 sectors from tower/."""
    sm_model = standard_model.build()
    n1, n2, n3 = e8.node(0), e8.node(1), e8.node(2)

    sm_gauge8 = []
    d5_lq12 = []
    d5_slab20 = []
    coltrip36 = []
    higgs24 = []
    a3_roots12 = []
    matter_pos64 = []
    matter_neg64 = []

    copy_map = {}
    species_map = {}
    sector_of = {}

    for r in ROOTS:
        c = (PAIR(r, n1), PAIR(r, n3))
        t2 = PAIR(r, n2)
        y = charges.hyper_A(r)
        bl = F(charges.bl3(r), 3)
        t3r = F(r[4], 2) - F(r[3], 2)  # wait: verify h_T3R below!
        top_r = e8.top(r)
        trip = (r[5], r[6], r[7])

        if top_r <= 5:
            if c != (0, 0) and t2 == 0 and y == 0:
                sm_gauge8.append(r)
                sector_of[r] = "smGauge8"
            elif c == (0, 0) and abs(t2) == 2 and y == 0:
                sm_gauge8.append(r)
                sector_of[r] = "smGauge8"
            elif abs(y) == F(5, 6):
                d5_lq12.append(r)
                sector_of[r] = "d5Leptoquark12"
            else:
                d5_slab20.append(r)
                sector_of[r] = "d5Slab5_20"
        elif r[5] in (2, -2) and c != (0, 0):
            coltrip36.append(r)
            sector_of[r] = "coltrip36"
        elif r[5] in (2, -2) and c == (0, 0):
            higgs24.append(r)
            sector_of[r] = "higgs24"
        elif c == (0, 0) and t2 == 0 and y == 0 and r[5] in (0, 4, -4):
            a3_roots12.append(r)
            sector_of[r] = "a3Roots12"
        elif trip in standard_model.LAB:
            matter_pos64.append(r)
            sector_of[r] = "matter_pos"
            copy_map[r] = standard_model.LAB.index(trip) + 1
        else:
            matter_neg64.append(r)
            sector_of[r] = "matter_neg"
            neg_trip = tuple(-x for x in trip)
            copy_map[r] = -(standard_model.LAB.index(neg_trip) + 1)

        # Exact SM irrep label (colour_dim, weak_dim, Y)
        # Check species for matter / mirrors / higgs / coltrip
        species_map[r] = (c, t2, y)

    assert len(sm_gauge8) == 8
    assert len(d5_lq12) == 12
    assert len(d5_slab20) == 20
    assert len(coltrip36) == 36
    assert len(higgs24) == 24
    assert len(a3_roots12) == 12
    assert len(matter_pos64) == 64
    assert len(matter_neg64) == 64
    assert len(sector_of) == 240

    # Also verify exact species names on copy1..4
    def sm_species_name(r):
        sec = sector_of[r]
        y = charges.hyper_A(r)
        if sec == "smGauge8":
            return "gluon" if y == 0 and (PAIR(r, n1), PAIR(r, n3)) != (0, 0) else "W_L"
        if sec == "d5Leptoquark12":
            return "X_Y"
        if sec == "d5Slab5_20":
            if abs(y) == 1:
                return "W_R"
            if abs(y) == F(1, 6):
                return "slab_32"
            return "slab_31"
        if sec == "coltrip36":
            return "T" if y == F(-1, 3) else "Tbar"
        if sec == "higgs24":
            return "H_u" if y == F(1, 2) else "H_d"
        if sec == "a3Roots12":
            return "A3"
        # matter or mirror
        if y == F(1, 6):
            return "Q"
        if y == F(-2, 3):
            return "u^c"
        if y == F(1, 3):
            return "d^c"
        if y == F(-1, 2):
            return "L"
        if y == F(1):
            return "e^c"
        if y == F(0):
            return "nu^c"
        if y == F(-1, 6):
            return "Qbar"
        if y == F(2, 3):
            return "ubar^c"
        if y == F(-1, 3):
            return "dbar^c"
        if y == F(1, 2):
            return "Lbar"
        if y == F(-1):
            return "ebar^c"
        raise ValueError(f"Unexpected root {r} y={y}")

    sp_names = {r: sm_species_name(r) for r in ROOTS}
    return {
        "smGauge8": sm_gauge8,
        "d5Leptoquark12": d5_lq12,
        "d5Slab5_20": d5_slab20,
        "coltrip36": coltrip36,
        "higgs24": higgs24,
        "a3Roots12": a3_roots12,
        "matter_pos64": matter_pos64,
        "matter_neg64": matter_neg64,
        "sector_of": sector_of,
        "copy_map": copy_map,
        "species_map": sp_names,
    }


class E8Chevalley:
    """Exact 248-dim E_8 Chevalley Lie algebra in the real Hermitian basis."""

    def __init__(self):
        self.pos_roots = [r for r in ROOTS if e8.height(r) > 0]
        assert len(self.pos_roots) == 120
        self.pos_idx = {r: i for i, r in enumerate(self.pos_roots)}
        # Basis order (248):
        # 0..7: H_0..H_7
        # 8..127: X_r^+ for r in pos_roots
        # 128..247: X_r^- for r in pos_roots
        self.dim = 248

        # Killing metric G (248 x 248)
        self.G = [[F(0)] * 248 for _ in range(248)]
        for i in range(8):
            for j in range(8):
                self.G[i][j] = F(CARTAN[i][j])
        for k in range(120):
            self.G[8 + k][8 + k] = F(2)
            self.G[128 + k][128 + k] = F(2)

        # Verify Jacobi and ad-invariance on deterministic sample triples
        self._verify_algebra()

    def root_coeff_to_herm(self, r, coeff):
        """Convert complex coeff * E_r into real Hermitian coords (v_re + i v_im)."""
        # E_r = (X^+ - i X^-)/2 if r > 0
        # E_{-r} = c(r) * (X^+ + i X^-)/2 if r > 0
        vec_re = [F(0)] * 248
        vec_im = [F(0)] * 248
        if e8.height(r) > 0:
            k = self.pos_idx[r]
            vec_re[8 + k] += coeff.real * F(1, 2)
            vec_im[8 + k] += coeff.imag * F(1, 2)
            vec_re[128 + k] += coeff.imag * F(1, 2)
            vec_im[128 + k] += -coeff.real * F(1, 2)
        else:
            rp = e8.neg(r)
            k = self.pos_idx[rp]
            c = c_root8(rp)
            vec_re[8 + k] += coeff.real * F(c, 2)
            vec_im[8 + k] += coeff.imag * F(c, 2)
            vec_re[128 + k] += -coeff.imag * F(c, 2)
            vec_im[128 + k] += coeff.real * F(c, 2)
        return vec_re, vec_im

    def bracket_basis(self, a, b):
        """Compute [E_a, E_b] or Cartan brackets in complex Chevalley basis."""
        pass

    def herm_to_chevalley(self, vec):
        """Convert 248-dim real Hermitian vector to dict {('H', i): F, ('E', r): complex_F}."""
        res = defaultdict(lambda: [F(0), F(0)])
        for i in range(8):
            if vec[i] != 0:
                res[("H", i)][0] += F(vec[i])
        for k, r in enumerate(self.pos_roots):
            xp = vec[8 + k]
            xm = vec[128 + k]
            c = c_root8(r)
            if xp != 0:
                res[("E", r)][0] += xp
                res[("E", e8.neg(r))][0] += c * xp
            if xm != 0:
                res[("E", r)][1] += xm
                res[("E", e8.neg(r))][1] -= c * xm
        return {k: v for k, v in res.items() if v[0] != 0 or v[1] != 0}

    def chevalley_bracket(self, d1, d2):
        """Exact bracket [d1, d2] in Chevalley dict representation."""
        out = defaultdict(lambda: [F(0), F(0)])
        for k1, (r1, i1) in d1.items():
            for k2, (r2, i2) in d2.items():
                # (r1 + i i1) * (r2 + i i2) = (r1*r2 - i1*i2) + i(r1*i2 + i1*r2)
                cr = r1 * r2 - i1 * i2
                ci = r1 * i2 + i1 * r2
                if cr == 0 and ci == 0:
                    continue
                t1, v1 = k1
                t2, v2 = k2
                if t1 == "H" and t2 == "H":
                    continue
                elif t1 == "H" and t2 == "E":
                    fac = PAIR(e8.node(v1), v2)
                    if fac != 0:
                        out[("E", v2)][0] += fac * cr
                        out[("E", v2)][1] += fac * ci
                elif t1 == "E" and t2 == "H":
                    fac = -PAIR(e8.node(v2), v1)
                    if fac != 0:
                        out[("E", v1)][0] += fac * cr
                        out[("E", v1)][1] += fac * ci
                else:
                    # [E_v1, E_v2]
                    if v1 == e8.neg(v2):
                        c = c_root8(v1)
                        for j in range(8):
                            if v1[j] != 0:
                                out[("H", j)][0] += c * v1[j] * cr
                                out[("H", j)][1] += c * v1[j] * ci
                    else:
                        s = e8.add(v1, v2)
                        if s in ROOTSET:
                            ep = eps_tits(v1, v2)
                            out[("E", s)][0] += ep * cr
                            out[("E", s)][1] += ep * ci
        return {k: v for k, v in out.items() if v[0] != 0 or v[1] != 0}

    def chevalley_to_herm_i(self, d):
        """Convert pure anti-Hermitian [Phi, T_j] = i * sum A_kj T_k -> real 248-dim A_{., j}."""
        vec = [F(0)] * 248
        # Multiply by -i: (cr + i ci) * (-i) = ci - i cr -> real Hermitian part!
        for k, (cr, ci) in d.items():
            # Wait: check hermiticity: we extract real coefficients of (-i * d)
            pass
        # Better: express (-i * d) directly in H_i, X^+_r, X^-_r
        # In (-i * d): coeff(E_r) = ci - i cr
        # Note H_i has coeff ci (and cr must be 0!)
        # For r > 0: coeff(E_r) = a_r + i b_r, coeff(E_{-r}) = c * (a_{-r} + i b_{-r})
        # X^+_r = E_r + c E_{-r}, X^-_r = i E_r - i c E_{-r}
        # So xp * X^+_r + xm * X^-_r has E_r coeff (xp + i xm) and E_{-r} coeff c (xp - i xm)
        # Hence xp = a_r, xm = b_r, and we assert a_{-r} == xp, b_{-r} == -xm!
        for j in range(8):
            if ("H", j) in d:
                cr, ci = d[("H", j)]
                assert cr == 0, f"Non-zero real part on H_{j}: {cr}"
                vec[j] = ci
        for idx, r in enumerate(self.pos_roots):
            cr_p, ci_p = d.get(("E", r), (F(0), F(0)))
            cr_m, ci_m = d.get(("E", e8.neg(r)), (F(0), F(0)))
            # Multiply by -i:
            ar, br = ci_p, -cr_p
            c = c_root8(r)
            am, bm = c * ci_m, -c * cr_m
            assert ar == am and br == -bm, f"Not anti-Hermitian on {r}: {(ar, br)} vs {(am, bm)}"
            vec[8 + idx] = ar
            vec[128 + idx] = br
        return vec

    def killing_chevalley(self, d1, d2):
        """Exact Killing form B(d1, d2) in Chevalley basis."""
        total_r = F(0)
        total_i = F(0)
        for i in range(8):
            if ("H", i) not in d1:
                continue
            r1, i1 = d1[("H", i)]
            for j in range(8):
                if ("H", j) not in d2:
                    continue
                r2, i2 = d2[("H", j)]
                c = CARTAN[i][j]
                total_r += c * (r1 * r2 - i1 * i2)
                total_i += c * (r1 * i2 + i1 * r2)
        for k, (r1, i1) in d1.items():
            if k[0] != "E":
                continue
            a = k[1]
            neg_k = ("E", e8.neg(a))
            if neg_k not in d2:
                continue
            r2, i2 = d2[neg_k]
            c = c_root8(a)
            total_r += c * (r1 * r2 - i1 * i2)
            total_i += c * (r1 * i2 + i1 * r2)
        return total_r, total_i

    def _verify_algebra(self):
        # Verify Jacobi and ad-invariance on a representative set of triples
        samples = [
            {("H", 3): [F(1), F(0)]},
            {("E", ROOTS[0]): [F(1), F(0)]},
            {("E", ROOTS[17]): [F(1), F(0)]},
            {("E", e8.neg(ROOTS[17])): [F(1), F(0)]},
            {("E", ROOTS[105]): [F(1), F(0)]},
            {("E", ROOTS[210]): [F(1), F(0)]},
        ]
        for x in samples:
            for y in samples:
                for z in samples:
                    t1 = self.chevalley_bracket(x, self.chevalley_bracket(y, z))
                    t2 = self.chevalley_bracket(y, self.chevalley_bracket(z, x))
                    t3 = self.chevalley_bracket(z, self.chevalley_bracket(x, y))
                    for k in set(t1) | set(t2) | set(t3):
                        sr = t1.get(k, [F(0), F(0)])[0] + t2.get(k, [F(0), F(0)])[0] + t3.get(k, [F(0), F(0)])[0]
                        si = t1.get(k, [F(0), F(0)])[1] + t2.get(k, [F(0), F(0)])[1] + t3.get(k, [F(0), F(0)])[1]
                        assert sr == 0 and si == 0
                    b1 = self.killing_chevalley(self.chevalley_bracket(x, y), z)
                    b2 = self.killing_chevalley(y, self.chevalley_bracket(x, z))
                    assert b1[0] + b2[0] == 0 and b1[1] + b2[1] == 0

    def ad_matrix_A(self, phi_vec):
        """Return exact 248 x 248 rational matrix A where [Phi, T_j] = i sum_k A_{kj} T_k."""
        phi_d = self.herm_to_chevalley(phi_vec)
        cols = []
        # Prebuild basis chevalley dicts for fast evaluation
        for j in range(248):
            e_j = [F(0)] * 248
            e_j[j] = F(1)
            tj_d = self.herm_to_chevalley(e_j)
            br = self.chevalley_bracket(phi_d, tj_d)
            cols.append(self.chevalley_to_herm_i(br))
        A = [[cols[j][i] for j in range(248)] for i in range(248)]
        # Verify G A = -A^T G (skew-adjointness)
        GA = frac_mat_mul(self.G, A)
        for i in range(248):
            for j in range(i, 248):
                assert GA[i][j] + GA[j][i] == 0, f"Skew-adjointness failed at ({i}, {j})"
        return A


def compute_A_fast(che, phi_vec):
    """Fast exact 248 x 248 matrix A using direct root-table lookups (verified against E8Chevalley)."""
    phi_h = [F(phi_vec[i]) for i in range(8)]
    phi_xp = [F(phi_vec[8 + k]) for k in range(120)]
    phi_xm = [F(phi_vec[128 + k]) for k in range(120)]

    # Build sparse A directly via chevalley_bracket on nonzero components of phi
    phi_d = che.herm_to_chevalley(phi_vec)
    A = [[F(0)] * 248 for _ in range(248)]

    # Cartan columns j = 0..7: [Phi, H_j] = sum_{r > 0} ...
    for j in range(8):
        n_j = e8.node(j)
        for k, r in enumerate(che.pos_roots):
            p = PAIR(n_j, r)
            if p == 0:
                continue
            # [X^+_r, H_j] = i p X^-_r ; [X^-_r, H_j] = -i p X^+_r
            if phi_xp[k] != 0:
                A[128 + k][j] += phi_xp[k] * p
            if phi_xm[k] != 0:
                A[8 + k][j] -= phi_xm[k] * p

    # Root columns X^+_r, X^-_r
    # First the Cartan part of Phi: [H_phi, X^+_r] = -i (phi_h, r) X^-_r ; [H_phi, X^-_r] = i (phi_h, r) X^+_r
    for k, r in enumerate(che.pos_roots):
        pr = PAIR(phi_h, r)
        if pr != 0:
            A[128 + k][8 + k] -= pr
            A[8 + k][128 + k] += pr

    # Non-Cartan part of Phi: only nonzero (phi_xp[k0], phi_xm[k0])!
    for k0, r0 in enumerate(che.pos_roots):
        axp = phi_xp[k0]
        axm = phi_xm[k0]
        if axp == 0 and axm == 0:
            continue
        c0 = c_root8(r0)
        # Iterate over all 120 positive roots r
        for k, r in enumerate(che.pos_roots):
            if k == k0:
                # [X^+_r0, X^+_r0] = 0, [X^-_r0, X^-_r0] = 0
                # [X^+_r0, X^-_r0] = -2i H_r0 ; [X^-_r0, X^+_r0] = +2i H_r0
                if axp != 0:
                    for j in range(8):
                        if r0[j] != 0:
                            A[j][128 + k] -= 2 * axp * r0[j]
                if axm != 0:
                    for j in range(8):
                        if r0[j] != 0:
                            A[j][8 + k] += 2 * axm * r0[j]
                continue
            # r != r0: compute [Phi_r0, E_r + c E_{-r}] and [Phi_r0, i(E_r - c E_{-r})] via chevalley
            phi_part = {}
            if axp != 0 or axm != 0:
                phi_part[("E", r0)] = [axp, axm]
                phi_part[("E", e8.neg(r0))] = [c0 * axp, -c0 * axm]
            c = c_root8(r)
            xp_d = {("E", r): [F(1), F(0)], ("E", e8.neg(r)): [F(c), F(0)]}
            xm_d = {("E", r): [F(0), F(1)], ("E", e8.neg(r)): [F(0), F(-c)]}
            col_p = che.chevalley_to_herm_i(che.chevalley_bracket(phi_part, xp_d))
            col_m = che.chevalley_to_herm_i(che.chevalley_bracket(phi_part, xm_d))
            for i in range(248):
                if col_p[i] != 0:
                    A[i][8 + k] += col_p[i]
                if col_m[i] != 0:
                    A[i][128 + k] += col_m[i]

    GA = frac_mat_mul(che.G, A)
    for i in range(248):
        for j in range(i, 248):
            assert GA[i][j] + GA[j][i] == 0
    return A


# ---------------------------------------------------------------------------
# TEST 1: Full 248-dim spectrum of W7-2's V_YM = 0 D-flat 45 + 15 vacuum
# ---------------------------------------------------------------------------

def run_test1(che, sec):
    t0 = time.time()
    print("=== TEST 1: Full 248-Dim Spectrum of W7-2 D-Flat 45 + 15 Vacuum ===")

    # Exact Cartans from W7-2
    H_BL = [F(-2, 3), F(-1), F(-4, 3), F(-2), F(-1), F(0), F(0), F(0)]
    H_Y = [F(-1, 3), F(-1, 2), F(-2, 3), F(-1), F(0), F(0), F(0), F(0)]
    H_T3R = [F(0), F(0), F(0), F(0), F(1, 2), F(0), F(0), F(0)]
    H_T3L = [F(0), F(1, 2), F(0), F(0), F(0), F(0), F(0), F(0)]

    # Solve CARTAN * H_A3 = (0, 0, 0, 0, 0, 1, -1, 0) for a = (1, 0, 0, -1) on copy1..4
    C_inv = frac_inv([[F(x) for x in row] for row in CARTAN])
    rhs_a3 = [F(0), F(0), F(0), F(0), F(0), F(1), F(-1), F(0)]
    H_A3 = frac_mat_vec(C_inv, rhs_a3)
    assert all(x.denominator == 1 for x in H_A3)

    # Verify charges on copy1..4
    bl_expected = {"u": F(1, 3), "d": F(1, 3), "Q": F(1, 3), "u^c": F(-1, 3), "d^c": F(-1, 3), "L": F(-1), "e^c": F(1), "nu^c": F(1)}
    for r in sec["matter_pos64"]:
        cp = sec["copy_map"][r]
        expected_a3 = {1: 1, 2: 0, 3: 0, 4: -1}[cp]
        assert PAIR(H_A3, r) == expected_a3
        assert PAIR(H_Y, r) == charges.hyper_A(r)
        assert PAIR(H_BL, r) == bl_expected[sec["species_map"][r]]

    # nu^c_4 root and X^+_{nuc4}
    nuc4_neg = (-2, -3, -4, -6, -5, -3, -2, -1)
    assert nuc4_neg in ROOTSET and sec["species_map"][nuc4_neg] == "nu^c" and sec["copy_map"][nuc4_neg] == 4
    r_nuc4 = e8.neg(nuc4_neg)  # positive root (2, 3, 4, 6, 5, 3, 2, 1)
    k_nuc4 = che.pos_idx[r_nuc4]

    # Check [H_BL + H_A3, X^+_{nuc4}] = 0
    H_sum = [H_BL[i] + H_A3[i] for i in range(8)]
    assert PAIR(H_sum, r_nuc4) == 0

    phi_H = H_sum + [F(0)] * 240
    phi_X = [F(0)] * 248
    phi_X[8 + k_nuc4] = F(1)
    phi_Xpm = [F(0)] * 248
    phi_Xpm[8 + k_nuc4] = F(1)
    phi_Xpm[128 + k_nuc4] = F(1)

    A_H = compute_A_fast(che, phi_H)
    A_X = compute_A_fast(che, phi_X)
    A_Xpm = compute_A_fast(che, phi_Xpm)

    # Verify [A_H, A_X] == 0 and [A_H, A_Xpm] == 0!
    AH_AX = frac_mat_mul(A_H, A_X)
    AX_AH = frac_mat_mul(A_X, A_H)
    for i in range(248):
        for j in range(248):
            assert AH_AX[i][j] == AX_AH[i][j], "A_H and A_X did not commute!"

    A_DW = [[A_H[i][j] + A_X[i][j] for j in range(248)] for i in range(248)]
    M2_DW = [[-x for x in row] for row in frac_mat_mul(A_DW, A_DW)]

    # Verify exact V_YM(Phi_1, Phi_2) = 0 for Phi_1 = H_BL + H_A3, Phi_2 = X^+_{nuc4}
    # Check Killing norm of commutator [Phi_1, Phi_2]
    d_phi1 = che.herm_to_chevalley(phi_H)
    d_phi2 = che.herm_to_chevalley(phi_X)
    comm_12 = che.chevalley_bracket(d_phi1, d_phi2)
    assert len(comm_12) == 0, "V_YM != 0!"

    # Connected components of M2_DW and A_DW on the 248 basis
    adj = [set() for _ in range(248)]
    for i in range(248):
        for j in range(248):
            if A_DW[i][j] != 0 or M2_DW[i][j] != 0:
                adj[i].add(j)
                adj[j].add(i)
    seen = [False] * 248
    blocks = []
    for i in range(248):
        if not seen[i]:
            comp = []
            stack = [i]
            seen[i] = True
            while stack:
                u = stack.pop()
                comp.append(u)
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        stack.append(w)
            blocks.append(sorted(comp))

    # Basis labels for each of 248 indices
    def idx_label(idx):
        if idx < 8:
            return f"H_{idx}"
        k = (idx - 8) % 120
        pm = "+" if idx < 128 else "-"
        r = che.pos_roots[k]
        nr = e8.neg(r)
        s_p = f"{sec['sector_of'][r]}:{sec['species_map'][r]}"
        if r in sec["copy_map"]:
            s_p += f"(c{sec['copy_map'][r]})"
        s_m = f"{sec['sector_of'][nr]}:{sec['species_map'][nr]}"
        if nr in sec["copy_map"]:
            s_m += f"(c{sec['copy_map'][nr]})"
        return f"X{pm}[{s_p} | {s_m}]"

    # Compute exact eigenvalue spectrum across blocks using G-orthogonalization / exact rational eigenvalues
    # Since M2_DW eigenvalues from W7-2 are rational squares (k/3)^2, check exact rational eigenvalues!
    cand_eigs = [F(k * k, 9) for k in range(0, 15)]
    eig_counts = Counter()
    zero_modes_detail = []
    block_summaries = []

    for comp in blocks:
        sz = len(comp)
        sub_M2 = [[M2_DW[r][c] for c in comp] for r in comp]
        sub_A = [[A_DW[r][c] for c in comp] for r in comp]
        # Check which candidate rational eigenvalues match
        found_dims = {}
        tot_found = 0
        for ev in cand_eigs:
            shifted = [[sub_M2[i][j] - (ev if i == j else F(0)) for j in range(sz)] for i in range(sz)]
            ns = frac_nullspace(shifted)
            if ns:
                found_dims[str(ev)] = len(ns)
                eig_counts[str(ev)] += len(ns)
                tot_found += len(ns)
                if ev == 0:
                    for v in ns:
                        nz = [(idx_label(comp[p]), str(v[p])) for p in range(sz) if v[p] != 0]
                        zero_modes_detail.append(nz)
        assert tot_found == sz, f"Non-rational eigenvalue in block {comp}: {found_dims} vs {sz}"
        block_summaries.append({"size": sz, "labels": [idx_label(x) for x in comp], "eigs": found_dims})

    assert sum(eig_counts.values()) == 248

    # Sector-by-sector exact SM breakdown of M^2 = 0 vs M^2 > 0
    # Compute projection of each basis direction and each SM irrep onto ker(M2_DW)
    ker_DW = frac_nullspace(M2_DW)
    assert len(ker_DW) == 34

    # Check exact M^2 action on every SM sector:
    # Build SM subspace projections:
    # For Cartan: H_0..H_7; for each root pair {r, -r}: X^+_r, X^-_r
    # Even better: check in complex Chevalley basis E_a (a in ROOTS) + H_i!
    # Wait: ad(V_DW) maps complex E_a -> linear combinations of E_b and H_i!
    # Let's analyze each SM irrep in complex root space (since G_{SM} is unbroken, M^2 preserves each (colour, T3L, Y) eigenspace!).
    sm_irreps = defaultdict(list)
    for r in ROOTS:
        c = (PAIR(r, e8.node(0)), PAIR(r, e8.node(2)))
        t2 = PAIR(r, e8.node(1))
        y = charges.hyper_A(r)
        sm_irreps[(c, t2, y)].append(("E", r))
    for i in range(8):
        sm_irreps[((0, 0), 0, F(0))].append(("H", i))

    # Build exact 248 x 248 complex representation of ad(V_DW) in basis (H_0..H_7, E_r for r in ROOTS)
    # Wait: in Hermitian basis, we already know ker_DW (34 real modes) and M2_DW (exact rational matrix)!
    # Let's check for EVERY root pair {r, -r} (or individual root E_r in complexification) what its M^2 projection onto ker_DW is!
    # Complex vector for E_r in real Hermitian basis is v_re + i v_im; E_r is in ker(M2_DW) iff BOTH v_re and v_im are in ker(M2_DW) (since M2_DW is real!).
    # Wait: since V_DW is Hermitian, M^2 = ad(V_DW)^dag ad(V_DW) is real on Hermitian basis, so on complex E_r,
    # M^2(E_r) = sum c_s E_s + ... where for any complex irrep (c, t2, y) != (0,0,0), E_r and E_{-r} have OPPOSITE SM quantum numbers!
    # Wait: ad(X^+_{nuc4}) maps (c, t2, y) -> (c, t2, y) because nu^c_4 is an SM singlet!
    # So inside each (c, t2, y) root list (say 18 T + 12 dbar^c for (3,1)_{-1/3}), ad(V_DW) acts DIRECTLY on the complex span of those roots!
    irrep_spectra = {}
    for key, basis_items in sorted(sm_irreps.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2])):
        # Construct exact matrix of ad(V_DW) on this complex SM eigenspace (wait: ad(V_DW) maps real Hermitian -> i real Hermitian,
        # in Chevalley basis, [H + E_{r0} + c0 E_{-r0}, x] is purely real in Chevalley dict!)
        n_b = len(basis_items)
        idx_b = {it: idx for idx, it in enumerate(basis_items)}
        d_V = che.herm_to_chevalley([phi_H[i] + phi_X[i] for i in range(248)])
        # Build real matrix D where [V_DW, b_j] = sum_i D_{ij} b_i (check!)
        D = [[F(0)] * n_b for _ in range(n_b)]
        for j, it in enumerate(basis_items):
            d_it = {it: [F(1), F(0)]}
            br = che.chevalley_bracket(d_V, d_it)
            for k_br, (cr, ci) in br.items():
                assert ci == 0, f"Complex coeff in Chevalley bracket: {ci}"
                assert k_br in idx_b, f"Escaped SM irrep {key} -> {k_br}"
                D[idx_b[k_br]][j] += cr
        # Note: ad(V_DW)^dag in Killing inner product:
        # Build G_sub on basis_items (note E_r pairs with E_{-r}, so for (c,t2,y)!=(0,0,0), adjoint is in (-c,-t2,-y)!
        # Better: M^2 = ad(V_DW)^dag ad(V_DW) = -ad(V_DW)^2 because V_DW is anti-Hermitian? NO: V_DW is HERMITIAN, so ad(V_DW)^dag = ad(V_DW)!
        # Wait: let's check B([V, X], [V, Y]) = -B(X, [V, [V, Y]])?
        # By ad-invariance: B([V, X], Z) + B(X, [V, Z]) = 0 -> ad(V)^T = -ad(V) wrt B!
        # Wait: for Hermitian form <X, Y> = B(X^dag, Y):
        # <X, ad(V) Y> = B(X^dag, [V, Y]) = -B([V, X^dag], Y) = -B(([V^dag, X])^dag, Y) ... Wait:
        # ([V, X])^dag = [X^dag, V^dag] = -[V, X^dag] -> [V, X^dag] = -([V, X])^dag!
        # So <X, ad(V) Y> = -B(-([V, X])^dag, Y) = +B(([V, X])^dag, Y) = <ad(V) X, Y>!
        # Thus ad(V) IS HERMITIAN wrt <X, Y> = B(X^dag, Y), so M^2 = ad(V)^dag ad(V) = + ad(V)^2 on complex Chevalley space!
        M2_c = frac_mat_mul(D, D)
        # Check eigenvalues of M2_c on this SM irrep
        eigs_c = {}
        tot_c = 0
        for ev in cand_eigs:
            sh = [[M2_c[i][j] - (ev if i == j else F(0)) for j in range(n_b)] for i in range(n_b)]
            ns = frac_nullspace(sh)
            if ns:
                eigs_c[str(ev)] = len(ns)
                tot_c += len(ns)
        assert tot_c == n_b, f"Irrep {key} missing eigs: {tot_c} vs {n_b}"
        # Sector composition of basis_items and zero modes
        comp_counts = Counter()
        for it in basis_items:
            if it[0] == "H":
                comp_counts["Cartan"] += 1
            else:
                r = it[1]
                tag = sec["sector_of"][r] + ":" + sec["species_map"][r]
                if r in sec["copy_map"]:
                    tag += f"_c{sec['copy_map'][r]}"
                comp_counts[tag] += 1
        zero_vecs = frac_nullspace(M2_c)
        zero_support = []
        for v in zero_vecs:
            terms = []
            for j, coeff in enumerate(v):
                if coeff != 0:
                    it = basis_items[j]
                    if it[0] == "H":
                        terms.append((f"H_{it[1]}", str(coeff)))
                    else:
                        r = it[1]
                        lbl = f"{sec['sector_of'][r]}:{sec['species_map'][r]}"
                        if r in sec["copy_map"]:
                            lbl += f"(c{sec['copy_map'][r]})"
                        elif sec["sector_of"][r] in ("higgs24", "coltrip36"):
                            lbl += f"[{r[5]},{r[6]},{r[7]}]"
                        terms.append((lbl, str(coeff)))
            zero_support.append(terms)

        # Special audit for coltrip36 + d^c: check T <-> Tbar pairing in M^2_c and D!
        # Note: (3,1)_{-1/3} has T (coltrip36) + dbar^c (-copy1..-4).
        # Wait: Tbar is in (3bar, 1)_{+1/3} = conjugate irrep!
        # Let's check exact matrix D on (3,1)_{-1/3} AND whether (T, Tbar) pairs!
        # Note in complexified D_5, T and Tbar sit in opposite irreps (3,1)_{-1/3} and (3bar,1)_{+1/3},
        # so the Dirac mass pairing between (3,1)_{-1/3} and (3bar,1)_{+1/3} IS the operator D acting on (3,1)_{-1/3}
        # (since Tbar^dag transforms as (3,1)_{-1/3}!).
        extra = {}
        if key == ((1, 0), 0, F(-1, 3)):  # one color component of (3,1)_{-1/3}: 6 T + 4 dbar^c
            # Inspect exact nonzero entries of D (10 x 10)
            t_idx = [j for j, it in enumerate(basis_items) if sec["sector_of"][it[1]] == "coltrip36"]
            d_idx = [j for j, it in enumerate(basis_items) if sec["sector_of"][it[1]] == "matter_neg"]
            # Check subblocks D_TT, D_Td, D_dT, D_dd
            d_tt = [[str(D[i][j]) for j in t_idx] for i in t_idx]
            d_td = [[str(D[i][j]) for j in d_idx] for i in t_idx]
            d_dd = [[str(D[i][j]) for j in d_idx] for i in d_idx]
            t_labels = [(sec["species_map"][basis_items[i][1]], basis_items[i][1][5]) for i in t_idx]
            d_labels = [sec["copy_map"][basis_items[i][1]] for i in d_idx]
            extra = {
                "T_count": len(t_idx) * 3,
                "dbar_count": len(d_idx) * 3,
                "T_labels": t_labels,
                "dbar_copies": d_labels,
                "D_TT_nonzero": sum(1 for row in d_tt for x in row if x != "0"),
                "D_Td_nonzero": sum(1 for row in d_td for x in row if x != "0"),
                "D_dd_nonzero": sum(1 for row in d_dd for x in row if x != "0"),
                "D_TT": d_tt,
                "D_Td": d_td,
                "D_dd": d_dd,
            }
        if key == ((0, 0), 1, F(1, 2)):  # T3L=+1/2 component of (1,2)_{1/2}: 6 H_u + 4 Lbar
            hu_idx = [j for j, it in enumerate(basis_items) if sec["sector_of"][it[1]] == "higgs24"]
            lb_idx = [j for j, it in enumerate(basis_items) if sec["sector_of"][it[1]] == "matter_neg"]
            d_hh = [[str(D[i][j]) for j in hu_idx] for i in hu_idx]
            d_hl = [[str(D[i][j]) for j in lb_idx] for i in hu_idx]
            d_ll = [[str(D[i][j]) for j in lb_idx] for i in lb_idx]
            extra = {
                "Hu_count": len(hu_idx) * 2,
                "Lbar_count": len(lb_idx) * 2,
                "Hu_trips": [(basis_items[i][1][5], basis_items[i][1][6], basis_items[i][1][7]) for i in hu_idx],
                "Lbar_copies": [sec["copy_map"][basis_items[i][1]] for i in lb_idx],
                "D_HH_nonzero": sum(1 for row in d_hh for x in row if x != "0"),
                "D_HL_nonzero": sum(1 for row in d_hl for x in row if x != "0"),
                "D_LL_nonzero": sum(1 for row in d_ll for x in row if x != "0"),
                "D_HL": d_hl,
            }

        k_str = f"c={key[0]}, 2T3={key[1]}, Y={key[2]}"
        irrep_spectra[k_str] = {
            "dim": n_b,
            "composition": dict(comp_counts),
            "M2_eigs": eigs_c,
            "zero_modes": zero_support,
            "extra": extra,
        }

    # Also test chiral restriction: what if -copy1..-3 are projected out (only copy1..3 Weyl fermions exist)?
    # Check what X^+_{nuc4} pairs in D without Cartan terms, i.e., [X^+_{nuc4}, r] for all 240 roots!
    nuc4_links = []
    d_X_ch = che.herm_to_chevalley(phi_X)
    for r in ROOTS:
        br = che.chevalley_bracket(d_X_ch, {("E", r): [F(1), F(0)]})
        if br:
            targets = []
            for k_br, (cr, ci) in br.items():
                if k_br[0] == "H":
                    targets.append(f"H_{k_br[1]}({cr})")
                else:
                    rt = k_br[1]
                    tg = f"{sec['sector_of'][rt]}:{sec['species_map'][rt]}"
                    if rt in sec["copy_map"]:
                        tg += f"(c{sec['copy_map'][rt]})"
                    targets.append(f"{tg}({cr})")
            src = f"{sec['sector_of'][r]}:{sec['species_map'][r]}"
            if r in sec["copy_map"]:
                src += f"(c{sec['copy_map'][r]})"
            nuc4_links.append((src, targets))

    # Summarize unique link patterns of X^+_{nuc4}
    link_patterns = Counter()
    for src, tgs in nuc4_links:
        link_patterns[(src, tuple(sorted(tgs)))] += 1

    print(f"  248-dim M^2 eigenvalues: {dict(eig_counts)}")
    print(f"  Total zero modes: {len(ker_DW)}")
    for k_str, info in irrep_spectra.items():
        if info["zero_modes"] or "extra" in info and info["extra"]:
            print(f"  Irrep {k_str}: dim={info['dim']}, eigs={info['M2_eigs']}, zeros={len(info['zero_modes'])}")
    print(f"  X^+_nuc4 nonzero links total={len(nuc4_links)}, distinct patterns={len(link_patterns)}")
    print(f"  Test 1 done in {time.time() - t0:.2f}s")

    return {
        "H_BL": [str(x) for x in H_BL],
        "H_A3": [str(x) for x in H_A3],
        "r_nuc4": list(r_nuc4),
        "V_YM": 0,
        "eig_counts_248": dict(eig_counts),
        "num_zero_modes": len(ker_DW),
        "irrep_spectra": irrep_spectra,
        "nuc4_link_patterns": {f"{k[0]} -> {list(k[1])}": v for k, v in sorted(link_patterns.items())},
    }


# ---------------------------------------------------------------------------
# TEST 2: Exhaustive Z_5 x Z_M (M = 2..7) & Z_5 x P_F / W(A_4) Scan
# ---------------------------------------------------------------------------

def run_test2(sec):
    t0 = time.time()
    print("=== TEST 2: Exhaustive Z_5 x Z_M (M=2..7) & Z_5 x P_F / W(A_4) Scan ===")

    # Partition all 240 roots by Z_5 grade k_1 = r[4] % 5
    z5_sectors = defaultdict(list)
    for r in ROOTS:
        z5_sectors[r[4] % 5].append(r)
    assert {k: len(v) for k, v in z5_sectors.items()} == {0: 40, 1: 50, 2: 50, 3: 50, 4: 50}

    # Build exact 5-weights and 10-weights for SU(5)_{hid} from W7-1:
    # W_{hid}(v) = q_0 v_4 + (q_1 - q_0) v_5 + (q_2 - q_1) v_6 + (q_3 - q_2) v_7
    # Test basis vectors e_a (a=0..4) in SU(5)_{hid}
    def hid_weights(r):
        # Returns tuple of 5 ints summing to 0? No: 10_a -> e_a, 5bar_{ab} -> e_a+e_b, 1_{a-b} -> e_a-e_b
        # Since W_{hid}(r) = q_0 r_4 + (q_1-q_0) r_5 + (q_2-q_1) r_6 + (q_3-q_2) r_7
        # = q_0 (r_4 - r_5) + q_1 (r_5 - r_6) + q_2 (r_6 - r_7) + q_3 r_7
        # and sum q_a = 0 -> q_4 = -(q_0+q_1+q_2+q_3), so shifting by q_4 doesn't work unless we add multiple of r_4%5!
        # Let's extract exact index a (for k_1=1), (a,b) (for k_1=2), etc. using standard basis q = e_i - e_4:
        # Actually W_{hid} is a linear form in (q_0..q_4) with sum q_a = 0:
        c0 = r[4] - r[5]
        c1 = r[5] - r[6]
        c2 = r[6] - r[7]
        c3 = r[7]
        #Wait: on k_1 = 1 (10_a), r_4 in {1, -4}! Specifically if r_4 == -4, then (r_4 - r_5) uses -4,
        # and adding 5*(something) -> remember sum q_a = 0!
        # Wait: let's check what (r[4], r[5], r[6], r[7]) actually takes on k_1=1 and k_1=2!
        return (c0, c1, c2, c3)

    # Identify exact SU(5)_{hid} indices a in {0..4} for k_1=1 (10_a), {a,b} for k_1=2 (5bar_{ab}),
    # {a,b} complement for k_1=3 (5_{abbar}), a for k_1=4 (10bar_a), (a,b) for k_1=0 (1_{a-b})
    ten_roots = defaultdict(list)       # a -> 10 roots
    fivebar_roots = defaultdict(list)   # (a,b) -> 5 roots
    five_roots = defaultdict(list)      # (a,b) complement -> 5 roots
    tenbar_roots = defaultdict(list)    # a -> 10 roots
    singlet_roots = {}                  # (a,b) -> 1 root in (1, 24)

    def eval_q(r, q):
        return q[0] * r[4] + (q[1] - q[0]) * r[5] + (q[2] - q[1]) * r[6] + (q[3] - q[2]) * r[7]

    # Basis q vectors: use 5 test q's where q_a = 4 if a == i else -1 (sum = 0)
    q_probes = [[4 if a == i else -1 for a in range(5)] for i in range(5)]
    for r in z5_sectors[1]:
        vals = [eval_q(r, qp) for qp in q_probes]
        a = vals.index(4)
        assert vals == [4 if i == a else -1 for i in range(5)]
        ten_roots[a].append(r)
    for r in z5_sectors[4]:
        vals = [eval_q(r, qp) for qp in q_probes]
        a = vals.index(-4)
        assert vals == [-4 if i == a else 1 for i in range(5)]
        tenbar_roots[a].append(r)
    for r in z5_sectors[2]:
        vals = [eval_q(r, qp) for qp in q_probes]
        ab = tuple(i for i in range(5) if vals[i] == 3)
        assert len(ab) == 2 and all(vals[i] == -2 for i in range(5) if i not in ab)
        fivebar_roots[ab].append(r)
    for r in z5_sectors[3]:
        vals = [eval_q(r, qp) for qp in q_probes]
        ab = tuple(i for i in range(5) if vals[i] == -3)
        assert len(ab) == 2 and all(vals[i] == 2 for i in range(5) if i not in ab)
        five_roots[ab].append(r)
    for r in z5_sectors[0]:
        if charges.colour(r) == (0, 0) and PAIR(r, e8.node(1)) == 0 and charges.hyper_A(r) == 0:
            vals = [eval_q(r, qp) for qp in q_probes]
            a = vals.index(5)
            b = vals.index(-5)
            singlet_roots[(a, b)] = r

    assert len(ten_roots) == 5 and all(len(v) == 10 for v in ten_roots.values())
    assert len(fivebar_roots) == 10 and all(len(v) == 5 for v in fivebar_roots.values())
    assert len(five_roots) == 10 and all(len(v) == 5 for v in five_roots.values())
    assert len(tenbar_roots) == 5 and all(len(v) == 10 for v in tenbar_roots.values())
    assert len(singlet_roots) == 20

    # SM species inside Z_5 (k_1 = 0..4) using colour, T3L, Y
    # Inside k_1=1 (10_a): Q (6), u^c (3), e^c (1)
    # Inside k_1=2 (5bar_{ab}): d^c (3), L (2)
    # Inside k_1=3 (5_{ab}): T (3), H_u (2)
    # Inside k_1=4 (10bar_a): Qbar (6), ubar^c (3), ebar^c (1)
    def z5_sm_type(r):
        k1 = r[4] % 5
        y = charges.hyper_A(r)
        if k1 == 0:
            if charges.colour(r) == (0, 0) and PAIR(r, e8.node(1)) == 0 and y == 0:
                return "singlet_24"
            if abs(y) == F(5, 6):
                return "X_Y"
            return "smGauge8"
        if k1 == 1:
            if y == F(1, 6): return "Q"
            if y == F(-2, 3): return "u^c"
            if y == F(1): return "e^c"
        if k1 == 2:
            if y == F(1, 3): return "d^c"
            if y == F(-1, 2): return "L"
        if k1 == 3:
            if y == F(-1, 3): return "T"
            if y == F(1, 2): return "H_u"
        if k1 == 4:
            if y == F(-1, 6): return "Qbar"
            if y == F(2, 3): return "ubar^c"
            if y == F(-1): return "ebar^c"
        raise ValueError(f"Unexpected root {r} in k1={k1}")

    root_type = {r: z5_sm_type(r) for r in ROOTS}
    # Check v_3 values on X_Y and on Q, u^c, e^c, d^c, L, T, H_u
    v3_by_type = defaultdict(set)
    for r in ROOTS:
        v3_by_type[root_type[r]].add(r[3])

    # Precompute root tuples (r3, r4, r5, r6, r7, mult_id, type) for fast M=2..7 scan
    # Even faster: represent each multiplet (10_a, 5bar_{ab}, etc.) by one representative root of each SM component!
    reps_10 = {}
    for a in range(5):
        reps_10[a] = {
            "Q": next(r for r in ten_roots[a] if root_type[r] == "Q"),
            "u^c": next(r for r in ten_roots[a] if root_type[r] == "u^c"),
            "e^c": next(r for r in ten_roots[a] if root_type[r] == "e^c"),
        }
    reps_10bar = {}
    for a in range(5):
        reps_10bar[a] = {
            "Qbar": next(r for r in tenbar_roots[a] if root_type[r] == "Qbar"),
            "ubar^c": next(r for r in tenbar_roots[a] if root_type[r] == "ubar^c"),
            "ebar^c": next(r for r in tenbar_roots[a] if root_type[r] == "ebar^c"),
        }
    reps_5bar = {}
    for ab in sorted(fivebar_roots):
        reps_5bar[ab] = {
            "d^c": next(r for r in fivebar_roots[ab] if root_type[r] == "d^c"),
            "L": next(r for r in fivebar_roots[ab] if root_type[r] == "L"),
        }
    reps_5 = {}
    for ab in sorted(five_roots):
        reps_5[ab] = {
            "T": next(r for r in five_roots[ab] if root_type[r] == "T"),
            "H_u": next(r for r in five_roots[ab] if root_type[r] == "H_u"),
        }
    xy_reps = [r for r in z5_sectors[0] if root_type[r] == "X_Y"]

    # Check if r[3..7] is invariant across all color/weak members of the same SM component inside 10_a, 5bar_{ab}!
    for a in range(5):
        for sp in ("Q", "u^c", "e^c"):
            vals = {(r[3], r[4], r[5], r[6], r[7]) for r in ten_roots[a] if root_type[r] == sp}
            assert len(vals) == 1, f"Non-constant r[3..7] in 10_{a} {sp}: {vals}"
    for ab in fivebar_roots:
        for sp in ("d^c", "L"):
            vals = {(r[3], r[4], r[5], r[6], r[7]) for r in fivebar_roots[ab] if root_type[r] == sp}
            assert len(vals) == 1
    for ab in five_roots:
        for sp in ("T", "H_u"):
            vals = {(r[3], r[4], r[5], r[6], r[7]) for r in five_roots[ab] if root_type[r] == sp}
            assert len(vals) == 1

    # Exhaustive Z_5 x Z_M scan (M = 2..7)
    import itertools
    scan_summary = {}
    k2_zero_pure_winners = []
    k2_zero_net_winners = []
    multi_sector_candidates = []

    for M in range(2, 8):
        n_total = 0
        n_prim = 0
        n_no_lq = 0
        n_pure_3gen_dt = 0
        n_net_3gen_dt = 0
        n_multi_3gen_dt = 0
        n_multi_anarchy = 0
        n_all_pass = 0

        for w in itertools.product(range(M), repeat=5):
            n_total += 1
            a3, a4, a5, a6, a7 = w
            if math.gcd(M, math.gcd(a3, math.gcd(a4, math.gcd(a5, math.gcd(a6, a7))))) != 1:
                continue
            n_prim += 1

            def k2(r):
                return (a3 * r[3] + a4 * r[4] + a5 * r[5] + a6 * r[6] + a7 * r[7]) % M

            # (a) Check 0 leptoquarks in (0, 0)
            if any(k2(r) == 0 for r in xy_reps):
                continue
            n_no_lq += 1

            # Check k_2 = 0 invariant sector counts
            c_Q = sum(1 for a in range(5) if k2(reps_10[a]["Q"]) == 0)
            c_Qbar = sum(1 for a in range(5) if k2(reps_10bar[a]["Qbar"]) == 0)
            c_uc = sum(1 for a in range(5) if k2(reps_10[a]["u^c"]) == 0)
            c_ub = sum(1 for a in range(5) if k2(reps_10bar[a]["ubar^c"]) == 0)
            c_ec = sum(1 for a in range(5) if k2(reps_10[a]["e^c"]) == 0)
            c_eb = sum(1 for a in range(5) if k2(reps_10bar[a]["ebar^c"]) == 0)
            c_dc = sum(1 for ab in reps_5bar if k2(reps_5bar[ab]["d^c"]) == 0)
            c_T = sum(1 for ab in reps_5 if k2(reps_5[ab]["T"]) == 0)
            c_L = sum(1 for ab in reps_5bar if k2(reps_5bar[ab]["L"]) == 0)
            c_Hu = sum(1 for ab in reps_5 if k2(reps_5[ab]["H_u"]) == 0)

            # Pure chiral 3-gen + >= 1 (H_u + H_d) + 0 triplets at k_2 = 0:
            # Wait: at k_2 = 0, L and H_d are identical SM reps (1,2)_{-1/2} in k_1 = 2,
            # while H_u is (1,2)_{+1/2} in k_1 = 3.
            # So pure chiral 3 gen + n_H (H_u + H_d) + 0 T means:
            # c_Q = c_uc = c_ec = c_dc = 3, c_Qbar = c_ub = c_eb = c_T = 0, c_Hu >= 1, c_L == 3 + c_Hu!
            pure_ok = (
                c_Q == 3 and c_uc == 3 and c_ec == 3 and c_dc == 3
                and c_Qbar == 0 and c_ub == 0 and c_eb == 0 and c_T == 0
                and c_Hu >= 1 and c_L == 3 + c_Hu
            )
            # Net chiral 3-gen + DT (allowing vectorlike pairs to decouple, EXCEPT requiring 0 excess massless triplets T==0 or net_dc==3):
            net_ok = (
                (c_Q - c_Qbar) == 3 and (c_uc - c_ub) == 3 and (c_ec - c_eb) == 3
                and (c_dc - c_T) == 3 and (c_L - c_Hu) == 3 and c_Hu >= 1 and c_T == 0
            )
            if pure_ok:
                n_pure_3gen_dt += 1
                k2_zero_pure_winners.append((M, w, (c_Q, c_uc, c_ec, c_dc, c_L, c_Hu, c_T)))
            if net_ok:
                n_net_3gen_dt += 1
                k2_zero_net_winners.append((M, w, (c_Q, c_Qbar, c_uc, c_ub, c_ec, c_eb, c_dc, c_T, c_L, c_Hu)))

            # Check multi-sector:
            # Can any sector (1, k_Q), (1, k_uc), (1, k_ec) each hold 3 states, AND (2, k_dc), (2, k_L) hold 3 states,
            # AND some Higgs sector (3, k_Hu), (2, k_Hd) hold >=1 H_u + >=1 H_d with 0 T in (3, k_Hu)?
            cnt_Q = Counter(k2(reps_10[a]["Q"]) for a in range(5))
            cnt_uc = Counter(k2(reps_10[a]["u^c"]) for a in range(5))
            cnt_ec = Counter(k2(reps_10[a]["e^c"]) for a in range(5))
            cnt_dc = Counter(k2(reps_5bar[ab]["d^c"]) for ab in reps_5bar)
            cnt_L = Counter(k2(reps_5bar[ab]["L"]) for ab in reps_5bar)
            cnt_Hu = Counter(k2(reps_5[ab]["H_u"]) for ab in reps_5)
            cnt_T = Counter(k2(reps_5[ab]["T"]) for ab in reps_5)

            k_Qs = [k for k, v in cnt_Q.items() if v == 3]
            k_ucs = [k for k, v in cnt_uc.items() if v == 3]
            k_ecs = [k for k, v in cnt_ec.items() if v == 3]
            k_dcs = [k for k, v in cnt_dc.items() if v == 3]
            k_Ls = [k for k, v in cnt_L.items() if v == 3]
            # Wait: what if L (3) and H_d (1) share k_L? Then cnt_L[k_L] == 4 (or 3 if separate)!
            k_Ls_or4 = [k for k, v in cnt_L.items() if v in (3, 4)]
            # DT-split H_u: k_Hu where cnt_Hu[k_Hu] >= 1 and cnt_T[k_Hu] == 0!
            k_Hus = [k for k, v in cnt_Hu.items() if v >= 1 and cnt_T[k] == 0]
            # DT-split H_d: k_Hd where cnt_L[k_Hd] >= 1 and (cnt_dc[k_Hd] == 0 or k_Hd == k_L with no extra Tbar? Wait: d^c IS Tbar!)
            # Notice: in (2, k_Hd), H_d has partners d^c = Tbar! Requiring 0 massless Tbar in (2, k_Hd) (unless k_Hd == k_dc) means cnt_dc[k_Hd] == 0 (if k_Hd != k_dc) or cnt_L == 4 at k_dc!
            k_Hds = [k for k, v in cnt_L.items() if v >= 1 and cnt_dc[k] == 0]

            if k_Qs and k_ucs and k_ecs and k_dcs and k_Ls_or4 and k_Hus:
                # Check if H_d exists (either separate DT-split k_Hds or inside k_L with 4 L's)
                if k_Hds or any(cnt_L[k] == 4 for k in k_Ls_or4):
                    n_multi_3gen_dt += 1
                    if len(multi_sector_candidates) < 20:
                        multi_sector_candidates.append((M, w, {
                            "k_Q": k_Qs, "k_uc": k_ucs, "k_ec": k_ecs, "k_dc": k_dcs,
                            "k_L": k_Ls_or4, "k_Hu": k_Hus, "k_Hd": k_Hds
                        }))

        scan_summary[M] = {
            "total": n_total,
            "primitive": n_prim,
            "no_lq_in_00": n_no_lq,
            "k2_zero_pure_3gen_dt": n_pure_3gen_dt,
            "k2_zero_net_3gen_dt": n_net_3gen_dt,
            "multi_sector_3gen_dt": n_multi_3gen_dt,
        }
        print(f"  M={M}: prim={n_prim}, no_lq={n_no_lq}, k2_zero_pure={n_pure_3gen_dt}, k2_zero_net={n_net_3gen_dt}, multi_3gen_dt={n_multi_3gen_dt}")

    # Now inspect ALL k2_zero_net_winners and k2_zero_pure_winners for:
    # (1) SU(5) coherence (do Q, u^c, e^c come from the SAME 3 copies of 10_a, and d^c, L from SAME 3 copies of 5bar_{ab}?),
    # (2) 5bar-anarchy + 10-hierarchy under an orthogonal U(1)_{hid},
    # (3) dim-4 RPV (84 operators: L L e^c, L Q d^c, u^c d^c d^c, L H_u) and dim-5 proton decay (162 operators: Q Q Q L, u^c u^c d^c e^c)!
    k2_zero_detailed = []
    for item in k2_zero_net_winners:
        M, w, counts = item
        a3, a4, a5, a6, a7 = w
        def k2(r):
            return (a3 * r[3] + a4 * r[4] + a5 * r[5] + a6 * r[6] + a7 * r[7]) % M

        Q_idx = [a for a in range(5) if k2(reps_10[a]["Q"]) == 0]
        uc_idx = [a for a in range(5) if k2(reps_10[a]["u^c"]) == 0]
        ec_idx = [a for a in range(5) if k2(reps_10[a]["e^c"]) == 0]
        dc_idx = [ab for ab in reps_5bar if k2(reps_5bar[ab]["d^c"]) == 0]
        L_idx = [ab for ab in reps_5bar if k2(reps_5bar[ab]["L"]) == 0]
        Hu_idx = [ab for ab in reps_5 if k2(reps_5[ab]["H_u"]) == 0]
        # Check SU(5) alignment of (Q, uc, ec) and (dc, L)
        su5_10_aligned = (Q_idx == uc_idx == ec_idx)
        su5_5bar_aligned = set(dc_idx).issubset(set(L_idx))

        # Count dim-4 RPV invariant under (k_1, k_2) at k_2 = 0 (all fields sit at k_2 = 0, so ONLY k_1 matters!)
        # Wait: at k_2 = 0, ALL light fields have k_2 = 0! So ANY product of them automatically has k_2 = 0 mod M!
        # And k_1:
        # L L e^c: k_1 = 2 + 2 + 1 = 5 === 0 mod 5!
        # L Q d^c: k_1 = 2 + 1 + 2 = 5 === 0 mod 5!
        # u^c d^c d^c: k_1 = 1 + 2 + 2 = 5 === 0 mod 5!
        # L H_u: k_1 = 2 + 3 = 5 === 0 mod 5!
        # Q Q Q L: k_1 = 1 + 1 + 1 + 2 = 5 === 0 mod 5!
        # u^c u^c d^c e^c: k_1 = 1 + 1 + 2 + 1 = 5 === 0 mod 5!
        # Wait: what about SU(5)_{hid} (1, 24) Cartan weights / U(1)' inside k_2 = 0?
        # Check if ALL zero-modes in k_2 = 0 allow those couplings via E_8 root/Cartan selection!
        # Specifically, check unbroken hidden gauge group in (0, 0)
        hid_00 = [ab for ab, r in singlet_roots.items() if k2(r) == 0]
        k2_zero_detailed.append({
            "M": M, "w": list(w), "counts": list(counts),
            "Q_idx": Q_idx, "uc_idx": uc_idx, "ec_idx": ec_idx,
            "dc_idx": [list(x) for x in dc_idx], "L_idx": [list(x) for x in L_idx],
            "Hu_idx": [list(x) for x in Hu_idx],
            "su5_10_aligned": su5_10_aligned,
            "su5_5bar_aligned": su5_5bar_aligned,
            "hid_00_count": len(hid_00),
        })

    # Also test: Can a multi-sector Z_5 x Z_M (with k_Q, k_uc, k_ec, k_dc, k_L, k_Hu, k_Hd possibly != 0)
    # forbid dim-4 RPV AND dim-5 proton decay AND allow Yukawa couplings Y_u, Y_d, Y_e AND keep 5bar-anarchy?
    # Let's check EVERY M = 2..7 and EVERY W_2 for:
    # - 0 leptoquarks in (0,0)
    # - exists k_Q, k_uc, k_ec (each mult 3, or coherent 10s), k_dc, k_L (mult 3, or 3+1), k_Hu, k_Hd (DT-split: 0 T in k_Hu, 0 extra d^c in k_Hd)
    # - Yukawa selection rules: at least one entry in Q u^c H_u (k_Q + k_uc + k_Hu == 0 mod M),
    #   Q d^c H_d (k_Q + k_dc + k_Hd == 0 mod M), L e^c H_d (k_L + k_ec + k_Hd == 0 mod M)
    #   (or with a single flavon k_phi!)
    # - dim-4 RPV forbidden: k_L + k_L + k_ec != 0, k_L + k_Q + k_dc != 0, k_uc + k_dc + k_dc != 0, k_L + k_Hu != 0 mod M
    # - dim-5 proton decay forbidden: 3 k_Q + k_L != 0, 2 k_uc + k_dc + k_ec != 0 mod M!
    multi_proton_safe = []
    multi_proton_and_yuk_safe = []
    for M in range(2, 8):
        for w in itertools.product(range(M), repeat=5):
            a3, a4, a5, a6, a7 = w
            if math.gcd(M, math.gcd(a3, math.gcd(a4, math.gcd(a5, math.gcd(a6, a7))))) != 1:
                continue
            def k2(r):
                return (a3 * r[3] + a4 * r[4] + a5 * r[5] + a6 * r[6] + a7 * r[7]) % M
            if any(k2(r) == 0 for r in xy_reps):
                continue

            cnt_Q = Counter(k2(reps_10[a]["Q"]) for a in range(5))
            cnt_uc = Counter(k2(reps_10[a]["u^c"]) for a in range(5))
            cnt_ec = Counter(k2(reps_10[a]["e^c"]) for a in range(5))
            cnt_dc = Counter(k2(reps_5bar[ab]["d^c"]) for ab in reps_5bar)
            cnt_L = Counter(k2(reps_5bar[ab]["L"]) for ab in reps_5bar)
            cnt_Hu = Counter(k2(reps_5[ab]["H_u"]) for ab in reps_5)
            cnt_T = Counter(k2(reps_5[ab]["T"]) for ab in reps_5)

            k_Qs = [k for k, v in cnt_Q.items() if v == 3]
            k_ucs = [k for k, v in cnt_uc.items() if v == 3]
            k_ecs = [k for k, v in cnt_ec.items() if v == 3]
            k_dcs = [k for k, v in cnt_dc.items() if v == 3]
            k_Ls = [k for k, v in cnt_L.items() if v == 3]
            k_Hus = [k for k, v in cnt_Hu.items() if v >= 1 and cnt_T[k] == 0]
            k_Hds = [k for k, v in cnt_L.items() if v >= 1 and cnt_dc[k] == 0]
            if not (k_Qs and k_ucs and k_ecs and k_dcs and k_Ls and k_Hus and k_Hds):
                continue

            for kQ in k_Qs:
                for kuc in k_ucs:
                    for kec in k_ecs:
                        for kdc in k_dcs:
                            for kL in k_Ls:
                                # Check dim-4 RPV forbidden and dim-5 proton decay forbidden
                                if (2 * kL + kec) % M == 0: continue
                                if (kL + kQ + kdc) % M == 0: continue
                                if (kuc + 2 * kdc) % M == 0: continue
                                if (3 * kQ + kL) % M == 0: continue
                                if (2 * kuc + kdc + kec) % M == 0: continue
                                for kHu in k_Hus:
                                    if (kL + kHu) % M == 0: continue
                                    for kHd in k_Hds:
                                        multi_proton_safe.append((M, w, kQ, kuc, kec, kdc, kL, kHu, kHd))
                                        # Also check renormalizable 3rd-gen Yukawa allowed:
                                        if (kQ + kuc + kHu) % M == 0 and (kQ + kdc + kHd) % M == 0 and (kL + kec + kHd) % M == 0:
                                            multi_proton_and_yuk_safe.append((M, w, kQ, kuc, kec, kdc, kL, kHu, kHd))

    print(f"  Multi-sector DT-split + 0 dim-4 + 0 dim-5 (degenerate 3-gen sector): {len(multi_proton_safe)}")
    print(f"  With O(1) Yukawa (Q u^c H_u, Q d^c H_d, L e^c H_d) allowed: {len(multi_proton_and_yuk_safe)}")

    # Audit multi_3gen_dt and multi_proton_and_yuk_safe for SU(5) coherence & 5bar-anarchy + 10-hierarchy!
    # Enumerate all primitive U(1)_{hid} profiles q = (q_0..q_4), |q_a| <= 2, sum q_a = 0 (normalized)
    q_cands = []
    for q0 in range(-2, 3):
        for q1 in range(-2, 3):
            for q2 in range(-2, 3):
                for q3 in range(-2, 3):
                    q4 = -(q0 + q1 + q2 + q3)
                    if -2 <= q4 <= 2 and any(x != 0 for x in (q0, q1, q2, q3, q4)):
                        q_cands.append((q0, q1, q2, q3, q4))

    def is_arith3(vals):
        s = sorted(vals)
        return s[1] - s[0] == s[2] - s[1] and s[1] - s[0] > 0

    def is_anarchic3(vals):
        return len(set(vals)) == 1

    def is_semianarchic3(vals):
        s = sorted(vals)
        return (s[0] == s[1] < s[2]) or (s[0] < s[1] == s[2])

    multi_su5_coherent = 0
    multi_anarchy_same_sets = 0
    multi_anarchy_split_sets = 0
    multi_anarchy_proton_safe = 0
    multi_anarchy_samples = []

    for M in range(4, 8):
        for w in itertools.product(range(M), repeat=5):
            a3, a4, a5, a6, a7 = w
            if math.gcd(M, math.gcd(a3, math.gcd(a4, math.gcd(a5, math.gcd(a6, a7))))) != 1:
                continue
            def k2(r):
                return (a3 * r[3] + a4 * r[4] + a5 * r[5] + a6 * r[6] + a7 * r[7]) % M
            if any(k2(r) == 0 for r in xy_reps):
                continue
            Q_by_k = defaultdict(list)
            uc_by_k = defaultdict(list)
            ec_by_k = defaultdict(list)
            for a in range(5):
                Q_by_k[k2(reps_10[a]["Q"])].append(a)
                uc_by_k[k2(reps_10[a]["u^c"])].append(a)
                ec_by_k[k2(reps_10[a]["e^c"])].append(a)
            dc_by_k = defaultdict(list)
            L_by_k = defaultdict(list)
            for ab in reps_5bar:
                dc_by_k[k2(reps_5bar[ab]["d^c"])].append(ab)
                L_by_k[k2(reps_5bar[ab]["L"])].append(ab)
            Hu_by_k = defaultdict(list)
            T_by_k = defaultdict(list)
            for ab in reps_5:
                Hu_by_k[k2(reps_5[ab]["H_u"])].append(ab)
                T_by_k[k2(reps_5[ab]["T"])].append(ab)

            k_Qs = [k for k, v in Q_by_k.items() if len(v) == 3]
            k_ucs = [k for k, v in uc_by_k.items() if len(v) == 3]
            k_ecs = [k for k, v in ec_by_k.items() if len(v) == 3]
            k_dcs = [k for k, v in dc_by_k.items() if len(v) == 3]
            k_Ls = [k for k, v in L_by_k.items() if len(v) == 3]
            k_Hus = [k for k, v in Hu_by_k.items() if len(v) >= 1 and len(T_by_k[k]) == 0]
            k_Hds = [k for k, v in L_by_k.items() if len(v) >= 1 and len(dc_by_k[k]) == 0]
            if not (k_Qs and k_ucs and k_ecs and k_dcs and k_Ls and k_Hus and k_Hds):
                continue

            for kQ in k_Qs:
                I_Q = Q_by_k[kQ]
                for kuc in k_ucs:
                    I_uc = uc_by_k[kuc]
                    for kec in k_ecs:
                        I_ec = ec_by_k[kec]
                        for kdc in k_dcs:
                            P_dc = dc_by_k[kdc]
                            for kL in k_Ls:
                                P_L = L_by_k[kL]
                                coh = (I_Q == I_uc == I_ec) and (P_dc == P_L)
                                if coh:
                                    multi_su5_coherent += 1
                                # Check if ANY q_cands gives arith3 on I_Q, I_uc, I_ec AND anarchic3 on P_dc, P_L
                                found_q = None
                                found_q_split = None
                                for q in q_cands:
                                    qQ = [q[a] for a in I_Q]
                                    quc = [q[a] for a in I_uc]
                                    qec = [q[a] for a in I_ec]
                                    qdc = [q[a] + q[b] for (a, b) in P_dc]
                                    qL = [q[a] + q[b] for (a, b) in P_L]
                                    if is_arith3(qQ) and is_arith3(qL) is False:
                                        if is_anarchic3(qL) and is_anarchic3(qdc) and is_arith3(quc) and is_arith3(qec):
                                            found_q_split = q
                                            if coh:
                                                found_q = q
                                                break
                                if found_q is not None:
                                    multi_anarchy_same_sets += 1
                                if found_q_split is not None:
                                    multi_anarchy_split_sets += 1
                                    p_safe = (
                                        (2 * kL + kec) % M != 0
                                        and (kL + kQ + kdc) % M != 0
                                        and (kuc + 2 * kdc) % M != 0
                                        and (3 * kQ + kL) % M != 0
                                        and (2 * kuc + kdc + kec) % M != 0
                                        and any((kL + kHu) % M != 0 for kHu in k_Hus)
                                    )
                                    if p_safe:
                                        multi_anarchy_proton_safe += 1
                                        if len(multi_anarchy_samples) < 10:
                                            multi_anarchy_samples.append({
                                                "M": M, "w": list(w), "coh": coh,
                                                "I_Q": I_Q, "I_uc": I_uc, "I_ec": I_ec,
                                                "P_dc": [list(x) for x in P_dc], "P_L": [list(x) for x in P_L],
                                                "q": list(found_q_split),
                                            })

    print(f"  Multi-sector audit: SU5-coherent={multi_su5_coherent}, anarchy_same_sets={multi_anarchy_same_sets}, anarchy_split_sets={multi_anarchy_split_sets}, anarchy+proton_safe={multi_anarchy_proton_safe}")

    # Now check Z_5 x W(A_4) (all 120 Weyl elements of SU(5)_{hid} = S_5) + optional W_{vis} Z_M twist!
    # First build simple roots of A_4 = "the room" (SU(5)_{hid}) from W7-2 / standard_model.py
    a4_simple = [e8.node(5), e8.node(6), e8.node(7), (2, 3, 4, 6, 5, 3, 2, 1)]
    for s in a4_simple:
        assert s in ROOTSET and charges.colour(s) == (0, 0) and PAIR(s, e8.node(1)) == 0 and charges.hyper_A(s) == 0

    # Generate all 120 elements of W(A_4) as 8x8 integer matrices acting on node coords
    def mat_mul_int(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)) for i in range(8))

    id8 = tuple(tuple(1 if i == j else 0 for j in range(8)) for i in range(8))
    gen_mats = [tuple(tuple(x) for x in e8.mat_of(lambda v, r=s: e8.mirror_root(r, v))) for s in a4_simple]
    w_a4 = {id8}
    todo = [id8]
    while todo:
        cur = todo.pop()
        for gm in gen_mats:
            nxt = mat_mul_int(gm, cur)
            if nxt not in w_a4:
                w_a4.add(nxt)
                todo.append(nxt)
    assert len(w_a4) == 120

    # For each w in W(A_4), find the induced permutation on the 5 indices {0..4} of 10_a!
    wa4_s5_summary = Counter()
    for wmat in w_a4:
        # Check action on 10_a (using rep Q of 10_a)
        perm = []
        for a in range(5):
            rQ = reps_10[a]["Q"]
            wrQ = e8.mat_apply(wmat, rQ)
            assert wrQ in ROOTSET and root_type[wrQ] == "Q"
            b = next(x for x in range(5) if wrQ in ten_roots[x])
            perm.append(b)
        # Cycle decomposition of perm
        vis = [False] * 5
        cyc = []
        for i in range(5):
            if not vis[i]:
                L = 0
                c = i
                while not vis[c]:
                    vis[c] = True
                    c = perm[c]
                    L += 1
                cyc.append(L)
        cyc_t = tuple(sorted(cyc, reverse=True))
        # Count fixed 10_a and fixed 5bar_{ab}
        fix10 = sum(1 for a in range(5) if perm[a] == a)
        # Note: on 5bar_{ab}, wmat maps 5bar_{ab} to 5bar_{perm[a], perm[b]} (with possible sign if we check root eigenvalue on fixed pairs!)
        fix5bar = 0
        eig_10 = None
        # For involutions (order <= 2), compute exact eigenvalue (+1/-1) on the 5 copies of Q and 10 copies of L!
        if mat_mul_int(wmat, wmat) == id8:
            # Build 5x5 signed permutation matrix on reps_10[a]["Q"]? Note wmat maps Q_a -> Q_{perm[a]} (exact root!)
            # So it's a literal permutation matrix with +1 entries! Wait: check if wrQ == reps_10[perm[a]]["Q"]!
            # Wait: rQ is a fixed representative, wrQ might be in the same 10_b or different? Wait: wmat fixes G_{SM} pointwise!
            # Since wmat fixes node(0), node(1), node(2), and h_Y, wmat maps the highest weight Q of 10_a to the highest weight Q of 10_{perm[a]}!
            # Let's verify wrQ == reps_10[perm[a]]["Q"]!
            exact_perm10 = all(e8.mat_apply(wmat, reps_10[a]["Q"]) == reps_10[perm[a]]["Q"] for a in range(5))
            exact_perm5b = True
            perm5b = {}
            for ab in fivebar_roots:
                rL = reps_5bar[ab]["L"]
                wrL = e8.mat_apply(wmat, rL)
                nab = tuple(sorted((perm[ab[0]], perm[ab[1]])))
                if wrL != reps_5bar[nab]["L"]:
                    exact_perm5b = False
                perm5b[ab] = nab
            assert exact_perm10 and exact_perm5b
            # Number of +1 and -1 eigenstates of involution on 10 (5-dim) and 5bar (10-dim)
            n10_pos = (5 + fix10) // 2
            n10_neg = (5 - fix10) // 2
            fix_5b_cnt = sum(1 for ab, nab in perm5b.items() if ab == nab)
            n5b_pos = (10 + fix_5b_cnt) // 2
            n5b_neg = (10 - fix_5b_cnt) // 2
            wa4_s5_summary[(cyc_t, n10_pos, n10_neg, n5b_pos, n5b_neg)] += 1
        else:
            wa4_s5_summary[(cyc_t, fix10)] += 1

    # Also check Z_5 x Z_2 (Cartan P_F / Z_2 shifts b_3..b_7 mod 2, i.e., M=2) combined with W(A_4) involution
    # Wait: if w in W(A_4) is (2, 2, 1) (fixing 3 10s as +1, 2 10s as -1; 6 5bars as +1, 4 5bars as -1):
    # Can a Cartan Z_2 (or Z_M) shift commuting with w project 6 -> 3 5bars while keeping 3 -> 3 10s AND DT-splitting?
    # Let's test ALL pairs (w in W(A_4) of cycle type (2,2,1) or (3,1,1) etc., Cartan Z_M shift commuting with w) for M=2..7!
    wa4_plus_cartan_hits = []
    for wmat in w_a4:
        # Only test order-2..5 elements that leave 3 copies of 10 in some eigenspace
        perm = [next(x for x in range(5) if e8.mat_apply(wmat, reps_10[a]["Q"]) in ten_roots[x]) for a in range(5)]
        # Order of perm
        ord_w = 1
        cur_p = list(perm)
        while cur_p != [0, 1, 2, 3, 4]:
            cur_p = [perm[x] for x in cur_p]
            ord_w += 1
        if ord_w not in (2, 3):
            continue
        # Test Z_M (M=2, 3, 4, 5, 6) Cartan twists W_2(v) invariant under wmat!
        # Since wmat fixes node(0..2) and h_Y, W_2(v) = a3 v3 + ... is w-invariant iff W_2(wmat(v)) == W_2(v) mod M for all v!
        for M in (2, 3, 4, 5, 6):
            for w in itertools.product(range(M), repeat=5):
                a3, a4, a5, a6, a7 = w
                if a3 == 0:
                    continue  # must remove leptoquarks X, Y in (0, 0)
                def k2(r):
                    return (a3 * r[3] + a4 * r[4] + a5 * r[5] + a6 * r[6] + a7 * r[7]) % M
                # Check wmat invariance of k2 on all 240 roots (or the 8 nodes)
                if not all(k2(e8.mat_apply(wmat, e8.node(j))) == k2(e8.node(j)) for j in range(8)):
                    continue
                # Check if combined (wmat, k2) = (1, 0) sector has 3 Q, 3 u^c, 3 e^c, 3 d^c, 3+nH L, nH>=1 H_u, 0 T!
                # Since k2 commutes with wmat, k2 is constant on each wmat-orbit!
                # Count +1 eigenspace (sum over orbits of k2 == 0 -> each orbit contributes 1 state to w=1!)
                # Wait: for a root orbit of size L under wmat, eigenvalue 1 appears 1 time iff k2 == 0 on that orbit!
                # Check Q, u^c, e^c in 10:
                def count_w1_k0(reps_dict, sp):
                    seen_orb = set()
                    cnt = 0
                    for key_id, mp in reps_dict.items():
                        r = mp[sp]
                        if r in seen_orb:
                            continue
                        orb = []
                        cur = r
                        while cur not in orb:
                            orb.append(cur)
                            seen_orb.add(cur)
                            cur = e8.mat_apply(wmat, cur)
                        if k2(r) == 0:
                            cnt += 1  # exactly one w=1 state per orbit!
                    return cnt
                cQ = count_w1_k0(reps_10, "Q")
                cuc = count_w1_k0(reps_10, "u^c")
                cec = count_w1_k0(reps_10, "e^c")
                cdc = count_w1_k0(reps_5bar, "d^c")
                cL = count_w1_k0(reps_5bar, "L")
                cT = count_w1_k0(reps_5, "T")
                cHu = count_w1_k0(reps_5, "H_u")
                cQb = count_w1_k0(reps_10bar, "Qbar")
                cub = count_w1_k0(reps_10bar, "ubar^c")
                ceb = count_w1_k0(reps_10bar, "ebar^c")
                if (cQ - cQb) == 3 and (cuc - cub) == 3 and (cec - ceb) == 3 and (cdc - cT) == 3 and (cL - cHu) == 3 and cHu >= 1 and cT == 0:
                    wa4_plus_cartan_hits.append((ord_w, M, w, (cQ, cQb, cuc, cub, cec, ceb, cdc, cT, cL, cHu)))

    # Also test P_F = (-1)^{r_5} as a Z_2 twist on top of Z_5: note r_5 is ALREADY tested in M=2 Cartan shifts (w=(0,0,1,0,0)),
    # Wait: what about Z_5 x Z_M x Z_2 where Z_2 is an extra Cartan shift (e.g. P_F or arbitrary Z_2) on top of Z_5 x Z_M?
    # Notice: in Z_5, k_1(5bar_{matter}) = k_1(H_{5bar}) = 2 mod 5, and for any Z_2 twist P(v):
    # What if P(v) = (b_3 v_3 + b_4 v_4 + b_5 v_5 + b_6 v_6 + b_7 v_7) mod 2 is ADDED as a third twist (k_1, k_2, p)?
    # Check: can (k_1, k_2, p) with k_2 = 0, p = 0 give 3 x 10 + 3 x 5bar + 1 H_u + 1 H_d + 0 T + 0 LQ + 0 dim-4 + 0 dim-5?
    # Note: for odd M (3, 5, 7), Z_M x Z_2 = Z_{2M} (a single cyclic twist of order 2M!).
    # In particular, M = 6 ALREADY covers Z_3 x Z_2! Let's also check M = 10 (= Z_5 x Z_2) and M = 14 (= Z_7 x Z_2) just on P_F = v_5 mod 2 + W_2!
    # Wait: if we add P_F = v_5 mod 2 as a SEPARATE Z_2 parity (NOT projecting out H_u/H_d, wait: P_F(H_u)=+1, P_F(matter)=-1!):
    # Let's check what P_F = (-1)^{r_5} ACTUALLY takes on Z_5's (10, 5) and (5bar, 10)!!
    pf_on_10 = Counter()
    for a in range(5):
        for sp in ("Q", "u^c", "e^c"):
            r = reps_10[a][sp]
            pf_on_10[(a, sp, (-1) ** r[5])] += 1
    pf_on_5bar = Counter()
    for ab in sorted(fivebar_roots):
        for sp in ("d^c", "L"):
            r = reps_5bar[ab][sp]
            pf_on_5bar[(ab, sp, (-1) ** r[5])] += 1
    pf_on_5 = Counter()
    for ab in sorted(five_roots):
        for sp in ("T", "H_u"):
            r = reps_5[ab][sp]
            pf_on_5[(ab, sp, (-1) ** r[5])] += 1

    print(f"  k2_zero_pure_winners: {len(k2_zero_pure_winners)}, k2_zero_net_winners: {len(k2_zero_net_winners)}")
    print(f"  W(A_4) x Z_M hits (ord_w in 2,3, M=2..6): {len(wa4_plus_cartan_hits)}")
    print(f"  Test 2 done in {time.time() - t0:.2f}s")

    return {
        "scan_summary_M2_to_M7": scan_summary,
        "k2_zero_pure_count": len(k2_zero_pure_winners),
        "k2_zero_net_count": len(k2_zero_net_winners),
        "k2_zero_detailed_sample": k2_zero_detailed[:30],
        "k2_zero_su5_aligned_count": sum(1 for x in k2_zero_detailed if x["su5_10_aligned"] and x["su5_5bar_aligned"]),
        "multi_sector_sample": multi_sector_candidates[:15],
        "multi_proton_safe_count": len(multi_proton_safe),
        "multi_proton_and_yuk_safe_count": len(multi_proton_and_yuk_safe),
        "multi_proton_and_yuk_sample": [list(x) for x in multi_proton_and_yuk_safe[:15]],
        "multi_su5_coherent": multi_su5_coherent,
        "multi_anarchy_same_sets": multi_anarchy_same_sets,
        "multi_anarchy_split_sets": multi_anarchy_split_sets,
        "multi_anarchy_proton_safe": multi_anarchy_proton_safe,
        "multi_anarchy_samples": multi_anarchy_samples,
        "wa4_s5_summary": {str(k): v for k, v in sorted(wa4_s5_summary.items())},
        "wa4_plus_cartan_hits": [list(x) for x in wa4_plus_cartan_hits[:20]],
        "wa4_plus_cartan_count": len(wa4_plus_cartan_hits),
        "pf_on_10": {str(k): v for k, v in sorted(pf_on_10.items())},
        "pf_on_5bar": {str(k): v for k, v in sorted(pf_on_5bar.items())},
        "pf_on_5": {str(k): v for k, v in sorted(pf_on_5.items())},
    }


# ---------------------------------------------------------------------------
# TEST 3: 1-Loop Coleman-Weinberg / Hosotani Potential Along 45 + 15 Valley
# ---------------------------------------------------------------------------

def run_test3(che, sec):
    t0 = time.time()
    print("=== TEST 3: 1-Loop CW & Hosotani Potential Along V_DW(a, b) ===")

    H_BL = [F(-2, 3), F(-1), F(-4, 3), F(-2), F(-1), F(0), F(0), F(0)]
    H_Y = [F(-1, 3), F(-1, 2), F(-2, 3), F(-1), F(0), F(0), F(0), F(0)]
    C_inv = frac_inv([[F(x) for x in row] for row in CARTAN])
    H_A3 = frac_mat_vec(C_inv, [F(0), F(0), F(0), F(0), F(0), F(1), F(-1), F(0)])
    H_sum = [H_BL[i] + H_A3[i] for i in range(8)]
    nuc4_neg = (-2, -3, -4, -6, -5, -3, -2, -1)
    r_nuc4 = e8.neg(nuc4_neg)
    k_nuc4 = che.pos_idx[r_nuc4]

    phi_H = H_sum + [F(0)] * 240
    phi_X = [F(0)] * 248
    phi_X[8 + k_nuc4] = F(1)
    phi_Xpm = [F(0)] * 248
    phi_Xpm[8 + k_nuc4] = F(1)
    phi_Xpm[128 + k_nuc4] = F(1)

    A_H = compute_A_fast(che, phi_H)
    A_X = compute_A_fast(che, phi_X)
    A_Xpm = compute_A_fast(che, phi_Xpm)

    # Exact Killing norms
    def knorm(vec):
        gv = frac_mat_vec(che.G, vec)
        return sum(vec[i] * gv[i] for i in range(248))

    norm_H = knorm(phi_H)
    norm_X = knorm(phi_X)
    norm_Xpm = knorm(phi_Xpm)
    norm_BL = knorm(H_BL + [F(0)] * 240)
    norm_Y = knorm(H_Y + [F(0)] * 240)
    norm_A3 = knorm(H_A3 + [F(0)] * 240)
    print(f"  Killing norms: H_sum={norm_H}, X^+={norm_X}, X^++X^-={norm_Xpm}, BL={norm_BL}, Y={norm_Y}, A3={norm_A3}")

    # Extract exact simultaneous eigenpairs (m_H, m_X) on all 248 modes!
    # Also track fermion parity P_F = (-1)^{r_5} on each mode!
    # Notice: for Cartan H_0..H_7: P_F = +1 (boson).
    # For X^+_r, X^-_r: r and -r have r_5 and -r_5, so (-1)^{r_5} == (-1)^{-r_5} is well-defined!
    pf_sign = [1] * 248
    for k, r in enumerate(che.pos_roots):
        s = -1 if (r[5] % 2) else 1
        pf_sign[8 + k] = s
        pf_sign[128 + k] = s
    assert sum(1 for x in pf_sign if x == 1) == 120 and sum(1 for x in pf_sign if x == -1) == 128

    # Verify A_H and A_X preserve P_F (wait: does X^+_{nuc4} preserve P_F?! NO!! nu^c_4 has r_5 = -3 (ODD)!
    # Wait: let's check!! Does X^+_{nuc4} mix P_F = +1 bosons with P_F = -1 fermions?!
    # YES! Because nu^c_4 is in (16, 4) (fermionic!), V_DW(a, b) mixes bosons and fermions if b != 0!
    # Wait: let's check how P_F behaves on the simultaneous eigenblocks of (A_H, A_X)!
    mixes_pf = any(A_X[i][j] != 0 and pf_sign[i] != pf_sign[j] for i in range(248) for j in range(248))
    print(f"  Does A_X (X^+_nuc4) mix P_F=+1 and P_F=-1 sectors? {mixes_pf}")

    # Compute exact joint spectrum {(m_H, m_X)} of (A_H, A_X) on all 248 modes using rational nullspaces!
    # We know A_H has eigenvalues m_H in {k/3 : k in -6..6} and A_X has m_X in {-2, -1, 0, 1, 2}
    # Wait: A_H is real skew-adjoint wrt G, so A_H^2 has eigenvalues -(m_H)^2 <= 0!
    # Specifically, M_H^2 = -A_H^2 has eigenvalues m_H^2 in {(k/3)^2}, M_X^2 = -A_X^2 has eigenvalues in {0, 1, 4}.
    # Even simpler: A(a, b) = a A_H + b A_X has M^2(a, b) = -(a A_H + b A_X)^2.
    # For ANY fixed rational (a, b), M^2(a, b) has eigenvalues (a m_H + b m_X)^2!
    # Let's extract the EXACT multiset of unordered pairs {(m_H, m_X)} up to overall sign +-(m_H, m_X)
    # by decomposing into connected components of (A_H, A_X) and finding exact joint nullspaces of
    # (M_H^2 - c_H^2) and (M_X^2 - c_X^2) and (-(A_H + A_X)^2 - (c_H + c_X)^2)!
    M2_H = [[-x for x in row] for row in frac_mat_mul(A_H, A_H)]
    M2_X = [[-x for x in row] for row in frac_mat_mul(A_X, A_X)]
    M2_HpX = [[-x for x in row] for row in frac_mat_mul(
        [[A_H[i][j] + A_X[i][j] for j in range(248)] for i in range(248)],
        [[A_H[i][j] + A_X[i][j] for j in range(248)] for i in range(248)]
    )]
    M2_Hp2X = [[-x for x in row] for row in frac_mat_mul(
        [[A_H[i][j] + 2 * A_X[i][j] for j in range(248)] for i in range(248)],
        [[A_H[i][j] + 2 * A_X[i][j] for j in range(248)] for i in range(248)]
    )]

    # Check exact trace polynomials Tr(M^2(a, b)) and Tr(M^4(a, b)) directly from matrices!
    # M^2(a, b) = a^2 M2_H + 2 a b (-A_H A_X) + b^2 M2_X
    AH_AX = [[-x for x in row] for row in frac_mat_mul(A_H, A_X)]
    def mat_trace(M):
        return sum(M[i][i] for i in range(len(M)))

    tr_H2 = mat_trace(M2_H)
    tr_X2 = mat_trace(M2_X)
    tr_HX = mat_trace(AH_AX)
    tr_Xpm2 = mat_trace([[-x for x in row] for row in frac_mat_mul(A_Xpm, A_Xpm)])
    assert tr_H2 == 60 * norm_H
    assert tr_X2 == 60 * norm_X
    assert tr_Xpm2 == 60 * norm_Xpm
    assert tr_HX == 0

    # Tr(M^4(a, b)) = Tr((a^2 M2_H + 2 a b C + b^2 M2_X)^2)
    # = a^4 Tr(M2_H^2) + 4 a^3 b Tr(M2_H C) + a^2 b^2 (2 Tr(M2_H M2_X) + 4 Tr(C^2)) + 4 a b^3 Tr(C M2_X) + b^4 Tr(M2_X^2)
    # Wait: because A_H and A_X commute, M2_H = -A_H^2, C = -A_H A_X, M2_X = -A_X^2 all commute!
    # And C^2 = A_H^2 A_X^2 = M2_H M2_X!
    c4_a4 = mat_trace(frac_mat_mul(M2_H, M2_H))
    c4_a3b = 4 * mat_trace(frac_mat_mul(M2_H, AH_AX))
    c4_a2b2 = 6 * mat_trace(frac_mat_mul(M2_H, M2_X))
    c4_ab3 = 4 * mat_trace(frac_mat_mul(AH_AX, M2_X))
    c4_b4 = mat_trace(frac_mat_mul(M2_X, M2_X))
    print(f"  Exact Tr(M^4(a,b)): {c4_a4} a^4 + {c4_a3b} a^3 b + {c4_a2b2} a^2 b^2 + {c4_ab3} a b^3 + {c4_b4} b^4")

    # Find exact pairs (|m_H|, m_X * sign(m_H)) on all 248 modes!
    # Also compute exact P_F-weighted supertrace Str(M^2) and Str(M^4) (when P_F is evaluated in the basis)
    # Note: if P_F = diag(pf_sign), Str_basis(M) = sum_i pf_sign[i] * M[i][i] (exact even when X^+_nuc4 mixes B and F!).
    def mat_str(M):
        return sum(pf_sign[i] * M[i][i] for i in range(248))

    str2_H = mat_str(M2_H)
    str2_X = mat_str(M2_X)
    str2_HX = mat_str(AH_AX)
    str4_a4 = mat_str(frac_mat_mul(M2_H, M2_H))
    str4_a3b = 4 * mat_str(frac_mat_mul(M2_H, AH_AX))
    str4_a2b2 = 6 * mat_str(frac_mat_mul(M2_H, M2_X))
    str4_ab3 = 4 * mat_str(frac_mat_mul(AH_AX, M2_X))
    str4_b4 = mat_str(frac_mat_mul(M2_X, M2_X))
    print(f"  Exact Str_PF(M^2(a,b)): {str2_H} a^2 + {2*str2_HX} ab + {str2_X} b^2")
    print(f"  Exact Str_PF(M^4(a,b)): {str4_a4} a^4 + {str4_a3b} a^3 b + {str4_a2b2} a^2 b^2 + {str4_ab3} a b^3 + {str4_b4} b^4")

    # Extract exact 248 pairs (m_H, m_X) up to global sign +-1:
    joint_pairs = Counter()
    # Test all candidate m_H in [0, 1/3, 2/3, 1, 4/3, 5/3, 2] and m_X in [-2, -1, 0, 1, 2]
    # Note: if m_H == 0, m_X and -m_X give identical M^2(a, b) = b^2 m_X^2, so keep m_X >= 0 when m_H == 0.
    for kH in range(0, 7):
        mH = F(kH, 3)
        x_vals = [0, 1, 2] if kH == 0 else [-2, -1, 0, 1, 2]
        for mX in x_vals:
            # Find joint nullspace of (M2_H - mH^2 I), (M2_X - mX^2 I), (M2_HpX - (mH+mX)^2 I)
            rows = []
            for i in range(248):
                r1 = [M2_H[i][j] - (mH * mH if i == j else F(0)) for j in range(248)]
                r2 = [M2_X[i][j] - (mX * mX if i == j else F(0)) for j in range(248)]
                r3 = [M2_HpX[i][j] - ((mH + mX) ** 2 if i == j else F(0)) for j in range(248)]
                if any(r1): rows.append(r1)
                if any(r2): rows.append(r2)
                if any(r3): rows.append(r3)
            # Wait: 744 x 248 RREF is slow if done 30 times!
            # Instead, use connected components of M2_H + M2_X + M2_HpX (exact block size <= 8!)
            break
        break

    # Block-wise joint spectrum extraction (instantaneous!)
    adj = [set() for _ in range(248)]
    for i in range(248):
        for j in range(248):
            if M2_H[i][j] != 0 or M2_X[i][j] != 0 or M2_HpX[i][j] != 0:
                adj[i].add(j)
                adj[j].add(i)
    seen = [False] * 248
    blocks = []
    for i in range(248):
        if not seen[i]:
            comp = []
            st = [i]
            seen[i] = True
            while st:
                u = st.pop()
                comp.append(u)
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        st.append(w)
            blocks.append(sorted(comp))

    joint_pairs = Counter()
    for comp in blocks:
        sz = len(comp)
        bH = [[M2_H[r][c] for c in comp] for r in comp]
        bX = [[M2_X[r][c] for c in comp] for r in comp]
        bHX = [[M2_HpX[r][c] for c in comp] for r in comp]
        bH2X = [[M2_Hp2X[r][c] for c in comp] for r in comp]
        tot = 0
        for kH in range(0, 7):
            mH = F(kH, 3)
            x_vals = [0, 1, 2] if kH == 0 else [-2, -1, 0, 1, 2]
            for mX in x_vals:
                rows = []
                for i in range(sz):
                    rows.append([bH[i][j] - (mH * mH if i == j else F(0)) for j in range(sz)])
                    rows.append([bX[i][j] - (mX * mX if i == j else F(0)) for j in range(sz)])
                    rows.append([bHX[i][j] - ((mH + mX) ** 2 if i == j else F(0)) for j in range(sz)])
                    rows.append([bH2X[i][j] - ((mH + 2 * mX) ** 2 if i == j else F(0)) for j in range(sz)])
                ns = frac_nullspace(rows)
                if ns:
                    joint_pairs[(mH, F(mX))] += len(ns)
                    tot += len(ns)
        assert tot == sz, f"Block {comp} got {tot} != {sz}"

    assert sum(joint_pairs.values()) == 248
    # Verify exact polynomial matches joint_pairs!
    assert sum(cnt * (mH ** 4) for (mH, mX), cnt in joint_pairs.items()) == c4_a4
    assert sum(cnt * 4 * (mH ** 3) * mX for (mH, mX), cnt in joint_pairs.items()) == c4_a3b
    assert sum(cnt * 6 * (mH ** 2) * (mX ** 2) for (mH, mX), cnt in joint_pairs.items()) == c4_a2b2
    assert sum(cnt * 4 * mH * (mX ** 3) for (mH, mX), cnt in joint_pairs.items()) == c4_ab3
    assert sum(cnt * (mX ** 4) for (mH, mX), cnt in joint_pairs.items()) == c4_b4
    print("  Verified exact 248 joint eigenvalues (m_H, m_X) against Tr(M^4(a, b))!")

    # Also verify X^+ + X^- spectrum equals M^2(a, sqrt(2)*b) at a=1, b=1 (checking trace of M2_Xpm^2)!
    M2_Xpm = [[-x for x in row] for row in frac_mat_mul(A_Xpm, A_Xpm)]
    tr4_Xpm = mat_trace(frac_mat_mul(M2_Xpm, M2_Xpm))
    assert tr4_Xpm == 4 * c4_b4, f"Expected 4*c4_b4={4*c4_b4}, got {tr4_Xpm}"
    AH_AXpm = [[-x for x in row] for row in frac_mat_mul(A_H, A_Xpm)]
    assert mat_trace(frac_mat_mul(M2_H, M2_Xpm)) == 2 * mat_trace(frac_mat_mul(M2_H, M2_X))
    assert mat_trace(frac_mat_mul(M2_H, AH_AXpm)) == 0 and c4_a3b == 0 and c4_ab3 == 0
    print(f"  Verified X^+ + X^- scales b -> sqrt(2) b identically (and c4_a3b == c4_ab3 == 0)!")

    # Also compute exact spectra of pure D_5 baselines normalized to Killing norm = 1:
    # 1. H_{B-L} (norm = 4/3)
    # 2. H_Y (norm = 5/6)
    # 3. H_{A3}(1,0,0,-1) (norm = 2) -> D_5-preserving!
    # 4. H_{sum} = H_{B-L} + H_{A3} (norm = 10/3? Let's use actual norm_H)
    # 5. X^+_{nuc4} (norm = 2)
    def pure_cartan_eigs(vec_8):
        return [float(PAIR(vec_8, r)) for r in ROOTS] + [0.0] * 8

    # Evaluate 4D CW analytical minimum along fixed Killing norm rays theta in [0, pi/2]:
    # Wait: normalize (a, b) such that ||a H_sum + b X^+_{nuc4}||^2 = R^2 = 1:
    # Since H_sum and X^+_{nuc4} are orthogonal in Killing form (check!):
    assert sum(phi_H[i] * frac_mat_vec(che.G, phi_X)[i] for i in range(248)) == 0
    # So ||a H_sum + b X^+||^2 = a^2 * norm_H + b^2 * norm_X
    # Parameterize a = cos(theta) / sqrt(norm_H), b = sin(theta) / sqrt(norm_X)
    # Then m_i^2(theta) = (a * m_H + b * m_X)^2 has unit Killing norm (sum m_i^2 = 60)!

    def cw_ray_min(m_list, weights, c_list):
        """Given normalized masses m_i^2 (at R=1), return A_4, B_4, R_*^2/mu^2, V_CW(R_*)/mu^4."""
        A4 = sum(w * (m2 ** 2) for m2, w in zip(m_list, weights))
        B4 = sum(w * (m2 ** 2) * (math.log(m2) - c) for m2, w, c in zip(m_list, weights, c_list) if m2 > 1e-18)
        if A4 <= 0:
            return {"A4": A4, "B4": B4, "runaway": True, "V_CW_min": float("-inf")}
        log_u = -0.5 - B4 / A4
        u_star = math.exp(log_u)
        v_min = -(A4 / (128.0 * math.pi * math.pi)) * (u_star ** 2)
        return {"A4": A4, "B4": B4, "R_star_over_mu": math.sqrt(u_star), "V_CW_min_over_mu4": v_min, "runaway": False}

    # Pure E_8 gauge (248 vectors: w = +3, c = 5/6)
    weights_gauge = [3.0] * 248
    c_gauge = [5.0 / 6.0] * 248

    # Also test P_F-graded models (for Cartan backgrounds where P_F is exact, and using basis Str for general):
    # Note: for Cartans, 120 B (n_B=3, c=5/6) and 128 F (n_F=-2 Weyl or -4 Dirac, c=3/2)
    def cw_ray_pf_str(m2_func_list):
        pass

    cw_ray_scan = []
    n_angles = 181
    best_gauge_theta = None
    best_gauge_val = float("inf")
    for idx in range(n_angles):
        th = (math.pi / 2.0) * idx / (n_angles - 1)
        a = math.cos(th) / math.sqrt(float(norm_H))
        b = math.sin(th) / math.sqrt(float(norm_X))
        m2_list = []
        for (mH, mX), cnt in joint_pairs.items():
            val = (a * float(mH) + b * float(mX)) ** 2
            m2_list.extend([val] * cnt)
        res_g = cw_ray_min(m2_list, weights_gauge, c_gauge)
        if res_g["V_CW_min_over_mu4"] < best_gauge_val:
            best_gauge_val = res_g["V_CW_min_over_mu4"]
            best_gauge_theta = (th, a, b, res_g)
        if idx in (0, 30, 45, 60, 90, 120, 150, 180):
            cw_ray_scan.append({
                "theta_deg": round(math.degrees(th), 2),
                "a": a, "b": b,
                "A4_gauge": res_g["A4"],
                "R_star_over_mu": res_g["R_star_over_mu"],
                "V_CW_min_over_mu4": res_g["V_CW_min_over_mu4"],
            })

    # Compare pure Cartan baselines in 4D CW (pure gauge)
    baselines_4d_gauge = {}
    for name, vec, kn in [
        ("H_BL (45_BL)", H_BL, norm_BL),
        ("H_Y (U1_Y)", H_Y, norm_Y),
        ("H_A3(1,0,0,-1) (D5 unbr)", H_A3, norm_A3),
        ("H_sum = H_BL + H_A3 (b=0)", H_sum, norm_H),
    ]:
        eigs = pure_cartan_eigs(vec)
        m2_list = [(x ** 2) / float(kn) for x in eigs]
        baselines_4d_gauge[name] = cw_ray_min(m2_list, weights_gauge, c_gauge)
    # Also X^+_nuc4 (a=0)
    m2_x_norm = [(float(mX) ** 2) / float(norm_X) for (mH, mX), cnt in joint_pairs.items() for _ in range(cnt)]
    baselines_4d_gauge["X^+_nuc4 (a=0, E7xU1)"] = cw_ray_min(m2_x_norm, weights_gauge, c_gauge)

    # Also evaluate 4D CW with P_F = (-1)^{r_5} (120 B, 128 F) on Cartan baselines AND along V_DW(a, b) using exact Str!
    # Wait: for general (a, b), M^4(a, b) diagonal matrix entries can be weighted by pf_sign[i] for Str(M^4 log(M^2)),
    # OR even more directly: build M^2(a, b) = a^2 M2_H + 2ab C + b^2 M2_X in block form, diagonalize each block (<= 8x8)
    # to get projectors P_k, and evaluate sum_i pf_sign[i] * (M^4 log M^2)_{ii}!
    # Let's check Str(M^4) sign first:
    # For n_B=3, n_F=2: Str_3_2(M^4) = sum_{i in B} 3 M^4 - sum_{i in F} 2 M^4
    # For n_B=1, n_F=2: Str_1_2(M^4) = sum_{i in B} 1 M^4 - sum_{i in F} 2 M^4
    # For n_B=3, n_F=4: Str_3_4(M^4) = sum_{i in B} 3 M^4 - sum_{i in F} 4 M^4
    # Notice: (n_B - n_F)/2 * Tr(M^4) + (n_B + n_F)/2 * Str_PF(M^4)!
    pf_cw_baselines = {}
    for model_lbl, nB, nF, cB, cF in [
        ("gauge+Weyl (nB=3, nF=2)", 3.0, 2.0, 5.0 / 6.0, 3.0 / 2.0),
        ("4D_helicity (nB=2, nF=2)", 2.0, 2.0, 5.0 / 6.0, 3.0 / 2.0),
        ("scalar+Weyl (nB=1, nF=2)", 1.0, 2.0, 3.0 / 2.0, 3.0 / 2.0),
        ("gauge+Dirac (nB=3, nF=4)", 3.0, 4.0, 5.0 / 6.0, 3.0 / 2.0),
    ]:
        # Evaluate on Cartan baselines + exact blocks of V_DW(a, b)
        mod_res = {}
        for name, vec, kn in [
            ("H_BL (45_BL)", H_BL, norm_BL),
            ("H_Y (U1_Y)", H_Y, norm_Y),
            ("H_A3(1,0,0,-1) (D5 unbr)", H_A3, norm_A3),
            ("H_sum (b=0)", H_sum, norm_H),
        ]:
            m2s = [(float(PAIR(vec, r)) ** 2) / float(kn) for r in ROOTS] + [0.0] * 8
            ws = [nB if (r[5] % 2 == 0) else -nF for r in ROOTS] + [nB] * 8
            cs = [cB if (r[5] % 2 == 0) else cF for r in ROOTS] + [cB] * 8
            mod_res[name] = cw_ray_min(m2s, ws, cs)
        # Check Str(M^4) on V_DW(a=1/sqrt(norm_H), b=1/sqrt(norm_X)) at 45 deg
        a45 = 1.0 / math.sqrt(2.0 * float(norm_H))
        b45 = 1.0 / math.sqrt(2.0 * float(norm_X))
        tr4_45 = float(c4_a4) * a45**4 + float(c4_a2b2) * a45**2 * b45**2 + float(c4_b4) * b45**4
        str4_45 = float(str4_a4) * a45**4 + float(str4_a2b2) * a45**2 * b45**2 + float(str4_b4) * b45**4
        A4_45 = 0.5 * (nB - nF) * tr4_45 + 0.5 * (nB + nF) * str4_45
        mod_res["V_DW_45deg_A4"] = A4_45
        pf_cw_baselines[model_lbl] = mod_res

    # Full ray scan for 4D gauge+Weyl (nB=3, nF=2) using exact block P_F weights
    cw_4d_gw_ray_scan = []
    best_gw_theta = None
    best_gw_val = float("inf")
    for idx in range(0, 91, 5):
        th = math.radians(idx)
        a = math.cos(th) / math.sqrt(float(norm_H))
        b = math.sin(th) / math.sqrt(float(norm_X))
        A4_val = 0.0
        B4_val = 0.0
        for comp in blocks:
            sz = len(comp)
            touches_cartan = any(u < 8 for u in comp)
            if not touches_cartan:
                m2_b = [[float(a * a * M2_H[r][c] + 2 * a * b * AH_AX[r][c] + b * b * M2_X[r][c]) for c in comp] for r in comp]
                evals, evecs = block_eigenvalues_real_sym(m2_b)
                for k_ev, ev in enumerate(evals):
                    m2 = max(0.0, ev)
                    w_pf = sum((evecs[r_i][k_ev] ** 2) * pf_sign[comp[r_i]] for r_i in range(sz))
                    pB = 0.5 * (1.0 + w_pf)
                    pF = 0.5 * (1.0 - w_pf)
                    A4_val += (3.0 * pB - 2.0 * pF) * (m2 ** 2)
                    if m2 > 1e-18:
                        B4_val += (3.0 * pB * (math.log(m2) - 5.0 / 6.0) - 2.0 * pF * (math.log(m2) - 1.5)) * (m2 ** 2)
            else:
                sub_G = [[float(che.G[r][c]) for c in comp] for r in comp]
                g_vals, g_vecs = block_eigenvalues_real_sym(sub_G)
                S = [[sum(g_vecs[i][k] * math.sqrt(g_vals[k]) * g_vecs[j][k] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                Sinv = [[sum(g_vecs[i][k] / math.sqrt(g_vals[k]) * g_vecs[j][k] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                m2_raw = [[float(a * a * M2_H[r][c] + 2 * a * b * AH_AX[r][c] + b * b * M2_X[r][c]) for c in comp] for r in comp]
                tmp = [[sum(m2_raw[i][k] * Sinv[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                m2_sym = [[sum(S[i][k] * tmp[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                evals, evecs = block_eigenvalues_real_sym(m2_sym)
                for k_ev, ev in enumerate(evals):
                    m2 = max(0.0, ev)
                    v_orig = [sum(Sinv[i][j] * evecs[j][k_ev] for j in range(sz)) for i in range(sz)]
                    w_pf = sum(v_orig[i] * sub_G[i][j] * pf_sign[comp[j]] * v_orig[j] for i in range(sz) for j in range(sz))
                    pB = 0.5 * (1.0 + w_pf)
                    pF = 0.5 * (1.0 - w_pf)
                    A4_val += (3.0 * pB - 2.0 * pF) * (m2 ** 2)
                    if m2 > 1e-18:
                        B4_val += (3.0 * pB * (math.log(m2) - 5.0 / 6.0) - 2.0 * pF * (math.log(m2) - 1.5)) * (m2 ** 2)
        u_star = math.exp(-0.5 - B4_val / A4_val)
        v_min = -(A4_val / (128.0 * math.pi * math.pi)) * (u_star ** 2)
        if v_min < best_gw_val:
            best_gw_val = v_min
            best_gw_theta = (idx, a, b, A4_val, B4_val, math.sqrt(u_star), v_min)
        if idx in (0, 15, 30, 45, 60, 75, 90):
            cw_4d_gw_ray_scan.append({
                "theta_deg": idx, "A4": A4_val, "B4": B4_val,
                "R_star_over_mu": math.sqrt(u_star), "V_CW_min_over_mu4": v_min
            })
    print(f"  4D gauge+Weyl (3,2) best ray: theta={best_gw_theta[0]} deg, V/mu^4={best_gw_theta[6]:.6e}")

    # 5D R^4 x S^1 Hosotani 1-loop Casimir potential V_Hos(a, b)
    # Using exact Bernoulli B_4(x) = -1 + 30 x^2 (1 - x)^2 (periodic compactification, V_1 = pi^2 / 120)
    # For a non-Cartan constant gauge background A_5 = V_DW(a, b) in 5D R^4 x S^1:
    # Each mode with mass eigenvalue m_i(a, b) = (a * m_H + b * m_X) shifts p_5 -> p_5 + m_i(a, b) (mod 1 in units of 2 pi / L)!
    # Wait: let's check both:
    # (i) Pure 5D E_8 gauge (all 248 bosons, periodic P): V_Hos_gauge(a, b) = sum_i B4(frac(a mH + b mX))
    # (ii) 5D E_8 gauge + P_F fermion (120 B, 128 F, periodic P or antiperiodic AP):
    #      Note: when b != 0, X^+_nuc4 mixes P_F = +1 and P_F = -1! So under AP fermion BCs, the boundary twist is
    #      exp(i 2 pi A_5) * P_F = exp(i 2 pi (a A_H + b A_X)) * diag(pf_sign)!
    #      Aha! In 5D on S^1 with antiperiodic fermion BC, the holonomy matrix U = exp(i 2 pi A(a, b)) * P_F!
    #      And its eigenvalues exp(i 2 pi x_k) give the exact 5D AP spectrum, even when A_X mixes B and F!!
    #      Wait: for periodic (P) BC, U = exp(i 2 pi A(a, b)), while P_F enters as (-1)^F on the free energy!
    #      Wait: if b != 0 mixes B and F, in a 5D SUSY / N=1 E_8 theory, gauge bosons AND gauginos BOTH live in 248 (each of the 248 generators has a gauge boson AND a gaugino, OR 120 B + 128 F!).
    #      In the clean-crystal W4-5 convention (120 B + 128 F), for exact comparison with W4-5:
    #      - Check pure E_8 gauge (248 bosons, V_1 units: B4(frac(m))),
    #      - Check (P_F = +1, -1) on b = 0 Cartan lines (H_sum, H_BL, H_Y, H_A3) AND along (a, b) using exact Str!
    def b4_norm(x):
        f = x - math.floor(x)
        return -1.0 + 30.0 * (f * f) * ((1.0 - f) ** 2)

    def hos_5d_pure_gauge(a, b):
        # 248 gauge modes: eigenvalues m_i = a * mH + b * mX
        return sum(cnt * b4_norm(a * float(mH) + b * float(mX)) for (mH, mX), cnt in joint_pairs.items())

    # Scan 5D pure gauge Hosotani on (a, b) in [0, 3] x [0, 1] (periodicity: mH in 1/3 Z -> period 3 in a; mX in Z -> period 1 in b!)
    best_hos_gauge = None
    hos_grid_sample = []
    for ia in range(61):
        a = 3.0 * ia / 60.0
        for ib in range(41):
            b = 1.0 * ib / 40.0
            v = hos_5d_pure_gauge(a, b)
            if best_hos_gauge is None or v < best_hos_gauge[0]:
                best_hos_gauge = (v, a, b)
            if ia in (0, 10, 20, 30, 40, 50, 60) and ib in (0, 10, 20, 40):
                hos_grid_sample.append({"a": round(a, 3), "b": round(b, 3), "V_Hos_gauge": round(v, 4)})

    # Also compute exact 5D Hosotani (120 B, 128 F under P and AP BCs) along b = 0 (Cartan valley a * H_sum) and pure D_5 Cartan a * H_A3!
    # Plus compute 5D Hosotani (120 B, 128 F) on (a, b) using block-diagonal Str_PF(B_4(M(a,b))):
    # On each block of (A_H, A_X), M(a,b) is symmetric/Hermitian in the G-metric, and we weight each eigenmode by its exact <v_k | P_F | v_k>!
    # First get orthonormal blocks of A_H, A_X in G-inner product (note G is diagonal except on Cartan 0..7!):
    G_diag_blocks = []  # Wait: G is block diagonal: 8x8 on Cartan (0..7) and 2 I on 8..247!
    # And Cartan 0..7 all have pf_sign = +1!
    # So we can evaluate exact <v | P_F | v> on every eigenmode of A(a, b) via our exact connected-component blocks!
    def eval_pf_hos_5d(a, b, ap_fermion=False):
        total = 0.0
        for comp in blocks:
            sz = len(comp)
            # Note: A_DW(a,b) is skew-symmetric wrt G; in orthonormal coords for Cartan 0..7?
            # Actually M2(a, b) on block has eigenvalues (a mH + b mX)^2, and if sz == 1 or all pf_sign in comp are equal, it's trivial!
            pfs = {pf_sign[u] for u in comp}
            # Construct real symmetric G^{1/2} A G^{-1/2} if comp touches 0..7, else G = 2 I so A itself is real skew-symmetric!
            touches_cartan = any(u < 8 for u in comp)
            if not touches_cartan:
                # A is skew-symmetric, M2 = -A^2 is real symmetric!
                m2_b = [[float(a * a * M2_H[r][c] + 2 * a * b * AH_AX[r][c] + b * b * M2_X[r][c]) for c in comp] for r in comp]
                evals, evecs = block_eigenvalues_real_sym(m2_b)
                for k_ev, ev in enumerate(evals):
                    m = math.sqrt(max(0.0, ev))
                    w_pf = sum((evecs[r_i][k_ev] ** 2) * pf_sign[comp[r_i]] for r_i in range(sz))
                    # Note: w_pf = P_B - P_F where P_B + P_F = 1 -> P_B = (1 + w_pf)/2, P_F = (1 - w_pf)/2
                    pB = 0.5 * (1.0 + w_pf)
                    pF = 0.5 * (1.0 - w_pf)
                    total += pB * b4_norm(m) - pF * b4_norm(m + (0.5 if ap_fermion else 0.0))
            else:
                # Touches Cartan: use G-orthonormalization via Cholesky / eigendecomposition of sub_G
                sub_G = [[float(che.G[r][c]) for c in comp] for r in comp]
                g_vals, g_vecs = block_eigenvalues_real_sym(sub_G)
                # T = g_vecs * diag(sqrt(g_vals)) -> M2_sym = T^{-1} M2 T? Wait: G M2 = M2^T G -> (G^{1/2} M2 G^{-1/2}) is symmetric!
                # Build S = G^{1/2}, S_inv = G^{-1/2}
                S = [[sum(g_vecs[i][k] * math.sqrt(g_vals[k]) * g_vecs[j][k] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                Sinv = [[sum(g_vecs[i][k] / math.sqrt(g_vals[k]) * g_vecs[j][k] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                m2_raw = [[float(a * a * M2_H[r][c] + 2 * a * b * AH_AX[r][c] + b * b * M2_X[r][c]) for c in comp] for r in comp]
                # S * m2_raw * Sinv
                tmp = [[sum(m2_raw[i][k] * Sinv[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                m2_sym = [[sum(S[i][k] * tmp[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
                evals, evecs = block_eigenvalues_real_sym(m2_sym)
                # Original eigenvector v = Sinv * evecs[:, k] (normalized in G-norm!)
                for k_ev, ev in enumerate(evals):
                    m = math.sqrt(max(0.0, ev))
                    v_orig = [sum(Sinv[i][j] * evecs[j][k_ev] for j in range(sz)) for i in range(sz)]
                    # <v | P_F | v>_G = sum_{i, j} v_i G_{ij} pf_sign[j] v_j (Wait: P_F commutes with G since G is block-diag on Cartan vs roots!)
                    w_pf = sum(v_orig[i] * sub_G[i][j] * pf_sign[comp[j]] * v_orig[j] for i in range(sz) for j in range(sz))
                    pB = 0.5 * (1.0 + w_pf)
                    pF = 0.5 * (1.0 - w_pf)
                    total += pB * b4_norm(m) - pF * b4_norm(m + (0.5 if ap_fermion else 0.0))
        return total

    # Compare 5D Hosotani (120 B, 128 F, P and AP) across (a, b) and pure Cartans!
    hos_pf_scan_P = []
    hos_pf_scan_AP = []
    best_P = None
    best_AP = None
    for ia in range(31):
        a = 3.0 * ia / 30.0
        for ib in range(21):
            b = 1.0 * ib / 20.0
            vp = eval_pf_hos_5d(a, b, ap_fermion=False)
            va = eval_pf_hos_5d(a, b, ap_fermion=True)
            if best_P is None or vp < best_P[0]:
                best_P = (vp, a, b)
            if best_AP is None or va < best_AP[0]:
                best_AP = (va, a, b)
            if ia in (0, 5, 10, 15, 20, 25, 30) and ib in (0, 5, 10, 20):
                hos_pf_scan_P.append({"a": round(a, 2), "b": round(b, 2), "V_P": round(vp, 4), "V_AP": round(va, 4)})

    # Pure Cartan 5D Hosotani baselines (120 B, 128 F, P and AP)
    def hos_cartan_pf(vec8, ap=False):
        tot = 8.0 * b4_norm(0.0)
        for r in ROOTS:
            x = float(PAIR(vec8, r))
            if r[5] % 2 == 0:
                tot += b4_norm(x)
            else:
                tot -= b4_norm(x + (0.5 if ap else 0.0))
        return tot

    # Find best t along H_A3(1,0,0,-1) (D_5-preserving!) and H_BL and H_Y and H_Wstar = (0,0,0,0,0,1/2,0,0)?
    # Recall W_* = (0,0,3,0,0) mod 6 -> x_r = 1/2 * r[5]!
    w_star_dir = frac_mat_vec(C_inv, [F(0), F(0), F(0), F(0), F(0), F(1, 2), F(0), F(0)])
    # Wait: W_* shifts r by 1/2 * r[5] mod 1, so P_F = +1 has x=0, P_F = -1 has x=1/2!
    hos_baselines = {
        "origin (0,0) P": eval_pf_hos_5d(0.0, 0.0, False),
        "origin (0,0) AP": eval_pf_hos_5d(0.0, 0.0, True),
        "W_* (unbroken D_5, P)": hos_cartan_pf(w_star_dir, False),
        "H_A3(1/2, 0, 0, -1/2) (D_5 unbr, P)": hos_cartan_pf([x * F(1, 2) for x in H_A3], False),
        "H_BL(t=3/2) (45_BL, P)": hos_cartan_pf([x * F(3, 2) for x in H_BL], False),
        "H_Y(t=1) (U1_Y, P)": hos_cartan_pf(H_Y, False),
        "V_DW(a=1, b=1) (45+15, P)": eval_pf_hos_5d(1.0, 1.0, False),
        "V_DW(a=1, b=0.5) (45+15, P)": eval_pf_hos_5d(1.0, 0.5, False),
        "V_DW_best_P": {"V": best_P[0], "a": best_P[1], "b": best_P[2]},
        "V_DW_best_AP": {"V": best_AP[0], "a": best_AP[1], "b": best_AP[2]},
    }

    print(f"  4D pure gauge CW best ray: theta={math.degrees(best_gauge_theta[0]):.2f} deg, V/mu^4={best_gauge_val:.6e}")
    print(f"  5D pure gauge Hosotani best: V={best_hos_gauge[0]:.4f} at (a={best_hos_gauge[1]:.3f}, b={best_hos_gauge[2]:.3f}) (origin={hos_5d_pure_gauge(0,0):.4f})")
    print(f"  5D P_F Hosotani best P: V={best_P[0]:.4f} at (a={best_P[1]:.3f}, b={best_P[2]:.3f}) vs W_*={hos_baselines['W_* (unbroken D_5, P)']:.4f}")
    print(f"  5D P_F Hosotani best AP: V={best_AP[0]:.4f} at (a={best_AP[1]:.3f}, b={best_AP[2]:.3f}) vs origin_AP={hos_baselines['origin (0,0) AP']:.4f}")
    print(f"  Test 3 done in {time.time() - t0:.2f}s")

    return {
        "killing_norms": {
            "H_sum": str(norm_H), "X^+_nuc4": str(norm_X), "X^+ + X^-": str(norm_Xpm),
            "H_BL": str(norm_BL), "H_Y": str(norm_Y), "H_A3": str(norm_A3),
        },
        "X_nuc4_mixes_PF": mixes_pf,
        "joint_pairs_248": {f"({mH}, {mX})": cnt for (mH, mX), cnt in sorted(joint_pairs.items())},
        "exact_Tr_M2": f"{tr_H2} a^2 + {tr_X2} b^2",
        "exact_Tr_M4": f"{c4_a4} a^4 + {c4_a2b2} a^2 b^2 + {c4_b4} b^4",
        "exact_Str_PF_M2": f"{str2_H} a^2 + {2*str2_HX} ab + {str2_X} b^2",
        "exact_Str_PF_M4": f"{str4_a4} a^4 + {str4_a3b} a^3 b + {str4_a2b2} a^2 b^2 + {str4_ab3} a b^3 + {str4_b4} b^4",
        "cw_4d_gauge_ray_scan": cw_ray_scan,
        "cw_4d_gauge_best": {
            "theta_deg": math.degrees(best_gauge_theta[0]),
            "a": best_gauge_theta[1], "b": best_gauge_theta[2],
            **best_gauge_theta[3],
        },
        "cw_4d_gauge_baselines": baselines_4d_gauge,
        "cw_4d_pf_models": pf_cw_baselines,
        "cw_4d_gw_ray_scan": cw_4d_gw_ray_scan,
        "cw_4d_gw_best": {
            "theta_deg": best_gw_theta[0], "a": best_gw_theta[1], "b": best_gw_theta[2],
            "A4": best_gw_theta[3], "B4": best_gw_theta[4],
            "R_star_over_mu": best_gw_theta[5], "V_CW_min_over_mu4": best_gw_theta[6],
        },
        "hos_5d_pure_gauge_origin": hos_5d_pure_gauge(0.0, 0.0),
        "hos_5d_pure_gauge_best": {"V": best_hos_gauge[0], "a": best_hos_gauge[1], "b": best_hos_gauge[2]},
        "hos_5d_pure_gauge_sample": hos_grid_sample,
        "hos_5d_pf_baselines": hos_baselines,
        "hos_5d_pf_grid_sample": hos_pf_scan_P,
    }


def main():
    t_start = time.time()
    sec = build_root_sectors()
    che = E8Chevalley()

    res1 = run_test1(che, sec)
    res2 = run_test2(sec)
    res3 = run_test3(che, sec)

    results = {
        "run": "run1604",
        "date": "2026-11-30",
        "elapsed_s": round(time.time() - t_start, 3),
        "test1": res1,
        "test2": res2,
        "test3": res3,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path} in {results['elapsed_s']}s")


if __name__ == "__main__":
    main()
