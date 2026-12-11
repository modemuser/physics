"""Run 1513: The fourth copy and the three generations across E8 to E13.

Clean crystal only: tower/e8.py, tower/stack.py, tower/charges.py,
tower/standard_model.py, tower/days.py.
Pure Python 3.9 stdlib (integers, Fractions, Decimal for >40-digit root eval).
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, days, e8, stack, standard_model

getcontext().prec = 60

LAB = standard_model.LAB  # [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]
MEMBERS = standard_model.MEMBERS  # ["u", "d", "u^c", "d^c", "nu", "e", "e^c", "nu^c"]
F_NODES_1BASED = {2, 3, 5, 7, 9, 11, 13}
G_NODES_1BASED = {1, 4, 6, 8, 10, 12}

T_BIP = (1, 0, 0, 3, 0, 2, 0, 1)
T_HUB = (3, 6, 8, 15, 10, 6, 3, 1)


def cartan_n(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(8, n):
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def form_n(C, v, w):
    n = len(C)
    return sum(v[i] * C[i][j] * w[j] for i in range(n) for j in range(n))


def mirror_mat(C, i):
    n = len(C)
    M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    for c in range(n):
        M[i][c] -= C[i][c]
    return M


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k_len = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(m)] for i in range(n)]


def mat_vec(A, v):
    return tuple(sum(row[j] * v[j] for j in range(len(v))) for row in A)


def mat_pow(A, p):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [list(row) for row in A]
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        p >>= 1
    return res


def half_step_mats(n):
    C = cartan_n(n)
    eye = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    F_mat = [list(r) for r in eye]
    G_mat = [list(r) for r in eye]
    for idx in range(n):
        node1 = idx + 1
        S = mirror_mat(C, idx)
        if node1 in F_NODES_1BASED:
            F_mat = mat_mul(S, F_mat)
        elif node1 in G_NODES_1BASED:
            G_mat = mat_mul(S, G_mat)
        else:
            raise ValueError(f"Node {node1} not assigned to F or G")
    M_mat = mat_mul(G_mat, F_mat)
    return C, F_mat, G_mat, M_mat


def exact_det_frac(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        piv = A[c][c]
        d *= piv
        for r in range(c + 1, n):
            fac = A[r][c] / piv
            if fac != 0:
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return d


def poly_add(p, q):
    m = max(len(p), len(q))
    out = [0] * m
    for i in range(len(p)):
        out[i] += p[i]
    for i in range(len(q)):
        out[i] += q[i]
    return out


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_eval(p, x):
    acc = x * 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def interpolate_int_poly(vals):
    """Interpolate polynomial of degree <= len(vals)-1 from values at t = 0, 1, ..., d."""
    d = len(vals) - 1
    # Newton forward differences
    diff = [F(v) for v in vals]
    newton = [diff[0]]
    for k in range(1, d + 1):
        diff = [diff[i + 1] - diff[i] for i in range(len(diff) - 1)]
        newton.append(diff[0] / math.factorial(k))
    poly = [F(0)]
    basis = [F(1)]
    for k in range(d + 1):
        term = [newton[k] * b for b in basis]
        poly = poly_add(poly, term)
        basis = poly_mul(basis, [-k, 1])
    int_poly = []
    for c in poly:
        assert c.denominator == 1, f"Non-integer coeff {c}"
        int_poly.append(c.numerator)
    return int_poly


def charpoly_and_eigvecs(M):
    """Compute exact integer charpoly det(tI - M), plus row N-1 and col N-1 of adj(tI - M)."""
    n = len(M)
    cp_vals = []
    for t in range(n + 1):
        A = [[(t if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]
        det_val = exact_det_frac(A)
        assert det_val.denominator == 1
        cp_vals.append(det_val.numerator)
    cp = interpolate_int_poly(cp_vals)

    # Row i0 = n - 1 of adj(tI - M): u_j(t) = (-1)^(i0 + j) det((tI - M)_{\hat{j}, \hat{i0}})
    i0 = n - 1
    u_polys = []
    v_polys = []
    for j in range(n):
        u_vals = []
        v_vals = []
        sign = -1 if ((i0 + j) % 2 == 1) else 1
        for t in range(n):
            A = [[(t if r == c else 0) - M[r][c] for c in range(n)] for r in range(n)]
            sub_u = [[A[r][c] for c in range(n) if c != i0] for r in range(n) if r != j]
            sub_v = [[A[r][c] for c in range(n) if c != j] for r in range(n) if r != i0]
            du = exact_det_frac(sub_u)
            dv = exact_det_frac(sub_v)
            assert du.denominator == 1 and dv.denominator == 1
            u_vals.append(sign * du.numerator)
            v_vals.append(sign * dv.numerator)
        u_polys.append(interpolate_int_poly(u_vals))
        v_polys.append(interpolate_int_poly(v_vals))

    # Algebraic verification: u(t)^T (tI - M) == cp(t) * e_{i0}^T and (tI - M) v(t) == cp(t) * e_{i0}
    for k in range(n):
        # sum_j u_j(t) * (t delta_{jk} - M_{jk})
        lhs = [0] * (n + 1)
        for j in range(n):
            entry = [-M[j][k], 1] if j == k else [-M[j][k]]
            lhs = poly_add(lhs, poly_mul(u_polys[j], entry))
        expected = cp if k == i0 else [0] * (n + 1)
        assert lhs == expected, f"u poly check failed at col {k}"

        rhs = [0] * (n + 1)
        for j in range(n):
            entry = [-M[k][j], 1] if k == j else [-M[k][j]]
            rhs = poly_add(rhs, poly_mul(entry, v_polys[j]))
        expected_v = cp if k == i0 else [0] * (n + 1)
        assert rhs == expected_v, f"v poly check failed at row {k}"

    return cp, u_polys, v_polys


def isolate_root_frac(poly, lo_num=11, hi_num=14, den=10, steps=150):
    lo = F(lo_num, den)
    hi = F(hi_num, den)
    flo = poly_eval(poly, lo)
    fhi = poly_eval(poly, hi)
    assert flo * fhi < 0, f"Root not bracketed: {flo}, {fhi}"
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = poly_eval(poly, mid)
        if fmid == 0:
            lo = hi = mid
            break
        if (flo > 0 and fmid > 0) or (flo < 0 and fmid < 0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return lo, hi


def frac_to_decimal(f, prec=55):
    return Decimal(f.numerator) / Decimal(f.denominator)


def solve_eigen_decimal(M, cp, u_polys, v_polys, lam_lo, lam_hi):
    lam_dec = (frac_to_decimal(lam_lo) + frac_to_decimal(lam_hi)) / Decimal(2)
    inv_lam_dec = Decimal(1) / lam_dec

    def eval_vec(polys, x):
        return [poly_eval(p, x) for p in polys]

    u_raw = eval_vec(u_polys, lam_dec)
    v_raw = eval_vec(v_polys, lam_dec)
    um_raw = eval_vec(u_polys, inv_lam_dec)
    vm_raw = eval_vec(v_polys, inv_lam_dec)

    # Check residual u^T M - lam u^T
    n = len(M)
    res_u = max(
        abs(sum(u_raw[i] * Decimal(M[i][j]) for i in range(n)) - lam_dec * u_raw[j])
        for j in range(n)
    ) / max(abs(x) for x in u_raw)
    res_v = max(
        abs(sum(Decimal(M[i][j]) * v_raw[j] for j in range(n)) - lam_dec * v_raw[i])
        for i in range(n)
    ) / max(abs(x) for x in v_raw)
    assert res_u < Decimal("1e-40") and res_v < Decimal("1e-40"), (res_u, res_v)

    # Normalize v_raw so v_raw[9] == sqrt(lam_dec) (matching what-moves.md: u_10 = 1, v_+[9] = sqrt(lam))
    # and orient u_raw so u_raw . v_raw == 1 (wait: check sign of u_raw[9]!).
    sqrt_lam = lam_dec.sqrt()
    scale_v = sqrt_lam / v_raw[9]
    v_wm = [x * scale_v for x in v_raw]
    uv_dot = sum(u * v for u, v in zip(u_raw, v_wm))
    u_wm = [u / uv_dot for u in u_raw]

    # Check DELTA_N normalization: u . DELTA_N = 1
    delta_n = list(stack.DELTA) + [0] * (n - 9)
    ud_dot = sum(u * Decimal(d) for u, d in zip(u_wm, delta_n))
    u_delta = [u / ud_dot for u in u_wm]

    # Also for shrunk mode (1/lambda): scale vm so vm[9] == 1/sqrt(lam_dec), um . vm == 1
    scale_vm = (Decimal(1) / sqrt_lam) / vm_raw[9]
    vm_wm = [x * scale_vm for x in vm_raw]
    uvm_dot = sum(u * v for u, v in zip(um_raw, vm_wm))
    um_wm = [u / uvm_dot for u in um_raw]
    umd_dot = sum(u * Decimal(d) for u, d in zip(um_wm, delta_n))
    um_delta = [u / umd_dot for u in um_wm]

    return {
        "lam": lam_dec,
        "inv_lam": inv_lam_dec,
        "u_wm": u_wm,
        "v_wm": v_wm,
        "u_delta": u_delta,
        "ud_dot": ud_dot,
        "um_wm": um_wm,
        "vm_wm": vm_wm,
        "um_delta": um_delta,
        "umd_dot": umd_dot,
        "res_u": float(res_u),
        "res_v": float(res_v),
    }


def w9_linear_matrix():
    """8x8 integer matrix of the E8 linear part of G9 * F9."""
    C9, F9, G9, M9 = half_step_mats(9)
    cols = []
    for j in range(8):
        ej = tuple(1 if i == j else 0 for i in range(9))
        img = mat_vec(M9, ej)
        # w_of(img): img[:8] - img[8]*THETA
        w = tuple(img[i] - img[8] * e8.THETA[i] for i in range(8))
        cols.append(w)
    W = [[cols[j][i] for j in range(8)] for i in range(8)]
    return W, C9, F9, G9, M9


def proj_r2_r3_r5(W):
    """Exact rational Fourier projectors P_1, P_2, P_3, P_5 on E8 for W (order 30)."""
    W_pows = [mat_pow(W, j) for j in range(30)]
    assert W_pows[0] == mat_pow(W, 30)

    def make_proj(weights):
        P = [[F(0)] * 8 for _ in range(8)]
        for j in range(30):
            wj = F(weights[j], 30)
            Mj = W_pows[j]
            for r in range(8):
                for c in range(8):
                    P[r][c] += wj * Mj[r][c]
        return P

    P1 = make_proj([1] * 30)
    P2 = make_proj([1 if j % 2 == 0 else -1 for j in range(30)])
    P3 = make_proj([2 if j % 3 == 0 else -1 for j in range(30)])
    P5 = make_proj([4 if j % 5 == 0 else -1 for j in range(30)])
    # Verify P1 + P2 + P3 + P5 == I_8
    for r in range(8):
        for c in range(8):
            s = P1[r][c] + P2[r][c] + P3[r][c] + P5[r][c]
            assert s == (1 if r == c else 0)
    return P1, P2, P3, P5


def stats_list(vals):
    n = len(vals)
    abs_vals = [abs(x) for x in vals]
    pos = sum(1 for x in vals if x > 0)
    neg = sum(1 for x in vals if x < 0)
    zero = sum(1 for x in vals if x == 0)
    return {
        "n": n,
        "pos": pos,
        "neg": neg,
        "zero": zero,
        "mean_abs": float(sum(abs_vals) / n),
        "min_abs": float(min(abs_vals)),
        "max_abs": float(max(abs_vals)),
        "mean": float(sum(vals) / n),
        "sum_sq": float(sum(x * x for x in vals)),
        "vals_12d": [round(float(x), 12) for x in vals],
    }


def main():
    t0 = time.time()
    sm = standard_model.build()
    RO = e8.ROOTS
    IDX = e8.INDEX
    COPY = sm["COPY"]
    member_fn = sm["member"]

    # Build copy root lists (4 matter copies, 4 mirror copies)
    matter_copies = {}
    mirror_copies = {}
    for ci, t in enumerate(LAB, start=1):
        vs = [r for r in RO if COPY.get(r) == t]
        assert len(vs) == 16
        matter_copies[ci] = vs
        nt = tuple(-x for x in t)
        mvs = [r for r in RO if COPY.get(r) == nt]
        assert len(mvs) == 16
        mirror_copies[ci] = mvs

    # ---- PART 1: Exact Perron-Frobenius eigenvectors for N = 10, 11, 12, 13 ----
    eigen_data = {}
    mats_N = {}
    for N in (10, 11, 12, 13):
        C_N, F_N, G_N, M_N = half_step_mats(N)
        mats_N[N] = (C_N, F_N, G_N, M_N)
        # Verify M_N^T C_N M_N == C_N
        MT = [[M_N[j][i] for j in range(N)] for i in range(N)]
        assert mat_mul(mat_mul(MT, C_N), M_N) == C_N
        cp, u_polys, v_polys = charpoly_and_eigvecs(M_N)
        lam_lo, lam_hi = isolate_root_frac(cp, 11, 14, 10, steps=150)
        eig = solve_eigen_decimal(M_N, cp, u_polys, v_polys, lam_lo, lam_hi)
        eigen_data[N] = {
            "cp": cp,
            "lam_lo": str(lam_lo),
            "lam_hi": str(lam_hi),
            "eig": eig,
        }
        print(f"N={N}: lambda={str(eig['lam'])[:22]}, res_u={eig['res_u']:.2e}, res_v={eig['res_v']:.2e}")

    # Cross-check N=10 against what-moves.md and M_10^60, M_10^300 power iteration
    e10_data = eigen_data[10]["eig"]
    u10_wm = e10_data["u_wm"]
    um10_wm = e10_data["um_wm"]
    v10_wm = e10_data["v_wm"]
    u10_delta = e10_data["u_delta"]
    lam10 = e10_data["lam"]

    # Check what-moves.md vectors:
    # 1. top root at frame 0: (2,3,4,6,5,4,3,2,0,0)
    # 2. hub's root at frame 0: (0,0,0,1,0,0,0,0,0,0)
    # 3. node 1's root at frame 0: (1,0,0,0,0,0,0,0,0,0)
    # 4. nought place: (0,0,0,0,0,0,0,0,0,1)
    wm_checks = {}
    for name, vec in [
        ("theta_f0", e8.THETA + (0, 0)),
        ("hub_f0", e8.node(3) + (0, 0)),
        ("node1_f0", e8.node(0) + (0, 0)),
        ("nought_place", (0,) * 9 + (1,)),
    ]:
        a_wm = sum(u10_wm[i] * Decimal(vec[i]) for i in range(10))
        b_wm = sum(um10_wm[i] * Decimal(vec[i]) for i in range(10))
        wm_checks[name] = {"a_wm": float(a_wm), "b_wm": float(b_wm)}
    print("what-moves check:", wm_checks)

    # Power iteration cross-check: M_10^60 and M_10^300
    M10 = mats_N[10][3]
    M10_60 = mat_pow(M10, 60)
    M10_300 = mat_pow(M10, 300)
    lam10_60 = lam10 ** 60
    lam10_300 = lam10 ** 300
    max_err_60 = Decimal(0)
    max_err_300 = Decimal(0)
    for r in RO:
        vec = r + (0, 0)
        a_exact = sum(u10_wm[i] * Decimal(vec[i]) for i in range(10))
        img60 = mat_vec(M10_60, vec)
        a_60 = Decimal(img60[9]) / (lam10_60 * v10_wm[9])
        max_err_60 = max(max_err_60, abs(a_exact - a_60))
        img300 = mat_vec(M10_300, vec)
        a_300 = Decimal(img300[9]) / (lam10_300 * v10_wm[9])
        max_err_300 = max(max_err_300, abs(a_exact - a_300))
    print(f"Power iter cross-check across 240 roots: max_err(M^60)={float(max_err_60):.3e}, max_err(M^300)={float(max_err_300):.3e}")

    # Evaluate a_+ and a_- across all 240 E8 roots for N = 10 (both normalizations) and N = 11, 12, 13
    a_plus_240 = [sum(u10_wm[i] * Decimal(r[i]) for i in range(8)) for r in RO]
    a_minus_240 = [sum(um10_wm[i] * Decimal(r[i]) for i in range(8)) for r in RO]
    up_count = sum(1 for x in a_plus_240 if x > 0)
    down_count = sum(1 for x in a_plus_240 if x < 0)
    print(f"240 E8 roots a_+(r): up={up_count}, down={down_count}, zero={240 - up_count - down_count}")

    # Tabulate all 64 matter roots for N=10
    matter_rows = []
    for ci in (1, 2, 3, 4):
        for r in matter_copies[ci]:
            sp = member_fn(r)
            ap_wm = sum(u10_wm[i] * Decimal(r[i]) for i in range(8))
            am_wm = sum(um10_wm[i] * Decimal(r[i]) for i in range(8))
            ap_del = sum(u10_delta[i] * Decimal(r[i]) for i in range(8))
            matter_rows.append({
                "idx": IDX[r],
                "copy": ci,
                "triple": list(LAB[ci - 1]),
                "species": sp,
                "root": list(r),
                "Q": str(charges.electric(r)),
                "Y": str(charges.hyper_A(r)),
                "T3": str(charges.weak(r)),
                "colour": list(charges.colour(r)),
                "a_plus_wm": float(ap_wm),
                "a_minus_wm": float(am_wm),
                "a_plus_delta": float(ap_del),
                "a_plus_wm_str": str(ap_wm)[:22],
                "a_plus_delta_str": str(ap_del)[:22],
            })

    # Summary by copy for N = 10, 11, 12, 13
    copy_stretch_summary = {}
    for N in (10, 11, 12, 13):
        u_wm = eigen_data[N]["eig"]["u_wm"]
        u_del = eigen_data[N]["eig"]["u_delta"]
        per_copy_wm = {}
        per_copy_del = {}
        for ci in (1, 2, 3, 4):
            vals_wm = [sum(u_wm[i] * Decimal(r[i]) for i in range(8)) for r in matter_copies[ci]]
            vals_del = [sum(u_del[i] * Decimal(r[i]) for i in range(8)) for r in matter_copies[ci]]
            per_copy_wm[ci] = stats_list(vals_wm)
            per_copy_del[ci] = stats_list(vals_del)
        copy_stretch_summary[N] = {
            "lambda": str(eigen_data[N]["eig"]["lam"])[:24],
            "u_wm": [float(x) for x in u_wm],
            "u_delta": [float(x) for x in u_del],
            "ud_dot": float(eigen_data[N]["eig"]["ud_dot"]),
            "per_copy_wm": per_copy_wm,
            "per_copy_delta": per_copy_del,
        }

    # Summary by species (pooled across 4 copies, and per copy) for N = 10
    species_summary = {}
    for sp in MEMBERS:
        vals_wm = [Decimal(str(row["a_plus_wm"])) for row in matter_rows if row["species"] == sp]
        # Recompute exact from u10_wm so zero rounding drift
        exact_vals_wm = [sum(u10_wm[i] * Decimal(r[i]) for i in range(8))
                         for ci in (1, 2, 3, 4) for r in matter_copies[ci] if member_fn(r) == sp]
        exact_vals_del = [sum(u10_delta[i] * Decimal(r[i]) for i in range(8))
                          for ci in (1, 2, 3, 4) for r in matter_copies[ci] if member_fn(r) == sp]
        by_copy = {}
        for ci in (1, 2, 3, 4):
            cv = [sum(u10_wm[i] * Decimal(r[i]) for i in range(8))
                  for r in matter_copies[ci] if member_fn(r) == sp]
            by_copy[ci] = stats_list(cv)
        species_summary[sp] = {
            "pooled_wm": stats_list(exact_vals_wm),
            "pooled_delta": stats_list(exact_vals_del),
            "by_copy_wm": by_copy,
        }

    # Check weak doublet splitting a_+(u) - a_+(d) and a_+(nu) - a_+(e)
    doublet_diffs = set()
    for ci in (1, 2, 3, 4):
        rs = matter_copies[ci]
        nus = [r for r in rs if member_fn(r) == "nu"]
        es = [r for r in rs if member_fn(r) == "e"]
        assert len(nus) == 1 and len(es) == 1
        diff_vec = e8.sub(nus[0], es[0])
        doublet_diffs.add(diff_vec)
        us = {charges.colour(r): r for r in rs if member_fn(r) == "u"}
        ds = {charges.colour(r): r for r in rs if member_fn(r) == "d"}
        for col, ur in us.items():
            doublet_diffs.add(e8.sub(ur, ds[col]))
    print("Weak doublet diff vectors (u-d, nu-e):", doublet_diffs)

    # ---- PART 2: E9/E10/E11/E12/E13 operators on the 4 copies ----
    W9, C9, F9, G9, M9 = w9_linear_matrix()
    # Verify T_bip == (G9 * F9)^30 on e_9? No, (G9 * F9)^30 on (x, 0) + e_9 -> check (G9*F9)^30(0..0, L=1?)
    # Check W9^30 == I_8 and (M9^30)(e_9)... wait M9^30 on (r, 0) gives (r, pair(r, T_bip))!
    M9_30 = mat_pow(M9, 30)
    for r in RO:
        v9 = stack.of_pair(r, 0)
        img = mat_vec(M9_30, v9)
        assert img == stack.of_pair(r, e8.pair(r, T_BIP))

    P1, P2, P3, P5 = proj_r2_r3_r5(W9)

    def r_parts(r):
        def sq_proj(P):
            pr = tuple(sum(P[i][j] * r[j] for j in range(8)) for i in range(8))
            return e8.pair(pr, pr)
        r1sq = sq_proj(P1)
        r2sq = sq_proj(P2)
        r3sq = sq_proj(P3)
        r5sq = sq_proj(P5)
        fb = e8.pair(r, T_BIP)
        assert r1sq == F(fb * fb, 30)
        assert r1sq + r2sq + r3sq + r5sq == 2
        return r2sq, r3sq, r5sq

    f_bip_by_copy = {}
    f_hub_by_copy = {}
    cry265_by_copy = {}
    for ci in (1, 2, 3, 4):
        fb_vals = [e8.pair(r, T_BIP) for r in matter_copies[ci]]
        fh_vals = [e8.pair(r, T_HUB) for r in matter_copies[ci]]
        kinds = Counter()
        for r in matter_copies[ci]:
            fb = e8.pair(r, T_BIP)
            r2sq, r3sq, r5sq = r_parts(r)
            kinds[(fb, str(r2sq), str(r3sq), str(r5sq))] += 1
        f_bip_by_copy[ci] = dict(sorted(Counter(fb_vals).items()))
        f_hub_by_copy[ci] = dict(sorted(Counter(fh_vals).items()))
        cry265_by_copy[ci] = {str(k): v for k, v in sorted(kinds.items())}

    # Also mirror copies for f_bip, f_hub (negatives flip sign of linear pairings, keep squares)
    f_bip_mirror_by_copy = {ci: dict(sorted(Counter(-e8.pair(r, T_BIP) for r in matter_copies[ci]).items())) for ci in (1, 2, 3, 4)}
    f_hub_mirror_by_copy = {ci: dict(sorted(Counter(-e8.pair(r, T_HUB) for r in matter_copies[ci]).items())) for ci in (1, 2, 3, 4)}

    # step9: F9, G9, G9*F9 (F9-first), F9*G9 (G9-first) on (r, 0)
    def classify_e8_root(r):
        t = COPY.get(r)
        if t is not None:
            if t in LAB:
                return f"copy{LAB.index(t)+1}"
            nt = tuple(-x for x in t)
            if nt in LAB:
                return f"mirror{LAB.index(nt)+1}"
        # check group
        i = next(row for row in sm["rows"] if row["i"] == IDX[r])
        return f"other:{i['g']}"

    M9_Gfirst = mat_mul(F9, G9)
    step9_ops = {
        "F9": F9,
        "G9": G9,
        "G9_F9_Ffirst": M9,
        "F9_G9_Gfirst": M9_Gfirst,
    }
    step9_summary = {}
    for op_name, mat in step9_ops.items():
        per_copy = {}
        for ci in (1, 2, 3, 4):
            trans = Counter()
            for r in matter_copies[ci]:
                v9 = stack.of_pair(r, 0)
                img = mat_vec(mat, v9)
                f_step = stack.frame_of(img)
                w = stack.w_of(img)
                cls = classify_e8_root(w)
                trans[(f_step, cls)] += 1
            per_copy[ci] = {f"f={k[0]} -> {k[1]}": v for k, v in sorted(trans.items())}
        step9_summary[op_name] = per_copy

    # Also check mirror copies under step9
    step9_mirror_summary = {}
    for op_name, mat in step9_ops.items():
        per_copy = {}
        for ci in (1, 2, 3, 4):
            trans = Counter()
            for r in mirror_copies[ci]:
                v9 = stack.of_pair(r, 0)
                img = mat_vec(mat, v9)
                f_step = stack.frame_of(img)
                w = stack.w_of(img)
                cls = classify_e8_root(w)
                trans[(f_step, cls)] += 1
            per_copy[ci] = {f"f={k[0]} -> {k[1]}": v for k, v in sorted(trans.items())}
        step9_mirror_summary[op_name] = per_copy

    # T10 at steps 1, 2, 5, 10 on L and f values of the 4 copies starting from (r, 0, 0)
    M10_Ffirst = mats_N[10][3]
    M10_Gfirst = mat_mul(mats_N[10][1], mats_N[10][2])
    t10_steps_summary = {}
    for dir_name, M10_op in [("T10_Ffirst", M10_Ffirst), ("T10_Gfirst", M10_Gfirst)]:
        step_pows = {k: mat_pow(M10_op, k) for k in (1, 2, 5, 10)}
        per_step = {}
        for k, Mk in step_pows.items():
            per_copy = {}
            for ci in (1, 2, 3, 4):
                L_cnt = Counter()
                Lf_cnt = Counter()
                for r in matter_copies[ci]:
                    img = mat_vec(Mk, r + (0, 0))
                    L_val = stack.level(img)
                    f_val = stack.frame10(img)
                    L_cnt[L_val] += 1
                    Lf_cnt[(L_val, f_val)] += 1
                per_copy[ci] = {
                    "L_dist": dict(sorted(L_cnt.items())),
                    "Lf_dist": {f"({k2[0]},{k2[1]})": v for k2, v in sorted(Lf_cnt.items())},
                    "L_min": min(L_cnt),
                    "L_max": max(L_cnt),
                }
            per_step[k] = per_copy
        t10_steps_summary[dir_name] = per_step

    # n_9^2, s_9, s_10 on the 4 copies (matter and mirror)
    # n_9^2 on stack (r, 0) is (-1)^pair_9((r,0), e_9) = (-1)^(-r[7]) = (-1)^pair8(r, THETA)
    n9sq_matter = {}
    n9sq_mirror = {}
    s9_matter = {}
    s9_mirror = {}
    s10_summary = {}
    S9_mat = mirror_mat(C9, 8)
    C10, _, _, _ = mats_N[10]
    S10_mat = mirror_mat(C10, 9)

    for ci in (1, 2, 3, 4):
        n9_m = Counter()
        s9_m = Counter()
        s10_10_m = Counter()
        s10_01_m = Counter()
        for r in matter_copies[ci]:
            p9 = -r[7]
            assert p9 == -e8.pair(r, e8.THETA)
            n9_m[1 if p9 % 2 == 0 else -1] += 1
            img9 = mat_vec(S9_mat, stack.of_pair(r, 0))
            w9 = stack.w_of(img9)
            f9 = stack.frame_of(img9)
            s9_m[(f9, "fixed" if w9 == r and f9 == 0 else classify_e8_root(w9))] += 1

            # s10 on (r, 1, 0) = r + e_9 + e_10? Wait: x = c[:8] - c[8]*THETA, L = c[9], f = c[8] - c[9].
            # So (r, L, f) <-> c = r + (L + f)*DELTA10 + (0,)*8 + (0, L)? No:
            # c[8] = L + f, c[9] = L, c[:8] = r + (L + f)*THETA!
            c_10 = tuple(r[i] + 1 * e8.THETA[i] for i in range(8)) + (1, 1)
            assert stack.xpart(c_10) == r and stack.level(c_10) == 1 and stack.frame10(c_10) == 0
            c_01 = tuple(r[i] + 1 * e8.THETA[i] for i in range(8)) + (1, 0)
            assert stack.xpart(c_01) == r and stack.level(c_01) == 0 and stack.frame10(c_01) == 1
            img10 = mat_vec(S10_mat, c_10)
            s10_10_m[(stack.level(img10), stack.frame10(img10), stack.xpart(img10) == r)] += 1
            img01 = mat_vec(S10_mat, c_01)
            s10_01_m[(stack.level(img01), stack.frame10(img01), stack.xpart(img01) == r)] += 1

        n9sq_matter[ci] = dict(sorted(n9_m.items()))
        s9_matter[ci] = {f"f={k[0]} -> {k[1]}": v for k, v in sorted(s9_m.items())}
        s10_summary[ci] = {
            "from_(r,1,0)": {str(k): v for k, v in s10_10_m.items()},
            "from_(r,0,1)": {str(k): v for k, v in s10_01_m.items()},
        }

        n9_mir = Counter(-r[7] % 2 for r in mirror_copies[ci])
        n9sq_mirror[ci] = {1 if k == 0 else -1: v for k, v in sorted(n9_mir.items())}
        s9_mir = Counter()
        for r in mirror_copies[ci]:
            img9 = mat_vec(S9_mat, stack.of_pair(r, 0))
            w9 = stack.w_of(img9)
            f9 = stack.frame_of(img9)
            s9_mir[(f9, "fixed" if w9 == r and f9 == 0 else classify_e8_root(w9))] += 1
        s9_mirror[ci] = {f"f={k[0]} -> {k[1]}": v for k, v in sorted(s9_mir.items())}

    # ---- PART 3: E13_Phi8 (b0..b3, CRY-284) pairing with all 64 matter roots ----
    C13, F13, G13, M13 = mats_N[13]
    b0 = (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0)
    b1 = (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0)
    b2 = (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0)
    b3 = (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1)
    bs = [b0, b1, b2, b3]
    # Verify T13 cycle and Gram matrix
    assert mat_vec(M13, b0) == b2
    assert mat_vec(M13, b2) == b3
    assert mat_vec(M13, b3) == b1
    assert mat_vec(M13, b1) == tuple(-x for x in b0)
    Gram13 = [[form_n(C13, bs[i], bs[j]) for j in range(4)] for i in range(4)]
    assert Gram13 == [[4, 1, -1, 0], [1, 4, 0, -1], [-1, 0, 4, -1], [0, -1, -1, 4]]

    # Exact inverse of Gram13 (4x4 integer matrix, det = 196)
    def inv_gram4(G):
        aug = [[F(G[i][j]) for j in range(4)] + [F(1 if i == j else 0) for j in range(4)] for i in range(4)]
        for c in range(4):
            p = next(r for r in range(c, 4) if aug[r][c] != 0)
            aug[c], aug[p] = aug[p], aug[c]
            piv = aug[c][c]
            aug[c] = [x / piv for x in aug[c]]
            for r in range(4):
                if r != c and aug[r][c] != 0:
                    fac = aug[r][c]
                    aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(8)]
        return [row[4:] for row in aug]

    Gram13_inv = inv_gram4(Gram13)

    e13_phi8_matter = {}
    e13_phi8_rows = []
    for ci in (1, 2, 3, 4):
        proj_sqs = Counter()
        abs_tuples = Counter()
        bk_dists = [Counter() for _ in range(4)]
        for r in matter_copies[ci]:
            v13 = r + (0, 0, 0, 0, 0)
            pairs = [form_n(C13, bk, v13) for bk in bs]
            for k in range(4):
                bk_dists[k][pairs[k]] += 1
            sq = sum(F(pairs[i]) * Gram13_inv[i][j] * F(pairs[j]) for i in range(4) for j in range(4))
            proj_sqs[str(sq)] += 1
            abs_tuples[tuple(sorted(abs(x) for x in pairs))] += 1
            e13_phi8_rows.append({
                "copy": ci,
                "species": member_fn(r),
                "idx": IDX[r],
                "pairs_b0_b3": pairs,
                "proj_sq": str(sq),
            })
        e13_phi8_matter[ci] = {
            "proj_sq_dist": dict(sorted(proj_sqs.items())),
            "sorted_abs_pair_tuple_dist": {str(k): v for k, v in sorted(abs_tuples.items())},
            "bk_pair_dists": [dict(sorted(d.items())) for d in bk_dists],
        }

    # Check E13_Phi8 projection norm across all 240 E8 roots too
    e13_phi8_240 = Counter()
    for r in RO:
        v13 = r + (0, 0, 0, 0, 0)
        pairs = [form_n(C13, bk, v13) for bk in bs]
        sq = sum(F(pairs[i]) * Gram13_inv[i][j] * F(pairs[j]) for i in range(4) for j in range(4))
        e13_phi8_240[str(sq)] += 1

    # Check F13, G13, T13 orbit structure on the 16-element projection sets s1, s2, s3, s4 in Z^4
    rows_by_copy = {ci: {tuple(r["pairs_b0_b3"]) for r in e13_phi8_rows if r["copy"] == ci} for ci in (1, 2, 3, 4)}
    neg_set = lambda st: {tuple(-x for x in p) for p in st}
    f13_p = lambda p: (p[1], p[0], p[3], p[2])
    g13_p = lambda p: (-p[0], p[2], p[1], p[3])
    t13_p = lambda p: g13_p(f13_p(p))
    s1, s2, s3, s4 = [rows_by_copy[ci] for ci in (1, 2, 3, 4)]
    assert {f13_p(p) for p in s1} == s2
    assert {g13_p(p) for p in s1} == s1
    assert {g13_p(p) for p in s2} == s3
    assert {g13_p(p) for p in s4} == s4
    t13_orbit_s1 = []
    cur = s1
    named = [
        ("s1", s1), ("s2", s2), ("s3", s3), ("s4", s4),
        ("-s1", neg_set(s1)), ("-s2", neg_set(s2)), ("-s3", neg_set(s3)), ("-s4", neg_set(s4)),
    ]
    for k in range(8):
        matches = [nm for nm, st in named if cur == st]
        t13_orbit_s1.append({"k": k, "matches": matches})
        cur = {t13_p(p) for p in cur}
    assert cur == s1

    # Unsigned CRY-265 (|f_bip|, r2^2, r3^2, r5^2) per copy
    cry265_abs_by_copy = {}
    for ci in (1, 2, 3, 4):
        kinds_abs = Counter()
        for r in matter_copies[ci]:
            fb = abs(e8.pair(r, T_BIP))
            r2sq, r3sq, r5sq = r_parts(r)
            kinds_abs[(fb, str(r2sq), str(r3sq), str(r5sq))] += 1
        cry265_abs_by_copy[ci] = {str(k): v for k, v in sorted(kinds_abs.items())}
    assert cry265_abs_by_copy[1] == cry265_abs_by_copy[2]
    assert cry265_abs_by_copy[3] == cry265_abs_by_copy[4]
    assert cry265_abs_by_copy[1] != cry265_abs_by_copy[3]

    results = {
        "runtime_sec": round(time.time() - t0, 4),
        "what_moves_checks": wm_checks,
        "power_iter_max_err": {
            "M10_60": float(max_err_60),
            "M10_300": float(max_err_300),
        },
        "a_plus_240_counts": {"up": up_count, "down": down_count},
        "copy_stretch_summary": copy_stretch_summary,
        "species_summary_N10": species_summary,
        "matter_rows_N10": matter_rows,
        "doublet_diffs": [list(d) for d in sorted(doublet_diffs)],
        "f_bip_by_copy": f_bip_by_copy,
        "f_hub_by_copy": f_hub_by_copy,
        "f_bip_mirror_by_copy": f_bip_mirror_by_copy,
        "f_hub_mirror_by_copy": f_hub_mirror_by_copy,
        "cry265_by_copy": cry265_by_copy,
        "cry265_abs_by_copy": cry265_abs_by_copy,
        "step9_matter_summary": step9_summary,
        "step9_mirror_summary": step9_mirror_summary,
        "t10_steps_summary": t10_steps_summary,
        "n9sq_matter": n9sq_matter,
        "n9sq_mirror": n9sq_mirror,
        "s9_matter": s9_matter,
        "s9_mirror": s9_mirror,
        "s10_summary": s10_summary,
        "e13_phi8_gram": Gram13,
        "e13_phi8_matter": e13_phi8_matter,
        "e13_phi8_240": dict(sorted(e13_phi8_240.items())),
        "e13_phi8_t13_orbit_s1": t13_orbit_s1,
        "e13_phi8_rows": e13_phi8_rows,
    }

    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)

    print("\n--- COPY STRETCH SUMMARY (N=10, wm units) ---")
    for ci in (1, 2, 3, 4):
        s = copy_stretch_summary[10]["per_copy_wm"][ci]
        print(f"Copy {ci} {LAB[ci-1]}: pos={s['pos']} neg={s['neg']} mean|a+|={s['mean_abs']:.8f} min={s['min_abs']:.8f} max={s['max_abs']:.8f} sum_sq={s['sum_sq']:.8f}")

    print("\n--- COPY STRETCH SUMMARY (N=10, DELTA units, u_+ . DELTA10 = 1) ---")
    for ci in (1, 2, 3, 4):
        s = copy_stretch_summary[10]["per_copy_delta"][ci]
        print(f"Copy {ci} {LAB[ci-1]}: pos={s['pos']} neg={s['neg']} mean|a+|={s['mean_abs']:.8f} min={s['min_abs']:.8f} max={s['max_abs']:.8f} sum_sq={s['sum_sq']:.8f}")

    print("\n--- SPECIES SUMMARY (N=10, wm units, pooled across 4 copies) ---")
    for sp in MEMBERS:
        s = species_summary[sp]["pooled_wm"]
        print(f"{sp:4s}: pos={s['pos']:2d} neg={s['neg']:2d} mean|a+|={s['mean_abs']:.8f} min={s['min_abs']:.8f} max={s['max_abs']:.8f} sum_sq={s['sum_sq']:.8f}")

    print("\n--- N=11, 12, 13 COPY MEAN |a+| (wm units) ---")
    for N in (11, 12, 13):
        line = f"N={N} (lam={copy_stretch_summary[N]['lambda'][:10]}): "
        line += ", ".join(f"C{ci}={copy_stretch_summary[N]['per_copy_wm'][ci]['mean_abs']:.6f}({copy_stretch_summary[N]['per_copy_wm'][ci]['pos']}+/{copy_stretch_summary[N]['per_copy_wm'][ci]['neg']}-)" for ci in (1, 2, 3, 4))
        print(line)

    print("\n--- E13_Phi8 MATTER PROJ_SQ ---")
    for ci in (1, 2, 3, 4):
        print(f"Copy {ci}: proj_sq={e13_phi8_matter[ci]['proj_sq_dist']}, abs_tuples={e13_phi8_matter[ci]['sorted_abs_pair_tuple_dist']}")

    print(f"\nDone in {results['runtime_sec']}s")


if __name__ == "__main__":
    main()
