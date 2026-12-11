"""Run 1419: Quantum probes across E8 to E11 (28 Nov).

1. Non-commuting shifts in E10 (Stack 1 vs Stack 2 via s_10) and [s_11, T_u] in E11.
2. Diagram-edge exchange sign (Chevalley 2-cocycle from the tower's node order) on E8 and SM pairs.
3. Lifted mirror double cover (Tits group on 248-dim E8) and standard-model sectors.

Pure Python 3.9 stdlib only (integers and Fractions; float only where explicitly labelled approx).
"""
import json
import math
import os
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, sixteen, stack, standard_model, wires


# ---------------------------------------------------------------------------
# Exact matrix and polynomial helpers
# ---------------------------------------------------------------------------
def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(klen)) for j in range(m)] for i in range(n)]


def mat_vec(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A)))


def mat_inv_int(A):
    """Exact inverse of a unimodular integer matrix (returns integer matrix)."""
    n = len(A)
    M = [[F(A[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [M[r][k] - fac * M[c][k] for k in range(2 * n)]
    out = []
    for i in range(n):
        row = []
        for j in range(n, 2 * n):
            assert M[i][j].denominator == 1
            row.append(int(M[i][j]))
        out.append(row)
    return out


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def faddeev_leverrier(A):
    """Exact coefficients of det(t I - A) = sum_{k=0}^n c[k] t^k, returned [c[0], ..., c[n]]."""
    n = len(A)
    I = mat_eye(n)
    c = [0] * (n + 1)
    c[n] = 1
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        # M_k = A * M_{k-1} + c_{n-k+1} * I
        AM = mat_mul(A, M) if k > 1 else [[0] * n for _ in range(n)]
        M = [[AM[i][j] + (c[n - k + 1] if i == j else 0) for j in range(n)] for i in range(n)]
        AM_cur = mat_mul(A, M)
        tr = mat_trace(AM_cur)
        assert tr % k == 0
        c[n - k] = -(tr // k)
    # Verify Cayley-Hamilton: A*M + c[0]*I == 0
    AM_end = mat_mul(A, M)
    for i in range(n):
        for j in range(n):
            assert AM_end[i][j] + (c[0] if i == j else 0) == 0
    return c


def divide_by_t_minus_1(coeffs):
    """Given poly sum coeffs[k] t^k, factor out as many (t - 1) factors as divide it."""
    p = list(coeffs)
    mult = 0
    while len(p) > 1 and sum(p) == 0:
        # Synthetic division by (t - 1) from highest degree down
        n = len(p) - 1
        q = [0] * n
        rem = p[n]
        q[n - 1] = rem
        for k in range(n - 1, 0, -1):
            rem = p[k] + rem
            q[k - 1] = rem
        assert p[0] + rem == 0
        p = q
        mult += 1
    return mult, p


def nullspace_dim(A):
    """Exact dimension of ker(A) over Q."""
    n = len(A)
    m = len(A[0])
    M = [[F(A[i][j]) for j in range(m)] for i in range(n)]
    rank = 0
    for c in range(m):
        p = next((r for r in range(rank, n) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        piv = M[rank][c]
        M[rank] = [x / piv for x in M[rank]]
        for r in range(n):
            if r != rank and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [M[r][k] - fac * M[rank][k] for k in range(m)]
        rank += 1
    return m - rank


def poly_str(c):
    """Format polynomial sum c[k] t^k nicely."""
    terms = []
    for k in range(len(c) - 1, -1, -1):
        v = c[k]
        if v == 0:
            continue
        sgn = "+" if v > 0 else "-"
        av = abs(v)
        if k == 0:
            term = str(av)
        elif k == 1:
            term = "t" if av == 1 else f"{av}t"
        else:
            term = f"t^{k}" if av == 1 else f"{av}t^{k}"
        if not terms:
            terms.append(term if v > 0 else f"-{term}")
        else:
            terms.append(f" {sgn} {term}")
    return "".join(terms) if terms else "0"


def approx_roots_deg2_to_4(c):
    """Approximate (float) eigenvalues for degree <= 4 remainder polynomial c."""
    deg = len(c) - 1
    if deg == 0:
        return []
    if deg == 1:
        return [{"re": float(-c[0]) / float(c[1]), "im": 0.0, "abs": abs(float(-c[0]) / float(c[1]))}]
    if deg == 2:
        a, b, d = float(c[2]), float(c[1]), float(c[0])
        disc = b * b - 4 * a * d
        if disc >= 0:
            s = math.sqrt(disc)
            r1 = (-b + s) / (2 * a)
            r2 = (-b - s) / (2 * a)
            return [{"re": r1, "im": 0.0, "abs": abs(r1)}, {"re": r2, "im": 0.0, "abs": abs(r2)}]
        else:
            s = math.sqrt(-disc)
            re = -b / (2 * a)
            im = s / (2 * a)
            ab = math.hypot(re, im)
            return [{"re": re, "im": im, "abs": ab}, {"re": re, "im": -im, "abs": ab}]
    # General Durand-Kerner for degree 3 or 4
    lead = float(c[deg])
    monic = [float(x) / lead for x in c]

    def eval_p(z):
        val = 0j
        for k in range(deg, -1, -1):
            val = val * z + monic[k]
        return val

    roots = [complex(0.4 + 0.9j) ** k for k in range(deg)]
    for _ in range(300):
        new_r = []
        for i in range(deg):
            prod = 1 + 0j
            for j in range(deg):
                if i != j:
                    prod *= (roots[i] - roots[j])
            new_r.append(roots[i] - eval_p(roots[i]) / prod)
        roots = new_r
    return [{"re": round(z.real, 10), "im": round(z.imag, 10), "abs": round(abs(z), 10)} for z in roots]


# ---------------------------------------------------------------------------
# Part 1: Web coordinates, Stack-1 & Stack-2 shifts in E10, and E11
# ---------------------------------------------------------------------------
def vec10_to_xlf(v):
    L = v[9]
    f = v[8] - v[9]
    x = tuple(v[i] - v[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)


def xlf_to_vec10(x, L, f):
    v8 = f + L
    return tuple(x[i] + v8 * e8.THETA[i] for i in range(8)) + (v8, L)


def pair10_xlf(a, b):
    return e8.pair(a[0], b[0]) - a[1] * b[2] - a[2] * b[1]


def T_shift_xlf(u, xlf):
    x, L, f = xlf
    hu = e8.pair(u, u) // 2
    return (e8.add(x, e8.scale(L, u)), L, f + e8.pair(x, u) + L * hu)


def s10_xlf(xlf):
    x, L, f = xlf
    return (x, f, L)


def S_shift_xlf(w, xlf):
    return s10_xlf(T_shift_xlf(w, s10_xlf(xlf)))


def T_shift_vec10(u, v):
    x, L, f = vec10_to_xlf(v)
    nx, nL, nf = T_shift_xlf(u, (x, L, f))
    return xlf_to_vec10(nx, nL, nf)


def S_shift_vec10(w, v):
    x, L, f = vec10_to_xlf(v)
    nx, nL, nf = S_shift_xlf(w, (x, L, f))
    return xlf_to_vec10(nx, nL, nf)


def mirror_vec10(r_xlf, v):
    v_xlf = vec10_to_xlf(v)
    c = pair10_xlf(v_xlf, r_xlf)
    res = (e8.sub(v_xlf[0], e8.scale(c, r_xlf[0])), v_xlf[1] - c * r_xlf[1], v_xlf[2] - c * r_xlf[2])
    return xlf_to_vec10(*res)


def mat_of_vec10(fn):
    cols = []
    for j in range(10):
        e = tuple(1 if i == j else 0 for i in range(10))
        cols.append(fn(e))
    return [[cols[j][i] for j in range(10)] for i in range(10)]


def run_part1():
    rng = random.Random(1419)
    # 1a. Verify coordinate round-trip, form formula, and T_u / S_w preservation of C10
    rand_vecs = [tuple(rng.randint(-5, 5) for _ in range(10)) for _ in range(500)]
    for v in rand_vecs:
        x, L, f = vec10_to_xlf(v)
        assert xlf_to_vec10(x, L, f) == v
        assert stack.form(stack.C10, v, v) == e8.pair(x, x) - 2 * L * f
        # Verify s_10 in node coords equals swapping L and f
        s10v = stack.mirror(stack.C10, 9, v)
        assert vec10_to_xlf(s10v) == (x, f, L)

    sample_roots = [e8.ROOTS[0], e8.ROOTS[50], e8.ROOTS[120], e8.ROOTS[239], e8.THETA]
    for u in sample_roots:
        for v in rand_vecs:
            tv = T_shift_vec10(u, v)
            sv = S_shift_vec10(u, v)
            assert stack.form(stack.C10, tv, tv) == stack.form(stack.C10, v, v)
            assert stack.form(stack.C10, sv, sv) == stack.form(stack.C10, v, v)
            # Verify T_u = s_(u, 0, 1) * s_(u, 0, 0)
            m0 = mirror_vec10((u, 0, 0), v)
            m1 = mirror_vec10((u, 0, 1), m0)
            assert m1 == tv

    # Also verify non-root lattice vector u preserves C10
    u_lat = e8.add(e8.node(0), e8.node(1))  # square 4
    for v in rand_vecs[:100]:
        assert stack.form(stack.C10, T_shift_vec10(u_lat, v)) == stack.form(stack.C10, v)
        assert stack.form(stack.C10, S_shift_vec10(u_lat, v)) == stack.form(stack.C10, v)

    # Verify [T_u, T_w] = I and [S_u, S_w] = I
    for u in sample_roots:
        for w in sample_roots:
            MT_u = mat_of_vec10(lambda v, uu=u: T_shift_vec10(uu, v))
            MT_w = mat_of_vec10(lambda v, ww=w: T_shift_vec10(ww, v))
            MS_u = mat_of_vec10(lambda v, uu=u: S_shift_vec10(uu, v))
            MS_w = mat_of_vec10(lambda v, ww=w: S_shift_vec10(ww, v))
            assert mat_mul(MT_u, MT_w) == mat_mul(MT_w, MT_u)
            assert mat_mul(MS_u, MS_w) == mat_mul(MS_w, MS_u)
            assert mat_mul(MT_u, mat_of_vec10(lambda v, uu=u: T_shift_vec10(e8.neg(uu), v))) == mat_eye(10)
            assert mat_mul(MS_u, mat_of_vec10(lambda v, uu=u: S_shift_vec10(e8.neg(uu), v))) == mat_eye(10)

    # 1b. Linearized difference T_u(S_w(v)) - S_w(T_u(v)) check
    for _ in range(200):
        v = tuple(rng.randint(-5, 5) for _ in range(10))
        u = tuple(rng.randint(-2, 2) for _ in range(8))
        w = tuple(rng.randint(-2, 2) for _ in range(8))
        hu = e8.pair(u, u) // 2
        hw = e8.pair(w, w) // 2
        p = e8.pair(u, w)
        x, L, f = vec10_to_xlf(v)
        ts = vec10_to_xlf(T_shift_vec10(u, S_shift_vec10(w, v)))
        st = vec10_to_xlf(S_shift_vec10(w, T_shift_vec10(u, v)))
        dx = e8.sub(ts[0], st[0])
        dL = ts[1] - st[1]
        df = ts[2] - st[2]
        exp_dx = e8.sub(e8.scale(e8.pair(x, w) + f * hw, u), e8.scale(e8.pair(x, u) + L * hu, w))
        exp_dL = -L * p - (e8.pair(x, u) + L * hu) * hw
        exp_df = f * p + (e8.pair(x, w) + f * hw) * hu
        assert (dx, dL, df) == (exp_dx, exp_dL, exp_df)

    # 1c. Group commutator K(u, w) = T_u * S_w * T_u^-1 * S_w^-1 for each p in {-2, -1, 0, 1, 2}
    u0 = e8.THETA
    by_p = {}
    for w in e8.ROOTS:
        p = e8.pair(u0, w)
        by_p.setdefault(p, []).append(w)
    # Also test a second anchor root u1 = e8.node(0) to confirm invariance of invariants
    u1 = e8.node(0)
    by_p_alt = {}
    for w in e8.ROOTS:
        by_p_alt.setdefault(e8.pair(u1, w), []).append(w)

    comm_results = {}
    I10 = mat_eye(10)
    for p in [-2, -1, 0, 1, 2]:
        rep_pairs = [(u0, by_p[p][0]), (u0, by_p[p][-1]), (u1, by_p_alt[p][0])]
        invariants = []
        for idx_pair, (u, w) in enumerate(rep_pairs):
            MT = mat_of_vec10(lambda v, uu=u: T_shift_vec10(uu, v))
            MTi = mat_of_vec10(lambda v, uu=u: T_shift_vec10(e8.neg(uu), v))
            MS = mat_of_vec10(lambda v, ww=w: S_shift_vec10(ww, v))
            MSi = mat_of_vec10(lambda v, ww=w: S_shift_vec10(e8.neg(ww), v))
            assert mat_mul(MT, MTi) == I10 and mat_mul(MS, MSi) == I10
            K = mat_mul(mat_mul(MT, MS), mat_mul(MTi, MSi))
            # Check K preserves C10
            for rv in rand_vecs[:20]:
                krv = mat_vec(K, rv)
                assert stack.form(stack.C10, krv) == stack.form(stack.C10, rv)

            tr = mat_trace(K)
            cp = faddeev_leverrier(K)
            mult1, qpoly = divide_by_t_minus_1(cp)
            fix_dim = nullspace_dim([[K[i][j] - (1 if i == j else 0) for j in range(10)] for i in range(10)])

            # Check finite order up to 120
            order = None
            P_pow = I10
            for k in range(1, 121):
                P_pow = mat_mul(P_pow, K)
                if P_pow == I10:
                    order = k
                    break

            # Check unipotency (K - I)^k == 0
            K_minus_I = [[K[i][j] - (1 if i == j else 0) for j in range(10)] for i in range(10)]
            nil_pow = None
            N_pow = I10
            for k in range(1, 11):
                N_pow = mat_mul(N_pow, K_minus_I)
                if all(N_pow[i][j] == 0 for i in range(10) for j in range(10)):
                    nil_pow = k
                    break

            inv = (K == I10, tr, tuple(cp), mult1, tuple(qpoly), fix_dim, order, nil_pow)
            invariants.append(inv)
            if idx_pair == 0:
                K_main = K
                u_main, w_main = u, w
                if p == 0:
                    M_r2 = mat_of_vec10(lambda v, uu=u: mirror_vec10((uu, 0, 1), v))
                    M_s2 = mat_of_vec10(lambda v, ww=w: mirror_vec10((ww, 1, 0), v))
                    M_rs = mat_mul(M_r2, M_s2)
                    assert mat_mul(M_rs, M_rs) == K_main

        # Assert all 3 representative pairs at pairing p share the exact same invariants
        assert all(x == invariants[0] for x in invariants)
        is_id, tr, cp, mult1, qpoly, fix_dim, order, nil_pow = invariants[0]

        # Action on (0, 1, 1) and on stack roots (a, 0, 0)
        v011 = xlf_to_vec10((0,) * 8, 1, 1)
        k_v011 = vec10_to_xlf(mat_vec(K_main, v011))
        ku_00 = vec10_to_xlf(mat_vec(K_main, xlf_to_vec10(u_main, 0, 0)))
        kw_00 = vec10_to_xlf(mat_vec(K_main, xlf_to_vec10(w_main, 0, 0)))
        orth_a = next((r for r in e8.ROOTS if e8.pair(r, u_main) == 0 and e8.pair(r, w_main) == 0), None)
        ka_orth = vec10_to_xlf(mat_vec(K_main, xlf_to_vec10(orth_a, 0, 0))) if orth_a else None

        approx_eigs = approx_roots_deg2_to_4(list(qpoly))
        if is_id:
            kind = "identity"
        elif nil_pow is not None:
            kind = f"shift (unipotent, (K-I)^{nil_pow}=0)"
        elif order is not None:
            kind = f"turn (finite order {order})"
        elif any(abs(r["abs"] - 1.0) > 1e-6 for r in approx_eigs):
            kind = "boost (hyperbolic, infinite order)"
        else:
            kind = "turn (infinite-order rotation on unit circle)"

        comm_results[str(p)] = {
            "p": p,
            "u": list(u_main),
            "w": list(w_main),
            "is_identity": is_id,
            "trace": tr,
            "charpoly": list(cp),
            "charpoly_str": poly_str(cp),
            "t_minus_1_alg_mult": mult1,
            "quotient_poly": list(qpoly),
            "quotient_poly_str": poly_str(qpoly),
            "fixed_space_dim": fix_dim,
            "order_le_120": order,
            "unipotent_index": nil_pow,
            "kind": kind,
            "approx_quotient_eigenvalues": approx_eigs,
            "K_matrix_node_coords": K_main,
            "action_on_0_1_1": {"x": list(k_v011[0]), "L": k_v011[1], "f": k_v011[2]},
            "action_on_u_0_0": {"x": list(ku_00[0]), "L": ku_00[1], "f": ku_00[2]},
            "action_on_w_0_0": {"x": list(kw_00[0]), "L": kw_00[1], "f": kw_00[2]},
            "action_on_orth_0_0": {"a": list(orth_a), "x": list(ka_orth[0]), "L": ka_orth[1], "f": ka_orth[2]} if orth_a else None,
        }

    # 1d. E11: [s_11, T_u] and [s_11, S_w]
    C11 = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            C11[i][j] = stack.C10[i][j]
    C11[10][10] = 2
    C11[9][10] = C11[10][9] = -1

    v_orth = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0, 1)
    assert stack.form(C11, v_orth, v_orth) == 2
    for j in range(10):
        e_j = tuple(1 if i == j else 0 for i in range(11))
        assert stack.form(C11, v_orth, e_j) == 0

    def split11_to_vec11(x, L, f, k):
        y10 = xlf_to_vec10(x, L, f)
        return tuple(y10[i] + k * v_orth[i] for i in range(10)) + (k,)

    def vec11_to_split11(v):
        k = v[10]
        y10 = tuple(v[i] - k * v_orth[i] for i in range(10))
        x, L, f = vec10_to_xlf(y10)
        return (x, L, f, k)

    # Check s_11 formula on ((x, L, f), k)
    for _ in range(200):
        x = tuple(rng.randint(-3, 3) for _ in range(8))
        L, f, k = rng.randint(-3, 3), rng.randint(-3, 3), rng.randint(-3, 3)
        v11 = split11_to_vec11(x, L, f, k)
        assert vec11_to_split11(v11) == (x, L, f, k)
        s11v = stack.mirror(C11, 10, v11)
        assert vec11_to_split11(s11v) == (x, L, f + L - 2 * k, L - k)

    def mat_of_vec11(fn):
        cols = []
        for j in range(11):
            e = tuple(1 if i == j else 0 for i in range(11))
            cols.append(fn(e))
        return [[cols[j][i] for j in range(11)] for i in range(11)]

    def T11_vec11(u, v):
        x, L, f, k = vec11_to_split11(v)
        nx, nL, nf = T_shift_xlf(u, (x, L, f))
        return split11_to_vec11(nx, nL, nf, k)

    def S11_vec11(w, v):
        x, L, f, k = vec11_to_split11(v)
        nx, nL, nf = S_shift_xlf(w, (x, L, f))
        return split11_to_vec11(nx, nL, nf, k)

    M_s11 = mat_of_vec11(lambda v: stack.mirror(C11, 10, v))
    I11 = mat_eye(11)
    assert mat_mul(M_s11, M_s11) == I11

    e11_T_comm = []
    e11_S_comm = []
    for u in [e8.node(0), e8.node(7), e8.THETA]:
        MT11 = mat_of_vec11(lambda v, uu=u: T11_vec11(uu, v))
        MT11i = mat_of_vec11(lambda v, uu=u: T11_vec11(e8.neg(uu), v))
        MS11 = mat_of_vec11(lambda v, uu=u: S11_vec11(uu, v))
        MS11i = mat_of_vec11(lambda v, uu=u: S11_vec11(e8.neg(uu), v))
        KT = mat_mul(mat_mul(M_s11, MT11), mat_mul(M_s11, MT11i))
        KS = mat_mul(mat_mul(M_s11, MS11), mat_mul(M_s11, MS11i))
        assert KT == I11
        tr_s = mat_trace(KS)
        cp_s = faddeev_leverrier(KS)
        m1_s, qp_s = divide_by_t_minus_1(cp_s)
        fdim_s = nullspace_dim([[KS[i][j] - (1 if i == j else 0) for j in range(11)] for i in range(11)])
        ord_s = None
        Pw = I11
        for kk in range(1, 61):
            Pw = mat_mul(Pw, KS)
            if Pw == I11:
                ord_s = kk
                break
        act_v = vec11_to_split11(mat_vec(KS, split11_to_vec11((0,) * 8, 0, 1, 0)))
        e11_T_comm.append({"u": list(u), "is_identity": KT == I11})
        e11_S_comm.append({
            "w": list(u),
            "is_identity": KS == I11,
            "trace": tr_s,
            "quotient_poly": list(qp_s),
            "quotient_poly_str": poly_str(qp_s),
            "fixed_space_dim": fdim_s,
            "order_le_60": ord_s,
            "action_on_0_0_1_0": {"x": list(act_v[0]), "L": act_v[1], "f": act_v[2], "k": act_v[3]},
        })

    return {
        "verified_500_random_c10_and_roundtrip": True,
        "verified_T_equals_two_mirrors": True,
        "verified_single_stack_commutes": True,
        "verified_200_random_linearized_commutator": True,
        "commutators_by_pairing": comm_results,
        "e11_s11_vs_Tu": e11_T_comm,
        "e11_s11_vs_Sw": e11_S_comm,
    }


# ---------------------------------------------------------------------------
# Part 2: Diagram-edge exchange sign (Chevalley 2-cocycle) on E8 and SM pairs
# ---------------------------------------------------------------------------
def B_form(a, b):
    return sum(a[i] * e8.CARTAN[i][j] * b[j] for i in range(8) for j in range(i + 1, 8))


def eps_sign(a, b):
    return 1 if (B_form(a, b) % 2 == 0) else -1


def run_part2():
    R = e8.ROOTS
    RS = e8.ROOTSET

    # 2a. Verify exact identities on all 240 x 240 pairs
    pair_exchange_counts = Counter()
    pair_eps_counts = Counter()
    meeting_pairs = []
    for a in R:
        for b in R:
            p = e8.pair(a, b)
            bab = B_form(a, b)
            bba = B_form(b, a)
            assert bab + bba == p - 2 * sum(a[i] * b[i] for i in range(8))
            ea, eb = eps_sign(a, b), eps_sign(b, a)
            exch = ea * eb
            assert exch == (1 if p % 2 == 0 else -1)
            pair_exchange_counts[(p, exch)] += 1
            pair_eps_counts[(p, ea)] += 1
            if p == -1:
                meeting_pairs.append((a, b))
    assert len(meeting_pairs) == 240 * 56

    # Check 2-cocycle identity on all meeting triples (a, b, c) where a+b in R and c is simple root, plus 5000 random lattice triples
    for a, b in meeting_pairs:
        ab = e8.add(a, b)
        assert ab in RS
        for c in [e8.node(j) for j in range(8)]:
            assert eps_sign(a, b) * eps_sign(ab, c) == eps_sign(a, e8.add(b, c)) * eps_sign(b, c)
    rng = random.Random(1419)
    for _ in range(5000):
        a = tuple(rng.randint(-3, 3) for _ in range(8))
        b = tuple(rng.randint(-3, 3) for _ in range(8))
        c = tuple(rng.randint(-3, 3) for _ in range(8))
        assert eps_sign(a, b) * eps_sign(e8.add(a, b), c) == eps_sign(a, e8.add(b, c)) * eps_sign(b, c)

    # Check all 128 directed orientations of E8's 7 edges (exact on 8x8 simple-root basis + 500 root pairs)
    edges0 = [(a - 1, b - 1) for a, b in e8.EDGES]
    simple_roots = [e8.node(j) for j in range(8)]
    sample_pairs_dir = [(a, b) for a in simple_roots for b in simple_roots] + [
        (rng.choice(R), rng.choice(R)) for _ in range(500)
    ]
    n_orient_ok = 0
    for mask in range(128):
        dir_edges = [(u, v) if ((mask >> idx) & 1) == 0 else (v, u) for idx, (u, v) in enumerate(edges0)]

        def B_dir(a, b, de=dir_edges):
            return sum(-a[u] * b[v] for u, v in de)

        diff_edges = []
        for idx, (u, v) in enumerate(edges0):
            tu, tv = (u, v) if u < v else (v, u)
            du, dv = dir_edges[idx]
            if (du, dv) != (tu, tv):
                diff_edges.append((tu, tv))

        def eta(a, de=diff_edges):
            s = sum(a[u] * a[v] for u, v in de)
            return 1 if s % 2 == 0 else -1

        for a, b in sample_pairs_dir:
            e_d = 1 if B_dir(a, b) % 2 == 0 else -1
            e_d_rev = 1 if B_dir(b, a) % 2 == 0 else -1
            assert e_d * e_d_rev == (1 if e8.pair(a, b) % 2 == 0 else -1)
            assert e_d == eps_sign(a, b) * eta(a) * eta(b) * eta(e8.add(a, b))
        n_orient_ok += 1
    assert n_orient_ok == 128

    # 2b. Standard model pair tables
    SM = standard_model.build()
    by_root = {R[r["i"]]: r for r in SM["rows"]}

    def stats_for_pairs(pair_iter):
        exch_c = Counter()
        eps_c = Counter()
        p_c = Counter()
        for a, b in pair_iter:
            p = e8.pair(a, b)
            exch = 1 if p % 2 == 0 else -1
            ep = eps_sign(a, b)
            p_c[p] += 1
            exch_c[exch] += 1
            eps_c[ep] += 1
        return {
            "by_pair": {str(k): v for k, v in sorted(p_c.items())},
            "exchange_sign": {"+1": exch_c[1], "-1": exch_c[-1]},
            "tower_eps": {"+1": eps_c[1], "-1": eps_c[-1]},
        }

    # Same copy of the sixteen (all 4 matter copies, unordered distinct pairs 120 and ordered 256)
    matter_copies = standard_model.LAB
    copy_roots = {t: [v for v in R if SM["COPY"].get(v) == t] for t in SM["copies"]}
    same_copy_unordered = {}
    same_copy_ordered = {}
    for t in matter_copies:
        vs = copy_roots[t]
        assert len(vs) == 16
        same_copy_unordered[str(t)] = stats_for_pairs((vs[i], vs[j]) for i in range(16) for j in range(i + 1, 16))
        same_copy_ordered[str(t)] = stats_for_pairs((a, b) for a in vs for b in vs)

    # Same-named particle in two different matter copies
    same_name_same_col = []
    same_name_diff_col = []
    for i in range(len(matter_copies)):
        for j in range(i + 1, len(matter_copies)):
            c1, c2 = copy_roots[matter_copies[i]], copy_roots[matter_copies[j]]
            for a in c1:
                for b in c2:
                    if by_root[a]["mem"] == by_root[b]["mem"]:
                        if by_root[a]["c"] == by_root[b]["c"]:
                            same_name_same_col.append((a, b))
                        else:
                            same_name_diff_col.append((a, b))

    # Same-named particle: copy vs its own mirror, and copy vs other mirror
    copy_vs_own_mirror_same_mem = []
    copy_vs_other_mirror_same_mem = []
    for t in matter_copies:
        neg_t = tuple(-x for x in t)
        for a in copy_roots[t]:
            for b in copy_roots[neg_t]:
                if by_root[a]["mem"] == by_root[b]["mem"] and by_root[a]["c"] == by_root[b]["c"]:
                    copy_vs_own_mirror_same_mem.append((a, b))
            for t2 in matter_copies:
                if t2 == t:
                    continue
                neg_t2 = tuple(-x for x in t2)
                for b in copy_roots[neg_t2]:
                    if by_root[a]["mem"] == by_root[b]["mem"] and by_root[a]["c"] == by_root[b]["c"]:
                        copy_vs_other_mirror_same_mem.append((a, b))

    # Mass partners inside each matter copy
    mass_pairs = []
    weak_pairs = []
    colour_pairs = []
    for t in matter_copies:
        vs = copy_roots[t]
        for a in vs:
            mp = sixteen.mass_pair(a)
            assert mp in vs
            mass_pairs.append((a, mp))
        for i in range(16):
            for j in range(i + 1, 16):
                a, b = vs[i], vs[j]
                ra, rb = by_root[a], by_root[b]
                if ra["c"] == rb["c"] and ra["Y"] == rb["Y"] and ra["w2"] != rb["w2"]:
                    weak_pairs.append((a, b))
                if ra["mem"] == rb["mem"] and ra["c"] != rb["c"]:
                    colour_pairs.append((a, b))

    # Matter with carriers
    col_carriers = [R[r["i"]] for r in SM["rows"] if r["g"] == "carriers" and r["mult"] == "(8,1)_{0}"]
    wk_carriers = [R[r["i"]] for r in SM["rows"] if r["g"] == "carriers" and r["mult"] == "(1,3)_{0}"]
    room_carriers = [R[idx] for idx in SM["carrier_root"].values()]
    assert len(col_carriers) == 6 and len(wk_carriers) == 2 and len(room_carriers) == 12

    all_matter_64 = [v for t in matter_copies for v in copy_roots[t]]
    # Room carrier pairing broken down: active (t -> t2) vs reverse (t2 -> t) vs orthogonal
    active_room_pairs = []
    reverse_room_pairs = []
    other_room_pairs = []
    for (ta, tb), ridx in SM["carrier_root"].items():
        cr = R[ridx]
        for a in copy_roots[ta]:
            active_room_pairs.append((a, cr))
        for b in copy_roots[tb]:
            reverse_room_pairs.append((b, cr))
        for tc in matter_copies:
            if tc != ta and tc != tb:
                for c in copy_roots[tc]:
                    other_room_pairs.append((c, cr))

    sm_tables = {
        "same_copy_16_unordered_120": same_copy_unordered,
        "same_copy_16_ordered_256": same_copy_ordered,
        "same_name_same_colour_across_4_copies": stats_for_pairs(same_name_same_col),
        "same_name_diff_colour_across_4_copies": stats_for_pairs(same_name_diff_col),
        "same_name_same_colour_copy_vs_own_mirror": stats_for_pairs(copy_vs_own_mirror_same_mem),
        "same_name_same_colour_copy_vs_other_mirror": stats_for_pairs(copy_vs_other_mirror_same_mem),
        "mass_partners_4_copies_64": stats_for_pairs(mass_pairs),
        "weak_partners_4_copies": stats_for_pairs(weak_pairs),
        "colour_partners_4_copies": stats_for_pairs(colour_pairs),
        "matter64_with_colour_carriers6": stats_for_pairs((a, c) for a in all_matter_64 for c in col_carriers),
        "matter64_with_weak_carriers2": stats_for_pairs((a, c) for a in all_matter_64 for c in wk_carriers),
        "matter64_with_room_carriers12_all": stats_for_pairs((a, c) for a in all_matter_64 for c in room_carriers),
        "matter_with_active_room_carrier": stats_for_pairs(active_room_pairs),
        "matter_with_reverse_room_carrier": stats_for_pairs(reverse_room_pairs),
        "matter_with_other_room_carrier": stats_for_pairs(other_room_pairs),
    }

    return {
        "all_240x240_by_pair_and_exchange": {f"pair={p},exch={ex}": cnt for (p, ex), cnt in sorted(pair_exchange_counts.items())},
        "all_240x240_by_pair_and_tower_eps": {f"pair={p},eps={ep}": cnt for (p, ep), cnt in sorted(pair_eps_counts.items())},
        "verified_57600_pairs_and_cocycle": True,
        "verified_all_128_tree_orientations_cohomologous": True,
        "standard_model_pairs": sm_tables,
    }


# ---------------------------------------------------------------------------
# Part 3: Lifted mirror double cover (Tits group on 248-dim E8)
# ---------------------------------------------------------------------------
def build_tits_generators():
    """Return exact Tits group generators n_0..n_7 as (W_mat_8x8, perm_240, sign_240)."""
    R = e8.ROOTS
    IDX = e8.INDEX
    gens = []
    for j in range(8):
        aj = e8.node(j)
        # Cartan matrix: h_k -> h_k - C8[j][k] * h_j
        W_mat = [[(1 if r == c else 0) - (e8.CARTAN[j][c] if r == j else 0) for c in range(8)] for r in range(8)]
        perm = [0] * 240
        sgn = [0] * 240
        for ri, r in enumerate(R):
            sr = e8.mirror_node(j, r)
            perm[ri] = IDX[sr]
            p = e8.pair(r, aj)
            if r == aj or r == e8.neg(aj):
                sgn[ri] = -1
            elif p == 0:
                sgn[ri] = 1
            elif p == -1:
                sgn[ri] = eps_sign(aj, r)
            elif p == 1:
                sgn[ri] = -eps_sign(aj, r)
            else:
                raise AssertionError(p)
        gens.append((W_mat, perm, sgn))
    return gens


def tits_eye():
    return (mat_eye(8), list(range(240)), [1] * 240)


def tits_mul(A, B):
    WA, pA, sA = A
    WB, pB, sB = B
    W = mat_mul(WA, WB)
    perm = [pA[pB[i]] for i in range(240)]
    sgn = [sA[pB[i]] * sB[i] for i in range(240)]
    return (W, perm, sgn)


def tits_pow(A, k):
    res = tits_eye()
    base = A
    e = k
    while e > 0:
        if e & 1:
            res = tits_mul(res, base)
        base = tits_mul(base, base)
        e >>= 1
    return res


def verify_tits_brackets(gens):
    """Verify every n_j preserves [ , ] on all (h_k, X_r) and all meeting / opposite (X_a, X_b)."""
    R = e8.ROOTS
    IDX = e8.INDEX
    RS = e8.ROOTSET

    def apply_h(W_mat, coeffs_h):
        return [sum(W_mat[r][c] * coeffs_h[c] for c in range(8)) for r in range(8)]

    eps_mat = [[eps_sign(a, b) for b in R] for a in R]
    h_pair = [[e8.pair(e8.node(k), r) for r in R] for k in range(8)]
    meet_idx = []
    opp_idx = []
    for ai, a in enumerate(R):
        for bi, b in enumerate(R):
            ab = e8.add(a, b)
            if ab in RS:
                meet_idx.append((ai, bi, IDX[ab]))
            elif b == e8.neg(a):
                opp_idx.append((ai, bi))

    for j in range(8):
        W, perm, sgn = gens[j]
        for k in range(8):
            hk = [1 if i == k else 0 for i in range(8)]
            nhk = apply_h(W, hk)
            for ri in range(240):
                sri = perm[ri]
                lhs_coef = sum(nhk[m] * h_pair[m][sri] for m in range(8)) * sgn[ri]
                rhs_coef = h_pair[k][ri] * sgn[ri]
                assert lhs_coef == rhs_coef

        for ai, bi, abi in meet_idx:
            sa_idx, sa_sgn = perm[ai], sgn[ai]
            sb_idx, sb_sgn = perm[bi], sgn[bi]
            assert e8.add(R[sa_idx], R[sb_idx]) == R[perm[abi]]
            assert sa_sgn * sb_sgn * eps_mat[sa_idx][sb_idx] == eps_mat[ai][bi] * sgn[abi]

        for ai, bi in opp_idx:
            sa_idx, sa_sgn = perm[ai], sgn[ai]
            sb_idx, sb_sgn = perm[bi], sgn[bi]
            sa = R[sa_idx]
            assert R[sb_idx] == e8.neg(sa)
            lhs_h = [sa_sgn * sb_sgn * eps_mat[sa_idx][sb_idx] * sa[m] for m in range(8)]
            rhs_h = apply_h(W, [eps_mat[ai][bi] * R[ai][m] for m in range(8)])
            assert lhs_h == rhs_h


def run_part3():
    R = e8.ROOTS
    gens = build_tits_generators()
    verify_tits_brackets(gens)

    # Verify braid relations and n_j^2 = h_j(-1)
    adj = {(a - 1, b - 1) for a, b in e8.EDGES} | {(b - 1, a - 1) for a, b in e8.EDGES}
    for i in range(8):
        n2 = tits_mul(gens[i], gens[i])
        assert n2[0] == mat_eye(8)
        assert n2[1] == list(range(240))
        ai = e8.node(i)
        for ri, r in enumerate(R):
            assert n2[2][ri] == (-1 if e8.pair(r, ai) % 2 else 1)
        assert tits_pow(gens[i], 4) == tits_eye()
        for j in range(i + 1, 8):
            if (i, j) in adj:
                lhs = tits_mul(gens[i], tits_mul(gens[j], gens[i]))
                rhs = tits_mul(gens[j], tits_mul(gens[i], gens[j]))
                assert lhs == rhs
            else:
                assert tits_mul(gens[i], gens[j]) == tits_mul(gens[j], gens[i])

    # Bipartite half-steps (1-based F = {3, 2, 5, 7}, G = {1, 4, 6, 8})
    F_idx = [2, 1, 4, 6]
    G_idx = [0, 3, 5, 7]
    tilde_F = tits_eye()
    for i in F_idx:
        tilde_F = tits_mul(tilde_F, gens[i])
    tilde_G = tits_eye()
    for i in G_idx:
        tilde_G = tits_mul(tilde_G, gens[i])

    tilde_F2 = tits_mul(tilde_F, tilde_F)
    tilde_G2 = tits_mul(tilde_G, tilde_G)
    assert tilde_F2[0] == mat_eye(8) and tilde_F2[1] == list(range(240))
    assert tilde_G2[0] == mat_eye(8) and tilde_G2[1] == list(range(240))
    assert tits_pow(tilde_F, 4) == tits_eye() and tits_pow(tilde_G, 4) == tits_eye()

    tilde_W = tits_mul(tilde_F, tilde_G)
    tilde_W2 = tits_mul(tilde_W, tilde_W)
    tilde_W15 = tits_pow(tilde_W, 15)
    tilde_W30 = tits_pow(tilde_W, 30)

    # Also tower node-order Coxeter element
    tilde_W_node = tits_eye()
    for i in range(8):
        tilde_W_node = tits_mul(tilde_W_node, gens[i])
    tilde_W_node15 = tits_pow(tilde_W_node, 15)
    tilde_W_node30 = tits_pow(tilde_W_node, 30)

    # Check Cartan wires and root permutations of tilde_W15 and tilde_W30
    neg_I8 = [[-1 if i == j else 0 for j in range(8)] for i in range(8)]
    neg_perm = [e8.INDEX[e8.neg(r)] for r in R]
    assert tilde_W15[0] == neg_I8 and tilde_W15[1] == neg_perm
    assert tilde_W30 == tits_eye()
    assert tilde_W_node15[0] == neg_I8 and tilde_W_node15[1] == neg_perm
    assert tilde_W_node30 == tits_eye()

    # Check eta(r) = eta(-r) on tilde_W15
    for ri in range(240):
        assert tilde_W15[2][ri] == tilde_W15[2][neg_perm[ri]]

    # Product of all 8 n_i^2
    prod_all_n2 = tits_eye()
    for i in range(8):
        prod_all_n2 = tits_mul(prod_all_n2, tits_mul(gens[i], gens[i]))

    # n_2^2 * n_3^2 (indices 1 and 2)
    n2_n3_sq = tits_mul(tits_mul(gens[1], gens[1]), tits_mul(gens[2], gens[2]))

    # Standard-model sectors and blocks
    SM = standard_model.build()
    rows = SM["rows"]
    wire_kind = {}
    for ri, r in enumerate(R):
        w = wires.to_wires(r)
        is_half_first4 = all(w[k].denominator == 2 for k in range(4))
        is_half_all8 = all(w[k].denominator == 2 for k in range(8))
        assert is_half_first4 == is_half_all8
        wire_kind[ri] = "half_int" if is_half_first4 else "int"
    assert Counter(wire_kind.values()) == {"half_int": 128, "int": 112}

    # Check all 256 elements of T[2] (subsets of {n_1^2..n_8^2})
    n_sq_signs = [[tits_mul(gens[i], gens[i])[2][ri] for ri in range(240)] for i in range(8)]
    separates_128_halfint_from_112_int = []
    separates_128_matter_from_112_other = []
    separates_64_matter_64_mirror = []
    uniform_on_128_halfint = []
    uniform_on_112_int = []
    uniform_on_128_matter = []
    uniform_on_112_other = []
    for mask in range(256):
        sg = [1] * 240
        nodes_1based = []
        for i in range(8):
            if (mask >> i) & 1:
                nodes_1based.append(i + 1)
                for ri in range(240):
                    sg[ri] *= n_sq_signs[i][ri]
        s128_w = {sg[r["i"]] for r in rows if wire_kind[r["i"]] == "half_int"}
        s112_w = {sg[r["i"]] for r in rows if wire_kind[r["i"]] == "int"}
        s128_m = {sg[r["i"]] for r in rows if r["kind"] == "matter"}
        s112_o = {sg[r["i"]] for r in rows if r["kind"] != "matter"}
        s64_mat = {sg[r["i"]] for r in rows if r["ck"] == "sixteen"}
        s64_mir = {sg[r["i"]] for r in rows if r["ck"] == "mirror"}
        if len(s128_w) == 1:
            uniform_on_128_halfint.append((nodes_1based, list(s128_w)[0]))
        if len(s112_w) == 1:
            uniform_on_112_int.append((nodes_1based, list(s112_w)[0]))
        if len(s128_m) == 1:
            uniform_on_128_matter.append((nodes_1based, list(s128_m)[0]))
        if len(s112_o) == 1:
            uniform_on_112_other.append((nodes_1based, list(s112_o)[0]))
        if s128_w != s112_w and len(s128_w) == 1 and len(s112_w) == 1:
            separates_128_halfint_from_112_int.append((nodes_1based, list(s128_w)[0], list(s112_w)[0]))
        if s128_m != s112_o and len(s128_m) == 1 and len(s112_o) == 1:
            separates_128_matter_from_112_other.append((nodes_1based, list(s128_m)[0], list(s112_o)[0]))
        if s64_mat != s64_mir and len(s64_mat) == 1 and len(s64_mir) == 1:
            separates_64_matter_64_mirror.append(nodes_1based)

    def sector_breakdown(signs_240):
        by_group = defaultdict(Counter)
        by_block = defaultdict(Counter)
        by_wire = defaultdict(Counter)
        by_copy_kind = defaultdict(Counter)
        by_all = Counter()
        for r in rows:
            s = signs_240[r["i"]]
            by_all[s] += 1
            by_group[r["g"]][s] += 1
            by_block[r["blk"]][s] += 1
            by_wire[wire_kind[r["i"]]][s] += 1
            ck = r["ck"] if r["ck"] is not None else "non_copy"
            by_copy_kind[ck][s] += 1
        fmt = lambda d: {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(d.items())}
        return {
            "total": {"+1": by_all[1], "-1": by_all[-1]},
            "by_wire_kind": fmt(by_wire),
            "by_group": fmt(by_group),
            "by_block": fmt(by_block),
            "by_copy_kind": fmt(by_copy_kind),
        }

    named_elements = {
        "tilde_F2": tilde_F2[2],
        "tilde_G2": tilde_G2[2],
        "prod_all_n_i2": prod_all_n2[2],
        "n2_sq_n3_sq": n2_n3_sq[2],
        "tilde_W15_eta": tilde_W15[2],
        "tilde_W_node15_eta": tilde_W_node15[2],
    }
    for nd, _, _ in separates_128_matter_from_112_other:
        el = tits_eye()
        for node_num in nd:
            i = node_num - 1
            el = tits_mul(el, tits_mul(gens[i], gens[i]))
        named_elements["matter_sep_" + "_".join(map(str, nd))] = el[2]
    for i in range(8):
        named_elements[f"n_{i+1}_sq"] = n_sq_signs[i]

    breakdowns = {name: sector_breakdown(sg) for name, sg in named_elements.items()}

    # Analyze (tilde_F * tilde_G)^2 = tilde_W2 on W^2 orbits and W orbits
    # W has 8 orbits of size 30; W^2 has 16 orbits of size 15.
    seen_w = set()
    w_orbits = []
    for ri in range(240):
        if ri in seen_w:
            continue
        orb = []
        cur = ri
        for _ in range(30):
            orb.append(cur)
            seen_w.add(cur)
            cur = tilde_W[1][cur]
        assert cur == ri
        # Product of signs along the 30-step W orbit
        orb_sign = 1
        for x in orb:
            orb_sign *= tilde_W[2][x]
        w_orbits.append({
            "start_idx": ri,
            "length": len(orb),
            "product_sign_30_steps": orb_sign,
            "minus_count_in_tilde_W": sum(1 for x in orb if tilde_W[2][x] == -1),
            "minus_count_in_tilde_W2": sum(1 for x in orb if tilde_W2[2][x] == -1),
        })

    return {
        "verified_all_brackets_and_braid_relations": True,
        "tilde_F_order": 4,
        "tilde_G_order": 4,
        "tilde_W_order": 30,
        "tilde_W15_on_wires": "minus_I",
        "tilde_W30_is_identity_on_248": tilde_W30 == tits_eye(),
        "tilde_W_node30_is_identity_on_248": tilde_W_node30 == tits_eye(),
        "t2_search_256": {
            "separates_128_halfint_from_112_int": [{"nodes": nd, "sign_128_halfint": s1, "sign_112_int": s2} for nd, s1, s2 in separates_128_halfint_from_112_int],
            "separates_128_matter_from_112_other": [{"nodes": nd, "sign_128_matter": s1, "sign_112_other": s2} for nd, s1, s2 in separates_128_matter_from_112_other],
            "separates_64_matter_from_64_mirror": separates_64_matter_64_mirror,
            "uniform_on_128_halfint": [{"nodes": nd, "sign": s} for nd, s in uniform_on_128_halfint],
            "uniform_on_112_int": [{"nodes": nd, "sign": s} for nd, s in uniform_on_112_int],
            "uniform_on_128_matter": [{"nodes": nd, "sign": s} for nd, s in uniform_on_128_matter],
            "uniform_on_112_other": [{"nodes": nd, "sign": s} for nd, s in uniform_on_112_other],
        },
        "sector_breakdowns": breakdowns,
        "tilde_W2_step_signs_summary": {
            "plus1": sum(1 for x in tilde_W2[2] if x == 1),
            "minus1": sum(1 for x in tilde_W2[2] if x == -1),
            "orbits_30": w_orbits,
        },
    }


def main():
    p1 = run_part1()
    p2 = run_part2()
    p3 = run_part3()
    out = {
        "run": 1419,
        "part1_noncommuting_shears_e10_e11": p1,
        "part2_chevalley_exchange_sign_e8": p2,
        "part3_tits_double_cover_e8": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("Wrote", out_path)
    print("\n--- PART 1 SUMMARY ---")
    for p, d in p1["commutators_by_pairing"].items():
        print(f"p={p}: id={d['is_identity']}, tr={d['trace']}, fix={d['fixed_space_dim']}, ord={d['order_le_120']}, kind={d['kind']}, q={d['quotient_poly_str']}")
        print("   approx eigs:", d["approx_quotient_eigenvalues"])
        print("   on (0,1,1):", d["action_on_0_1_1"])
    print("E11 [s11, Tu]:", p1["e11_s11_vs_Tu"])
    print("E11 [s11, Sw]:", p1["e11_s11_vs_Sw"])

    print("\n--- PART 2 SUMMARY ---")
    print("All 240x240 by (pair, exch):", p2["all_240x240_by_pair_and_exchange"])
    for k, v in p2["standard_model_pairs"].items():
        if k.startswith("same_copy_16"):
            first_key = next(iter(v))
            print(f"{k} [{first_key}]:", v[first_key])
        else:
            print(f"{k}:", v)

    print("\n--- PART 3 SUMMARY ---")
    print("tilde_W order:", p3["tilde_W_order"], "tilde_W30 == I:", p3["tilde_W30_is_identity_on_248"])
    print("T[2] separates 128 halfint from 112 int:", p3["t2_search_256"]["separates_128_halfint_from_112_int"])
    print("T[2] separates 128 matter from 112 other:", p3["t2_search_256"]["separates_128_matter_from_112_other"])
    print("T[2] separates 64 matter from 64 mirror:", p3["t2_search_256"]["separates_64_matter_from_64_mirror"])
    for nm in p3["sector_breakdowns"]:
        if nm.startswith("n_") and nm.endswith("_sq"):
            continue
        b = p3["sector_breakdowns"][nm]
        print(f"{nm}: total={b['total']}, wire={b['by_wire_kind']}, block={b['by_block']}, copy_kind={b['by_copy_kind']}")


if __name__ == "__main__":
    main()
