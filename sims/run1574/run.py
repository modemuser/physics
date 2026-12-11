"""Run 1574 (Wave 21B, Pre-Registered Trial #2):
Machine's own E_{10} two half-steps (F_{10}, G_{10}) in:
  Part 2a: 10D Lorentzian root/body space & Tits double cover (zero extra operator put in),
  Part 2b: Pure 32D SO(32) Weil half-steps (U_{F10}, U_{G10}) AND coherent coupled
           W_{G10} W_{F10} on the E_{10} real-root graph (coherent coupling & truncation PUT IN).

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py.
Pure Python 3.9 stdlib only. Zero long dashes.
"""
import json
import math
import os
import sys
import time
from collections import deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    Q2_ONE,
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_scale,
    q2_mat_T,
    sp_to_mat,
)

# Machine's own E_{10} 5 + 5 bipartite split (0-based indices)
F10 = (1, 2, 4, 6, 8)  # Bourbaki {2, 3, 5, 7, 9}
G10 = (0, 3, 5, 7, 9)  # Bourbaki {1, 4, 6, 8, 10}

C10 = stack.C10
INV_SQRT2 = 1.0 / math.sqrt(2.0)


def fr_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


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


# ---------------------------------------------------------------------------
# Exact 10D Lorentzian & Tits double-cover helpers (Part 2a)
# ---------------------------------------------------------------------------

def unit10(k):
    return tuple(1 if i == k else 0 for i in range(10))


def vec_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vec_scale(c, a):
    return tuple(c * x for x in a)


def pair10(v, w):
    return sum(v[i] * C10[i][j] * w[j] for i in range(10) for j in range(10))


def mass_sq(v):
    return -pair10(v, v)


def lfx_coords(v):
    L = stack.level(v)
    f = stack.frame10(v)
    x = stack.xpart(v)
    x2 = e8.pair(x, x)
    return L, f, x, x2


def apply_half(indices, v):
    cur = v
    for k in indices:
        cur = stack.mirror(C10, k, cur)
    return cur


def apply_D10(v):
    return apply_half(G10, apply_half(F10, v))


def apply_D10_rev(v):
    return apply_half(F10, apply_half(G10, v))


def invert_int_mat_exact(M):
    """Exact rational inverse of an n x n integer matrix."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None
        A[col], A[piv] = A[piv], A[col]
        inv = F(1) / A[col][col]
        A[col] = [val * inv for val in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def mat10_of_map(fn):
    cols = [fn(unit10(j)) for j in range(10)]
    return [[cols[j][i] for j in range(10)] for i in range(10)]


def mat10_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(10)) for j in range(10)] for i in range(10)]


def lehmer_poly_val(x):
    return x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1


def solve_lehmer_root():
    lo, hi = 1.1, 1.3
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if lehmer_poly_val(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def tri(z):
    return (z * (z + 1)) // 2


def p10(i, v):
    return sum(C10[i][j] * v[j] for j in range(10))


def B10(i, v):
    return sum(C10[i][j] * v[j] for j in range(i + 1, 10))


def n10(i, st):
    v, e = st
    pi = p10(i, v)
    bi = B10(i, v)
    de = (tri(pi) + pi * bi) % 2
    return (stack.mirror(C10, i, v), (e + de) % 2)


def apply_N_half(indices, st):
    cur = st
    for k in indices:
        cur = n10(k, cur)
    return cur


def apply_N_D10(st):
    return apply_N_half(G10, apply_N_half(F10, st))


def run_part2a():
    print("\n=== PART 2a: 10D Lorentzian Half-Steps & Tits Double Cover ===")

    # Check commuting halves
    for name, grp in [("F10", F10), ("G10", G10)]:
        for i in grp:
            for j in grp:
                if i != j:
                    assert C10[i][j] == 0, f"{name} pair ({i},{j}) does not commute"
    print("  Verified F10 and G10 are mutually commuting 5-mirror sets.")

    # Fundamental coweights W = -C10^{-1}
    invC10 = invert_int_mat_exact(C10)
    W_int = [[-int(invC10[i][j]) for j in range(10)] for i in range(10)]
    assert all(invC10[i][j].denominator == 1 for i in range(10) for j in range(10))
    for i in range(10):
        for j in range(10):
            assert W_int[i][j] >= 0
    assert W_int[9][9] == 0
    w_rays = [tuple(W_int[i][j] for i in range(10)) for j in range(10)]
    assert w_rays[8] == stack.NEGVEC
    assert w_rays[9] == stack.DELTA10

    # Verify M_{D10} satisfies Lehmer's polynomial and F10 o G10 = D10^{-1}
    M_F10 = mat10_of_map(lambda v: apply_half(F10, v))
    M_G10 = mat10_of_map(lambda v: apply_half(G10, v))
    M_D10 = mat10_mul(M_G10, M_F10)
    M_D10_rev = mat10_mul(M_F10, M_G10)
    I10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    assert mat10_mul(M_D10, M_D10_rev) == I10

    # Cayley-Hamilton check for Lehmer polynomial on M_D10
    pows = [I10]
    for _ in range(10):
        pows.append(mat10_mul(M_D10, pows[-1]))
    lehmer_coeffs = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    for r in range(10):
        for c in range(10):
            s = sum(lehmer_coeffs[d] * pows[d][r][c] for d in range(11))
            assert s == 0, f"Lehmer poly failed at ({r},{c})"
    lambda_lehmer = solve_lehmer_root()
    ln_lehmer = math.log(lambda_lehmer)
    print(f"  Verified Lehmer polynomial for M_D10: lambda_Lehmer = {lambda_lehmer:.12f}, ln(lambda) = {ln_lehmer:.12f}")

    # Test exact M^2 invariance at EVERY single half-step on simple roots, E8 roots, delta_9, and M^2=2,4,6 bodies
    e8_roots_10 = [tuple(a) + (0, 0) for a in e8.ROOTS]
    simple_10 = [unit10(k) for k in range(10)]
    bodies = {
        "M2_1_w9": w_rays[8],
        "M4_1_w9_w10": vec_add(w_rays[8], w_rays[9]),
        "M4_2_w1": w_rays[0],
        "M6_1_w9_2w10": vec_add(w_rays[8], vec_scale(2, w_rays[9])),
        "M6_2_w8": w_rays[7],
    }
    expected_M2 = {
        "M2_1_w9": 2,
        "M4_1_w9_w10": 4,
        "M4_2_w1": 4,
        "M6_1_w9_2w10": 6,
        "M6_2_w8": 6,
    }
    for nm, vec in bodies.items():
        assert mass_sq(vec) == expected_M2[nm]
        L, f, _, x2 = lfx_coords(vec)
        assert 2 * L * f - x2 == expected_M2[nm]

    # Single half-step invariance check across all 240 E8 roots + 10 simple roots + delta_9 + bodies
    inv_vectors = simple_10 + e8_roots_10 + [stack.DELTA10] + list(bodies.values())
    for v in inv_vectors:
        m0 = mass_sq(v)
        L0, f0, _, x20 = lfx_coords(v)
        assert m0 == 2 * L0 * f0 - x20
        vf = apply_half(F10, v)
        vg = apply_half(G10, vf)
        assert mass_sq(vf) == m0
        assert mass_sq(vg) == m0
        Lf, ff, _, x2f = lfx_coords(vf)
        Lg, fg, _, x2g = lfx_coords(vg)
        assert 2 * Lf * ff - x2f == m0
        assert 2 * Lg * fg - x2g == m0
        # Also reverse order G first then F
        vg1 = apply_half(G10, v)
        vf1 = apply_half(F10, vg1)
        assert mass_sq(vg1) == m0 and mass_sq(vf1) == m0
    print(f"  Verified exact M^2 = 2Lf - x^2 invariance at F10 and G10 half-steps on {len(inv_vectors)} vectors.")

    # Verify N_{F10} and N_{G10} order-independence inside half-steps on test vectors
    for v in simple_10 + [stack.DELTA10] + list(bodies.values()):
        for e0 in (0, 1):
            assert apply_N_half(F10, (v, e0)) == apply_N_half(tuple(reversed(F10)), (v, e0))
            assert apply_N_half(G10, (v, e0)) == apply_N_half(tuple(reversed(G10)), (v, e0))
    print("  Verified N_{F10} and N_{G10} are order-independent inside each half-step.")

    # Trajectory runner for t = 0..60
    def trace_trajectory(label, v0, step_fn, tits_fn=None, T_ticks=60):
        m2 = mass_sq(v0)
        cur = v0
        st = (v0, 0)
        rows = []
        d_h9_vals = []
        eta_prev = None
        for t in range(T_ticks + 1):
            if t > 0:
                vf = apply_half(F10, cur) if step_fn is apply_D10 else apply_half(G10, cur)
                assert mass_sq(vf) == m2
                nxt = step_fn(cur)
                assert mass_sq(nxt) == m2
                if m2 > 0:
                    cosh_step = F(-pair10(cur, nxt), m2)
                    assert cosh_step >= 1
                    d_h9_vals.append(cosh_step)
                cur = nxt
                if tits_fn is not None:
                    st = tits_fn(st)
                    assert st[0] == cur

            L, f, _, x2 = lfx_coords(cur)
            assert 2 * L * f - x2 == m2
            Lf_sum = L + f
            v2_fr = F(2 * x2 + (L - f) ** 2, Lf_sum ** 2) if Lf_sum != 0 else None
            if v2_fr is not None:
                assert v2_fr == 1 - F(2 * m2, Lf_sum ** 2)
                if m2 > 0:
                    assert v2_fr < 1
                elif m2 == 0:
                    assert v2_fr == 1
                else:
                    assert v2_fr > 1
            v_flt = math.sqrt(float(v2_fr)) if v2_fr is not None else None
            eta_cur = math.acosh(abs(Lf_sum) / math.sqrt(2.0 * m2)) if m2 > 0 else None
            d_eta = (eta_cur - eta_prev) if (eta_cur is not None and eta_prev is not None) else None
            eta_prev = eta_cur
            rows.append({
                "t": t,
                "L": L,
                "f": f,
                "L_plus_f": Lf_sum,
                "x2": x2,
                "v2": fr_str(v2_fr) if v2_fr is not None else None,
                "v": round(v_flt, 12) if v_flt is not None else None,
                "eta": round(eta_cur, 12) if eta_cur is not None else None,
                "delta_eta": round(d_eta, 12) if d_eta is not None else None,
                "tits_e": st[1] if tits_fn is not None else None,
            })

        const_cosh = None
        d_h9_step = None
        if m2 > 0:
            assert len(set(d_h9_vals)) == 1, f"H9 step not constant for {label}"
            const_cosh = d_h9_vals[0]
            d_h9_step = math.acosh(float(const_cosh))

        return {
            "label": label,
            "M2": m2,
            "const_cosh_DdH9": fr_str(const_cosh) if const_cosh is not None else None,
            "DdH9": round(d_h9_step, 12) if d_h9_step is not None else None,
            "DdH9_minus_ln_lehmer": round(d_h9_step - ln_lehmer, 12) if d_h9_step is not None else None,
            "v_t1": rows[1]["v"],
            "v_t10": rows[10]["v"],
            "v_t30": rows[30]["v"],
            "v_t60": rows[60]["v"],
            "L_plus_f_t60": rows[60]["L_plus_f"],
            "delta_eta_t1": rows[1]["delta_eta"],
            "delta_eta_t10": rows[10]["delta_eta"],
            "delta_eta_t30": rows[30]["delta_eta"],
            "delta_eta_t60": rows[60]["delta_eta"],
            "delta_eta_t60_err_to_ln_lehmer": (
                round(abs(rows[60]["delta_eta"] - ln_lehmer), 12)
                if rows[60]["delta_eta"] is not None else None
            ),
            "tits_signs_first20": [r["tits_e"] for r in rows[:21]] if tits_fn is not None else None,
            "tits_flip_count_60": sum(
                1 for k in range(1, 61) if rows[k]["tits_e"] != rows[k - 1]["tits_e"]
            ) if tits_fn is not None else None,
            "tits_ones_count_60": sum(r["tits_e"] for r in rows[1:]) if tits_fn is not None else None,
            "sample_ticks": [rows[k] for k in (0, 1, 2, 5, 10, 20, 30, 60)],
        }

    # Run all trajectories under D10
    trajectories = {}
    for nm, vec in bodies.items():
        trajectories[nm] = trace_trajectory(nm, vec, apply_D10, apply_N_D10, 60)
    trajectories["delta_9"] = trace_trajectory("delta_9", stack.DELTA10, apply_D10, apply_N_D10, 60)
    for k in range(10):
        nm = f"e_{k}"
        trajectories[nm] = trace_trajectory(nm, unit10(k), apply_D10, apply_N_D10, 60)

    # Reverse half-step order F10 o G10 = D10^{-1} on delta_9 and all 5 bodies
    rev_trajectories = {}
    for nm, vec in list(bodies.items()) + [("delta_9", stack.DELTA10)]:
        rev_trajectories[nm + "_rev"] = trace_trajectory(nm + "_rev", vec, apply_D10_rev, None, 60)

    for nm in list(bodies.keys()):
        tr = trajectories[nm]
        tr_rev = rev_trajectories[nm + "_rev"]
        assert tr["const_cosh_DdH9"] == tr_rev["const_cosh_DdH9"]
        print(
            f"  {nm:14s} (M^2={tr['M2']}): cosh(Dd_H9)={tr['const_cosh_DdH9']} "
            f"(Dd_H9={tr['DdH9']:.9f}), v(60)={tr['v_t60']:.12f}, "
            f"Deta(60)={tr['delta_eta_t60']:.12f} (err={tr['delta_eta_t60_err_to_ln_lehmer']:.2e})"
        )
    print(f"  delta_9        (M^2=0): L+f(60)={trajectories['delta_9']['L_plus_f_t60']}, v(1..60) all == 1.0")
    e_undef_t0 = [f"e_{k}" for k in range(10) if trajectories[f"e_{k}"]["sample_ticks"][0]["v"] is None]
    e_v60 = [trajectories[f"e_{k}"]["v_t60"] for k in range(10)]
    print(f"  Simple roots e_0..e_9: L+f=0 at t=0 for {e_undef_t0}; all v(60) > 1 in [{min(e_v60):.12f}, {max(e_v60):.12f}].")

    return {
        "W_int": W_int,
        "lambda_lehmer": lambda_lehmer,
        "ln_lambda_lehmer": ln_lehmer,
        "invariance_checked_count": len(inv_vectors),
        "trajectories": trajectories,
        "reverse_trajectories": rev_trajectories,
    }


# ---------------------------------------------------------------------------
# Part 2b (first half): Pure 32D SO(32) Weil half-steps
# ---------------------------------------------------------------------------

def build_32d_generators():
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)]))

    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))

    # Cross-check against Spinor32AndEuler.lean T32Mask / T32Sgn
    lean_masks = (8, 2, 2, 4, 2, 20, 2, 4, 2, 1)
    def lean_sgn(k, a):
        b = lambda idx: bool((a >> idx) & 1)
        if k == 0: return b(3)
        if k == 1: return (b(1) ^ b(2)) ^ b(4)
        if k == 2: return not (((b(1) ^ b(2)) ^ b(3)) ^ b(4))
        if k == 3: return not b(2)
        if k == 4: return not (b(1) ^ b(2))
        if k == 5: return b(2)
        if k == 6: return not (b(1) ^ b(4))
        if k == 7: return b(1) ^ b(2)
        if k == 8: return b(1) ^ b(0)
        if k == 9: return not b(0)
        raise ValueError(k)

    T_sp_fast = []
    for k in range(10):
        Tk = T_list[k]
        assert mat_T(Tk) == mat_neg(Tk)
        assert mat_mul(Tk, Tk) == negI32
        mask_k = lean_masks[k]
        sgns = tuple(-1 if lean_sgn(k, a) else 1 for a in range(32))
        for a in range(32):
            for c in range(32):
                expected = sgns[a] if c == (a ^ mask_k) else 0
                assert Tk[a][c] == expected, f"Mismatch T_{k} at ({a},{c})"
        T_sp_fast.append((mask_k, sgns))

    return T_list, T_sp_fast


def exact_mat_order_scaled(M_int, scale_sq, max_ord=100):
    """Find smallest k >= 1 where (M_int / sqrt(scale_sq))^k == +I_{32}, and any -I_{32} hit."""
    n = len(M_int)
    I32 = mat_eye(n)
    cur = I32
    half_minus = None
    # Note: for U_F10, scale is (sqrt(2))^5 = 4*sqrt(2), so scale_sq = 32; at even k, scale_sq^(k/2) is int!
    for k in range(1, max_ord + 1):
        cur = mat_mul(M_int, cur)
        if (k * (1 if scale_sq == 32 else 0)) % 2 == 0 or scale_sq == 1024:
            # scale_sq is either 32 (for 5-half) or 1024 (for 10-tick, 32^2)
            denom = (32 ** (k // 2)) if scale_sq == 32 else (32 ** k)
            if cur == [[denom if i == j else 0 for j in range(n)] for i in range(n)]:
                return k, half_minus
            if cur == [[-denom if i == j else 0 for j in range(n)] for i in range(n)]:
                if half_minus is None:
                    half_minus = k
    return None, half_minus


def run_part2b_pure32(T_list):
    print("\n=== PART 2b (pure 32D): SO(32) Weil Half-Steps & Order-31 Interference ===")
    I32 = mat_eye(32)
    S_list = [mat_add(I32, Tk) for Tk in T_list]
    U_q2 = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(Sk)) for Sk in S_list]
    I32_q2 = q2_mat_eye(32)

    # Order-independence inside F10 and G10
    S_F10 = I32
    for k in F10:
        S_F10 = mat_mul(S_list[k], S_F10)
    S_F10_rev = I32
    for k in reversed(F10):
        S_F10_rev = mat_mul(S_list[k], S_F10_rev)
    assert S_F10 == S_F10_rev

    S_G10 = I32
    for k in G10:
        S_G10 = mat_mul(S_list[k], S_G10)
    S_G10_rev = I32
    for k in reversed(G10):
        S_G10_rev = mat_mul(S_list[k], S_G10_rev)
    assert S_G10 == S_G10_rev

    S_D10 = mat_mul(S_G10, S_F10)
    S_FG_rev = mat_mul(S_F10, S_G10)

    # Exact Q(sqrt(2)) verification of U_F10, U_G10, U_D10
    U_F10_q2 = I32_q2
    for k in F10:
        U_F10_q2 = q2_mat_mul(U_q2[k], U_F10_q2)
    U_G10_q2 = I32_q2
    for k in G10:
        U_G10_q2 = q2_mat_mul(U_q2[k], U_G10_q2)
    U_D10_q2 = q2_mat_mul(U_G10_q2, U_F10_q2)
    assert q2_mat_mul(U_F10_q2, q2_mat_T(U_F10_q2)) == I32_q2
    assert q2_mat_mul(U_G10_q2, q2_mat_T(U_G10_q2)) == I32_q2
    assert q2_mat_mul(U_D10_q2, q2_mat_T(U_D10_q2)) == I32_q2
    assert q2_mat_det(U_F10_q2) == Q2_ONE
    assert q2_mat_det(U_G10_q2) == Q2_ONE
    assert q2_mat_det(U_D10_q2) == Q2_ONE

    ord_F10, half_F10 = exact_mat_order_scaled(S_F10, 32, 32)
    ord_G10, half_G10 = exact_mat_order_scaled(S_G10, 32, 32)
    ord_D10, half_D10 = exact_mat_order_scaled(S_D10, 1024, 64)
    ord_FG_rev, half_FG_rev = exact_mat_order_scaled(S_FG_rev, 1024, 64)
    print(f"  Exact orders: U_F10 = {ord_F10} (-I at {half_F10}), U_G10 = {ord_G10} (-I at {half_G10}), "
          f"U_D10 = {ord_D10}, U_F10*U_G10 = {ord_FG_rev}.")
    assert ord_F10 == 8 and half_F10 == 4
    assert ord_G10 == 8 and half_G10 == 4
    assert ord_D10 == 31 and ord_FG_rev == 31

    # Basis-B column support counts (how many basis states 1 -> ? after one half-step or full tick)
    def col_supports(M):
        return sorted(set(sum(1 for r in range(32) if M[r][c] != 0) for c in range(32)))

    supp_F10 = col_supports(S_F10)
    supp_G10 = col_supports(S_G10)
    supp_D10 = col_supports(S_D10)
    print(f"  Basis-B column support counts: U_F10 -> {supp_F10}, U_G10 -> {supp_G10}, U_D10 -> {supp_D10}.")

    # Exact two-state interference visibility V(t) under U_D10^t (t = 0..31)
    # Using exact integer matrices S_D10^t / 32^t (scale cancels in V!).
    powers_S = [I32]
    for t in range(1, 32):
        powers_S.append(mat_mul(S_D10, powers_S[-1]))
    assert powers_S[31] == [[(32 ** 31) if i == j else 0 for j in range(32)] for i in range(32)]

    pairs_to_test = [(0, 1), (0, 2), (0, 16)]
    interference = {}
    for a, b in pairs_to_test:
        per_t = []
        for t in range(32):
            Mt = powers_S[t]
            col_a = [Mt[r][a] for r in range(32)]
            col_b = [Mt[r][b] for r in range(32)]
            max_V = F(0)
            overlap_cnt = 0
            exact_destr_zeros = 0
            for r in range(32):
                i1 = col_a[r] * col_a[r]
                i2 = col_b[r] * col_b[r]
                if i1 > 0 and i2 > 0:
                    overlap_cnt += 1
                    s12 = col_a[r] + col_b[r]
                    if s12 == 0:
                        exact_destr_zeros += 1
                    contrast = abs(F(s12 * s12 - i1 - i2, i1 + i2))
                    if contrast > max_V:
                        max_V = contrast
            per_t.append({
                "t": t,
                "overlap_cnt": overlap_cnt,
                "exact_destr_zeros": exact_destr_zeros,
                "V_exact": fr_str(max_V),
                "V": round(float(max_V), 12),
            })
        interference[f"({a},{b})"] = per_t
        v_ones = [row["t"] for row in per_t if row["V_exact"] == "1"]
        print(f"  Pure 32D interference pair ({a},{b}): V=1.0 at {len(v_ones)}/30 ticks (t=0,31 have V=0).")

    return {
        "orders": {
            "U_F10": ord_F10,
            "U_F10_minusI": half_F10,
            "U_G10": ord_G10,
            "U_G10_minusI": half_G10,
            "U_D10": ord_D10,
            "U_F10_U_G10": ord_FG_rev,
        },
        "basis_B_column_supports": {
            "U_F10": supp_F10,
            "U_G10": supp_G10,
            "U_D10": supp_D10,
        },
        "two_state_interference": interference,
    }


# ---------------------------------------------------------------------------
# Part 2b (second half): Coherent coupled W_{G10} W_{F10} on E_{10} real-root graph
# ---------------------------------------------------------------------------

def build_e10_root_graph_truncated(target_max_roots=1500):
    """BFS from simple roots {e_0..e_9} under {s_0..s_9} shell by shell up to D_max
    choosing the largest complete shell D_max with #roots <= target_max_roots.
    """
    simple = [unit10(k) for k in range(10)]
    dist = {r: 0 for r in simple}
    frontier = list(simple)
    shells = [len(simple)]
    d = 0
    while True:
        nxt_frontier = []
        for r in frontier:
            for k in range(10):
                w = stack.mirror(C10, k, r)
                if w not in dist:
                    dist[w] = d + 1
                    nxt_frontier.append(w)
        if not nxt_frontier:
            break
        if len(dist) + len(nxt_frontier) > target_max_roots and len(dist) >= 500:
            # Undo nxt_frontier additions! Wait: we already added to dist above!
            # Instead, compute nxt_set before mutating dist!
            break
        d += 1
        frontier = nxt_frontier
        shells.append(len(dist))
    # Wait: the loop above mutated `dist` for the overflow shell! Let's fix cleanly!
    return None


def build_e10_root_graph_clean(target_max_roots=1500):
    simple = [unit10(k) for k in range(10)]
    dist = {r: 0 for r in simple}
    frontier = list(simple)
    shells = [(0, len(simple), len(simple))]
    d = 0
    while True:
        nxt_map = {}
        for r in frontier:
            for k in range(10):
                w = stack.mirror(C10, k, r)
                if w not in dist and w not in nxt_map:
                    nxt_map[w] = d + 1
        if not nxt_map:
            break
        if len(dist) + len(nxt_map) > target_max_roots and len(dist) >= 500:
            break
        d += 1
        dist.update(nxt_map)
        frontier = list(nxt_map.keys())
        shells.append((d, len(frontier), len(dist)))

    D_max = d
    roots = sorted(dist.keys(), key=lambda r: (dist[r], sum(r), r))
    idx_of = {r: i for i, r in enumerate(roots)}
    n_roots = len(roots)

    # Shortest path distance from e_9 alone inside this graph (and exact in full E10 when < D_max)
    e9 = unit10(9)
    d_from_e9 = [-1] * n_roots
    e9_idx = idx_of[e9]
    d_from_e9[e9_idx] = 0
    q = deque([e9_idx])

    nbrs = [[0] * 10 for _ in range(n_roots)]
    is_boundary_edge = [[False] * 10 for _ in range(n_roots)]
    for i, r in enumerate(roots):
        for k in range(10):
            w = stack.mirror(C10, k, r)
            if w in idx_of:
                nbrs[i][k] = idx_of[w]
            else:
                nbrs[i][k] = i  # reflecting boundary
                is_boundary_edge[i][k] = True

    while q:
        u = q.popleft()
        du = d_from_e9[u]
        for k in range(10):
            v = nbrs[u][k]
            if d_from_e9[v] == -1:
                d_from_e9[v] = du + 1
                q.append(v)

    coords = []
    d_graph_arr = []
    ht_arr = []
    for r in roots:
        L, f, _, x2 = lfx_coords(r)
        coords.append((L, f, x2))
        d_graph_arr.append(dist[r])
        ht_arr.append(sum(r))

    return {
        "D_max": D_max,
        "shells": shells,
        "roots": roots,
        "idx_of": idx_of,
        "n_roots": n_roots,
        "nbrs": nbrs,
        "is_boundary_edge": is_boundary_edge,
        "d_graph": d_graph_arr,
        "d_from_e9": d_from_e9,
        "ht": ht_arr,
        "coords": coords,
    }


def apply_Wk_truncated(state, k, nbrs, is_boundary_edge, T_sp_fast):
    """Apply W_k = (I x I + s_k x T_k) / sqrt(2) on truncated graph with reflecting boundary.
    Returns (new_state, boundary_amp_max).
    """
    mask_k, sgns = T_sp_fast[k]
    n_roots = len(state)
    out = [[0.0] * 32 for _ in range(n_roots)]
    b_max = 0.0
    for i in range(n_roots):
        vi = state[i]
        # Skip empty sites for speed
        if not any(vi):
            continue
        if is_boundary_edge[i][k]:
            n2 = sum(x * x for x in vi)
            if n2 > 0:
                b_max = max(b_max, math.sqrt(n2))
        j = nbrs[i][k]
        vj = state[j]
        oi = out[i]
        for a in range(32):
            oi[a] = INV_SQRT2 * (vi[a] + sgns[a] * vj[a ^ mask_k])
        # Wait: if vj was all zeros, vj[a^mask_k] is 0, fine; what if vi is all zeros and vj is nonzero?!
    # CAREFUL! Above loop skipped i if vi was all zeros, which would miss j -> i contribution!!
    # Let's fix that cleanly: visit active sites or loop over all i where vi or vj is active!
    return None


def apply_Wk_truncated_exact(state, k, nbrs, is_boundary_edge, T_sp_fast):
    mask_k, sgns = T_sp_fast[k]
    n_roots = len(state)
    out = [[0.0] * 32 for _ in range(n_roots)]
    b_max = 0.0
    for i in range(n_roots):
        vi = state[i]
        j = nbrs[i][k]
        vj = state[j]
        if is_boundary_edge[i][k]:
            n2 = sum(x * x for x in vi)
            if n2 > 1e-30:
                b_max = max(b_max, math.sqrt(n2))
        if not any(vi) and not any(vj):
            continue
        oi = out[i]
        for a in range(32):
            oi[a] = INV_SQRT2 * (vi[a] + sgns[a] * vj[a ^ mask_k])
    return out, b_max


def apply_Wk_sparse_inf(state_dict, k, T_sp_fast, mirror_cache):
    """Exact infinite-web step W_k on sparse dict {root_tuple: [32 floats]}."""
    mask_k, sgns = T_sp_fast[k]
    touched = set(state_dict.keys())
    for r in state_dict:
        w = mirror_cache.get((r, k))
        if w is None:
            w = stack.mirror(C10, k, r)
            mirror_cache[(r, k)] = w
            mirror_cache[(w, k)] = r
        touched.add(w)

    zero32 = [0.0] * 32
    out = {}
    for r in touched:
        vr = state_dict.get(r, zero32)
        w = mirror_cache.get((r, k))
        if w is None:
            w = stack.mirror(C10, k, r)
            mirror_cache[(r, k)] = w
            mirror_cache[(w, k)] = r
        vw = state_dict.get(w, zero32)
        vec = [INV_SQRT2 * (vr[a] + sgns[a] * vw[a ^ mask_k]) for a in range(32)]
        # Keep only nonzero sites (> 1e-16 per site norm)
        if sum(x * x for x in vec) > 1e-32:
            out[r] = vec
    return out


def apply_half_sparse(state_dict, indices, T_sp_fast, mirror_cache):
    cur = state_dict
    for k in indices:
        cur = apply_Wk_sparse_inf(cur, k, T_sp_fast, mirror_cache)
    return cur


def fit_power_law(ts, ys):
    """Ordinary least squares fit log(y) = alpha * log(t) + c."""
    xs = [math.log(t) for t in ts]
    zs = [math.log(y) for y in ys]
    n = len(xs)
    mx = sum(xs) / n
    mz = sum(zs) / n
    num = sum((x - mx) * (z - mz) for x, z in zip(xs, zs))
    den = sum((x - mx) ** 2 for x in xs)
    alpha = num / den if den > 0 else 0.0
    c = mz - alpha * mx
    return alpha, math.exp(c)


def run_part2b_coupled(T_sp_fast):
    print("\n=== PART 2b (coupled graph): W_{G10} W_{F10} on E_{10} Real-Root Graph ===")

    # 1. Build truncated BFS graph around {e_0..e_9} with #roots in [500, 1500]
    g = build_e10_root_graph_clean(target_max_roots=1500)
    D_max = g["D_max"]
    n_roots = g["n_roots"]
    nbrs = g["nbrs"]
    is_b = g["is_boundary_edge"]
    d_from_e9 = g["d_from_e9"]
    d_graph = g["d_graph"]
    coords = g["coords"]
    idx_of = g["idx_of"]

    print(f"  Built truncated E10 real-root graph: D_max = {D_max}, #roots = {n_roots}, shells = {g['shells']}.")
    assert 500 <= n_roots <= 1500

    e9 = unit10(9)
    e8 = unit10(8)
    e7 = unit10(7)
    e9_idx = idx_of[e9]
    e8_idx = idx_of[e8]
    e7_idx = idx_of[e7]
    print(f"  Distances from e_9 in graph: d(e_9, e_8) = {d_from_e9[e8_idx]}, d(e_9, e_7) = {d_from_e9[e7_idx]}.")

    # 2. Mode A: Truncated D_max graph for t = 1..35 (track zero-boundary window & t=31 beats)
    state = [[0.0] * 32 for _ in range(n_roots)]
    state[e9_idx][0] = 1.0
    L0, f0, _ = coords[e9_idx]

    modeA_rows = []
    first_boundary_tick = None
    max_norm_err_A = 0.0
    for t in range(1, 36):
        b_tick = 0.0
        for k in F10:
            state, bm = apply_Wk_truncated_exact(state, k, nbrs, is_b, T_sp_fast)
            b_tick = max(b_tick, bm)
        for k in G10:
            state, bm = apply_Wk_truncated_exact(state, k, nbrs, is_b, T_sp_fast)
            b_tick = max(b_tick, bm)
        if b_tick > 1e-14 and first_boundary_tick is None:
            first_boundary_tick = t

        probs = [sum(x * x for x in state[i]) for i in range(n_roots)]
        norm_sq = sum(probs)
        norm_err = abs(math.sqrt(norm_sq) - 1.0)
        max_norm_err_A = max(max_norm_err_A, norm_err)

        active_idx = [i for i, p in enumerate(probs) if p > 1e-28]
        max_dg = max(d_graph[i] for i in active_idx)
        max_de9 = max(d_from_e9[i] for i in active_idx)
        mean_d = sum(probs[i] * d_from_e9[i] for i in range(n_roots))
        mean_d2 = sum(probs[i] * (d_from_e9[i] ** 2) for i in range(n_roots))
        sigma_d = math.sqrt(max(0.0, mean_d2 - mean_d * mean_d))
        rms_x = math.sqrt(sum(probs[i] * coords[i][2] for i in range(n_roots)))
        max_dL = max(abs(coords[i][0] - L0) for i in active_idx)
        max_df = max(abs(coords[i][1] - f0) for i in active_idx)
        p_origin = probs[e9_idx]

        modeA_rows.append({
            "t": t,
            "boundary_amp_max": b_tick,
            "zero_boundary": (first_boundary_tick is None),
            "norm_err": norm_err,
            "active_roots": len(active_idx),
            "max_d_graph": max_dg,
            "max_d_from_e9": max_de9,
            "mean_d_from_e9": round(mean_d, 10),
            "sigma_d_from_e9": round(sigma_d, 10),
            "rms_x": round(rms_x, 10),
            "max_abs_dL": max_dL,
            "max_abs_df": max_df,
            "p_origin_e9": round(p_origin, 12),
        })

    T_strict = (first_boundary_tick - 1) if first_boundary_tick is not None else 35
    print(f"  Mode A (D_max={D_max}, {n_roots} roots): max norm err = {max_norm_err_A:.3e}, "
          f"first boundary hit at t = {first_boundary_tick} -> T_strict = {T_strict} ticks.")

    # 3. Mode B: Exact infinite-web sparse walk (ZERO boundary artifacts!)
    # Run from e_9 alone, e_8 alone, and e_7 alone, up to T_inf ticks (budget <= 25000 active roots)
    mirror_cache = {}
    s1 = {e9: [1.0 if a == 0 else 0.0 for a in range(32)]}
    s2 = {e8: [1.0 if a == 0 else 0.0 for a in range(32)]}
    # Linear superposition test state: s1 + s2 (unnormalized sum, norm^2 = 2)
    s_sum = {
        e9: [1.0 if a == 0 else 0.0 for a in range(32)],
        e8: [1.0 if a == 0 else 0.0 for a in range(32)],
    }

    # Precompute exact d_from_e9 on the infinite web via BFS up to radius 30 or on-demand?
    # Better: compute exact d_from_e9 incrementally using a distance dict!
    # Wait: shortest path in root graph from e_9 can be computed by BFS up to distance <= max_d if needed,
    # OR let's check how many roots exist at BFS radius from e_9!
    # Actually, let's check exact distance via BFS from e_9 up to say 10000 roots? No, at t=6, d_from_e9 could be 20+,
    # and we ONLY need d_from_e9 on the active roots; wait: in E10, a root's shortest-path distance from e_9
    # along {s_0..s_9} is NOT trivially readable from coords unless we BFS or A*.
    # Wait: in Mode B, every root reached at tick t came from {s_k} applications, so we know its upper bound;
    # can we compute exact shortest-path distance from e_9 for ALL roots reached? Let's check how many active roots we get at t=1..7!
    modeB_rows = []
    inter_rows = []
    max_norm_err_B = 0.0
    max_superpos_err = 0.0

    # Also test reverse order W_{F10} W_{G10} for t = 1..5
    s1_rev = {e9: [1.0 if a == 0 else 0.0 for a in range(32)]}

    T_inf_max = 12  # will stop early if active roots > 15000
    all_visited_roots = {e9}
    s1_history = [s1]
    s2_history = [s2]
    s3 = {e7: [1.0 if a == 0 else 0.0 for a in range(32)]}
    s3_history = [s3]
    s1_rev_history = [s1_rev]

    for t in range(1, T_inf_max + 1):
        t0_step = time.time()
        s1_f = apply_half_sparse(s1, F10, T_sp_fast, mirror_cache)
        s1 = apply_half_sparse(s1_f, G10, T_sp_fast, mirror_cache)
        s2_f = apply_half_sparse(s2, F10, T_sp_fast, mirror_cache)
        s2 = apply_half_sparse(s2_f, G10, T_sp_fast, mirror_cache)
        s3_f = apply_half_sparse(s3, F10, T_sp_fast, mirror_cache)
        s3 = apply_half_sparse(s3_f, G10, T_sp_fast, mirror_cache)
        s_sum_f = apply_half_sparse(s_sum, F10, T_sp_fast, mirror_cache)
        s_sum = apply_half_sparse(s_sum_f, G10, T_sp_fast, mirror_cache)

        if t <= 6:
            s1_rev_g = apply_half_sparse(s1_rev, G10, T_sp_fast, mirror_cache)
            s1_rev = apply_half_sparse(s1_rev_g, F10, T_sp_fast, mirror_cache)
            s1_rev_history.append(s1_rev)

        # Norm & linear superposition error
        norm1 = math.sqrt(sum(sum(x * x for x in v) for v in s1.values()))
        norm_err = abs(norm1 - 1.0)
        max_norm_err_B = max(max_norm_err_B, norm_err)

        all_keys_sup = set(s1.keys()) | set(s2.keys()) | set(s_sum.keys())
        sup_err2 = 0.0
        zero32 = [0.0] * 32
        for r in all_keys_sup:
            v1 = s1.get(r, zero32)
            v2 = s2.get(r, zero32)
            vs = s_sum.get(r, zero32)
            for a in range(32):
                dval = vs[a] - (v1[a] + v2[a])
                sup_err2 += dval * dval
        sup_err = math.sqrt(sup_err2)
        max_superpos_err = max(max_superpos_err, sup_err)

        def measure_pair_interference(sa, sb):
            ov = [r for r in sa if r in sb]
            mV = 0.0
            sV = 0.0
            mVd = 0.0
            mVc = 0.0
            for r in ov:
                v1 = sa[r]
                v2 = sb[r]
                i1 = sum(x * x for x in v1)
                i2 = sum(x * x for x in v2)
                if i1 + i2 > 1e-28:
                    i12 = sum((a + b) ** 2 for a, b in zip(v1, v2))
                    raw = (i12 - i1 - i2) / (i1 + i2)
                    c = abs(raw)
                    if c > mV:
                        mV = c
                    if raw < mVd:
                        mVd = raw
                    if raw > mVc:
                        mVc = raw
                    sV += c
            return {
                "t": t,
                "sa_roots": len(sa),
                "sb_roots": len(sb),
                "overlap_roots": len(ov),
                "V_max": round(mV, 12),
                "V_mean": round(sV / len(ov), 12) if ov else 0.0,
                "max_constructive": round(mVc, 12),
                "max_destructive": round(mVd, 12),
            }

        row_12 = measure_pair_interference(s1, s2)
        row_13 = measure_pair_interference(s1, s3)
        inter_rows.append({"e9_e8": row_12, "e9_e7": row_13})

        all_visited_roots.update(s1.keys())
        s1_history.append(s1)
        s2_history.append(s2)
        s3_history.append(s3)

        dt_step = time.time() - t0_step
        print(f"  Mode B tick {t}: #active(e9)={len(s1)}, ov(e9,e8)={row_12['overlap_roots']} V={row_12['V_max']:.6f}, "
              f"ov(e9,e7)={row_13['overlap_roots']} V={row_13['V_max']:.6f}, norm_err={norm_err:.2e} ({dt_step:.2f}s)")
        if len(s1) > 12000:
            print(f"  Stopping Mode B at t={t} (active roots {len(s1)} > 12000).")
            break

    T_inf = len(s1_history) - 1

    bfs_dist = {e9: 0}
    bfs_q = deque([e9])
    max_bfs_r = 0
    while bfs_q and len(bfs_dist) < 120000:
        u = bfs_q.popleft()
        du = bfs_dist[u]
        for k in range(10):
            w = mirror_cache.get((u, k))
            if w is None:
                w = stack.mirror(C10, k, u)
                mirror_cache[(u, k)] = w
                mirror_cache[(w, k)] = u
            if w not in bfs_dist:
                bfs_dist[w] = du + 1
                max_bfs_r = max(max_bfs_r, du + 1)
                bfs_q.append(w)

    missing_in_bfs = sum(1 for r in all_visited_roots if r not in bfs_dist)
    print(f"  BFS from e_9 reached {len(bfs_dist)} roots (max complete shell ~ {max_bfs_r - 1}); "
          f"missing among Mode B visited = {missing_in_bfs}.")

    simple_set = [unit10(k) for k in range(10)]
    bfs_simple = {r: 0 for r in simple_set}
    sq = deque(simple_set)
    while sq and len(bfs_simple) < 120000:
        u = sq.popleft()
        du = bfs_simple[u]
        for k in range(10):
            w = mirror_cache.get((u, k))
            if w is None:
                w = stack.mirror(C10, k, u)
                mirror_cache[(u, k)] = w
                mirror_cache[(w, k)] = u
            if w not in bfs_simple:
                bfs_simple[w] = du + 1
                sq.append(w)

    # Reverse order metrics for t = 1..6
    rev_rows_B = []
    for t in range(1, len(s1_rev_history)):
        st = s1_rev_history[t]
        probs = {r: sum(x * x for x in v) for r, v in st.items()}
        active_r = [r for r, p in probs.items() if p > 1e-28]
        mean_d = sum(p * bfs_dist[r] for r, p in probs.items()) if all(r in bfs_dist for r in active_r) else None
        max_de9 = max(bfs_dist[r] for r in active_r) if all(r in bfs_dist for r in active_r) else None
        rev_rows_B.append({
            "t": t,
            "active_roots": len(active_r),
            "max_d_from_e9": max_de9,
            "mean_d_from_e9": round(mean_d, 10) if mean_d is not None else None,
            "p_origin_e9": round(probs.get(e9, 0.0), 12),
        })

    # Now compute Mode B observables across t = 1..T_inf
    for t in range(1, T_inf + 1):
        st = s1_history[t]
        probs = {r: sum(x * x for x in v) for r, v in st.items()}
        active_r = [r for r, p in probs.items() if p > 1e-28]
        max_de9 = max(bfs_dist[r] for r in active_r) if all(r in bfs_dist for r in active_r) else None
        max_dg = max(bfs_simple[r] for r in active_r) if all(r in bfs_simple for r in active_r) else None
        mean_d = sum(p * bfs_dist[r] for r, p in probs.items()) if max_de9 is not None else None
        mean_d2 = sum(p * (bfs_dist[r] ** 2) for r, p in probs.items()) if max_de9 is not None else None
        sigma_d = math.sqrt(max(0.0, mean_d2 - mean_d * mean_d)) if mean_d is not None else None
        rms_x = math.sqrt(sum(p * lfx_coords(r)[3] for r, p in probs.items()))
        mean_abs_ht = sum(p * abs(sum(r)) for r, p in probs.items())
        max_dL = max(abs(stack.level(r) - L0) for r in active_r)
        max_df = max(abs(stack.frame10(r) - f0) for r in active_r)
        p_origin = probs.get(e9, 0.0)

        # Cross-check with Mode A when t <= T_strict
        if t <= T_strict:
            st_A = modeA_rows[t - 1]
            # Verify exact match of mean_d and p_origin!
            assert abs(p_origin - st_A["p_origin_e9"]) < 1e-10
            if mean_d is not None:
                assert abs(mean_d - st_A["mean_d_from_e9"]) < 1e-8

        modeB_rows.append({
            "t": t,
            "active_roots": len(active_r),
            "max_d_from_e9": max_de9,
            "max_d_graph": max_dg,
            "mean_d_from_e9": round(mean_d, 10) if mean_d is not None else None,
            "sigma_d_from_e9": round(sigma_d, 10) if sigma_d is not None else None,
            "rms_x": round(rms_x, 10),
            "mean_abs_ht": round(mean_abs_ht, 10),
            "max_abs_dL": max_dL,
            "max_abs_df": max_df,
            "p_origin_e9": round(p_origin, 12),
        })

    # Fit spreading exponents on Mode B (zero boundary artifacts!)
    valid_B = [r for r in modeB_rows if r["sigma_d_from_e9"] is not None and r["sigma_d_from_e9"] > 0]
    alpha_sigma, _ = fit_power_law([r["t"] for r in valid_B], [r["sigma_d_from_e9"] for r in valid_B])
    alpha_mean_d, v_front_fit = fit_power_law([r["t"] for r in valid_B], [r["mean_d_from_e9"] for r in valid_B])
    alpha_rms_x, _ = fit_power_law([r["t"] for r in modeB_rows], [r["rms_x"] for r in modeB_rows])
    v_front_last = modeB_rows[-1]["mean_d_from_e9"] / modeB_rows[-1]["t"] if modeB_rows[-1]["mean_d_from_e9"] else None

    print(f"  Mode B spreading fits (t=1..{T_inf}): alpha(sigma_d)={alpha_sigma:.4f}, "
          f"alpha(<d>)={alpha_mean_d:.4f}, alpha(rms_x)={alpha_rms_x:.4f}, "
          f"<d({T_inf})>/{T_inf}={v_front_last}.")

    return {
        "truncated_graph": {
            "D_max": D_max,
            "n_roots": n_roots,
            "shells": g["shells"],
            "d_e9_e8": d_from_e9[e8_idx],
            "d_e9_e7": d_from_e9[e7_idx],
            "T_strict_zero_boundary": T_strict,
            "first_boundary_hit_tick": first_boundary_tick,
            "max_norm_err": max_norm_err_A,
            "ticks_1_to_35": modeA_rows,
        },
        "infinite_web_sparse": {
            "T_inf": T_inf,
            "max_norm_err": max_norm_err_B,
            "max_superposition_err": max_superpos_err,
            "missing_in_bfs": missing_in_bfs,
            "alpha_sigma_d": round(alpha_sigma, 6),
            "alpha_mean_d": round(alpha_mean_d, 6),
            "alpha_rms_x": round(alpha_rms_x, 6),
            "v_front_last": round(v_front_last, 6) if v_front_last is not None else None,
            "ticks": modeB_rows,
            "reverse_order_ticks_1_to_6": rev_rows_B,
            "two_packet_interference": inter_rows,
        },
    }


def main():
    t_start = time.time()
    print("=== RUN 1574 (WAVE 21B, PRE-REGISTERED TRIAL #2): E_{10} Two Half-Steps ===")
    part2a = run_part2a()
    T_list, T_sp_fast = build_32d_generators()
    part2b_pure32 = run_part2b_pure32(T_list)
    part2b_coupled = run_part2b_coupled(T_sp_fast)

    elapsed = round(time.time() - t_start, 3)
    out = {
        "run": 1574,
        "wave": "21B",
        "trial": 2,
        "elapsed_sec": elapsed,
        "part2a": part2a,
        "part2b_pure32": part2b_pure32,
        "part2b_coupled": part2b_coupled,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {elapsed}s.")


if __name__ == "__main__":
    main()
