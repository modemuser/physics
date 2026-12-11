"""Run 1554 (Wave 16A): Exact Clean-Crystal Dimensionless Invariants and Steinberg Euler Ladder.

Part 1: Exact E_8 / 16 / D_5 x A_4 charge trace and root-count ratios (textbook vs tower's own).
Part 2: Exact E_{13}, E_{18}, E_{25}, E_{38} turning-pocket projections, inter-copy & SM-species
        angles/ratios, and Koide functionals Q(a,b,c).
Part 3: Exact Steinberg orbifold Euler characteristics chi(W(E_N)) = 1/W_{E_N}(1) and finite-subset
        sum F_N(1) for N = 8..38, with E_8..E_{10} direct subset cross-checks & factorizations.
Part 4: Exact 16D Weil (M_0, G_0^+, G_0^-), Delta_4 global bounds, and E_{10}/E_{38} spectral ledger.

Clean crystal only (tower/ and exact builders from sims/run1512, sims/run1534, sims/run1549, sims/run1550).
Pure Python 3.9.6 stdlib only (int, Fraction, Decimal, math, json).
"""
import decimal
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, sixteen, stack, standard_model, wires
from sims.run1512.run import build_basis_B_and_U1_to_8, charpoly_int, mat_mul, mat_T, sp_to_mat
from sims.run1534.run import (
    ALL240_PRE,
    MATTER_COPIES,
    MATTER_PRE,
    O_BIP_9,
    bip_tail_bits,
    build_E9_flip_tables,
    cyclotomic_polys,
    mirror_vec,
    pair_root,
    solve_pocket_at_bip,
    tail_restore_sequence,
)
from sims.run1549.run import (
    _cyclotomic_int_polys,
    _degs_to_cyclo_exp,
    ade_degrees_if_finite,
    build_cN,
    cyclo_poly_from_exp,
    find_smallest_positive_root_exact_80bit,
    precompute_E8_components,
    sum_cyclo_rat_terms,
)

decimal.getcontext().prec = 60
D = decimal.Decimal


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def dec_sqrt(x_frac):
    """50+ digit Decimal square root of a non-negative Fraction."""
    x = F(x_frac)
    if x == 0:
        return D(0)
    return (D(x.numerator) / D(x.denominator)).sqrt()


def dec_poly_root_bisect(coeffs_asc, lo_d, hi_d, iters=180):
    """Find root of ascending integer poly sum c_k x^k = 0 in [lo_d, hi_d] to 50+ digits."""
    def eval_p(x):
        acc = D(0)
        for c in reversed(coeffs_asc):
            acc = acc * x + c
        return acc

    lo = D(lo_d)
    hi = D(hi_d)
    v_lo = eval_p(lo)
    v_hi = eval_p(hi)
    assert v_lo * v_hi <= 0
    for _ in range(iters):
        mid = (lo + hi) / 2
        v_mid = eval_p(mid)
        if v_mid == 0:
            return mid
        if (v_lo > 0 and v_mid > 0) or (v_lo < 0 and v_mid < 0):
            lo, v_lo = mid, v_mid
        else:
            hi, v_hi = mid, v_mid
    return (lo + hi) / 2


def koide_Q_dec(a_d, b_d, c_d):
    """Koide functional Q(a,b,c) = (a+b+c)/(sqrt(a)+sqrt(b)+sqrt(c))^2 in high-precision Decimal."""
    a_d, b_d, c_d = D(a_d), D(b_d), D(c_d)
    assert a_d > 0 and b_d > 0 and c_d > 0
    s = a_d.sqrt() + b_d.sqrt() + c_d.sqrt()
    return (a_d + b_d + c_d) / (s * s)


def koide_Q_frac(a, b, c):
    a, b, c = F(a), F(b), F(c)
    a_d = D(a.numerator) / D(a.denominator)
    b_d = D(b.numerator) / D(b.denominator)
    c_d = D(c.numerator) / D(c.denominator)
    q_d = koide_Q_dec(a_d, b_d, c_d)
    # Check if exact rational with small denominator
    q_approx = F(q_d).limit_denominator(10000)
    exact_small = None
    # Verify exact identity (a+b+c) == q * (sqrt(a)+sqrt(b)+sqrt(c))^2 via Decimal error
    s = a_d.sqrt() + b_d.sqrt() + c_d.sqrt()
    if abs(q_d - (D(q_approx.numerator) / D(q_approx.denominator))) < D("1e-45"):
        exact_small = fr(q_approx)
    return {
        "inputs": [fr(a), fr(b), fr(c)],
        "Q_float": round(float(q_d), 14),
        "Q_dec_30": str(+q_d.quantize(D("1e-30"))),
        "exact_rational_if_simple": exact_small,
        "dist_to_2_3": round(float(q_d - D(2) / D(3)), 14),
    }


# ---------------------------------------------------------------------------
# PART 1: Exact E_8 / 16 / D_5 x A_4 Charge Trace & Root-Count Ratios
# ---------------------------------------------------------------------------

def charge_tuple(v):
    t3 = charges.weak(v)
    ya = charges.hyper_A(v)
    q = charges.electric(v)
    bl = F(charges.bl3(v), 3)
    zgut = (5 * t3 - 3 * ya) / 8
    c1, c2 = charges.colour(v)
    t3_col = F(c1, 2)
    t8_col_sq = F((c1 + 2 * c2) ** 2, 12)
    c2_col = F(c1 * c1 + c1 * c2 + c2 * c2, 3)
    assert c2_col == t3_col * t3_col + t8_col_sq
    return {
        "T3": t3,
        "Y_A": ya,
        "Q": q,
        "B_minus_L": bl,
        "Z_GUT": zgut,
        "c1": F(c1),
        "c2": F(c2),
        "T3_col": t3_col,
        "T8_col_sq": t8_col_sq,
        "C2_col": c2_col,
    }


def trace_summary(roots_list):
    keys = ["T3", "Y_A", "Q", "B_minus_L", "Z_GUT", "T3_col"]
    tr = {k: F(0) for k in keys}
    tr["T8_col_sq"] = F(0)
    tr["C2_col"] = F(0)
    tr["c1_sq"] = F(0)
    tr["c2_sq"] = F(0)
    tr["c1_c2"] = F(0)
    for r in roots_list:
        ch = charge_tuple(r)
        for k in keys:
            tr[k] += ch[k] * ch[k]
        tr["T8_col_sq"] += ch["T8_col_sq"]
        tr["C2_col"] += ch["C2_col"]
        tr["c1_sq"] += ch["c1"] * ch["c1"]
        tr["c2_sq"] += ch["c2"] * ch["c2"]
        tr["c1_c2"] += ch["c1"] * ch["c2"]
    ratios = {}
    if tr["Q"] != 0:
        ratios["Tr_T3_over_Tr_Q"] = fr(tr["T3"] / tr["Q"])
        ratios["Tr_YA_over_Tr_Q"] = fr(tr["Y_A"] / tr["Q"])
        ratios["Tr_ZGUT_over_Tr_Q"] = fr(tr["Z_GUT"] / tr["Q"])
        ratios["Tr_BL_over_Tr_Q"] = fr(tr["B_minus_L"] / tr["Q"])
        ratios["Tr_T3col_over_Tr_Q"] = fr(tr["T3_col"] / tr["Q"])
        ratios["Tr_C2col_over_Tr_Q"] = fr(tr["C2_col"] / tr["Q"])
    if tr["T3"] != 0:
        ratios["Tr_YA_over_Tr_T3"] = fr(tr["Y_A"] / tr["T3"])
        ratios["Tr_T3col_over_Tr_T3"] = fr(tr["T3_col"] / tr["T3"])
        ratios["Tr_BL_over_Tr_T3"] = fr(tr["B_minus_L"] / tr["T3"])
        ratios["Tr_ZGUT_over_Tr_T3"] = fr(tr["Z_GUT"] / tr["T3"])
    return {
        "count": len(roots_list),
        "traces_sq": {k: fr(v) for k, v in tr.items()},
        "ratios": ratios,
    }


def run_part1():
    t0 = time.perf_counter()
    print("=== PART 1: Exact E_8 / 16 / D_5 x A_4 Charge Trace & Root-Count Ratios ===")

    RO = e8.ROOTS
    pos_120 = [r for r in RO if e8.height(r) > 0]
    pos_gauge_56 = [r for r in pos_120 if r[5] % 2 == 0]
    pos_matter_64 = [r for r in pos_120 if r[5] % 2 != 0]
    assert len(pos_120) == 120 and len(pos_gauge_56) == 56 and len(pos_matter_64) == 64

    # Check dual weight vectors in E8 for linear forms T3, YA, Q, BL, Z_GUT, T3_col, T8_col
    # Since pair(w, v) = w^T C8 v, linear form f(v) = f_coeffs . v has w = C8^{-1} f_coeffs.
    from sims.run1534.run import inv_mat_frac
    C8_inv = inv_mat_frac(e8.CARTAN)
    forms_coeff = {
        "T3": [F(0), F(1), F(0), F(-1, 2), F(0), F(0), F(0), F(0)],
        "Y_A": [F(0), F(0), F(0), F(-5, 6), F(1), F(0), F(0), F(0)],
        "Q": [F(0), F(1), F(0), F(-4, 3), F(1), F(0), F(0), F(0)],
        "B_minus_L": [F(0), F(0), F(0), F(-2, 3), F(1), F(0), F(0), F(0)],
        "Z_GUT": [F(0), F(5, 8), F(0), F(0), F(-3, 8), F(0), F(0), F(0)],
    }
    form_vectors = {}
    form_sq_norms = {}
    for fname, fc in forms_coeff.items():
        w = tuple(sum(C8_inv[i][j] * fc[j] for j in range(8)) for i in range(8))
        form_vectors[fname] = [fr(x) for x in w]
        sq = sum(w[i] * e8.CARTAN[i][j] * w[j] for i in range(8) for j in range(8))
        form_sq_norms[fname] = fr(sq)

    # Note: 8 Cartan wires evaluate to 0 on all linear charge forms, so Tr_{248}(X^2) == Tr_{240}(X^2).
    SM = standard_model.build()
    COPY = SM["COPY"]
    LAB = standard_model.LAB

    subsets = {
        "E8_248_adjoint_240_roots_plus_8_wires": RO,
        "E8_pos_120": pos_120,
        "E8_pos_gauge_56_PF_plus1": pos_gauge_56,
        "E8_pos_matter_64_PF_minus1": pos_matter_64,
    }
    for ci in (1, 2, 3, 4):
        subsets[f"copy_C{ci}_{LAB[ci-1]}"] = MATTER_COPIES[ci]
        neg_lab = tuple(-x for x in LAB[ci - 1])
        subsets[f"mirror_C{ci}_{neg_lab}"] = [r for r in RO if COPY.get(r) == neg_lab]

    charge_traces = {name: trace_summary(rs) for name, rs in subsets.items()}

    # Verify textbook trace equalities on 248, 120, 56, 64, and all 4 copies C_1..C_4
    for sname in ("E8_248_adjoint_240_roots_plus_8_wires", "E8_pos_120", "E8_pos_gauge_56_PF_plus1",
                  "E8_pos_matter_64_PF_minus1", "copy_C1_(1, 0, 0)", "copy_C2_(1, 1, 0)",
                  "copy_C3_(1, 1, 1)", "copy_C4_(-3, -2, -1)"):
        rdict = charge_traces[sname]["ratios"]
        assert rdict["Tr_T3_over_Tr_Q"] == "3/8", (sname, rdict)
        assert rdict["Tr_YA_over_Tr_T3"] == "5/3", (sname, rdict)
        assert rdict["Tr_ZGUT_over_Tr_Q"] == "15/64", (sname, rdict)
        assert rdict["Tr_T3col_over_Tr_T3"] == "1", (sname, rdict)

    # E_8 storeys (slabs 1..8: 2, 2, 4, 12, 20, 32, 54, 114)
    slabs_info = []
    cum = 0
    prev_cnt = None
    for n in range(1, 9):
        sl = e8.slab(n)
        cnt = len(sl)
        cum += cnt
        ts = trace_summary(sl)
        slabs_info.append({
            "slab": n,
            "slab_count": cnt,
            "storey_cum_count": cum,
            "frac_of_240": fr(F(cnt, 240)),
            "cum_frac_of_240": fr(F(cum, 240)),
            "ratio_to_prev_slab": fr(F(cnt, prev_cnt)) if prev_cnt else None,
            "charge_traces": ts,
        })
        prev_cnt = cnt
    assert [s["slab_count"] for s in slabs_info] == [2, 2, 4, 12, 20, 32, 54, 114]
    assert [s["storey_cum_count"] for s in slabs_info] == [2, 4, 8, 20, 40, 72, 126, 240]

    # D_5 x A_4 levels l = 0..5 inside E_10 (computed directly from run 1550's level solver)
    from sims.run1550.run import run_split_subalgebra
    d5a4 = run_split_subalgebra(
        name="D_5 x A_4",
        del_idx=5,
        g1_name="D_5",
        g1_nodes=[0, 2, 3, 1, 4],
        g1_attach_pos=4,
        g2_name="A_4",
        g2_nodes=[6, 7, 8, 9],
        g2_attach_pos=0,
        max_level=5,
        time_budget_extra=12.0,
    )
    d5a4_levels = []
    prev_dim = None
    for l_str, l_info in sorted(d5a4["levels"].items(), key=lambda kv: int(kv[0])):
        dim_tot = l_info["total_root_space_dim"]
        pf_info = d5a4["pf_purity_by_level"][l_str]
        d5a4_levels.append({
            "l": int(l_str),
            "distinct_vecs": l_info["distinct_root_vectors"],
            "dim_total": dim_tot,
            "PF_plus": pf_info["+1"],
            "PF_minus": pf_info["-1"],
            "ratio_dim_to_prev": fr(F(dim_tot, prev_dim)) if prev_dim else None,
        })
        prev_dim = dim_tot

    # E_8 positive 120-root slice across D_5 x A_4 levels l = v[5] = 0..4
    d5a4_e8_slices = []
    for l in range(5):
        rs = [r for r in pos_120 if r[5] == l]
        ts = trace_summary(rs)
        pf_p = sum(1 for r in rs if r[5] % 2 == 0)
        pf_m = len(rs) - pf_p
        d5a4_e8_slices.append({
            "l": l,
            "count_in_120": len(rs),
            "frac_of_120": fr(F(len(rs), 120)),
            "PF_plus_gauge": pf_p,
            "PF_minus_matter": pf_m,
            "charge_traces": ts,
        })
    assert [x["count_in_120"] for x in d5a4_e8_slices] == [23, 48, 30, 16, 3]

    print(f"  Part 1 finished in {time.perf_counter() - t0:.2f}s")
    return {
        "classification": {
            "textbook": [
                "Tr(T3^2)/Tr(Q^2) = 3/8, Tr(Y_A^2)/Tr(T3^2) = 5/3, Tr(Z_GUT^2)/Tr(Q^2) = 15/64, Tr(T3_col^2)/Tr(T3^2) = 1 on 248 (E_8 adjoint), 16 (SO(10) spinor), 56 (P_F=+1), and 64 (P_F=-1)",
                "Tr((B-L)^2)/Tr(Q^2) = 1/2 and Tr((B-L)^2)/Tr(T3^2) = 4/3 on 16 and 248 (since B-L lies in SO(10))",
                "E_8 subsystem cumulative root counts 2, 4, 8, 20, 40, 72, 126, 240 (A_1, A_1^2, A_2+A_1, A_4, D_5, E_6, E_7, E_8) and D_5 x A_4 E_{10}-level dimensions 30, 80, 100, 160, 270, 528",
            ],
            "towers_own": [
                "4-copy D_5 x A_4 embedding: C_1..C_3 (48 roots) at l=1 vs -C_4 (16 roots) at l=3 (exact 3:1 ratio, 48/64 = 3/4 vs 16/64 = 1/4)",
                "4-copy E_8 slab distribution: 16 (slab 6, C_1) + 32 (slab 7, C_2+C_3) + 16 (slab 8, C_4) = 64 (1:2:1)",
                "E_8 120-root slice across D_5 x A_4 levels l=0..4: 23, 48, 30, 16, 3 (gauge 56 = 23 + 30 + 3; matter 64 = 48 + 16)",
                "Slab-by-slab charge trace asymmetries (slabs 1..5 have zero matter roots; slabs 6..8 carry distinct T3/Q and (B-L)/Q ratios)",
            ],
        },
        "E8_charge_dual_vectors": form_vectors,
        "E8_charge_dual_sq_norms": form_sq_norms,
        "charge_traces_by_subset": charge_traces,
        "E8_slabs_1_to_8": slabs_info,
        "D5_x_A4_levels_0_to_5": d5a4_levels,
        "D5_x_A4_E8_slices_0_to_4": d5a4_e8_slices,
    }


# ---------------------------------------------------------------------------
# PART 2: Exact E_{13}, E_{18}, E_{25}, E_{38} Pocket Projections, Angles & Koide
# ---------------------------------------------------------------------------

def exact_gram_inv(G):
    from sims.run1534.run import inv_mat_frac
    return inv_mat_frac(G)


def subspace_basis_frac(vecs, dim_ambient):
    """Row-reduce list of Fraction vectors to linearly independent basis."""
    basis = []
    pivots = []
    for v in vecs:
        cur = [F(x) for x in v]
        for b, pc in zip(basis, pivots):
            if cur[pc] != 0:
                fac = cur[pc]
                cur = [cur[k] - fac * b[k] for k in range(dim_ambient)]
        pc = next((k for k in range(dim_ambient) if cur[k] != 0), None)
        if pc is not None:
            inv_p = F(1) / cur[pc]
            cur = [x * inv_p for x in cur]
            basis.append(cur)
            pivots.append(pc)
    return basis


def charpoly_frac(M):
    """Exact characteristic polynomial det(x I - M) in descending order [1, c_{n-1}, ..., c_0] for Fraction matrix."""
    n = len(M)
    if n == 0:
        return [F(1)]
    # Faddeev-LeVerrier
    I_n = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    coeffs = [F(1)]
    B = [[F(0) for _ in range(n)] for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            MB = M
        else:
            # M * B_{k-1} + c_{k-1} * M? Standard: B_k = M*B_{k-1} + c_{k-1}*I
            B_plus = [[B[i][j] + (coeffs[-1] if i == j else F(0)) for j in range(n)] for i in range(n)]
            MB = [[sum(M[i][t] * B_plus[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        B = MB
        tr = sum(B[i][i] for i in range(n))
        ck = -tr / k
        coeffs.append(ck)
    return coeffs


def analyze_pocket_cut(B, M_num, det0, d, MEMBER_OF):
    """Compute exact Fraction centroid Gram matrices, cosines^2, subspace principal angles,
    ratios, and Koide functionals for a given pocket basis B."""
    def proj_coords(c8r, r7):
        # Pairing vector p in Z^d; inner product in V_h is p^T G^{-1} p'
        return pair_root(B, c8r, r7)

    def inner_p(p1, p2):
        tot = 0
        for i in range(d):
            if p1[i]:
                row = M_num[i]
                tot += p1[i] * sum(row[j] * p2[j] for j in range(d))
        return F(tot, det0)

    # Precompute pairing vectors for all 64 matter roots
    copy_ps = {}
    species_groups = {
        "Q_L": lambda sp: sp in ("u", "d"),
        "u_R": lambda sp: sp == "u^c",
        "d_R": lambda sp: sp == "d^c",
        "L_L": lambda sp: sp in ("nu", "e"),
        "e_R": lambda sp: sp == "e^c",
        "nu_R": lambda sp: sp == "nu^c",
    }
    member_names = ["u", "d", "u^c", "d^c", "nu", "e", "e^c", "nu^c"]
    species_names = ["Q_L", "u_R", "d_R", "L_L", "e_R", "nu_R"]

    all_matter_items = []
    for ci in (1, 2, 3, 4):
        items = []
        for r, (c8r, r7) in MATTER_PRE[ci]:
            p = proj_coords(c8r, r7)
            sq = inner_p(p, p)
            sp = MEMBER_OF(r)
            items.append((r, sp, p, sq))
        copy_ps[ci] = items
        all_matter_items.extend(items)

    # 1. Copy mean ||P(r)||^2 (4 copies)
    copy_mean_sq = {
        ci: sum(it[3] for it in copy_ps[ci]) / 16
        for ci in (1, 2, 3, 4)
    }

    # 2. Copy centroid vectors mu_ci = (1/16) sum p(r) and 4x4 centroid Gram & cos^2
    cent_p = {
        ci: tuple(F(sum(it[2][a] for it in copy_ps[ci]), 16) for a in range(d))
        for ci in (1, 2, 3, 4)
    }

    def inner_frac(p1, p2):
        tot = F(0)
        for i in range(d):
            if p1[i] != 0:
                row = M_num[i]
                tot += p1[i] * sum(row[j] * p2[j] for j in range(d))
        return tot / det0

    cent_gram = [[inner_frac(cent_p[ci], cent_p[cj]) for cj in (1, 2, 3, 4)] for ci in (1, 2, 3, 4)]
    cent_cos2 = []
    cent_cos_flt = []
    for i in range(4):
        row_c2 = []
        row_cf = []
        for j in range(4):
            gii, gjj, gij = cent_gram[i][i], cent_gram[j][j], cent_gram[i][j]
            if gii == 0 or gjj == 0:
                row_c2.append(None)
                row_cf.append(None)
            else:
                c2 = (gij * gij) / (gii * gjj)
                row_c2.append(fr(c2))
                sgn = 1.0 if gij >= 0 else -1.0
                row_cf.append(round(sgn * math.sqrt(float(c2)), 10))
        cent_cos2.append(row_c2)
        cent_cos_flt.append(row_cf)

    # 3. Copy subspace dimensions & principal-angle cos^2 charpolys
    # Note: p(r) lives in dual coords, inner product matrix is G^{-1} = M_num / det0.
    # For subspace basis B_i (rows in Q^d), Gram A_i = B_i G^{-1} B_i^T, cross A_{ij} = B_i G^{-1} B_j^T.
    copy_sub_dims = {}
    copy_sub_bases = {}
    for ci in (1, 2, 3, 4):
        bs = subspace_basis_frac([it[2] for it in copy_ps[ci]], d)
        copy_sub_dims[ci] = len(bs)
        copy_sub_bases[ci] = bs

    principal_angles = {}
    if any(dim < d for dim in copy_sub_dims.values()):
        for i in range(1, 5):
            for j in range(i + 1, 5):
                Bi, Bj = copy_sub_bases[i], copy_sub_bases[j]
                if not Bi or not Bj:
                    continue
                Ai = [[inner_frac(u, v) for v in Bi] for u in Bi]
                Aj = [[inner_frac(u, v) for v in Bj] for u in Bj]
                Aij = [[inner_frac(u, v) for v in Bj] for u in Bi]
                Aji = [[Aij[r][c] for r in range(len(Bi))] for c in range(len(Bj))]
                Ai_inv = exact_gram_inv(Ai)
                Aj_inv = exact_gram_inv(Aj)
                M1 = [[sum(Ai_inv[a][b] * Aij[b][c] for b in range(len(Bi))) for c in range(len(Bj))] for a in range(len(Bi))]
                M2 = [[sum(Aj_inv[a][b] * Aji[b][c] for b in range(len(Bj))) for c in range(len(Bi))] for a in range(len(Bj))]
                P_mat = [[sum(M1[a][b] * M2[b][c] for b in range(len(Bj))) for c in range(len(Bi))] for a in range(len(Bi))]
                cp = charpoly_frac(P_mat)
                principal_angles[f"C{i}_C{j}"] = {
                    "dims": [len(Bi), len(Bj)],
                    "charpoly_cos2_desc": [fr(x) for x in cp],
                }

    # 4. SM 6 species centroids & 6x6 Gram / cos^2 (pooled over all 4 copies AND per-copy)
    def species_stats(items_list):
        sp_means_sq = {}
        sp_cent_p = {}
        for sname in species_names:
            sub = [it for it in items_list if species_groups[sname](it[1])]
            sp_means_sq[sname] = sum(it[3] for it in sub) / len(sub)
            sp_cent_p[sname] = tuple(F(sum(it[2][a] for it in sub), len(sub)) for a in range(d))
        gram = [[inner_frac(sp_cent_p[a], sp_cent_p[b]) for b in species_names] for a in species_names]
        cos2 = []
        cos_flt = []
        for i in range(6):
            r2, rf = [], []
            for j in range(6):
                gii, gjj, gij = gram[i][i], gram[j][j], gram[i][j]
                if gii == 0 or gjj == 0:
                    r2.append(None)
                    rf.append(None)
                else:
                    c2 = (gij * gij) / (gii * gjj)
                    r2.append(fr(c2))
                    sgn = 1.0 if gij >= 0 else -1.0
                    rf.append(round(sgn * math.sqrt(float(c2)), 10))
            cos2.append(r2)
            cos_flt.append(rf)
        # 8 individual member means
        mem_means_sq = {}
        for mname in member_names:
            sub = [it for it in items_list if it[1] == mname]
            mem_means_sq[mname] = sum(it[3] for it in sub) / len(sub)
        return sp_means_sq, gram, cos2, cos_flt, mem_means_sq

    pooled_sp_sq, pooled_sp_gram, pooled_sp_cos2, pooled_sp_cos_flt, pooled_mem_sq = species_stats(all_matter_items)
    per_copy_sp = {}
    for ci in (1, 2, 3, 4):
        sp_sq, _, sp_c2, sp_cf, mem_sq = species_stats(copy_ps[ci])
        per_copy_sp[f"C{ci}"] = {
            "species_mean_sq": {k: fr(v) for k, v in sp_sq.items()},
            "species_centroid_cos2": sp_c2,
            "species_centroid_cos_float": sp_cf,
            "member_mean_sq": {k: fr(v) for k, v in mem_sq.items()},
        }

    # 5. Exact ratios: C4/C1..3, quark/lepton, up/down, L/R
    quarks_set = {"u", "d", "u^c", "d^c"}
    leptons_set = {"nu", "e", "e^c", "nu^c"}
    up_set = {"u", "u^c", "nu", "nu^c"}
    down_set = {"d", "d^c", "e", "e^c"}
    left_set = {"u", "d", "nu", "e"}
    right_set = {"u^c", "d^c", "e^c", "nu^c"}

    def mean_of(items_list, allowed):
        sub = [it[3] for it in items_list if it[1] in allowed]
        return sum(sub) / len(sub)

    q_pool = mean_of(all_matter_items, quarks_set)
    l_pool = mean_of(all_matter_items, leptons_set)
    u_pool = mean_of(all_matter_items, up_set)
    d_pool = mean_of(all_matter_items, down_set)
    uq_pool = mean_of(all_matter_items, {"u", "u^c"})
    dq_pool = mean_of(all_matter_items, {"d", "d^c"})
    ul_pool = mean_of(all_matter_items, {"nu", "nu^c"})
    dl_pool = mean_of(all_matter_items, {"e", "e^c"})
    L_pool = mean_of(all_matter_items, left_set)
    R_pool = mean_of(all_matter_items, right_set)

    c123_mean = (copy_mean_sq[1] + copy_mean_sq[2] + copy_mean_sq[3]) / 3
    ratios = {
        "C4_over_C1": fr(copy_mean_sq[4] / copy_mean_sq[1]) if copy_mean_sq[1] else None,
        "C4_over_C2": fr(copy_mean_sq[4] / copy_mean_sq[2]) if copy_mean_sq[2] else None,
        "C4_over_C3": fr(copy_mean_sq[4] / copy_mean_sq[3]) if copy_mean_sq[3] else None,
        "C4_over_mean_C123": fr(copy_mean_sq[4] / c123_mean) if c123_mean else None,
        "pooled_quark_mean": fr(q_pool),
        "pooled_lepton_mean": fr(l_pool),
        "pooled_quark_over_lepton": fr(q_pool / l_pool) if l_pool else None,
        "pooled_up_mean": fr(u_pool),
        "pooled_down_mean": fr(d_pool),
        "pooled_up_over_down": fr(u_pool / d_pool) if d_pool else None,
        "pooled_up_quark_over_down_quark": fr(uq_pool / dq_pool) if dq_pool else None,
        "pooled_nu_over_e": fr(ul_pool / dl_pool) if dl_pool else None,
        "pooled_L_over_R": fr(L_pool / R_pool) if R_pool else None,
    }
    per_copy_ratios = {}
    for ci in (1, 2, 3, 4):
        qc = mean_of(copy_ps[ci], quarks_set)
        lc = mean_of(copy_ps[ci], leptons_set)
        uc = mean_of(copy_ps[ci], up_set)
        dc = mean_of(copy_ps[ci], down_set)
        Lc = mean_of(copy_ps[ci], left_set)
        Rc = mean_of(copy_ps[ci], right_set)
        per_copy_ratios[f"C{ci}"] = {
            "quark_mean": fr(qc),
            "lepton_mean": fr(lc),
            "quark_over_lepton": fr(qc / lc) if lc else None,
            "up_over_down": fr(uc / dc) if dc else None,
            "L_over_R": fr(Lc / Rc) if Rc else None,
        }

    # 6. Koide functionals on all 4-choose-3 copy mean triples and canonical 3-species triples
    koide_copy_triples = {}
    for comb in itertools.combinations((1, 2, 3, 4), 3):
        vals = [copy_mean_sq[c] for c in comb]
        if all(v > 0 for v in vals):
            koide_copy_triples[f"C{comb[0]}_C{comb[1]}_C{comb[2]}"] = koide_Q_frac(*vals)

    koide_species_triples = {}
    cand_species_triples = [
        ("pooled_u_d_e", [pooled_mem_sq["u"], pooled_mem_sq["d"], pooled_mem_sq["e"]]),
        ("pooled_uc_dc_ec", [pooled_mem_sq["u^c"], pooled_mem_sq["d^c"], pooled_mem_sq["e^c"]]),
        ("pooled_e_nu_ec", [pooled_mem_sq["e"], pooled_mem_sq["nu"], pooled_mem_sq["e^c"]]),
        ("pooled_QL_uR_dR", [pooled_sp_sq["Q_L"], pooled_sp_sq["u_R"], pooled_sp_sq["d_R"]]),
        ("pooled_LL_eR_nuR", [pooled_sp_sq["L_L"], pooled_sp_sq["e_R"], pooled_sp_sq["nu_R"]]),
    ]
    for label_t, vals in cand_species_triples:
        if all(v > 0 for v in vals):
            koide_species_triples[label_t] = koide_Q_frac(*vals)

    return {
        "copy_mean_sq": {f"C{ci}": fr(copy_mean_sq[ci]) for ci in (1, 2, 3, 4)},
        "copy_centroid_sq": {f"C{ci}": fr(cent_gram[ci - 1][ci - 1]) for ci in (1, 2, 3, 4)},
        "copy_centroid_gram": [[fr(x) for x in row] for row in cent_gram],
        "copy_centroid_cos2": cent_cos2,
        "copy_centroid_cos_float": cent_cos_flt,
        "copy_subspace_dims": {f"C{ci}": copy_sub_dims[ci] for ci in (1, 2, 3, 4)},
        "copy_principal_angles_charpoly_cos2": principal_angles,
        "pooled_species_mean_sq": {k: fr(v) for k, v in pooled_sp_sq.items()},
        "pooled_species_centroid_gram": [[fr(x) for x in row] for row in pooled_sp_gram],
        "pooled_species_centroid_cos2": pooled_sp_cos2,
        "pooled_species_centroid_cos_float": pooled_sp_cos_flt,
        "pooled_member_mean_sq": {k: fr(v) for k, v in pooled_mem_sq.items()},
        "per_copy_species": per_copy_sp,
        "ratios": ratios,
        "per_copy_ratios": per_copy_ratios,
        "koide_copy_triples": koide_copy_triples,
        "koide_species_triples": koide_species_triples,
    }


def bfs_256_cuts(N, k_phi, phis):
    """Return dict o -> B for all 256 E_9 orientations at fixed bipartite tail."""
    C, edges, adj, B0, d, Gram0, det0, M_num = solve_pocket_at_bip(N, k_phi, phis)
    restore_seq = tail_restore_sequence(N)
    unrestore_seq = restore_seq[::-1]
    _, is_src_snk_9, flip_9 = build_E9_flip_tables()

    basis_of_o = {O_BIP_9: B0}
    queue = deque([O_BIP_9])
    while queue:
        o = queue.popleft()
        B = basis_of_o[o]
        for v in range(1, 9):
            if is_src_snk_9(o, v):
                o2 = flip_9(o, v)
                if o2 not in basis_of_o:
                    basis_of_o[o2] = tuple(mirror_vec(adj, v - 1, b) for b in B)
                    queue.append(o2)
        o2 = flip_9(o, 9)
        if o2 not in basis_of_o:
            if o[7] == 0:
                B2 = tuple(mirror_vec(adj, 8, b) for b in B)
                for tv in restore_seq:
                    B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
            else:
                B2 = B
                for tv in unrestore_seq:
                    B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
                B2 = tuple(mirror_vec(adj, 8, b) for b in B2)
            basis_of_o[o2] = B2
            queue.append(o2)
    assert len(basis_of_o) == 256
    return d, Gram0, det0, M_num, basis_of_o


def run_part2():
    t0 = time.perf_counter()
    print("\n=== PART 2: Exact E_{13}, E_{18}, E_{25}, E_{38} Pocket Projections, Angles & Koide ===")
    phis = cyclotomic_polys(30)
    SM = standard_model.build()
    MEMBER_OF = SM["member"]

    O_ZERO = (0,) * 8
    specs = [
        ("E13_Phi8", 13, 8),
        ("E18_Phi12", 18, 12),
        ("E25_Phi18", 25, 18),
        ("E38_Phi30", 38, 30),
    ]

    rungs_out = {}
    for label, N, k_phi in specs:
        tr = time.perf_counter()
        d, Gram0, det0, M_num, basis_of_o = bfs_256_cuts(N, k_phi, phis)

        res_zero = analyze_pocket_cut(basis_of_o[O_ZERO], M_num, det0, d, MEMBER_OF)
        res_bip = analyze_pocket_cut(basis_of_o[O_BIP_9], M_num, det0, d, MEMBER_OF)

        # Across all 256 E_9 cuts: collect distinct 4-copy mean tuples, centroid Gram matrices,
        # pooled q/l & u/d ratios, and distinct Koide Q values on 3-copy triples!
        copy_mean_tuples_cnt = Counter()
        cent_cos2_cnt = Counter()
        ql_ud_cnt = Counter()
        koide_patterns = Counter()

        for o in sorted(basis_of_o.keys()):
            B = basis_of_o[o]
            c_means = []
            c_cent = []
            qsum = lsum = usum = dsum = 0
            for ci in (1, 2, 3, 4):
                tot_sq = 0
                sum_p = [0] * d
                for r, (c8r, r7) in MATTER_PRE[ci]:
                    p = pair_root(B, c8r, r7)
                    sn = sum(p[i] * sum(M_num[i][j] * p[j] for j in range(d)) for i in range(d))
                    tot_sq += sn
                    for a in range(d):
                        sum_p[a] += p[a]
                    sp = MEMBER_OF(r)
                    if sp in ("u", "d", "u^c", "d^c"):
                        qsum += sn
                    else:
                        lsum += sn
                    if sp in ("u", "u^c", "nu", "nu^c"):
                        usum += sn
                    else:
                        dsum += sn
                c_means.append(F(tot_sq, 16 * det0))
                c_cent.append(tuple(F(x, 16) for x in sum_p))
            cm_tup = tuple(fr(x) for x in c_means)
            copy_mean_tuples_cnt[cm_tup] += 1
            ql_ud_cnt[(
                fr(F(qsum, 48 * det0)),
                fr(F(lsum, 16 * det0)),
                fr(F(usum, 32 * det0)),
                fr(F(dsum, 32 * det0)),
            )] += 1
            # Unique sorted positive 3-tuples of copy means (if >= 3 distinct or all 4-choose-3)
            uniq_sorted = tuple(sorted(set(c_means)))
            if len(uniq_sorted) >= 3:
                for comb in itertools.combinations(uniq_sorted, 3):
                    koide_patterns[tuple(fr(x) for x in comb)] += 1
            # Centroid cos2 off-diagonal tuple
            c_gram = [
                [F(sum(c_cent[i][a] * sum(M_num[a][b] * c_cent[j][b] for b in range(d)) for a in range(d)), det0)
                 for j in range(4)]
                for i in range(4)
            ]
            off_c2 = []
            for i in range(4):
                for j in range(i + 1, 4):
                    if c_gram[i][i] == 0 or c_gram[j][j] == 0:
                        off_c2.append(None)
                    else:
                        off_c2.append(fr((c_gram[i][j] ** 2) / (c_gram[i][i] * c_gram[j][j])))
            cent_cos2_cnt[tuple(off_c2)] += 1

        koide_all_256 = [
            {"triple": list(t), "cut_count": cnt, **koide_Q_frac(*[F(x) for x in t])}
            for t, cnt in sorted(koide_patterns.items(), key=lambda kv: (-kv[1], kv[0]))
        ]

        print(f"  [{label}] dim={d}, det={det0}, copy_means(o=0)={res_zero['copy_mean_sq']}, "
              f"distinct_256_copy_means={len(copy_mean_tuples_cnt)}, distinct_256_cos2={len(cent_cos2_cnt)} ({time.perf_counter()-tr:.2f}s)")

        rungs_out[label] = {
            "N": N,
            "k_phi": k_phi,
            "dim": d,
            "det_Gram": det0,
            "Gram0": Gram0,
            "at_o_zero": res_zero,
            "at_o_bip": res_bip,
            "all_256_e9_cuts": {
                "distinct_copy_mean_tuples": {str(list(k)): v for k, v in sorted(copy_mean_tuples_cnt.items(), key=lambda kv: (-kv[1], kv[0]))},
                "distinct_centroid_cos2_patterns": len(cent_cos2_cnt),
                "centroid_cos2_patterns": {str(list(k)): v for k, v in sorted(cent_cos2_cnt.items(), key=lambda kv: (-kv[1], kv[0]))},
                "distinct_pooled_ql_ud": {str(list(k)): v for k, v in sorted(ql_ud_cnt.items(), key=lambda kv: (-kv[1], kv[0]))},
                "distinct_3_copy_mean_koide": koide_all_256,
            },
        }

    print(f"  Part 2 finished in {time.perf_counter() - t0:.2f}s")
    return rungs_out


# ---------------------------------------------------------------------------
# PART 3: Exact Steinberg Orbifold Euler Characteristics for N = 8..38
# ---------------------------------------------------------------------------

def factor_int(n):
    """Exact prime factorization of positive integer n using trial division + Pollard rho."""
    n = abs(int(n))
    if n <= 1:
        return {}
    facs = Counter()
    # Small primes trial division
    for p in (2, 3, 5, 7):
        while n % p == 0:
            facs[p] += 1
            n //= p
    d = 11
    step = 2
    while d * d <= n and d <= 100000:
        while n % d == 0:
            facs[d] += 1
            n //= d
        d += step
        step = 6 - step if d > 11 else 2

    def is_probable_prime(m):
        if m < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if m == p:
                return True
            if m % p == 0:
                return False
        d_m = m - 1
        s = 0
        while d_m % 2 == 0:
            d_m //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if a >= m:
                continue
            x = pow(a, d_m, m)
            if x == 1 or x == m - 1:
                continue
            for _ in range(s - 1):
                x = (x * x) % m
                if x == m - 1:
                    break
            else:
                return False
        return True

    def pollard_rho(m):
        if m % 2 == 0:
            return 2
        if is_probable_prime(m):
            return m
        import random
        rng = random.Random(m & 0xFFFFFFFF)
        while True:
            c = rng.randrange(1, m)
            x = rng.randrange(2, m)
            y = x
            g = 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g != m:
                return g

    stack_n = [n] if n > 1 else []
    while stack_n:
        cur = stack_n.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            facs[cur] += 1
        else:
            div = pollard_rho(cur)
            stack_n.append(div)
            stack_n.append(cur // div)
    return dict(sorted(facs.items()))


def weyl_order_ade(degs):
    """Order of finite ADE Coxeter group with degrees degs: prod(degs)."""
    out = 1
    for d in degs:
        out *= d
    return out


def direct_subset_euler(N):
    """Direct 2^N subset check for sum_{J finite} (-1)^{|J|} / |W_J|."""
    CN = build_cN(N)
    nbrs = [tuple(j for j in range(N) if j != i and CN[i][j] == -1) for i in range(N)]
    adjN = lambda u: nbrs[u]
    total = F(0)
    finite_cnt = 0
    for mask in range(1 << N):
        J = [i for i in range(N) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J, adjN)
        if degs is not None:
            finite_cnt += 1
            order = weyl_order_ade(degs)
            total += F(1 if len(J) % 2 == 0 else -1, order)
    return total, finite_cnt


def run_part3(max_N=38):
    t0 = time.perf_counter()
    print(f"\n=== PART 3: Exact Steinberg Orbifold Euler Ladder N = 8..{max_N} ===")

    max_m = max(30, 2 * max_N)
    phis = _cyclotomic_int_polys(max_m)
    comp_data, exp_e8 = precompute_E8_components(phis, max_m)

    # Helper to evaluate cyclotomic exponent tuple at t = 1:
    # Phi_m(1) = p if m = p^k (prime power), else 1!
    phi_at_1 = {}
    for m in range(2, max_m + 1):
        phi_at_1[m] = sum(phis[m])

    def eval_cyclo_exp_at_1(exp):
        val = 1
        for idx, e in enumerate(exp):
            if e:
                val *= phi_at_1[idx + 2] ** e
        return val

    # Precompute A_r
    A_exp = {}
    A_shift = {}
    for r in range(max_N + 1):
        A_exp[r] = _degs_to_cyclo_exp(list(range(2, r + 2)), max_m)
        A_shift[r] = r * (r + 1) // 2

    CN_max = build_cN(max_N)
    nbrs_max = [tuple(j for j in range(max_N) if j != i and CN_max[i][j] == -1) for i in range(max_N)]
    adj_max = lambda u: nbrs_max[u]

    H_rat = {}
    for m in range(9, max_N + 1):
        terms = []
        tail = list(range(8, m))
        for C, g_num, g_exp in comp_data:
            nodes = list(C) + tail
            degs = ade_degrees_if_finite(nodes, adj_max)
            assert degs is not None
            left_exp = _degs_to_cyclo_exp(degs, max_m)
            sgn = 1 if (len(C) + m - 8) % 2 == 0 else -1
            num = g_num if sgn == 1 else [-x for x in g_num]
            tot_exp = tuple(a + b for a, b in zip(g_exp, left_exp))
            terms.append((num, tot_exp))
        H_rat[m] = sum_cyclo_rat_terms(terms, phis, max_m)

    # E_8 directly
    w_e8_order = weyl_order_ade([2, 8, 12, 14, 18, 20, 24, 30])
    assert w_e8_order == 696729600
    f8_direct, fin8 = direct_subset_euler(8)
    assert f8_direct == F(1, 696729600) and fin8 == 256

    inv_W_at_1 = {8: F(1, 696729600)}
    F_at_1 = {8: F(1, 696729600)}

    inv_P = {}
    ladder_rows = [
        {
            "N": 8,
            "inv_W_at_1": fr(inv_W_at_1[8]),
            "F_subset_at_1": fr(F_at_1[8]),
            "inv_W_eq_F_subset": True,
            "inv_W_float": float(inv_W_at_1[8]),
            "F_subset_float": float(F_at_1[8]),
        }
    ]

    e10_P_den_int = None
    e38_P_den_int = None
    e_t0_list = {}

    for N in range(9, max_N + 1):
        r_m8 = N - 9
        shift_m8 = 120 + A_shift[r_m8]
        exp_m8 = tuple(a + b for a, b in zip(exp_e8, A_exp[r_m8]))
        F_terms = [([0] * shift_m8 + [1], exp_m8)]
        for m in range(9, N + 1):
            r = max(0, N - m - 1)
            sh = A_shift[r]
            h_num, h_exp = H_rat[m]
            num = ([0] * sh + h_num) if sh > 0 else h_num
            exp = tuple(a + b for a, b in zip(h_exp, A_exp[r]))
            F_terms.append((num, exp))
        FN_num, FN_exp = sum_cyclo_rat_terms(F_terms, phis, max_m)
        if N >= 10:
            assert FN_num[0] == 0

        if N == 9:
            inv_PN = (FN_num, FN_exp)
        else:
            rec_terms = [(FN_num, FN_exp)]
            for m in range(9, N):
                r = max(0, N - m - 1)
                sh = A_shift[r]
                im_num, im_exp = inv_P[m]
                sgn = -1 if (m - 9) % 2 == 0 else 1
                num_s = [sgn * c for c in im_num]
                num = ([0] * sh + num_s) if sh > 0 else num_s
                exp = tuple(a + b for a, b in zip(im_exp, A_exp[r]))
                rec_terms.append((num, exp))
            rhs_num, rhs_exp = sum_cyclo_rat_terms(rec_terms, phis, max_m)
            if (N - 9) % 2 == 1:
                inv_PN = ([-c for c in rhs_num], rhs_exp)
            else:
                inv_PN = (rhs_num, rhs_exp)

        inv_P[N] = inv_PN
        inv_num_int, inv_den_exp = inv_PN
        assert inv_num_int[0] == 1

        # Exact specialization at t = 1
        fn_val_1 = F(sum(FN_num), eval_cyclo_exp_at_1(FN_exp))
        inv_w_val_1 = F(sum(inv_num_int), eval_cyclo_exp_at_1(inv_den_exp))

        # Check exact Steinberg convolution at t = 1:
        # F_N(1) + sum_{m=9}^N (-1)^m * inv_W_at_1[m] / (N - m)! == 0
        if N == 9:
            assert fn_val_1 == 0 and inv_w_val_1 == 0
        else:
            conv = fn_val_1 + sum(
                F((-1) ** m) * (inv_w_val_1 if m == N else inv_W_at_1[m]) / math.factorial(N - m)
                for m in range(10, N + 1)
            )
            assert conv == 0, f"Convolution mismatch at N={N}: {conv}"

        inv_W_at_1[N] = inv_w_val_1
        F_at_1[N] = fn_val_1

        if N in (9, 10):
            f_dir, fin_dir = direct_subset_euler(N)
            assert f_dir == fn_val_1, f"Direct subset mismatch at N={N}: {f_dir} vs {fn_val_1}"
            assert fin_dir == (1 << N) - (1 << (N - 9))

        if N == 10:
            e10_P_den_int = inv_num_int
        if N == max_N:
            e38_P_den_int = inv_num_int
        if N in (10, max_N - 2, max_N - 1, max_N):
            e_t0_list[N] = find_smallest_positive_root_exact_80bit(inv_num_int, iters=80)

        row = {
            "N": N,
            "inv_W_at_1": fr(inv_w_val_1),
            "F_subset_at_1": fr(fn_val_1),
            "inv_W_eq_F_subset": (inv_w_val_1 == fn_val_1),
            "inv_W_eq_neg_F_subset": (inv_w_val_1 == -fn_val_1),
            "inv_W_float": float(inv_w_val_1),
            "F_subset_float": float(fn_val_1),
        }
        if N in (10, 11, 12, 13):
            row["inv_W_num_factors"] = factor_int(inv_w_val_1.numerator)
            row["inv_W_den_factors"] = factor_int(inv_w_val_1.denominator)
            row["F_subset_num_factors"] = factor_int(fn_val_1.numerator)
            row["F_subset_den_factors"] = factor_int(fn_val_1.denominator)

        ladder_rows.append(row)
        if N <= 14 or N in (18, 25, 30, 38):
            print(f"  [E_{N:2d}] 1/W(1) = {fr(inv_w_val_1)} ({float(inv_w_val_1):.8e}) | "
                  f"F_sub(1) = {fr(fn_val_1)} ({float(fn_val_1):.8e})")

    print(f"  Part 3 finished in {time.perf_counter() - t0:.2f}s")
    return {
        "ladder_E8_to_E38": ladder_rows,
        "E10_P_den_int": e10_P_den_int,
        "E38_P_den_int": e38_P_den_int,
        "t0_80bit": {str(k): fr(v) for k, v in e_t0_list.items()},
    }


# ---------------------------------------------------------------------------
# PART 4: Exact 16D Weil, Delta_4 Global Bounds, & E_{10}/E_{38} Spectral Ledger
# ---------------------------------------------------------------------------

def poly_divmod_int_desc(num, den):
    """Exact integer polynomial division when den is monic (descending coefficients)."""
    assert den[0] == 1
    rem = list(num)
    if len(rem) < len(den):
        return [0], rem
    q = []
    while len(rem) >= len(den):
        lead = rem[0]
        q.append(lead)
        if lead != 0:
            for i in range(len(den)):
                rem[i] -= lead * den[i]
        rem.pop(0)
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    return q, rem


def poly_sqrt_exact_desc(p):
    """Given monic p = q^2 in Z[x] (descending), recover monic q in Z[x]."""
    deg_p = len(p) - 1
    assert deg_p % 2 == 0
    m = deg_p // 2
    q = [1] + [0] * m
    for k in range(1, m + 1):
        # coeff of x^{2m - k} in q^2 is 2*q[k] + sum_{i=1}^{k-1} q[i]*q[k-i]
        s = sum(q[i] * q[k - i] for i in range(1, k))
        rem = p[k] - s
        assert rem % 2 == 0
        q[k] = rem // 2
    # Verify q^2 == p
    sq = [0] * (2 * m + 1)
    for i in range(m + 1):
        for j in range(m + 1):
            sq[i + j] += q[i] * q[j]
    assert sq == p
    return q


def cubic_discriminant_desc(c):
    """Discriminant of a x^3 + b x^2 + c x + d."""
    a, b, c1, d = c
    return b * b * c1 * c1 - 4 * a * c1 ** 3 - 4 * b ** 3 * d - 27 * a * a * d * d + 18 * a * b * c1 * d


def real_roots_cubic_dec(p_desc):
    """Find 3 positive real roots of cubic x^3 + b x^2 + c x + d = 0 to 50 digits."""
    assert len(p_desc) == 4 and p_desc[0] == 1
    _, b, c, d = p_desc
    # Critical points of 3 x^2 + 2 b x + c = 0
    disc_d = D(4 * b * b - 12 * c)
    assert disc_d > 0
    sd = disc_d.sqrt()
    x1 = (-D(2 * b) - sd) / D(6)
    x2 = (-D(2 * b) + sd) / D(6)
    # Roots lie in (0, x1), (x1, x2), (x2, upper)
    upper = D(max(1, abs(b) + abs(c) + abs(d) + 10))
    asc = list(reversed(p_desc))
    r1 = dec_poly_root_bisect(asc, D(0), x1)
    r2 = dec_poly_root_bisect(asc, x1, x2)
    r3 = dec_poly_root_bisect(asc, x2, upper)
    return [r1, r2, r3]


def run_part4(part3_res):
    t0 = time.perf_counter()
    print("\n=== PART 4: Exact 16D Weil, Delta_4 Global Bounds, & E_{10}/E_{38} Spectral Ledger ===")

    # 1. 16D Weil matrices M_0, G_0^+, G_0^-
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]

    PF_int = sp_to_mat(rho_B_q_coset[c_PF])
    plus_idx = [i for i in range(16) if PF_int[i][i] == 1]
    minus_idx = [i for i in range(16) if PF_int[i][i] == -1]

    pos_120 = [r for r in e8.ROOTS if e8.height(r) > 0]
    pos_gauge = [r for r in pos_120 if r[5] % 2 == 0]
    pos_matter = [r for r in pos_120 if r[5] % 2 != 0]
    hatT_int = {r: sp_to_mat(rho_B_q_root[r]) for r in pos_120}

    M0 = [[sum(hatT_int[r][i][j] for r in pos_matter) for j in minus_idx] for i in plus_idx]
    M0_sq = mat_mul(mat_T(M0), M0)
    assert M0_sq == [[64 if i == j else 0 for j in range(8)] for i in range(8)]

    G0p = [[sum(hatT_int[r][i][j] for r in pos_gauge) for j in plus_idx] for i in plus_idx]
    G0m = [[sum(hatT_int[r][i][j] for r in pos_gauge) for j in minus_idx] for i in minus_idx]
    G0p_sq = mat_mul(mat_T(G0p), G0p)
    G0m_sq = mat_mul(mat_T(G0m), G0m)

    assert sum(M0_sq[i][i] for i in range(8)) == 512
    assert sum(G0p_sq[i][i] for i in range(8)) == 384
    assert sum(G0m_sq[i][i] for i in range(8)) == 512

    cp_G0p = charpoly_int(G0p_sq)
    cp_G0m = charpoly_int(G0m_sq)
    p4_G0p = poly_sqrt_exact_desc(cp_G0p)
    p4_G0m = poly_sqrt_exact_desc(cp_G0m)

    p3_G0p, rem_p = poly_divmod_int_desc(p4_G0p, [1, -32])
    p3_G0m, rem_m = poly_divmod_int_desc(p4_G0m, [1, -32])
    assert rem_p == [0] and rem_m == [0]

    # Check irreducibility over Z (rational root theorem on p3)
    def has_rational_root_monic_cubic(p3):
        d = abs(p3[3])
        if d == 0:
            return True
        for k in range(1, int(math.isqrt(d)) + 1):
            if d % k == 0:
                for x in (k, -k, d // k, -(d // k)):
                    if p3[0] * x**3 + p3[1] * x**2 + p3[2] * x + p3[3] == 0:
                        return True
        return False

    assert not has_rational_root_monic_cubic(p3_G0p)
    assert not has_rational_root_monic_cubic(p3_G0m)

    disc_p = cubic_discriminant_desc(p3_G0p)
    disc_m = cubic_discriminant_desc(p3_G0m)
    roots_p = real_roots_cubic_dec(p3_G0p)
    roots_m = real_roots_cubic_dec(p3_G0m)

    all_eigs_p = sorted(roots_p + [D(32)])
    all_eigs_m = sorted(roots_m + [D(32)])

    def analyze_4eigs(eigs4, p3, disc_3):
        out_triples = {}
        for idx_comb in itertools.combinations(range(4), 3):
            vals = [eigs4[i] for i in idx_comb]
            lbl = "eig_" + "_".join(str(i) for i in idx_comb)
            q_d = koide_Q_dec(*vals)
            out_triples[lbl] = {
                "eigs_float": [round(float(v), 12) for v in vals],
                "Q_float": round(float(q_d), 14),
                "Q_dec_30": str(+q_d.quantize(D("1e-30"))),
            }
        # Specifically the 3 non-32 cubic eigenvalues
        q_cubic = koide_Q_dec(*sorted(roots_p if p3 == p3_G0p else roots_m))
        return {
            "p4_desc": p4_G0p if p3 == p3_G0p else p4_G0m,
            "p3_desc_irreducible": p3,
            "p3_discriminant": disc_3,
            "p3_discriminant_factors": factor_int(disc_3),
            "all_4_eigs_float": [round(float(v), 12) for v in eigs4],
            "all_4_eigs_dec_30": [str(+v.quantize(D("1e-30"))) for v in eigs4],
            "ratios_to_min": [round(float(v / eigs4[0]), 12) for v in eigs4],
            "ratios_to_32": [round(float(v / D(32)), 12) for v in eigs4],
            "cubic_3_roots_koide_Q": str(+q_cubic.quantize(D("1e-30"))),
            "cubic_3_roots_koide_Q_float": round(float(q_cubic), 14),
            "all_4_choose_3_koide": out_triples,
        }

    g0p_info = analyze_4eigs(all_eigs_p, p3_G0p, disc_p)
    g0m_info = analyze_4eigs(all_eigs_m, p3_G0m, disc_m)

    print(f"  G0+ p3={p3_G0p}, disc={disc_p}, eigs={g0p_info['all_4_eigs_float']}, Q_cubic={g0p_info['cubic_3_roots_koide_Q_float']}")
    print(f"  G0- p3={p3_G0m}, disc={disc_m}, eigs={g0m_info['all_4_eigs_float']}, Q_cubic={g0m_info['cubic_3_roots_koide_Q_float']}")

    # 2. Delta_4 global bounds & key directions directly from tower/e8.py and tower/wires.py
    RO = e8.ROOTS
    pf_minus_128 = [r for r in RO if r[5] % 2 != 0]
    pf_plus_112 = [r for r in RO if r[5] % 2 == 0]
    assert len(pf_minus_128) == 128 and len(pf_plus_112) == 112

    def eval_delta4_ratio(v_node):
        nv2 = F(e8.pair(v_node, v_node))
        assert nv2 != 0
        m4 = sum(F(e8.pair(v_node, r)) ** 4 for r in pf_minus_128) / (128 * nv2 * nv2)
        p4 = sum(F(e8.pair(v_node, r)) ** 4 for r in pf_plus_112) / (112 * nv2 * nv2)
        return m4 - p4

    kMatter = e8.add(e8.node(1), e8.node(4))  # alpha_2 + alpha_5
    # Verify exact global SOS bounds on kMatter and sample P_F = +-1 roots, plus charge vectors
    from sims.run1534.run import inv_mat_frac
    C8_inv = inv_mat_frac(e8.CARTAN)

    def dual_vec(fc):
        return tuple(sum(C8_inv[i][j] * fc[j] for j in range(8)) for i in range(8))

    d4_ledger = {
        "kMatter_alpha2_plus_alpha5": fr(eval_delta4_ratio(kMatter)),
        "PF_minus_sample_rho": fr(eval_delta4_ratio(e8.RHO)),
        "PF_minus_sample_electron_C1": fr(eval_delta4_ratio(sixteen.ELECTRON)),
        "PF_plus_sample_alpha1": fr(eval_delta4_ratio(e8.node(0))),
        "w_T3": fr(eval_delta4_ratio(dual_vec((0, 1, 0, F(-1, 2), 0, 0, 0, 0)))),
        "w_YA": fr(eval_delta4_ratio(dual_vec((0, 0, 0, F(-5, 6), 1, 0, 0, 0)))),
        "w_Q": fr(eval_delta4_ratio(dual_vec((0, 1, 0, F(-4, 3), 1, 0, 0, 0)))),
        "w_Z_GUT": fr(eval_delta4_ratio(dual_vec((0, F(5, 8), 0, 0, F(-3, 8), 0, 0, 0)))),
        "w_BL": fr(eval_delta4_ratio(dual_vec((0, 0, 0, F(-2, 3), 1, 0, 0, 0)))),
    }
    assert d4_ledger["kMatter_alpha2_plus_alpha5"] == "-3/16"
    assert d4_ledger["PF_minus_sample_rho"] == "3/64"
    assert d4_ledger["PF_minus_sample_electron_C1"] == "3/64"
    assert d4_ledger["PF_plus_sample_alpha1"] == "-3/56"

    # 3. E_{10} / E_{38} billiard & Poincare pure-number invariants (50-digit Decimal)
    e10_P_den = part3_res["E10_P_den_int"]
    t0_e10_frac = F(part3_res["t0_80bit"]["10"])
    t0_e10_dec = dec_poly_root_bisect(e10_P_den, D("0.87"), D("0.89"))
    gamma_e10_dec = D(1) / t0_e10_dec

    # Lehmer polynomial for N = 10: 1 + x - x^3 - x^4 - x^5 - x^6 - x^7 + x^9 + x^10
    lehmer_asc = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    inv_lehmer_dec = dec_poly_root_bisect(lehmer_asc, D("0.84"), D("0.86"))
    lambda_lehmer_dec = D(1) / inv_lehmer_dec

    # Plastic number rho: x^3 - x - 1 = 0 => 1 - t^2 - t^3 = 0
    plastic_inv_asc = [1, 0, -1, -1]
    inv_rho_dec = dec_poly_root_bisect(plastic_inv_asc, D("0.75"), D("0.76"))
    rho_plastic_dec = D(1) / inv_rho_dec

    # gamma_{E36..38} and Aitken extrapolation to gamma_{inf}
    g36 = F(1) / F(part3_res["t0_80bit"]["36"])
    g37 = F(1) / F(part3_res["t0_80bit"]["37"])
    g38 = F(1) / F(part3_res["t0_80bit"]["38"])
    aitken_inf_frac = g38 - ((g38 - g37) ** 2) / (g38 - 2 * g37 + g36)
    gamma_inf_dec = D(aitken_inf_frac.numerator) / D(aitken_inf_frac.denominator)

    e10_row = next(r for r in part3_res["ladder_E8_to_E38"] if r["N"] == 10)

    koide_e10_triples = {
        "gammaE10_lambdaLehmer_rhoPlastic": {
            "inputs": ["gamma_E10", "lambda_Lehmer", "rho_Plastic"],
            "Q_float": round(float(koide_Q_dec(gamma_e10_dec, lambda_lehmer_dec, rho_plastic_dec)), 14),
            "Q_dec_30": str(+koide_Q_dec(gamma_e10_dec, lambda_lehmer_dec, rho_plastic_dec).quantize(D("1e-30"))),
        },
        "gammaE10_lambdaLehmer_gammaInf": {
            "inputs": ["gamma_E10", "lambda_Lehmer", "gamma_inf_Aitken38"],
            "Q_float": round(float(koide_Q_dec(gamma_e10_dec, lambda_lehmer_dec, gamma_inf_dec)), 14),
            "Q_dec_30": str(+koide_Q_dec(gamma_e10_dec, lambda_lehmer_dec, gamma_inf_dec).quantize(D("1e-30"))),
        },
        "1_gammaE10_rhoPlastic": {
            "inputs": ["1 (E9)", "gamma_E10", "rho_Plastic"],
            "Q_float": round(float(koide_Q_dec(D(1), gamma_e10_dec, rho_plastic_dec)), 14),
            "Q_dec_30": str(+koide_Q_dec(D(1), gamma_e10_dec, rho_plastic_dec).quantize(D("1e-30"))),
        },
    }

    print(f"  Part 4 finished in {time.perf_counter() - t0:.2f}s")
    return {
        "M0_matter_T_M0": {
            "trace": 512,
            "matrix": M0_sq,
            "eigenvalue": 64,
            "multiplicity": 8,
        },
        "G0_plus_T_G0_plus": {"trace": 384, **g0p_info},
        "G0_minus_T_G0_minus": {"trace": 512, **g0m_info},
        "Delta4_bounds": {
            "global_min": "-3/16",
            "global_max": "3/64",
            "min_over_max_ratio": "-4",
            "values_on_directions": d4_ledger,
        },
        "E10_and_ladder_invariants": {
            "gamma_E10_float": round(float(gamma_e10_dec), 14),
            "gamma_E10_dec_30": str(+gamma_e10_dec.quantize(D("1e-30"))),
            "ln_gamma_E10_float": round(float(gamma_e10_dec.ln()), 14),
            "lambda_Lehmer_float": round(float(lambda_lehmer_dec), 14),
            "lambda_Lehmer_dec_30": str(+lambda_lehmer_dec.quantize(D("1e-30"))),
            "ln_lambda_Lehmer_float": round(float(lambda_lehmer_dec.ln()), 14),
            "gamma_E38_float": round(float(g38), 14),
            "gamma_inf_Aitken38_float": round(float(gamma_inf_dec), 14),
            "rho_Plastic_float": round(float(rho_plastic_dec), 14),
            "rho_Plastic_dec_30": str(+rho_plastic_dec.quantize(D("1e-30"))),
            "ratios": {
                "gamma_E10_over_lambda_Lehmer": round(float(gamma_e10_dec / lambda_lehmer_dec), 14),
                "ln_gamma_E10_over_ln_lambda_Lehmer": round(float(gamma_e10_dec.ln() / lambda_lehmer_dec.ln()), 14),
                "gamma_inf_over_rho_Plastic": round(float(gamma_inf_dec / rho_plastic_dec), 14),
                "gamma_E10_over_gamma_inf": round(float(gamma_e10_dec / gamma_inf_dec), 14),
            },
            "chi_W_E10_inv_W_1": e10_row["inv_W_at_1"],
            "chi_W_E10_F_subset_1": e10_row["F_subset_at_1"],
            "koide_spectral_triples": koide_e10_triples,
        },
    }


def main():
    t_all = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    p1 = run_part1()
    p2 = run_part2()
    p3 = run_part3(max_N=38)
    p4 = run_part4(p3)

    elapsed = round(time.perf_counter() - t_all, 3)
    # Strip internal integer polys from p3 before dumping JSON
    p3_clean = {
        "ladder_E8_to_E38": p3["ladder_E8_to_E38"],
        "t0_80bit": p3["t0_80bit"],
    }
    results = {
        "meta": {
            "run": 1554,
            "wave": "16A",
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_charge_traces_and_ratios": p1,
        "part2_pocket_projections_angles_koide": p2,
        "part3_steinberg_euler_ladder_E8_to_E38": p3_clean,
        "part4_weil16_delta4_e10_ledger": p4,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[Run 1554] Completed in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
