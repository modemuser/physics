"""Run 1551: Wave 15B -- E10 Census to M^2 = 160 (E_{22} Entry & CRY-333 Descent Criterion),
E11 Rank-10 Siegel-Vinberg Saturation for m = 1..12, and
E12 Rank-11 Orthogonal Lattice & K_{12}^+ Orbit Weights for m = 1..8.

Clean crystal only (tower/e8.py, tower/stack.py, plus exact helpers from
sims/run1525/run.py, sims/run1528/run.py, sims/run1537/run.py,
sims/run1540/run.py, sims/run1544/run.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled approximate summary values).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1525.run import (  # noqa: E402
    adj_list_N,
    cartan_N,
    invert_matrix_exact,
    is_real_root_fast,
    lift_to_EN,
    pair_N,
    pairing_vec_N,
    partitions_for_qA,
    qA_form,
    sigma_k,
    stabilizer_info_N,
    trace_real_root_descent,
)
from sims.run1528.run import billiard_reduce, build_adj10  # noqa: E402
from sims.run1537.run import enumerate_K10_orbits_fast  # noqa: E402
from sims.run1540.run import (  # noqa: E402
    dynkin_isomorphisms,
    format_w_expansion,
    kernel_basis_int,
    kernel_basis_row,
    lattice_isometries_2d,
    mat_mul_F,
    prime_factorization,
)
from sims.run1544.run import (  # noqa: E402
    L5_over_pi5_sqrt_f,
    are_10d_isometric,
    enumerate_E11_positive_cone,
    enumerate_vectors_of_norm,
    exact_fund_disc,
    find_simple_roots,
    jordan_at_2,
    jordan_odd_p_clean,
    kronecker_symbol,
    lattice_isometries_general,
    snf_exact,
)


# ---------------------------------------------------------------------------
# Fast integer-accelerated E_{11} L_v analysis & O^+(L_{E_{11}}) equivalence
# ---------------------------------------------------------------------------

def lcm_int(a, b):
    return abs(a * b) // math.gcd(a, b)


def analyze_EN_Lv_fast(CN, entry, m, expected_det_factor):
    """Exact rank-(N-1) lattice analysis of L_v = v^perp cap L_{E_N} for primitive v."""
    dim_amb = len(CN)
    rk_L = dim_amb - 1
    y = entry["y"]
    assert entry["gcd"] == 1
    p = [sum(CN[i][j] * y[j] for j in range(dim_amb)) for i in range(dim_amb)]
    B, u_vec, div_chk = kernel_basis_row(p)
    assert div_chk == entry["div_v"]
    G = [
        [sum(B[a][i] * CN[i][j] * B[b][j] for i in range(dim_amb) for j in range(dim_amb)) for b in range(rk_L)]
        for a in range(rk_L)
    ]
    det_G = int(e8.det(G))
    expected_det = (expected_det_factor * 2 * m) // (div_chk * div_chk)
    assert det_G == expected_det

    roots = enumerate_vectors_of_norm(G, [2])[2]
    S_R = find_simple_roots(G, roots)
    rkR = len(S_R)
    rkM = rk_L - rkR
    subC_R = [
        [sum(S_R[a][i] * G[i][j] * S_R[b][j] for i in range(rk_L) for j in range(rk_L)) for b in range(rkR)]
        for a in range(rkR)
    ]
    st_R = stabilizer_info_N(subC_R, list(range(rkR)), verify_small_bfs=False)
    assert st_R["is_finite"] and st_R["root_count"] == len(roots)

    if rkR > 0:
        RG = [[sum(S_R[r][k] * G[k][c] for k in range(rk_L)) for c in range(rk_L)] for r in range(rkR)]
        M_basis = kernel_basis_int(RG)
    else:
        M_basis = [[1 if i == j else 0 for j in range(rk_L)] for i in range(rk_L)]
    assert len(M_basis) == rkM

    GM = [
        [sum(M_basis[a][i] * G[i][j] * M_basis[b][j] for i in range(rk_L) for j in range(rk_L)) for b in range(rkM)]
        for a in range(rkM)
    ]
    det_M = int(e8.det(GM)) if rkM > 0 else 1

    Q_cols_int = [
        [int(S_R[j][i]) for j in range(rkR)] + [int(M_basis[j][i]) for j in range(rkM)]
        for i in range(rk_L)
    ]
    Q_cols_F = [[F(x) for x in row] for row in Q_cols_int]
    Q_inv_F, _ = invert_matrix_exact(Q_cols_F)

    D_Q = 1
    for r in range(rk_L):
        for c in range(rk_L):
            D_Q = lcm_int(D_Q, Q_inv_F[r][c].denominator)
    Q_inv_int = [[int(Q_inv_F[r][c] * D_Q) for c in range(rk_L)] for r in range(rk_L)]

    auts_R = dynkin_isomorphisms(subC_R, subC_R)
    auts_M = lattice_isometries_general(GM)

    _, D_diag, V_snf = snf_exact(G)
    V_inv_F, det_V = invert_matrix_exact(V_snf)
    assert abs(det_V) == 1
    V_inv = [[int(V_inv_F[i][j]) for j in range(rk_L)] for i in range(rk_L)]
    nz_idx = [j for j in range(rk_L) if D_diag[j] > 1]
    inv_factors = [D_diag[j] for j in nz_idx]
    gens_D = [[F(V_snf[i][j], D_diag[j]) for i in range(rk_L)] for j in nz_idx]
    q_gens = [sum(g[a] * G[a][b] * g[b] for a in range(rk_L) for b in range(rk_L)) % 2 for g in gens_D]

    def coords_in_D(vec_F):
        y_c = [sum(V_inv[r][c] * vec_F[c] for c in range(rk_L)) for r in range(rk_L)]
        out_c = []
        for idx in nz_idx:
            val = y_c[idx] * D_diag[idx]
            assert val.denominator == 1
            out_c.append(int(val) % D_diag[idx])
        return tuple(out_c)

    Ginv_F, _ = invert_matrix_exact(G)
    BCu = [sum(B[a][i] * CN[i][j] * u_vec[j] for i in range(dim_amb) for j in range(dim_amb)) for a in range(rk_L)]
    w_L = [sum(Ginv_F[a][b] * BCu[b] for b in range(rk_L)) for a in range(rk_L)]
    w_L_coords = coords_in_D(w_L)
    glue_order = (2 * m) // div_chk
    assert all((glue_order * w_L_coords[k]) % inv_factors[k] == 0 for k in range(len(nz_idx)))

    for r in S_R:
        for g in gens_D:
            ip = sum(r[a] * G[a][b] * g[b] for a in range(rk_L) for b in range(rk_L))
            assert ip.denominator == 1

    valid_cosets = 0
    sharp_cosets = 0
    glue_fix_cosets = 0
    im_actions = set()

    for perm in auts_R:
        B_top = [None] * rkR
        for j in range(rkR):
            B_top[perm[j]] = Q_inv_int[j]
        for matM in auts_M:
            B_bot = [
                [sum(matM[i][k] * Q_inv_int[rkR + k][c] for k in range(rkM)) for c in range(rk_L)]
                for i in range(rkM)
            ]
            B_mat = B_top + B_bot
            ok = True
            T_int = [[0] * rk_L for _ in range(rk_L)]
            for r in range(rk_L):
                qr = Q_cols_int[r]
                for c in range(rk_L):
                    s = sum(qr[k] * B_mat[k][c] for k in range(rk_L))
                    if s % D_Q != 0:
                        ok = False
                        break
                    T_int[r][c] = s // D_Q
                if not ok:
                    break
            if ok:
                valid_cosets += 1
                img_gens = tuple(
                    coords_in_D([sum(T_int[r][c] * g[c] for c in range(rk_L)) for r in range(rk_L)])
                    for g in gens_D
                )
                im_actions.add(img_gens)
                is_sharp = all(
                    img_gens[idx][k] == (1 if idx == k else 0)
                    for idx in range(len(nz_idx))
                    for k in range(len(nz_idx))
                )
                if is_sharp:
                    sharp_cosets += 1
                TwL = coords_in_D([sum(T_int[r][c] * w_L[c] for c in range(rk_L)) for r in range(rk_L)])
                if TwL == w_L_coords:
                    glue_fix_cosets += 1

    assert valid_cosets == len(im_actions) * sharp_cosets
    O_Lv_order = st_R["weyl_order"] * valid_cosets
    O_sharp_order = st_R["weyl_order"] * sharp_cosets
    Stab_Op_order = st_R["weyl_order"] * glue_fix_cosets
    assert O_sharp_order % entry["stab_order"] == 0
    assert Stab_Op_order % entry["stab_order"] == 0

    j2 = jordan_at_2(G)

    return {
        "orbit_id": entry["orbit_id"],
        "m": m,
        "M2": 2 * m,
        "k1": entry.get("k1", entry.get("k", [0])[0]),
        "v10_orbit": entry["v10_orbit"],
        "div_v": div_chk,
        "det_Lv": det_G,
        "W_J_dynkin": entry["dynkin"],
        "W_J_order": entry["stab_order"],
        "R_Lv_dynkin": st_R["dynkin_type"],
        "R_Lv_weyl_order": st_R["weyl_order"],
        "rkR": rkR,
        "rkM": rkM,
        "det_M": det_M,
        "D_inv_factors": inv_factors,
        "D_q_gens": [str(q) for q in q_gens],
        "w_L_coords": list(w_L_coords),
        "glue_order": glue_order,
        "O_Lv_order": O_Lv_order,
        "O_sharp_order": O_sharp_order,
        "Stab_Op_order": Stab_Op_order,
        "Im_O_D_order": len(im_actions),
        "glue_orbit_size": valid_cosets // glue_fix_cosets,
        "index_Osharp_over_WJ": O_sharp_order // entry["stab_order"],
        "index_StabOp_over_WJ": Stab_Op_order // entry["stab_order"],
        "jordan_2": {str(e): d for e, d in j2.items()},
        "_G": G,
        "_Q_cols": Q_cols_F,
        "_Q_inv": Q_inv_F,
        "_subC_R": subC_R,
        "_GM": GM,
        "_rkR": rkR,
        "_rkM": rkM,
        "_det_M": det_M,
        "_w_L": w_L,
        "_V_inv": V_inv,
        "_D_diag": D_diag,
        "_nz_idx": nz_idx,
    }


def are_10d_Op_equivalent(d1, d2):
    """Exact test: is there an isometry T: L_{v1} -> L_{v2} mapping w_{L1} -> w_{L2} mod L_{v2}?"""
    if not are_10d_isometric(d1, d2):
        return False
    if d1["div_v"] != d2["div_v"] or d1["Stab_Op_order"] != d2["Stab_Op_order"]:
        return False
    rkR, rkM = d1["_rkR"], d1["_rkM"]
    isos_R = dynkin_isomorphisms(d1["_subC_R"], d2["_subC_R"])
    if rkM == 0:
        isos_M = [[]]
    elif rkM == 1:
        isos_M = [[[1]], [[-1]]]
    else:
        GM1, GM2 = d1["_GM"], d2["_GM"]
        diag_norms = {GM1[i][i] for i in range(rkM)}
        by_norm = enumerate_vectors_of_norm(GM2, diag_norms)
        cols = [None] * rkM
        isos_M = []

        def bt(c):
            if c == rkM:
                isos_M.append([[cols[j][i] for j in range(rkM)] for i in range(rkM)])
                return
            nrm = GM1[c][c]
            for cand in by_norm[nrm]:
                ok = True
                for prev in range(c):
                    ip = sum(cand[a] * GM2[a][b] * cols[prev][b] for a in range(rkM) for b in range(rkM))
                    if ip != GM1[c][prev]:
                        ok = False
                        break
                if ok:
                    cols[c] = cand
                    bt(c + 1)

        bt(0)

    w1 = d1["_w_L"]
    V_inv2 = d2["_V_inv"]
    D_diag2 = d2["_D_diag"]
    nz2 = d2["_nz_idx"]
    w2_coords = tuple(d2["w_L_coords"])

    for perm in isos_R:
        for matM in isos_M:
            A_QM = [[F(0)] * 10 for _ in range(10)]
            for j in range(rkR):
                A_QM[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A_QM[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F(d2["_Q_cols"], mat_mul_F(A_QM, d1["_Q_inv"]))
            if all(T[r][c].denominator == 1 for r in range(10) for c in range(10)):
                Tw1 = [sum(T[r][c] * w1[c] for c in range(10)) for r in range(10)]
                y_c = [sum(V_inv2[r][c] * Tw1[c] for c in range(10)) for r in range(10)]
                coords = tuple(int(y_c[idx] * D_diag2[idx]) % D_diag2[idx] for idx in nz2)
                if coords == w2_coords:
                    return True
    return False


# ---------------------------------------------------------------------------
# Exact 2D & 10D Siegel-Minkowski mass and glue-group helpers
# ---------------------------------------------------------------------------

def B1_chi(D0):
    f_c = -D0
    return sum(kronecker_symbol(D0, a) * (F(a, f_c) - F(1, 2)) for a in range(1, f_c))


def exact_genus_2d_mass(mw):
    """Exact Siegel mass of the 2D even positive-definite genus of diag(2, 2*mw)."""
    G0 = [[2, 0], [0, 2 * mw]]
    j2_0 = jordan_at_2(G0)
    odds = [p for p, _ in prime_factorization(mw) if p != 2]
    jp_0 = {p: jordan_odd_p_clean(G0, p) for p in odds}
    det_target = 4 * mw
    mass = F(0)
    forms = []
    amax = math.isqrt((4 * mw) // 3) + 1
    for a in range(1, amax + 1):
        for b in range(0, a + 1):
            num = det_target + b * b
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            G = [[2 * a, b], [b, 2 * c]]
            if jordan_at_2(G) == j2_0 and all(jordan_odd_p_clean(G, p) == jp_0[p] for p in odds):
                aut = len(lattice_isometries_2d(G, G))
                forms.append({"G": G, "aut": aut})
                mass += F(1, aut)
    return mass, forms


def siegel_mass_10d_div1(mw, C_9, prod4_inv):
    """Exact 10D Siegel-Minkowski mass of genus(E_8 (+) diag(2, 2*mw)) using exact 2D genus mass."""
    G2d = [[2, 0], [0, 2 * mw]]
    mass_2d, forms_2d = exact_genus_2d_mass(mw)
    det2d = 4 * mw
    D0_2, _ = exact_fund_disc(-det2d)
    f2 = -D0_2
    b1_2 = B1_chi(D0_2)
    base_rat2 = 2 * abs(b1_2)
    sq_acc2 = F(1, f2)
    odd_corr2 = F(1)
    for p, _ in prime_factorization(det2d):
        if p == 2:
            continue
        jp = jordan_odd_p_clean(G2d, p)
        exps = sorted(jp.keys())
        prod_M = F(1) / (F(2) ** len(exps))
        cross_exp = sum(
            (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
            for i in range(len(exps))
            for j in range(i + 1, len(exps))
        )
        if cross_exp % 2 == 1:
            sq_acc2 *= p
            cross_exp -= 1
        two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
        std_p = F(1) / (1 - F(kronecker_symbol(D0_2, p), p))
        odd_corr2 *= two_mp / std_p
    j2_2 = jordan_at_2(G2d)
    exps2 = sorted(j2_2.keys())
    cross2_2 = sum(
        (exps2[j] - exps2[i]) * j2_2[exps2[i]]["rank"] * j2_2[exps2[j]]["rank"]
        for i in range(len(exps2))
        for j in range(i + 1, len(exps2))
    )
    if cross2_2 % 2 == 1:
        sq_acc2 *= 2
        cross2_2 -= 1
    sqrt_val2 = F(math.isqrt(sq_acc2.numerator), math.isqrt(sq_acc2.denominator))
    full_base2 = base_rat2 * odd_corr2 * sqrt_val2 * (F(2) ** (cross2_2 // 2))
    std2_2 = F(1) / (1 - F(kronecker_symbol(D0_2, 2), 2))
    pure2_2d = mass_2d / (full_base2 / std2_2)

    det10_m = 4 * mw
    D0_10, _ = exact_fund_disc(-det10_m)
    R5 = L5_over_pi5_sqrt_f(D0_10)
    base_10 = C_9 * 24 * R5
    sq_acc10 = F(-D0_10)
    G10 = [[0] * 10 for _ in range(10)]
    for i in range(8):
        for j in range(8):
            G10[i][j] = e8.CARTAN[i][j]
    G10[8][8] = 2
    G10[9][9] = 2 * mw
    odd_corr10 = F(1)
    for p, _ in prime_factorization(det10_m):
        if p == 2:
            continue
        jp = jordan_odd_p_clean(G10, p)
        exps = sorted(jp.keys())
        prod_M = F(1)
        for e_val in exps:
            rk = jp[e_val]["rank"]
            eps = jp[e_val]["legendre"]
            if rk % 2 == 1:
                sp = (rk - 1) // 2
                denom = F(2)
                for j in range(1, sp + 1):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
            else:
                sp = rk // 2
                eps_p = kronecker_symbol((-1) ** sp, p) * eps
                denom = F(2) * (1 - F(eps_p, p ** sp))
                for j in range(1, sp):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
        cross_exp = sum(
            (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
            for i in range(len(exps))
            for j in range(i + 1, len(exps))
        )
        if cross_exp % 2 == 1:
            sq_acc10 *= p
            cross_exp -= 1
        two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
        std_p = F(1)
        for j in range(1, 5):
            std_p /= (1 - F(1, p ** (2 * j)))
        std_p /= (1 - F(kronecker_symbol(D0_10, p), p ** 5))
        odd_corr10 *= two_mp / std_p

    j2_10 = jordan_at_2(G10)
    exps10 = sorted(j2_10.keys())
    cross2_10 = sum(
        (exps10[j] - exps10[i]) * j2_10[exps10[i]]["rank"] * j2_10[exps10[j]]["rank"]
        for i in range(len(exps10))
        for j in range(i + 1, len(exps10))
    )
    if cross2_10 % 2 == 1:
        sq_acc10 *= 2
        cross2_10 -= 1
    sqrt_val10 = F(math.isqrt(sq_acc10.numerator), math.isqrt(sq_acc10.denominator))
    std2_10 = prod4_inv / (1 - F(kronecker_symbol(D0_10, 2), 32))
    pure2_10 = prod4_inv * pure2_2d * F(1, 256)
    mass_10d = (base_10 / std2_10) * odd_corr10 * sqrt_val10 * (F(2) ** (cross2_10 // 2)) * pure2_10
    return mass_10d, len(forms_2d), mass_2d


def siegel_mass_10d_div2(mw, C_9):
    """Exact 10D Siegel-Minkowski mass of genus(E_8 (+) [[2,1],[1,(mw+1)/2]]) for mw == 3 (mod 4)."""
    assert mw % 4 == 3
    D0_10, _ = exact_fund_disc(-mw)
    R5 = L5_over_pi5_sqrt_f(D0_10)
    base_10 = C_9 * 24 * R5
    sq_acc10 = F(-D0_10)

    G10 = [[0] * 10 for _ in range(10)]
    for i in range(8):
        for j in range(8):
            G10[i][j] = e8.CARTAN[i][j]
    G10[8][8] = 2
    G10[8][9] = G10[9][8] = 1
    G10[9][9] = (mw + 1) // 2

    odd_corr10 = F(1)
    for p, _ in prime_factorization(mw):
        jp = jordan_odd_p_clean(G10, p)
        exps = sorted(jp.keys())
        prod_M = F(1)
        for e_val in exps:
            rk = jp[e_val]["rank"]
            eps = jp[e_val]["legendre"]
            if rk % 2 == 1:
                sp = (rk - 1) // 2
                denom = F(2)
                for j in range(1, sp + 1):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
            else:
                sp = rk // 2
                eps_p = kronecker_symbol((-1) ** sp, p) * eps
                denom = F(2) * (1 - F(eps_p, p ** sp))
                for j in range(1, sp):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
        cross_exp = sum(
            (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
            for i in range(len(exps))
            for j in range(i + 1, len(exps))
        )
        if cross_exp % 2 == 1:
            sq_acc10 *= p
            cross_exp -= 1
        two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
        std_p = F(1)
        for j in range(1, 5):
            std_p /= (1 - F(1, p ** (2 * j)))
        std_p /= (1 - F(kronecker_symbol(D0_10, p), p ** 5))
        odd_corr10 *= two_mp / std_p

    sqrt_val10 = F(math.isqrt(sq_acc10.numerator), math.isqrt(sq_acc10.denominator))
    return base_10 * odd_corr10 * sqrt_val10 * F(1, 1024)


def glue_choices_div1(mw):
    """Exact valid glue vectors w_L in D(E_8 (+) diag(2, 2*mw)) = (Z/2Z, 1/2) (+) (Z/2mZ, 1/(2m))."""
    mod2m = 2 * mw
    mod4m = 4 * mw
    valid = []
    for a in (0, 1):
        for b in range(mod2m):
            ord_b = mod2m // math.gcd(b, mod2m)
            ord_ab = (2 * ord_b) if (a == 1 and ord_b % 2 == 1) else ord_b
            if ord_ab != mod2m:
                continue
            if (mw * a * a + b * b - 1) % mod4m != 0:
                continue
            perp_nz = []
            for ap in (0, 1):
                for bp in range(mod2m):
                    if (ap, bp) == (0, 0):
                        continue
                    if (mw * a * ap + b * bp) % mod2m == 0:
                        is_mult = any((k * a) % 2 == ap and (k * b) % mod2m == bp for k in range(1, mod2m))
                        if not is_mult:
                            perp_nz.append((ap, bp))
            if len(perp_nz) == 1:
                nz_h = perp_nz[0]
                if (2 * nz_h[0]) % 2 == 0 and (2 * nz_h[1]) % mod2m == 0:
                    if (mw * nz_h[0] * nz_h[0] + nz_h[1] * nz_h[1] - mw) % mod4m == 0:
                        valid.append((a, b))
    return valid


def glue_choices_div2_prime(mw):
    """Valid glue vectors in D(L_v) = Z/mZ for odd prime mw in {3, 7, 11}."""
    assert mw in (3, 7, 11)
    return [k for k in range(1, mw) if (k * k - 1) % mw == 0]


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()

    C10 = stack.C10
    adj10 = build_adj10(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    WE8 = 696729600
    inv_WE8 = F(1, WE8)
    omega10_1 = F(1, 2 * WE8)
    inv_WE8A1A1 = F(1, 4 * WE8)

    # ==================================================================
    # PART 1: E10 census M^2 = 2..160 (m = 1..80), E_{22} entry, & CRY-333 criterion
    # ==================================================================
    print("[Part 1] Enumerating K_10 orbits & classifying M^2 = 2..160 (m = 1..80)...")
    t_p1 = time.perf_counter()

    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 160)
    total_1_70 = sum(len(orbits_by_m2[m2]) for m2 in range(2, 141, 2))
    assert total_1_70 == 1429

    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    euler_prim_all_match = True
    census_table = []
    raw_drops = []
    omega_drops = []
    omega_prim_drops = []
    v10_to_orbit_id = {}

    for m2 in range(2, 161, 2):
        mw = m2 // 2
        olist = orbits_by_m2[m2]
        omega = F(0)
        omega_prim = F(0)
        min_stab = None
        min_stab_id = None
        min_stab_ade = None
        for e in olist:
            assert -pair_N(C10, e["v10"], e["v10"]) == m2
            v10_to_orbit_id[e["v10"]] = e["orbit_id"]
            zkey = tuple(i for i in range(10) if e["a"][i] == 0)
            if zkey not in stab_cache_10:
                st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=False)
                if st["is_finite"] and st["weyl_order"] <= 720 and zkey:
                    st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=True)
                stab_cache_10[zkey] = st
            st = stab_cache_10[zkey]
            assert st["is_finite"]
            w_inv = F(1, st["weyl_order"])
            omega += w_inv
            if e["gcd"] == 1:
                omega_prim += w_inv
            if min_stab is None or st["weyl_order"] < min_stab:
                min_stab = st["weyl_order"]
                min_stab_id = e["orbit_id"]
                min_stab_ade = st["dynkin_type"]
            e["stab_order"] = st["weyl_order"]
            e["ade"] = st["dynkin_type"]

        omega_by_m[mw] = omega
        omega_prim_by_m[mw] = omega_prim
        decomp = sum(omega_prim_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0)
        assert omega == decomp

        if mw > 1:
            if omega <= omega_by_m[mw - 1]:
                omega_drops.append({
                    "m": mw, "M2": m2,
                    "prev_ratio": int(omega_by_m[mw - 1] / omega10_1),
                    "cur_ratio": int(omega / omega10_1),
                })
            if omega_prim <= omega_prim_by_m[mw - 1]:
                omega_prim_drops.append({
                    "m": mw, "M2": m2,
                    "prev_ratio": int(omega_prim_by_m[mw - 1] / omega10_1),
                    "cur_ratio": int(omega_prim / omega10_1),
                })
            if len(olist) < len(orbits_by_m2[m2 - 2]):
                raw_drops.append({"m": mw, "M2": m2, "prev": len(orbits_by_m2[m2 - 2]), "cur": len(olist)})

        ratio = omega / omega_by_m[1]
        s4 = sigma_k(mw, 4)
        if ratio != s4:
            sigma4_all_match = False

        pf = prime_factorization(mw)
        euler_prim = F(mw ** 4)
        for p, _ in pf:
            euler_prim *= F(p ** 4 + 1, p ** 4)
        assert euler_prim.denominator == 1
        prim_ratio = omega_prim / omega_by_m[1]
        if prim_ratio != euler_prim:
            euler_prim_all_match = False

        census_table.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(olist),
            "prim_orbits": sum(1 for e in olist if e["gcd"] == 1),
            "omega_over_omega1": int(ratio),
            "sigma_4": s4,
            "matches_sigma_4": (ratio == s4),
            "omega_prim_over_omega1": int(prim_ratio),
            "euler_prim": int(euler_prim),
            "min_stab": min_stab,
            "min_stab_orbit": min_stab_id,
            "min_stab_ade": min_stab_ade,
        })

    assert omega_by_m[1] == omega10_1
    assert sigma4_all_match and euler_prim_all_match

    min_stab_global_1_80 = min(census_table, key=lambda r: (r["min_stab"], r["m"]))
    min_stab_71_80 = min(census_table[70:], key=lambda r: (r["min_stab"], r["m"]))

    # Partition Cutoff real-root test for ALL m = 1..80 (M^2 = 2..160, qA <= 162 => max_s == 12, E_{11}..E_{22})
    parts_162 = partitions_for_qA(162)
    max_s_162 = max(len(k) for plist in parts_162.values() for _, k in plist)
    assert max_s_162 == 12
    C_ext = {N: cartan_N(N) for N in range(11, 11 + max_s_162)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 11 + max_s_162)}

    taxonomy_1_80 = Counter()
    taxonomy_142_160 = Counter()
    m_web_class_71_80 = []
    entering_142_160 = []
    e21_new_entering = []
    e22_entering = []
    exceptional_1_80 = []
    orbit_status = {}
    max_N_min_all = 0
    max_N_any_witness = 0

    for m2 in range(2, 161, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_162.get(q_target, [])
        min_k1 = min((k[0] for _, k in ptails), default=None)
        ent_cnt = 0
        for e in orbits_by_m2[m2]:
            v10 = e["v10"]
            umin = e["u_min"]
            witnesses = []
            for d_part, k_tail in ptails:
                if k_tail[0] > umin:
                    continue
                N = 10 + len(k_tail)
                cN = lift_to_EN(v10, k_tail)
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=False):
                    assert pair_N(C_ext[N], cN, cN) == 2
                    tr = trace_real_root_descent(C_ext[N], cN, max_steps=600) if N >= 21 else None
                    if tr is not None:
                        assert tr["status"] == "simple_root", (e["orbit_id"], N, tr["status"])
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
                        "cN": list(cN) if N >= 21 else None,
                        "descent_steps": len(tr["steps"]) if tr is not None else None,
                        "root_node": tr["root_node"] if tr is not None else None,
                    })
            enters = len(witnesses) > 0
            if enters:
                ent_cnt += 1
                cause = "enters"
                n_min = witnesses[0]["N"]
                n_max = max(w["N"] for w in witnesses)
                if n_min > max_N_min_all:
                    max_N_min_all = n_min
                if n_max > max_N_any_witness:
                    max_N_any_witness = n_max
                if any(w["N"] == 22 for w in witnesses):
                    e22_entering.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "v10": list(v10),
                        "L": e["L"],
                        "f": e["f"],
                        "h_x": e["h_x"],
                        "gcd": e["gcd"],
                        "u_min": umin,
                        "stab_order": e["stab_order"],
                        "ade": e["ade"],
                        "N_min": n_min,
                        "witnesses": witnesses,
                    })
                if m2 >= 142 and any(w["N"] == 21 for w in witnesses):
                    e21_new_entering.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "v10": list(v10),
                        "L": e["L"],
                        "f": e["f"],
                        "h_x": e["h_x"],
                        "gcd": e["gcd"],
                        "u_min": umin,
                        "stab_order": e["stab_order"],
                        "ade": e["ade"],
                        "N_min": n_min,
                        "e21_witnesses": [w for w in witnesses if w["N"] == 21],
                    })
                if m2 >= 142:
                    entering_142_160.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "gcd": e["gcd"],
                        "N_min": n_min,
                        "N_max": n_max,
                        "witnesses": [{"N": w["N"], "d": w["d"], "k": w["k"]} for w in witnesses],
                    })
            elif not ptails:
                cause = "no_partition"
            elif e["L"] < min_k1:
                cause = "L_lt_min_k1"
            else:
                cause = "exceptional_descent_fail"
                exceptional_1_80.append({
                    "orbit_id": e["orbit_id"],
                    "M2": m2,
                    "m_web": mw,
                    "a": list(e["a"]),
                    "w_expansion": format_w_expansion(e["a"]),
                    "v10": list(v10),
                    "L": e["L"],
                    "f": e["f"],
                    "h_x": e["h_x"],
                    "gcd": e["gcd"],
                    "u_min": umin,
                    "min_k1": min_k1,
                    "ptails_count": len(ptails),
                })

            orbit_status[e["orbit_id"]] = cause
            taxonomy_1_80[cause] += 1
            if m2 >= 142:
                taxonomy_142_160[cause] += 1

        if m2 >= 142:
            m_web_class_71_80.append({
                "m_web": mw,
                "M2": m2,
                "total": len(orbits_by_m2[m2]),
                "entering": ent_cnt,
                "locked": len(orbits_by_m2[m2]) - ent_cnt,
                "min_k1": min_k1,
                "partition_count": len(ptails),
            })

    orbit_lookup = {e["orbit_id"]: e for m2 in range(2, 161, 2) for e in orbits_by_m2[m2]}
    exceptional_traces_142_160 = []
    mechanism_counts_all = Counter()
    mechanism_counts_142_160 = Counter()
    mech3_subtypes_all = Counter()
    mech3_subtypes_142_160 = Counter()
    fourth_mechanism_cases = []

    for ex in exceptional_1_80:
        oid = ex["orbit_id"]
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = ex["M2"]
        ptails = parts_162.get(m2 + 2, [])
        tail_records = []
        for d_part, k_tail in ptails:
            if k_tail[0] > e["u_min"]:
                tail_records.append({"d": list(d_part), "k": list(k_tail), "skipped_u_min": True})
                continue
            N = 10 + len(k_tail)
            cN = lift_to_EN(v10, k_tail)
            tr = trace_real_root_descent(C_ext[N], cN, max_steps=350)
            assert tr["status"] != "simple_root"
            st1 = tr["steps"][0] if tr["steps"] else None
            assert st1 is not None

            target_id = None
            target_cause = None
            g1 = None
            k_after_1 = st1["k_tail"]
            d1_prime = e["L"] - k_tail[0]
            d2 = d_part[1] if len(d_part) >= 2 else None

            if st1["node"] != 11:
                mech = f"fourth_step1_node_{st1['node']}"
            else:
                y10_step1 = tuple(st1["y10"])
                nrm1 = st1["nrm_y10"]
                if nrm1 == 0:
                    g1 = 0
                    for c in y10_step1:
                        g1 = math.gcd(g1, abs(c))
                    target_id = f"{g1}*DELTA10"
                    mech = "mech1_null_wall_gcd_ge_2" if g1 >= 2 else "fourth_null_wall_gcd_1"
                else:
                    assert nrm1 < 0
                    r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                    v0_y1 = r_e10["v0"]
                    target_id = v10_to_orbit_id.get(v0_y1, f"unknown_m2={-nrm1}")
                    target_cause = orbit_status.get(target_id, "unknown")
                    if target_cause in ("no_partition", "L_lt_min_k1", "exceptional_descent_fail"):
                        mech = "mech2_drops_to_locked_orbit"
                    elif target_cause == "enters":
                        if d2 is not None and d1_prime < d2:
                            mech = "mech3_unified_d1prime_lt_d2"
                            if d1_prime < 0:
                                sub = "strict_k2_gt_k1"
                            elif d1_prime == 0:
                                sub = "flat_head_k2_eq_k1"
                            else:
                                sub = "positive_d1prime_lt_d2"
                            mech3_subtypes_all[sub] += 1
                            if m2 >= 142:
                                mech3_subtypes_142_160[sub] += 1
                        else:
                            mech = "fourth_drops_to_entering_valid_d1prime"
                    else:
                        mech = f"fourth_unknown_target_{target_cause}"

            mechanism_counts_all[mech] += 1
            if m2 >= 142:
                mechanism_counts_142_160[mech] += 1
            if mech.startswith("fourth_"):
                fourth_mechanism_cases.append({
                    "orbit_id": oid, "M2": m2, "L": e["L"],
                    "d": list(d_part), "k": list(k_tail),
                    "d1_prime": d1_prime, "d2": d2, "mech": mech,
                })

            tail_records.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "d1_prime": d1_prime,
                "d2": d2,
                "step1_node": st1["node"],
                "p11_init": st1["pair"],
                "nrm_y10_step1": st1["nrm_y10"],
                "gcd_y10_step1": g1,
                "k_after_1": list(k_after_1),
                "y10_step1_K10_orbit": target_id,
                "y10_step1_orbit_status": target_cause,
                "fail_status": tr["status"],
                "fail_node": tr.get("fail_node"),
                "num_steps": len(tr["steps"]),
                "mechanism": mech,
            })

        if m2 >= 142:
            exceptional_traces_142_160.append({
                "orbit_id": oid,
                "M2": m2,
                "m_web": m2 // 2,
                "a": list(e["a"]),
                "w_expansion": ex["w_expansion"],
                "L": e["L"],
                "f": e["f"],
                "gcd": e["gcd"],
                "u_min": e["u_min"],
                "tails": tail_records,
            })

    t_p1_elapsed = round(time.perf_counter() - t_p1, 4)
    print(f"  Part 1 done in {t_p1_elapsed:.3f}s. Orbits(1..80)={len(orbit_status)}, "
          f"Orbits(71..80)={sum(len(orbits_by_m2[m2]) for m2 in range(142, 161, 2))}, "
          f"e22_cnt={len(e22_entering)}, fourth={len(fourth_mechanism_cases)}")

    # ==================================================================
    # PART 2: E11 positive-cone y >= 0 vs 10D Siegel-Vinberg saturation (m = 1..12)
    # ==================================================================
    print("[Part 2] Running E11 (det=-2) positive-cone & 10D Siegel-Vinberg saturation for m = 1..12...")
    t_p2 = time.perf_counter()

    C11 = cartan_N(11)
    C11_inv_F, det11 = invert_matrix_exact(C11)
    assert det11 == F(-2)
    W11 = [[-C11_inv_F[i][j] for j in range(11)] for i in range(11)]

    e11_by_m2 = enumerate_E11_positive_cone(orbits_by_m2, C11, W11, max_m=12)
    assert sum(len(v) for v in e11_by_m2.values()) == 110

    gam_rat_9 = F(12 * 1 * 3 * 15 * 105, 1024)
    B_bern = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30)}
    zeta_rat_4 = F(1)
    for j in range(1, 5):
        zeta_rat_4 *= F(2 ** (2 * j - 1)) * abs(B_bern[2 * j]) / math.factorial(2 * j)
    C_9 = 2 * gam_rat_9 * zeta_rat_4
    assert C_9 == F(16, WE8)
    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))

    lv_by_m = {}
    for mw in range(1, 13):
        m2 = 2 * mw
        ents = e11_by_m2[m2]
        prim_list = []
        nonprim_list = []
        for e in ents:
            if e["gcd"] == 1:
                prim_list.append(analyze_EN_Lv_fast(C11, e, mw, expected_det_factor=2))
            else:
                nonprim_list.append({
                    "orbit_id": e["orbit_id"],
                    "gcd": e["gcd"],
                    "div_v": e["div_v"],
                    "k1": e["k1"],
                    "W_J_dynkin": e["dynkin"],
                    "W_J_order": e["stab_order"],
                })
        iso_classes_div1 = []
        iso_classes_div2 = []
        for pa in prim_list:
            target_lst = iso_classes_div1 if pa["div_v"] == 1 else iso_classes_div2
            placed = False
            for cls in target_lst:
                if are_10d_isometric(pa, cls["rep"]):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                target_lst.append({"rep": pa, "orbits": [pa]})

        # Exact O^+(L_{E11}) deduplication check across ALL pairs in same 10D class
        distinct_Op_prim = []
        for pa in prim_list:
            assert not any(are_10d_Op_equivalent(pa, ex_pa) for ex_pa in distinct_Op_prim), (
                f"Duplicate O^+ orbit found in y >= 0 at m={mw}: {pa['orbit_id']}"
            )
            distinct_Op_prim.append(pa)

        lv_by_m[mw] = {
            "prim": prim_list,
            "nonprim": nonprim_list,
            "iso_classes_div1": iso_classes_div1,
            "iso_classes_div2": iso_classes_div2,
        }

    omega_E11_plus_by_m = {}
    omega_Op_prim_by_m = {}
    omega_Op_total_by_m = {}
    op_prim_count_by_m = {}
    op_total_count_by_m = {}
    e11_saturation_table = []

    for mw in range(1, 13):
        m2 = 2 * mw
        ents = e11_by_m2[m2]
        info = lv_by_m[mw]

        k0_ents = [e for e in ents if e["k1"] == 0]
        kpos_ents = [e for e in ents if e["k1"] > 0]
        om_WJ_k0 = sum((F(1, e["stab_order"]) for e in k0_ents), F(0))
        om_WJ_kpos = sum((F(1, e["stab_order"]) for e in kpos_ents), F(0))
        om_WJ_total = om_WJ_k0 + om_WJ_kpos
        omega_E11_plus_by_m[mw] = om_WJ_total
        assert om_WJ_k0 / omega10_1 == sigma_k(mw, 4)

        mass_div1, h_2d, mass_2d = siegel_mass_10d_div1(mw, C_9, prod4_inv)
        valid_glue_div1 = glue_choices_div1(mw)
        O_D_div1 = len(valid_glue_div1)
        mass_Op_div1 = O_D_div1 * mass_div1

        if mw % 4 == 3:
            mass_div2 = siegel_mass_10d_div2(mw, C_9)
            valid_glue_div2 = glue_choices_div2_prime(mw)
            O_D_div2 = len(valid_glue_div2)
            mass_Op_div2 = O_D_div2 * mass_div2
        else:
            mass_div2 = F(0)
            O_D_div2 = 0
            mass_Op_div2 = F(0)

        seen_div1_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in info["iso_classes_div1"]), F(0))
        seen_div2_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in info["iso_classes_div2"]), F(0))
        assert seen_div1_mass == mass_div1, (mw, seen_div1_mass, mass_div1)
        assert seen_div2_mass == mass_div2, (mw, seen_div2_mass, mass_div2)

        om_Op_prim_seen = sum((F(1, p["Stab_Op_order"]) for p in info["prim"]), F(0))
        exact_Op_prim_mass = mass_Op_div1 + mass_Op_div2
        assert om_Op_prim_seen == exact_Op_prim_mass

        # Index [Stab_Op : W_J] check
        for p in info["prim"]:
            if p["k1"] == 0:
                assert p["index_StabOp_over_WJ"] == 2
            else:
                assert p["index_StabOp_over_WJ"] == 1
                assert sorted(p["R_Lv_dynkin"].split(" + ")) == sorted(p["W_J_dynkin"].split(" + "))

        omega_Op_prim_by_m[mw] = om_Op_prim_seen
        om_Op_tot = sum((omega_Op_prim_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))
        omega_Op_total_by_m[mw] = om_Op_tot

        op_prim_cnt = len(info["prim"])
        op_prim_count_by_m[mw] = op_prim_cnt
        op_tot_cnt = sum(op_prim_count_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0)
        op_total_count_by_m[mw] = op_tot_cnt
        assert op_tot_cnt == len(ents)  # Since y >= 0 hits 100% of O^+ orbits with no duplicates!

        excess_over_E10 = (om_WJ_total - om_Op_tot) / omega10_1
        assert excess_over_E10 == F(sigma_k(mw, 4), 2)

        by_k1_counts = dict(sorted(Counter(e["k1"] for e in ents).items()))
        e11_saturation_table.append({
            "m": mw,
            "M2": m2,
            "k11_y_ge_0_total": len(ents),
            "k11_y_ge_0_k0": len(k0_ents),
            "k11_y_ge_0_kpos": len(kpos_ents),
            "k11_by_k1": {str(k): v for k, v in by_k1_counts.items()},
            "prim_orbits_y_ge_0": len(info["prim"]),
            "nonprim_orbits_y_ge_0": len(info["nonprim"]),
            "signed_Op_prim_orbits": op_prim_cnt,
            "signed_Op_total_orbits": op_tot_cnt,
            "div1_classes": len(info["iso_classes_div1"]),
            "div2_classes": len(info["iso_classes_div2"]),
            "h_2d_genus": h_2d,
            "mass_2d_genus": str(mass_2d),
            "O_D_div1": O_D_div1,
            "O_D_div2": O_D_div2,
            "div1_siegel_mass_times_WE8": str(mass_div1 * WE8),
            "div2_siegel_mass_times_WE8": str(mass_div2 * WE8),
            "saturated_100pct": True,
            "omega_E11_plus_exact": str(om_WJ_total),
            "omega_E11_plus_over_E11_1": str(om_WJ_total / omega_E11_plus_by_m[1]),
            "omega_E11_plus_over_E10_1": str(om_WJ_total / omega10_1),
            "omega_10D_prim_over_E10_1": str(om_Op_prim_seen / omega10_1),
            "omega_10D_tot_over_E10_1": str(om_Op_tot / omega10_1),
            "omega_10D_tot_over_10D_1": str(om_Op_tot / omega_Op_total_by_m[1]),
            "omega_10D_prim_over_m45_approx": round(float(om_Op_prim_seen / omega10_1) / (mw ** 4.5), 6),
            "excess_E11_plus_minus_10D_over_E10_1": str(excess_over_E10),
            "orbits_prim": [
                {k: v for k, v in d.items() if not k.startswith("_")}
                for d in info["prim"]
            ],
            "orbits_nonprim": info["nonprim"],
        })

    t_p2_elapsed = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 done in {t_p2_elapsed:.3f}s. All m=1..12 100% saturated! "
          f"(2D h_2D=2 at m=11, total E11 prim analyzed={sum(len(lv_by_m[m]['prim']) for m in range(1, 13))})")

    # ==================================================================
    # PART 3: E12 rank-11 orthogonal lattice L_{E12} and K_{12}^+ weights (m = 1..8)
    # ==================================================================
    print("[Part 3] Analyzing E12 (det=-3) orthogonal splitting & K_{12}^+ orbits for m = 1..8...")
    t_p3 = time.perf_counter()

    C12 = cartan_N(12)
    C12_inv_F, det12 = invert_matrix_exact(C12)
    assert det12 == F(-3)
    W12 = [[-C12_inv_F[i][j] for j in range(12)] for i in range(12)]
    assert all((3 * W12[i][j]).denominator == 1 for i in range(12) for j in range(12))

    # Orthogonal complement of E_10 inside L_{E_12}
    E10_rows = [C12[i] for i in range(10)]
    orth_basis = kernel_basis_int(E10_rows)
    assert len(orth_basis) == 2
    r11_12 = tuple(-stack.DELTA10[i] for i in range(10)) + (1, 0)
    r12_12 = tuple(0 for _ in range(11)) + (1,)
    assert [list(r11_12), list(r12_12)] == orth_basis
    G_orth = [
        [sum(orth_basis[a][i] * C12[i][j] * orth_basis[b][j] for i in range(12) for j in range(12)) for b in range(2)]
        for a in range(2)
    ]
    assert G_orth == [[2, -1], [-1, 2]]
    assert int(e8.det(G_orth)) == 3

    # Verify spacelike norms of w_11, w_12 and infinite t-family in K_{12} (y_{11}, y_{12} <= 0) at m = 1
    w11_12 = tuple(W12[r][10] for r in range(12))
    w12_12 = tuple(W12[r][11] for r in range(12))
    w11_sq = sum(w11_12[i] * C12[i][j] * w11_12[j] for i in range(12) for j in range(12))
    w12_sq = sum(w12_12[i] * C12[i][j] * w12_12[j] for i in range(12) for j in range(12))
    assert w11_sq == F(2, 3) and w12_sq == F(2, 3)

    inf_e12_m1_sample = []
    for t_val in range(0, 6):
        b = t_val * t_val
        y10_t = tuple((2 + b) * stack.DELTA10[r] + (1 if r == 9 else 0) for r in range(10))
        y12_t = tuple(y10_t[r] + t_val * stack.DELTA10[r] for r in range(10)) + (-t_val, -t_val)
        pvec = pairing_vec_N(C12, y12_t)
        a12_t = [-p for p in pvec]
        assert all(ai >= 0 for ai in a12_t)
        assert -pair_N(C12, y12_t, y12_t) == 2
        inf_e12_m1_sample.append({"t": t_val, "a": a12_t, "y": list(y12_t)})

    # Enumerate ALL K_{12}^+ (y >= 0 <=> k1 >= 2*k2 >= 0, 2*k1 - k2 <= L10) orbits for m = 1..8 (M^2 = 2..16)
    valid_k12 = []
    for k1 in range(0, 6):
        for k2 in range(0, k1 // 2 + 1):
            q = qA_form((k1, k2))
            if q <= 32:
                valid_k12.append((k1, k2, q))

    stab_cache_12 = {}
    e12_by_m2 = {2 * mw: [] for mw in range(1, 9)}
    for k1, k2, q in valid_k12:
        for m2_12 in range(2, 17, 2):
            m2_10 = m2_12 + q
            if m2_10 > 48:
                continue
            for e in orbits_by_m2[m2_10]:
                if 2 * k1 - k2 > e["L"]:
                    continue
                v10 = e["v10"]
                y12 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2)
                assert all(c >= 0 for c in y12)
                pvec = pairing_vec_N(C12, y12)
                a12 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a12)
                assert -pair_N(C12, y12, y12) == m2_12
                for r in range(12):
                    assert F(y12[r]) == sum(W12[r][c] * a12[c] for c in range(12))
                g = 0
                for c in y12:
                    g = math.gcd(g, abs(c))
                div_v = 0
                for c in a12:
                    div_v = math.gcd(div_v, abs(c))
                zkey = tuple(i for i in range(12) if a12[i] == 0)
                if zkey not in stab_cache_12:
                    stab_cache_12[zkey] = stabilizer_info_N(C12, list(zkey), verify_small_bfs=False)
                st = stab_cache_12[zkey]
                assert st["is_finite"]
                e12_by_m2[m2_12].append({
                    "a": list(a12),
                    "w_expansion": format_w_expansion(a12),
                    "y": list(y12),
                    "k": [k1, k2],
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "div_v": div_v,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })

    for m2_12, ents in e12_by_m2.items():
        ents.sort(key=lambda d: (d["k"][0], d["k"][1], d["v10_orbit"], d["a"]))
        assert len({tuple(d["a"]) for d in ents}) == len(ents)
        for idx, d in enumerate(ents):
            d["orbit_id"] = f"E12_M{m2_12}_{idx + 1}"

    assert sum(len(e12_by_m2[2 * mw]) for mw in range(1, 8)) == 51  # cross-check Run 1537

    omega12_by_m = {}
    for mw in range(1, 9):
        omega12_by_m[mw] = sum((F(1, e["stab_order"]) for e in e12_by_m2[2 * mw]), F(0))
    omega12_1 = omega12_by_m[1]
    assert omega12_1 / omega10_1 == F(5, 4)
    assert omega12_1 / inv_WE8A1A1 == F(5, 2)

    # 11D orthogonal lattice check on m = 1 and m = 6 (div=3)
    e12_11d_samples = []
    for target_m, target_id in [(1, "E12_M2_1"), (1, "E12_M2_2"), (6, "E12_M12_11")]:
        ent = next((e for e in e12_by_m2[2 * target_m] if e["orbit_id"] == target_id), None)
        if ent is not None and ent["gcd"] == 1:
            lv11 = analyze_EN_Lv_fast(C12, ent, target_m, expected_det_factor=3)
            e12_11d_samples.append({k: v for k, v in lv11.items() if not k.startswith("_")})

    e12_m1_8_table = []
    for mw in range(1, 9):
        ents = e12_by_m2[2 * mw]
        om_tot = omega12_by_m[mw]
        k0_ents = [e for e in ents if e["k"][0] == 0]
        kpos_ents = [e for e in ents if e["k"][0] > 0]
        kpos_k2_0 = [e for e in kpos_ents if e["k"][1] == 0]
        kpos_k2_pos = [e for e in kpos_ents if e["k"][1] > 0]

        om_k0 = sum((F(1, e["stab_order"]) for e in k0_ents), F(0))
        om_kpos = sum((F(1, e["stab_order"]) for e in kpos_ents), F(0))
        assert om_k0 / inv_WE8A1A1 == sigma_k(mw, 4)
        assert om_k0 / omega10_1 == F(sigma_k(mw, 4), 2)

        r_e12_1 = om_tot / omega12_1
        r_e10_1 = om_tot / omega10_1
        r_e8a1a1 = om_tot / inv_WE8A1A1
        r_e11_plus_1 = om_tot / omega_E11_plus_by_m[1]

        pf_denom_e12_1 = prime_factorization(r_e12_1.denominator) if r_e12_1.denominator > 1 else []
        pf_denom_e10_1 = prime_factorization(r_e10_1.denominator) if r_e10_1.denominator > 1 else []
        pf_denom_e8a1a1 = prime_factorization(r_e8a1a1.denominator) if r_e8a1a1.denominator > 1 else []

        # Identify which orbits have denominators not dividing 2*WE8 (for E10_1) or 4*WE8 (for E8A1A1)
        non_int_over_e10 = []
        for e in ents:
            w_e10 = F(1, e["stab_order"]) / omega10_1
            if w_e10.denominator != 1:
                non_int_over_e10.append({
                    "orbit_id": e["orbit_id"],
                    "k": e["k"],
                    "dynkin": e["dynkin"],
                    "div_v": e["div_v"],
                    "weight_over_E10_1": str(w_e10),
                })

        e12_m1_8_table.append({
            "m": mw,
            "M2": 2 * mw,
            "raw_orbits": len(ents),
            "prim_orbits": sum(1 for e in ents if e["gcd"] == 1),
            "k1_eq_0_count": len(k0_ents),
            "k1_gt_0_count": len(kpos_ents),
            "k1_gt_0_k2_eq_0_count": len(kpos_k2_0),
            "k1_gt_0_k2_gt_0_count": len(kpos_k2_pos),
            "omega_E12_exact": str(om_tot),
            "omega_E12_over_E12_1": str(r_e12_1),
            "omega_E12_over_E12_1_approx": round(float(r_e12_1), 6),
            "denom_pf_over_E12_1": pf_denom_e12_1,
            "omega_E12_over_E10_1": str(r_e10_1),
            "denom_pf_over_E10_1": pf_denom_e10_1,
            "omega_E12_over_WE8A1A1": str(r_e8a1a1),
            "denom_pf_over_WE8A1A1": pf_denom_e8a1a1,
            "omega_E12_over_E11_plus_1": str(r_e11_plus_1),
            "k0_over_E10_1": str(om_k0 / omega10_1),
            "kpos_over_E10_1": str(om_kpos / omega10_1),
            "E12_over_E10_ratio_to_sigma4": round(float(r_e10_1) / sigma_k(mw, 4), 6),
            "E12_over_E11_plus_m": round(float(om_tot / omega_E11_plus_by_m[mw]), 6),
            "non_int_over_E10_contributors": non_int_over_e10,
            "orbits": ents,
        })

    t_p3_elapsed = round(time.perf_counter() - t_p3, 4)
    total_elapsed = round(time.perf_counter() - t0, 4)
    print(f"  Part 3 done in {t_p3_elapsed:.3f}s. Total E12 orbits (m=1..8): {sum(len(v) for v in e12_by_m2.values())}")

    # ------------------------------------------------------------------
    # Print concise verified summary tables
    # ------------------------------------------------------------------
    print("\n=== PART 1: E10 m = 71..80 (M^2 = 142..160) ===")
    for r in census_table[70:]:
        print(f"  m={r['m']:2d} M^2={r['M2']:3d} raw={r['raw_orbits']:2d} prim={r['prim_orbits']:2d} "
              f"sigma4={r['sigma_4']} min_stab={r['min_stab']} ({r['min_stab_ade']})")
    print(f"  Global min |W_J| (1..80): {min_stab_global_1_80['min_stab']} at {min_stab_global_1_80['min_stab_orbit']} ({min_stab_global_1_80['min_stab_ade']})")
    print(f"  Min |W_J| (71..80): {min_stab_71_80['min_stab']} at {min_stab_71_80['min_stab_orbit']} ({min_stab_71_80['min_stab_ade']})")
    print(f"  Raw drops (1..80): {len(raw_drops)} (71..80: {[d for d in raw_drops if d['m']>=71]})")
    print(f"  Omega(m) drops (1..80): {omega_drops}")
    print(f"  Omega_prim(m) drops (1..80): {omega_prim_drops}")
    print(f"  Taxonomy (1..80): {dict(taxonomy_1_80)}")
    print(f"  Taxonomy (71..80): {dict(taxonomy_142_160)}")
    print(f"  Mechanisms (1..80): {dict(mechanism_counts_all)} | mech3 subtypes: {dict(mech3_subtypes_all)}")
    print(f"  Mechanisms (71..80): {dict(mechanism_counts_142_160)} | mech3 subtypes: {dict(mech3_subtypes_142_160)}")
    print(f"  E22 entering orbits ({len(e22_entering)}):")
    for eo in e22_entering:
        print(f"    {eo['orbit_id']} M^2={eo['M2']} (m={eo['m_web']}): {eo['w_expansion']} "
              f"L={eo['L']} f={eo['f']} h_x={eo['h_x']} |Stab|={eo['stab_order']} ({eo['ade']})")
        for w in eo["witnesses"]:
            print(f"      N={w['N']} d={w['d']} k={w['k']} steps={w['descent_steps']} root_node={w['root_node']}")

    print("\n=== PART 2: E11 y >= 0 vs 10D Siegel-Vinberg Saturation (m = 1..12) ===")
    for r in e11_saturation_table:
        print(f"  m={r['m']:2d} M^2={r['M2']:2d} tot={r['k11_y_ge_0_total']:2d} (k0={r['k11_y_ge_0_k0']}, k>0={r['k11_y_ge_0_kpos']}) "
              f"cls(d1,d2)=({r['div1_classes']},{r['div2_classes']}) |O_D|={r['O_D_div1']} "
              f"sat={r['saturated_100pct']} E11+/E11(1)={r['omega_E11_plus_over_E11_1']:11s} "
              f"10D/E10={r['omega_10D_tot_over_E10_1']:10s} 10D_prim/m^4.5={r['omega_10D_prim_over_m45_approx']:.5f}")

    print("\n=== PART 3: E12 Orth Lattice & K12+ Weights (m = 1..8) ===")
    print(f"  orth_basis={orth_basis}, G_orth={G_orth}, det={int(e8.det(G_orth))}")
    for r in e12_m1_8_table:
        print(f"  m={r['m']} M^2={r['M2']:2d} cnt={r['raw_orbits']:2d} (k0={r['k1_eq_0_count']}, k>0={r['k1_gt_0_count']} [k2=0:{r['k1_gt_0_k2_eq_0_count']},k2>0:{r['k1_gt_0_k2_gt_0_count']}]) "
              f"E12/E12(1)={r['omega_E12_over_E12_1']:12s} pf={r['denom_pf_over_E12_1']} "
              f"E12/E10={r['omega_E12_over_E10_1']:12s} E12/E11={r['E12_over_E11_plus_m']:.4f}")
    print(f"  11D L_v samples in E12: {e12_11d_samples}")
    print(f"\nTotal runtime: {total_elapsed:.3f}s")

    out = {
        "meta": {
            "run": 1551,
            "runtime_sec": total_elapsed,
            "part1_sec": t_p1_elapsed,
            "part2_sec": t_p2_elapsed,
            "part3_sec": t_p3_elapsed,
        },
        "part1": {
            "total_orbits_1_80": len(orbit_status),
            "total_orbits_71_80": sum(len(orbits_by_m2[m2]) for m2 in range(142, 161, 2)),
            "sigma4_all_match_1_80": sigma4_all_match,
            "euler_prim_all_match_1_80": euler_prim_all_match,
            "min_stab_global_1_80": min_stab_global_1_80,
            "min_stab_71_80": min_stab_71_80,
            "raw_drops_1_80": raw_drops,
            "omega_drops_1_80": omega_drops,
            "omega_prim_drops_1_80": omega_prim_drops,
            "census_71_80": census_table[70:],
            "census_summary_1_80": census_table,
            "taxonomy_1_80": dict(taxonomy_1_80),
            "taxonomy_142_160": dict(taxonomy_142_160),
            "m_web_class_71_80": m_web_class_71_80,
            "max_N_min_all": max_N_min_all,
            "max_N_any_witness": max_N_any_witness,
            "e22_entering": e22_entering,
            "e21_new_entering_142_160": e21_new_entering,
            "entering_142_160": entering_142_160,
            "exceptional_count_1_80": len(exceptional_1_80),
            "exceptional_count_142_160": len(exceptional_traces_142_160),
            "mechanism_counts_all_1_80": dict(mechanism_counts_all),
            "mechanism_counts_142_160": dict(mechanism_counts_142_160),
            "mech3_subtypes_all_1_80": dict(mech3_subtypes_all),
            "mech3_subtypes_142_160": dict(mech3_subtypes_142_160),
            "fourth_mechanism_cases": fourth_mechanism_cases,
            "exceptional_traces_142_160": exceptional_traces_142_160,
        },
        "part2": {
            "total_k11_y_ge_0_orbits_1_12": sum(len(v) for v in e11_by_m2.values()),
            "all_m1_12_saturated_100pct": all(r["saturated_100pct"] for r in e11_saturation_table),
            "e11_m1_to_12_saturation": e11_saturation_table,
        },
        "part3": {
            "det_C12": int(det12),
            "orth_E10_in_E12_basis": orth_basis,
            "orth_E10_in_E12_gram": G_orth,
            "orth_E10_in_E12_det": int(e8.det(G_orth)),
            "w11_norm": str(w11_sq),
            "w12_norm": str(w12_sq),
            "inf_m1_family_sample": inf_e12_m1_sample,
            "total_k12_y_ge_0_orbits_1_8": sum(len(v) for v in e12_by_m2.values()),
            "e12_11d_Lv_samples": e12_11d_samples,
            "e12_m1_to_8_table": e12_m1_8_table,
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
