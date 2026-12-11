"""Run 1540: First E_{20} Entering Orbit (M^2 = 102..120), E10 sigma_4(m) to m = 60 (M^2 = 120),
and Exact II_{9,1} Siegel-Vinberg Bridge for Omega(m) = sigma_4(m) / (2 * |W(E_8)|).

Clean crystal only (tower/e8.py, tower/stack.py, plus exact helpers from
sims/run1525/run.py, sims/run1528/run.py, and sims/run1537/run.py).
Pure Python 3.9 stdlib (exact integers and Fractions).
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
    partitions_for_qA,
    sigma_k,
    stabilizer_info_N,
    trace_real_root_descent,
)
from sims.run1528.run import billiard_reduce, build_adj10  # noqa: E402
from sims.run1537.run import enumerate_K10_orbits_fast  # noqa: E402


def format_w_expansion(a):
    terms = []
    for idx, coeff in enumerate(a):
        if coeff == 1:
            terms.append(f"w_{idx + 1}")
        elif coeff > 1:
            terms.append(f"{coeff}*w_{idx + 1}")
    return " + ".join(terms) if terms else "0"


def prime_factorization(n):
    out = []
    tmp = n
    p = 2
    while p * p <= tmp:
        if tmp % p == 0:
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            out.append((p, e))
        p += 1
    if tmp > 1:
        out.append((tmp, 1))
    return out


def o_q_elements(m):
    """Return all u in (Z / 2m Z)^* with u^2 == 1 (mod 4m)."""
    mod2m = 2 * m
    mod4m = 4 * m
    return [u for u in range(1, mod2m) if math.gcd(u, mod2m) == 1 and (u * u - 1) % mod4m == 0]


def kernel_basis_row(p):
    """Given integer vector p != 0 of length n, return (Z-basis of ker(p . x = 0), u with u . p = g, g > 0)."""
    n = len(p)
    rows = [[p[i]] + [1 if j == i else 0 for j in range(n)] for i in range(n)]
    while True:
        nz = [i for i in range(n) if rows[i][0] != 0]
        if len(nz) <= 1:
            break
        piv = min(nz, key=lambda i: abs(rows[i][0]))
        if rows[piv][0] < 0:
            rows[piv] = [-x for x in rows[piv]]
        pv = rows[piv][0]
        for i in nz:
            if i == piv:
                continue
            q = rows[i][0] // pv
            rows[i] = [rows[i][k] - q * rows[piv][k] for k in range(n + 1)]
    nz = [i for i in range(n) if rows[i][0] != 0]
    assert len(nz) == 1
    if rows[nz[0]][0] < 0:
        rows[nz[0]] = [-x for x in rows[nz[0]]]
    u = rows[nz[0]][1:]
    g = rows[nz[0]][0]
    basis = [rows[i][1:] for i in range(n) if rows[i][0] == 0]
    assert len(basis) == n - 1
    for b in basis:
        assert sum(b[k] * p[k] for k in range(n)) == 0
    assert sum(u[k] * p[k] for k in range(n)) == g
    return basis, u, g


def kernel_basis_int(A):
    """Return a Z-basis of {x in Z^n : A x = 0} for integer matrix A."""
    if not A:
        return []
    m = len(A)
    n = len(A[0])
    cur_basis = [[1 if j == i else 0 for j in range(n)] for i in range(n)]
    for r in range(m):
        p = [sum(A[r][c] * b[c] for c in range(n)) for b in cur_basis]
        if all(x == 0 for x in p):
            continue
        sub_b, _, _ = kernel_basis_row(p)
        cur_basis = [
            [sum(sb[k] * cur_basis[k][c] for k in range(len(cur_basis))) for c in range(n)]
            for sb in sub_b
        ]
    return cur_basis


def mat_mul_F(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][m] * B[m][j] for m in range(k)) for j in range(c)] for i in range(r)]


def dynkin_isomorphisms(subC1, subC2):
    """All graph isomorphisms phi: {0..k-1} -> {0..k-1} sending subC1 to subC2."""
    k = len(subC1)
    assert k == len(subC2)
    if k == 0:
        return [[]]
    degs1 = [sum(1 for j in range(k) if j != i and subC1[i][j] != 0) for i in range(k)]
    degs2 = [sum(1 for j in range(k) if j != i and subC2[i][j] != 0) for i in range(k)]
    used = [False] * k
    perm = [0] * k
    out = []

    def bt(pos):
        if pos == k:
            out.append(list(perm))
            return
        for cand in range(k):
            if used[cand] or degs2[cand] != degs1[pos]:
                continue
            if all(subC1[pos][prev] == subC2[cand][perm[prev]] for prev in range(pos)):
                used[cand] = True
                perm[pos] = cand
                bt(pos + 1)
                used[cand] = False

    bt(0)
    return out


def lattice_isometries_2d(G1, G2):
    """All integer 2x2 matrices P (columns = images of basis of M_1 in M_2) with P^T G2 P = G1."""
    a1, b1, c1 = G1[0][0], G1[0][1], G1[1][1]
    a2, b2, c2 = G2[0][0], G2[0][1], G2[1][1]
    det1 = a1 * c1 - b1 * b1
    det2 = a2 * c2 - b2 * b2
    if det1 != det2 or det2 <= 0:
        return []
    max_n = max(a1, c1)
    ymax = math.isqrt((max_n * a2) // det2) + 1
    vecs_a = []
    vecs_c = []
    for y in range(-ymax, ymax + 1):
        rem = a2 * max_n - det2 * y * y
        if rem < 0:
            continue
        s = math.isqrt(rem)
        xmin = (-b2 * y - s) // a2 - 1
        xmax = (-b2 * y + s) // a2 + 1
        for x in range(xmin, xmax + 1):
            nrm = a2 * x * x + 2 * b2 * x * y + c2 * y * y
            if nrm == a1:
                vecs_a.append((x, y))
            if nrm == c1:
                vecs_c.append((x, y))
    mats = []
    for v0 in vecs_a:
        for v1 in vecs_c:
            ip = a2 * v0[0] * v1[0] + b2 * (v0[0] * v1[1] + v0[1] * v1[0]) + c2 * v0[1] * v1[1]
            if ip == b1:
                mats.append([[v0[0], v1[0]], [v0[1], v1[1]]])
    return mats


def analyze_Lv_lattice(C10, e, m, oq):
    """Build explicit Z-basis, Gram matrix, discriminant generator, |O(L_v)|, and Im(O(L_v)->O(q_{2m}))."""
    v = e["v10"]
    p = [sum(C10[i][j] * v[j] for j in range(10)) for i in range(10)]
    B, u_vec, g_chk = kernel_basis_row(p)
    assert g_chk == e["gcd"]
    G = [
        [sum(B[a][i] * C10[i][j] * B[b][j] for i in range(10) for j in range(10)) for b in range(9)]
        for a in range(9)
    ]
    det_G = int(e8.det(G))
    assert det_G == (2 * m) // (g_chk * g_chk)

    if g_chk != 1:
        return {
            "orbit_id": e["orbit_id"],
            "gcd": g_chk,
            "det_Lv": det_G,
        }

    Ginv, _ = invert_matrix_exact(G)
    BCu = [sum(B[a][i] * C10[i][j] * u_vec[j] for i in range(10) for j in range(10)) for a in range(9)]
    g0 = [sum(Ginv[a][b] * BCu[b] for b in range(9)) for a in range(9)]
    q_g0 = sum(g0[a] * G[a][b] * g0[b] for a in range(9) for b in range(9))
    assert (q_g0 - F(1, 2 * m)) % 2 == 0

    z = [i for i in range(10) if e["a"][i] == 0]
    R_vecs = []
    for idx in z:
        ei_proj = [sum(B[a][i] * C10[i][idx] for i in range(10)) for a in range(9)]
        coord = [int(sum(Ginv[a][b] * ei_proj[b] for b in range(9))) for a in range(9)]
        assert all(F(coord[a]) == sum(Ginv[a][b] * ei_proj[b] for b in range(9)) for a in range(9))
        R_vecs.append(coord)

    if R_vecs:
        RG = [[sum(R_vecs[r][k] * G[k][c] for k in range(9)) for c in range(9)] for r in range(len(R_vecs))]
        M_basis = kernel_basis_int(RG)
    else:
        M_basis = [[1 if i == j else 0 for j in range(9)] for i in range(9)]
    rkR = len(z)
    rkM = len(M_basis)
    assert rkR + rkM == 9 and rkM <= 2

    Q_cols = [
        [F(R_vecs[j][i]) for j in range(rkR)] + [F(M_basis[j][i]) for j in range(rkM)]
        for i in range(9)
    ]
    Q_inv, _ = invert_matrix_exact(Q_cols)
    subC = [[C10[u][w] for w in z] for u in z]

    GM = [
        [sum(M_basis[a][i] * G[i][j] * M_basis[b][j] for i in range(9) for j in range(9)) for b in range(rkM)]
        for a in range(rkM)
    ]
    det_M = int(e8.det(GM)) if rkM > 0 else 1

    auts_R = dynkin_isomorphisms(subC, subC)
    if rkM == 0:
        auts_M = [[]]
    elif rkM == 1:
        auts_M = [[[1]], [[-1]]]
    else:
        auts_M = lattice_isometries_2d(GM, GM)

    valid_cosets = 0
    im_set = set()
    for perm in auts_R:
        for matM in auts_M:
            A_QM = [[F(0)] * 9 for _ in range(9)]
            for j in range(rkR):
                A_QM[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A_QM[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F(Q_cols, mat_mul_F(A_QM, Q_inv))
            if all(T[r][c].denominator == 1 for r in range(9) for c in range(9)):
                valid_cosets += 1
                Tg0 = [sum(T[r][c] * g0[c] for c in range(9)) for r in range(9)]
                k_hit = next((k for k in oq if all((Tg0[r] - k * g0[r]).denominator == 1 for r in range(9))), None)
                assert k_hit is not None
                im_set.add(k_hit)

    assert valid_cosets == len(im_set)
    return {
        "orbit_id": e["orbit_id"],
        "gcd": 1,
        "det_Lv": det_G,
        "ade": e["ade"],
        "stab_order": e["stab_order"],
        "rkR": rkR,
        "rkM": rkM,
        "det_M": det_M,
        "O_Lv_order": e["stab_order"] * valid_cosets,
        "index_O_over_WJ": valid_cosets,
        "im_O_q": sorted(im_set),
        "im_order": len(im_set),
        "_G": G,
        "_Q_cols": Q_cols,
        "_Q_inv": Q_inv,
        "_subC": subC,
        "_GM": GM,
    }


def are_Lv_isometric(d1, d2):
    """Rigorous exact isometry test L_{v1} -> L_{v2} via Aut(R1->R2) x Iso(M1->M2)."""
    if d1["ade"] != d2["ade"] or d1["rkM"] != d2["rkM"] or d1["det_M"] != d2["det_M"]:
        return False
    if d1["index_O_over_WJ"] != d2["index_O_over_WJ"]:
        return False
    rkR, rkM = d1["rkR"], d1["rkM"]
    isos_R = dynkin_isomorphisms(d1["_subC"], d2["_subC"])
    if not isos_R:
        return False
    if rkM == 0:
        isos_M = [[]]
    elif rkM == 1:
        if d1["_GM"][0][0] != d2["_GM"][0][0]:
            return False
        isos_M = [[[1]], [[-1]]]
    else:
        isos_M = lattice_isometries_2d(d1["_GM"], d2["_GM"])
        if not isos_M:
            return False

    for perm in isos_R:
        for matM in isos_M:
            A_QM = [[F(0)] * 9 for _ in range(9)]
            for j in range(rkR):
                A_QM[perm[j]][j] = F(1)
            for j in range(rkM):
                for i in range(rkM):
                    A_QM[rkR + i][rkR + j] = F(matM[i][j])
            T = mat_mul_F(d2["_Q_cols"], mat_mul_F(A_QM, d1["_Q_inv"]))
            if all(T[r][c].denominator == 1 for r in range(9) for c in range(9)):
                # Also verify det(T) == +-1
                detT = e8.det(T)
                assert detT in (F(1), F(-1))
                return True
    return False


def main():
    t0 = time.perf_counter()

    C10 = stack.C10
    adj10 = build_adj10(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]
    WE8 = 696729600
    omega10_1 = F(1, 2 * WE8)

    # ==================================================================
    # PART 1: E10 census, sigma_4(m), first E_{20} orbit, & s_{11} taxonomy to M^2 = 120
    # ==================================================================
    print("[Part 1] Enumerating K_10 orbits & classifying M^2 = 2..120 (m = 1..60)...")
    t_p1 = time.perf_counter()

    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 120)
    total_1_50 = sum(len(orbits_by_m2[m2]) for m2 in range(2, 101, 2))
    assert total_1_50 == 684  # cross-check with Run 1537

    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    euler_prim_all_match = True
    strictly_inc_omega = True
    strictly_inc_omega_prim = True
    census_table = []
    raw_drops = []
    v10_to_orbit_id = {}

    for m2 in range(2, 121, 2):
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
                strictly_inc_omega = False
            if omega_prim <= omega_prim_by_m[mw - 1]:
                strictly_inc_omega_prim = False
            if len(olist) < len(orbits_by_m2[m2 - 2]):
                raw_drops.append({"m": mw, "M2": m2, "prev": len(orbits_by_m2[m2 - 2]), "cur": len(olist)})

        ratio = omega / omega_by_m[1]
        s4 = sigma_k(mw, 4)
        if ratio != s4:
            sigma4_all_match = False

        # Exact Euler-product check for Omega_prim(m) / Omega(1) = m^4 * prod_{p|m} (1 + p^-4)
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
            "omega_exact": str(omega),
            "omega_over_omega1": str(ratio),
            "sigma_4": s4,
            "matches_sigma_4": (ratio == s4),
            "omega_prim_over_omega1": str(prim_ratio),
            "euler_prim": int(euler_prim),
            "min_stab": min_stab,
            "min_stab_orbit": min_stab_id,
            "min_stab_ade": min_stab_ade,
        })

    assert omega_by_m[1] == omega10_1
    assert sigma4_all_match
    assert euler_prim_all_match

    # Partition Cutoff real-root test for ALL m = 1..60 (M^2 = 2..120, qA <= 122 => max_s == 10, E_{11}..E_{20})
    parts_122 = partitions_for_qA(122)
    max_s_122 = max(len(k) for plist in parts_122.values() for _, k in plist)
    assert max_s_122 == 10
    C_ext = {N: cartan_N(N) for N in range(11, 11 + max_s_122)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 11 + max_s_122)}

    taxonomy_1_60 = Counter()
    taxonomy_102_120 = Counter()
    m_web_class_51_60 = []
    entering_102_120 = []
    e20_min_entering = []
    e20_any_witness = []
    exceptional_1_60 = []
    orbit_status = {}
    max_N_min_all = 0
    max_N_any_witness = 0

    for m2 in range(2, 121, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_122.get(q_target, [])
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
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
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
                if n_min == 20:
                    e20_min_entering.append({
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
                        "witnesses": witnesses,
                    })
                if any(w["N"] == 20 for w in witnesses):
                    e20_any_witness.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "w_expansion": format_w_expansion(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "N_min": n_min,
                        "stab_order": e["stab_order"],
                        "ade": e["ade"],
                        "e20_witnesses": [w for w in witnesses if w["N"] == 20],
                    })
                if m2 >= 102:
                    entering_102_120.append({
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
                        "witnesses": witnesses,
                    })
            elif not ptails:
                cause = "no_partition"
            elif e["L"] < min_k1:
                cause = "L_lt_min_k1"
            else:
                cause = "exceptional_descent_fail"
                exceptional_1_60.append({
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
            taxonomy_1_60[cause] += 1
            if m2 >= 102:
                taxonomy_102_120[cause] += 1

        if m2 >= 102:
            m_web_class_51_60.append({
                "m_web": mw,
                "M2": m2,
                "total": len(orbits_by_m2[m2]),
                "entering": ent_cnt,
                "locked": len(orbits_by_m2[m2]) - ent_cnt,
                "min_k1": min_k1,
                "partition_count": len(ptails),
            })

    # Trace EVERY valid tail of EVERY exceptional orbit in M^2 = 2..120
    orbit_lookup = {e["orbit_id"]: e for m2 in range(2, 121, 2) for e in orbits_by_m2[m2]}
    exceptional_traces_102_120 = []
    mechanism_counts_all = Counter()
    mechanism_counts_102_120 = Counter()
    fourth_mechanism_cases = []

    for ex in exceptional_1_60:
        oid = ex["orbit_id"]
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = ex["M2"]
        ptails = parts_122.get(m2 + 2, [])
        tail_records = []
        for d_part, k_tail in ptails:
            if k_tail[0] > e["u_min"]:
                tail_records.append({
                    "d": list(d_part),
                    "k": list(k_tail),
                    "skipped_u_min": True,
                })
                continue
            N = 10 + len(k_tail)
            cN = lift_to_EN(v10, k_tail)
            tr = trace_real_root_descent(C_ext[N], cN, max_steps=250)
            assert tr["status"] != "simple_root"
            st1 = tr["steps"][0] if tr["steps"] else None
            assert st1 is not None

            target_id = None
            target_cause = None
            g1 = None
            k_after_1 = st1["k_tail"]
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
                    if g1 >= 2:
                        mech = "mech1_null_wall_gcd_ge_2"
                    else:
                        mech = "fourth_null_wall_gcd_1"
                else:
                    assert nrm1 < 0
                    r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                    v0_y1 = r_e10["v0"]
                    target_id = v10_to_orbit_id.get(v0_y1, f"unknown_m2={-nrm1}")
                    target_cause = orbit_status.get(target_id, "unknown")
                    if target_cause in ("no_partition", "L_lt_min_k1", "exceptional_descent_fail"):
                        mech = "mech2_drops_to_locked_orbit"
                    elif target_cause == "enters":
                        nonmono = (len(k_after_1) >= 2 and k_after_1[1] > k_after_1[0])
                        if nonmono:
                            mech = "mech3_drops_to_entering_nonmonotonic_tail"
                        else:
                            mech = "fourth_drops_to_entering_monotonic_tail"
                    else:
                        mech = f"fourth_unknown_target_{target_cause}"

            mechanism_counts_all[mech] += 1
            if m2 >= 102:
                mechanism_counts_102_120[mech] += 1
            if mech.startswith("fourth_"):
                fourth_mechanism_cases.append({
                    "orbit_id": oid,
                    "M2": m2,
                    "d": list(d_part),
                    "k": list(k_tail),
                    "mech": mech,
                    "step1_node": st1["node"],
                    "nrm_y10_step1": st1["nrm_y10"],
                    "k_after_1": list(k_after_1),
                    "target_id": target_id,
                    "target_cause": target_cause,
                    "fail_status": tr["status"],
                    "fail_node": tr.get("fail_node"),
                })

            tail_records.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "k1_gt_L": (k_tail[0] > e["L"]),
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

        if m2 >= 102:
            exceptional_traces_102_120.append({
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
    print(f"  Part 1 done in {t_p1_elapsed:.3f}s. Orbits M^2<=120: {len(orbit_status)}, "
          f"sigma4_all_match={sigma4_all_match}, drops={len(raw_drops)}, "
          f"max_N_min={max_N_min_all}, max_N_any={max_N_any_witness}, "
          f"e20_min_count={len(e20_min_entering)}, exceptional_1_60={len(exceptional_1_60)}, "
          f"mechanisms={dict(mechanism_counts_all)}")

    # ==================================================================
    # PART 2: Exact II_{9,1} Siegel-Vinberg analytic bridge (m = 1..15 & 1..60)
    # ==================================================================
    print("[Part 2] Verifying II_{9,1} Siegel-Vinberg lattice bridge (m = 1..15 explicit, m = 1..60 algebraic)...")
    t_p2 = time.perf_counter()

    # 2A: Verify Aut(Dynkin(E10)) == {1}
    e10_auts = dynkin_isomorphisms(C10, C10)
    assert len(e10_auts) == 1 and e10_auts[0] == list(range(10))

    # 2B: Verify |O(q_{2m})| == 2^omega(m) for all m = 1..60
    oq_table_1_60 = []
    for mw in range(1, 61):
        oq = o_q_elements(mw)
        omega_m = len(prime_factorization(mw))
        assert len(oq) == 2 ** omega_m
        oq_table_1_60.append({
            "m": mw,
            "omega_primes": omega_m,
            "O_q_order": len(oq),
            "O_q_elements": oq if mw <= 15 else None,
        })

    # 2C: Exact Bernoulli / Minkowski-Siegel constant C_9 & mass(G_2)
    B = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30)}
    # prod_{j=1}^9 Gamma(j/2) / pi^(5/2) = 12 * (1*3*15*105) / 1024
    gam_rat = F(12 * 1 * 3 * 15 * 105, 1024)
    zeta_rat = F(1)
    for j in range(1, 5):
        zeta_rat *= F(2 ** (2 * j - 1)) * abs(B[2 * j]) / math.factorial(2 * j)
    C_9 = 2 * gam_rat * zeta_rat
    assert C_9 == F(1, 43545600)
    assert C_9 / 32 == omega10_1

    # 2D: Explicit L_v construction, |O(L_v)|, |Im(O(L_v) -> O(q_{2m}))|, isometry grouping, and mass(G_{2m}) for m = 1..15
    genus_bridge_1_15 = []
    e8_splitting_check = []
    all_Lv_stab_match = True
    all_genus_mass_match = True
    all_local_euler_match = True

    for mw in range(1, 16):
        m2 = 2 * mw
        oq = o_q_elements(mw)
        prim_analyses = []
        nonprim_checks = []
        for e in orbits_by_m2[m2]:
            res = analyze_Lv_lattice(C10, e, mw, oq)
            if e["gcd"] == 1:
                if res["O_Lv_order"] != res["stab_order"] * res["im_order"]:
                    all_Lv_stab_match = False
                prim_analyses.append(res)
            else:
                nonprim_checks.append(res)

        # Group primitive orbits into exact lattice isometry classes
        iso_classes = []
        for pa in prim_analyses:
            placed = False
            for cls in iso_classes:
                if are_Lv_isometric(pa, cls["rep"]):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                iso_classes.append({"rep": pa, "orbits": [pa]})

        # Verify orbit multiplicity per lattice class == |O(q_{2m})| / |Im(O(L) -> O(q_{2m}))|
        mass_G2m = F(0)
        class_summaries = []
        for cls_idx, cls in enumerate(iso_classes):
            rep = cls["rep"]
            expected_orbits = len(oq) // rep["im_order"]
            assert len(cls["orbits"]) == expected_orbits, (mw, rep["orbit_id"], len(cls["orbits"]), expected_orbits)
            mass_G2m += F(1, rep["O_Lv_order"])
            class_summaries.append({
                "class_idx": cls_idx + 1,
                "ade": rep["ade"],
                "rkR": rep["rkR"],
                "rkM": rep["rkM"],
                "det_M": rep["det_M"],
                "W_J_order": rep["stab_order"],
                "O_Lv_order": rep["O_Lv_order"],
                "index_O_over_WJ": rep["index_O_over_WJ"],
                "im_O_q": rep["im_O_q"],
                "im_order": rep["im_order"],
                "orbit_count": len(cls["orbits"]),
                "orbit_ids": [o["orbit_id"] for o in cls["orbits"]],
            })

        # Verify |O(q_{2m})| * mass(G_{2m}) == Omega_prim(m)
        if F(len(oq)) * mass_G2m != omega_prim_by_m[mw]:
            all_genus_mass_match = False

        # Verify mass(G_{2m}) / mass(G_2) == prod_{p^a || m} p^{4a}*(1 + p^-4) / 2
        local_prod = F(1)
        for p, a in prime_factorization(mw):
            local_prod *= F((p ** (4 * a)) * (p ** 4 + 1), 2 * (p ** 4))
        if mass_G2m / omega10_1 != local_prod:
            all_local_euler_match = False

        # Check E_8 + <2m> orbit splitting vs coprime factorizations m = a * b (1 <= a <= b)
        e8_orbs = [pa for pa in prim_analyses if pa["ade"] in ("E8", "E8 + A1")]
        coprime_pairs = [
            (a, mw // a)
            for a in range(1, math.isqrt(mw) + 1)
            if mw % a == 0 and math.gcd(a, mw // a) == 1
        ]
        assert len(e8_orbs) == len(coprime_pairs)
        e8_splitting_check.append({
            "m": mw,
            "e8_orbit_ids": [o["orbit_id"] for o in e8_orbs],
            "e8_L_f_pairs": [(orbit_lookup[o["orbit_id"]]["L"], orbit_lookup[o["orbit_id"]]["f"]) for o in e8_orbs],
            "coprime_factorizations": coprime_pairs,
        })

        genus_bridge_1_15.append({
            "m": mw,
            "M2": m2,
            "O_q_order": len(oq),
            "prim_orbits": len(prim_analyses),
            "genus_class_number": len(iso_classes),
            "mass_G2m_exact": str(mass_G2m),
            "mass_ratio_over_G2": str(mass_G2m / omega10_1),
            "local_euler_ratio": str(local_prod),
            "omega_prim_over_omega1": str(omega_prim_by_m[mw] / omega10_1),
            "matches_siegel_vinberg": (F(len(oq)) * mass_G2m == omega_prim_by_m[mw] and mass_G2m / omega10_1 == local_prod),
            "nonprim_dets": [{"orbit_id": np["orbit_id"], "gcd": np["gcd"], "det_Lv": np["det_Lv"]} for np in nonprim_checks],
            "isometry_classes": class_summaries,
        })

    assert all_Lv_stab_match and all_genus_mass_match and all_local_euler_match
    t_p2_elapsed = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 done in {t_p2_elapsed:.3f}s. all_Lv_stab_match={all_Lv_stab_match}, "
          f"all_genus_mass_match={all_genus_mass_match}, all_local_euler_match={all_local_euler_match}")

    # Print clear summary tables for inspection
    print("\n--- Census m = 51..60 (M^2 = 102..120) ---")
    for row in census_table[50:]:
        print(f"  m={row['m']:2d} M^2={row['M2']:3d} raw={row['raw_orbits']:2d} prim={row['prim_orbits']:2d} "
              f"ratio={row['omega_over_omega1']} sigma4={row['sigma_4']} min_stab={row['min_stab']} ({row['min_stab_ade']})")

    print("\n--- m_web Classification M^2 = 102..120 ---")
    for row in m_web_class_51_60:
        print(f"  m={row['m_web']:2d} M^2={row['M2']:3d} total={row['total']:2d} enter={row['entering']:2d} "
              f"locked={row['locked']:2d} min_k1={row['min_k1']} p_cnt={row['partition_count']}")

    print(f"\n--- E_20 Entering Orbits (N_min == 20: {len(e20_min_entering)}; any N==20: {len(e20_any_witness)}) ---")
    for eo in e20_min_entering:
        print(f"  {eo['orbit_id']} M^2={eo['M2']} (m={eo['m_web']}): a={eo['a']} ({eo['w_expansion']}), "
              f"L={eo['L']}, f={eo['f']}, h_x={eo['h_x']}, gcd={eo['gcd']}, u_min={eo['u_min']}, "
              f"|Stab|={eo['stab_order']} ({eo['ade']}), witnesses={eo['witnesses']}")

    print(f"\n--- Exceptional Descent Failures M^2 = 102..120 ({len(exceptional_traces_102_120)} orbits) ---")
    for ex in exceptional_traces_102_120:
        mechs = Counter(t["mechanism"] for t in ex["tails"] if not t.get("skipped_u_min"))
        print(f"  {ex['orbit_id']} M^2={ex['M2']} ({ex['w_expansion']}, L={ex['L']}, u_min={ex['u_min']}): {dict(mechs)}")

    print("\n--- Part 2 Genus Bridge Summary (m = 1..15) ---")
    for gb in genus_bridge_1_15:
        print(f"  m={gb['m']:2d} |O(q)|={gb['O_q_order']} prim={gb['prim_orbits']:2d} h(G)={gb['genus_class_number']} "
              f"mass/G2={gb['mass_ratio_over_G2']:>8s} Omega_prim/O1={gb['omega_prim_over_omega1']:>6s} "
              f"match={gb['matches_siegel_vinberg']}")

    total_elapsed = round(time.perf_counter() - t0, 4)
    print(f"\nTotal runtime: {total_elapsed:.3f}s")

    out = {
        "meta": {
            "run": 1540,
            "runtime_sec": total_elapsed,
            "part1_sec": t_p1_elapsed,
            "part2_sec": t_p2_elapsed,
        },
        "part1": {
            "total_orbits_1_60": len(orbit_status),
            "total_orbits_51_60": sum(len(orbits_by_m2[m2]) for m2 in range(102, 121, 2)),
            "sigma4_all_match_1_60": sigma4_all_match,
            "euler_prim_all_match_1_60": euler_prim_all_match,
            "strictly_inc_omega": strictly_inc_omega,
            "strictly_inc_omega_prim": strictly_inc_omega_prim,
            "raw_drops_1_60": raw_drops,
            "census_51_60": census_table[50:],
            "census_summary_1_60": census_table,
            "taxonomy_1_60": dict(taxonomy_1_60),
            "taxonomy_102_120": dict(taxonomy_102_120),
            "m_web_class_51_60": m_web_class_51_60,
            "max_N_min_all": max_N_min_all,
            "max_N_any_witness": max_N_any_witness,
            "e20_min_entering": e20_min_entering,
            "e20_any_witness": e20_any_witness,
            "entering_102_120": entering_102_120,
            "exceptional_count_1_60": len(exceptional_1_60),
            "exceptional_count_102_120": len(exceptional_traces_102_120),
            "mechanism_counts_all_1_60": dict(mechanism_counts_all),
            "mechanism_counts_102_120": dict(mechanism_counts_102_120),
            "fourth_mechanism_cases": fourth_mechanism_cases,
            "exceptional_traces_102_120": exceptional_traces_102_120,
        },
        "part2": {
            "Aut_Dynkin_E10_order": len(e10_auts),
            "C_9_exact": str(C_9),
            "mass_G2_exact": str(omega10_1),
            "C_9_over_mass_G2": str(C_9 / omega10_1),
            "all_Lv_stab_match_1_15": all_Lv_stab_match,
            "all_genus_mass_match_1_15": all_genus_mass_match,
            "all_local_euler_match_1_15": all_local_euler_match,
            "genus_bridge_1_15": genus_bridge_1_15,
            "e8_splitting_1_15": e8_splitting_check,
            "oq_table_1_60": oq_table_1_60,
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
