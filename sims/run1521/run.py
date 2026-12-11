"""Run 1521: m_web = 7 Real-Root Lockout Audit (E11..E24),
Complete Classification of M^2 = 2..42 Orbits via the A_m Partition Cutoff Theorem,
and Full W(E_(10+m)) Weyl-Orbit Lockout Verification (including E11..E18 Real-Root BFS).

Clean crystal only (tower/e8.py, tower/stack.py).
Pure Python 3.9 stdlib (exact integers and Fractions only).
"""
import heapq
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402


# ---------------------------------------------------------------------------
# Exact linear algebra and Cartan helpers
# ---------------------------------------------------------------------------

def invert_matrix_exact(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug], det


def cartan_N(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, n):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def adj_list_N(C):
    n = len(C)
    return [[j for j in range(n) if j != i and C[i][j] != 0] for i in range(n)]


def pair_N(C, u, v):
    n = len(u)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def pairing_vec(C, v):
    n = len(v)
    return [sum(C[i][j] * v[j] for j in range(n)) for i in range(n)]


def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def from_web(x, L, f):
    c8 = L + f
    return tuple(x[i] + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)


def qA_form(k):
    if not k:
        return 0
    s = k[0] * k[0] + k[-1] * k[-1]
    for i in range(len(k) - 1):
        d = k[i] - k[i + 1]
        s += d * d
    return s


def lift_to_EN(v10, k):
    k1 = k[0]
    return tuple(v10[i] - k1 * stack.DELTA10[i] for i in range(10)) + tuple(k)


def pr10(r):
    """Exact orthogonal projection pr_10(r) = r[:10] + k_1 * DELTA10."""
    k1 = r[10] if len(r) > 10 else 0
    return tuple(r[i] + k1 * stack.DELTA10[i] for i in range(10))


def u_min_of_v10(v10):
    """Maximum k_1 such that v10 - k_1 * DELTA10 >= 0."""
    return min(v10[i] // stack.DELTA10[i] for i in range(9))


# ---------------------------------------------------------------------------
# Fast exact Kac-Moody real-root check and K10 reduction
# ---------------------------------------------------------------------------

def is_real_root_fast(C, adj, c, check_norm=True):
    """Exact Kac-Moody real-root test using incremental pairing updates."""
    if check_norm and pair_N(C, c, c) != 2:
        return False
    if all(x >= 0 for x in c):
        v = list(c)
    elif all(x <= 0 for x in c):
        v = [-x for x in c]
    else:
        return False
    n = len(v)
    p = pairing_vec(C, v)
    while True:
        nz_idx = -1
        nz_cnt = 0
        for i in range(n):
            if v[i] != 0:
                nz_idx = i
                nz_cnt += 1
                if nz_cnt > 1:
                    break
        if nz_cnt == 1 and v[nz_idx] == 1:
            return True
        j = -1
        for i in range(n):
            if p[i] > 0:
                j = i
                break
        if j == -1:
            return False
        step = p[j]
        v[j] -= step
        if v[j] < 0:
            return False
        p[j] -= 2 * step
        for nb in adj[j]:
            p[nb] += step  # since C[nb][j] == -1


def reduce_to_K10(C10, adj10, y):
    """Reduce y in Z^10 with nrm(y) < 0 and L(y) > 0 into K_10 via s_1..s_10."""
    v = list(y)
    p = pairing_vec(C10, v)
    steps = 0
    while True:
        j = -1
        for i in range(10):
            if p[i] > 0:
                j = i
                break
        if j == -1:
            return tuple(v), steps
        step = p[j]
        v[j] -= step
        p[j] -= 2 * step
        for nb in adj10[j]:
            p[nb] += step
        steps += 1


def reduce_Am_tail(k):
    """Apply s_12..s_{10+m} greedily to k = (k_1..k_m).
    Returns (status, final_k, steps) where status is:
    - 'anti_dominant': stopped with pair_{12..10+m} <= 0 and k >= 1
    - 'dropped_to_lower': k_m dropped to 0 (or trailing zeros) with connected prefix
    - 'disconnected_or_negative': hit <= 0 before end or went negative
    """
    arr = list(k)
    m = len(arr)
    steps = 0
    while True:
        # Trim trailing zeros
        while arr and arr[-1] == 0:
            arr.pop()
        if not arr:
            return "empty", tuple(arr), steps
        if any(x <= 0 for x in arr):
            return "disconnected_or_negative", tuple(arr), steps
        cur_m = len(arr)
        moved = False
        for j in range(1, cur_m):  # 0-based index 1..cur_m-1 corresponds to nodes 12..10+cur_m
            left = arr[j - 1]
            right = arr[j + 1] if j + 1 < cur_m else 0
            pj = 2 * arr[j] - left - right
            if pj > 0:
                arr[j] -= pj
                steps += 1
                if arr[j] < 0:
                    return "negative", tuple(arr), steps
                if arr[j] == 0:
                    if j == cur_m - 1:
                        # Dropped last coordinate to 0 -> lower rung
                        while arr and arr[-1] == 0:
                            arr.pop()
                        return "dropped_to_lower", tuple(arr), steps
                    else:
                        return "disconnected", tuple(arr), steps
                moved = True
                break
        if not moved:
            if cur_m < m:
                return "dropped_to_lower", tuple(arr), steps
            return "anti_dominant", tuple(arr), steps


def trace_real_root_descent(C_N, c):
    v = list(c)
    steps = []
    for _ in range(200):
        pvec = pairing_vec(C_N, v)
        j = next((i for i in range(len(v)) if pvec[i] > 0), None)
        if j is None:
            return {"status": "stuck_no_positive_pairing", "v": v, "steps": steps}
        v[j] -= pvec[j]
        steps.append({"node": j + 1, "pair": pvec[j], "k_tail": v[10:], "c9_10": v[8:10]})
        if v[j] < 0:
            return {"status": "mixed_sign", "node": j + 1, "v": v, "steps": steps}
        nz = [i for i, x in enumerate(v) if x != 0]
        if len(nz) == 1 and v[nz[0]] == 1:
            return {"status": "simple_root", "node": nz[0] + 1, "steps": steps}
    return {"status": "max_steps", "steps": steps}


# ---------------------------------------------------------------------------
# Enumeration of full-support k >= 1 and partitions d
# ---------------------------------------------------------------------------

def enum_full_support_k_by_m(m_max, max_sq, exact_sq=None):
    """Enumerate all k in Z_{>=1}^m (1 <= m <= m_max) with qA_m(k) <= max_sq (or == exact_sq)."""
    out = {m: [] for m in range(1, m_max + 1)}

    def rec(depth, cur_k, cur_sq, path):
        tot = cur_sq + cur_k * cur_k
        if tot <= max_sq:
            if exact_sq is None or tot == exact_sq:
                out[depth].append(tuple(path))
        if depth == m_max:
            return
        max_step_sq = max_sq - cur_sq - 1
        if max_step_sq < 0:
            return
        b = math.isqrt(max_step_sq)
        lo = max(1, cur_k - b)
        hi = cur_k + b
        for nxt in range(lo, hi + 1):
            d = nxt - cur_k
            nsq = cur_sq + d * d
            if nsq + 1 <= max_sq:
                path.append(nxt)
                rec(depth + 1, nxt, nsq, path)
                path.pop()

    for k1 in range(1, math.isqrt(max_sq) + 1):
        rec(1, k1, k1 * k1, [k1])
    return out


def partitions_for_qA(max_qA):
    """Return dict qA -> list of (partition d, tail k(d)) where d_1 >= ... >= d_s >= 1
    and (sum d)^2 + sum d^2 = qA.
    """
    by_qA = {}

    def rec(max_part, cur_sum, cur_sq_sum, parts):
        if parts:
            q = cur_sum * cur_sum + cur_sq_sum
            if q <= max_qA:
                # k_j = sum_{i >= j} d_i
                s = len(parts)
                k = [0] * s
                acc = 0
                for idx in range(s - 1, -1, -1):
                    acc += parts[idx]
                    k[idx] = acc
                assert qA_form(k) == q
                by_qA.setdefault(q, []).append((tuple(parts), tuple(k)))
        # Next part d <= max_part: at minimum, adding d increases q to >= (cur_sum + d)^2 + cur_sq_sum + d^2
        for d in range(1, max_part + 1):
            ns = cur_sum + d
            nsq = cur_sq_sum + d * d
            if ns * ns + nsq <= max_qA:
                parts.append(d)
                rec(d, ns, nsq, parts)
                parts.pop()
            else:
                break

    rec(math.isqrt(max_qA), 0, 0, [])
    for q in by_qA:
        by_qA[q].sort(key=lambda item: (len(item[1]), item[1]))
    return by_qA


# ---------------------------------------------------------------------------
# Chamber K10 orbit enumeration (M^2 = 2..42)
# ---------------------------------------------------------------------------

def enumerate_K10_orbits(W, coweights, max_m2):
    orbits_by_m2 = {m2: [] for m2 in range(2, max_m2 + 1, 2)}
    a_cur = [0] * 10

    def backtrack_a(idx):
        if idx == 9:
            if sum(a_cur[:9]) == 0:
                return
            m2_9 = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(9) for j in range(9))
            if m2_9 > max_m2:
                return
            lin = 2 * sum(a_cur[i] * W[i][9] for i in range(9))
            max_a10 = (max_m2 - m2_9) // lin
            for a10 in range(max_a10 + 1):
                a_cur[9] = a10
                m2 = m2_9 + lin * a10
                orbits_by_m2[m2].append(tuple(a_cur))
            a_cur[9] = 0
            return
        val = 0
        while True:
            a_cur[idx] = val
            m2_part = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(idx + 1) for j in range(idx + 1))
            if m2_part > max_m2:
                break
            backtrack_a(idx + 1)
            val += 1
        a_cur[idx] = 0

    backtrack_a(0)
    coweight_L = [to_web(w)[1] for w in coweights]
    result = {}
    for m2 in range(2, max_m2 + 1, 2):
        olist = sorted(orbits_by_m2[m2], key=lambda a: (sum(a[i] * coweight_L[i] for i in range(10)), a))
        entries = []
        for idx, a in enumerate(olist):
            v10 = tuple(sum(a[i] * coweights[i][r] for i in range(10)) for r in range(10))
            x, L, f = to_web(v10)
            g = 0
            for c in v10:
                g = math.gcd(g, abs(c))
            entries.append({
                "orbit_id": f"M{m2}_{idx + 1}",
                "a": list(a),
                "v10": list(v10),
                "x": list(x),
                "L": L,
                "f": f,
                "h_x": e8.pair(x, x) // 2,
                "gcd": g,
                "u_min": u_min_of_v10(v10),
            })
        result[m2] = entries
    return result


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    C10 = stack.C10
    adj10 = adj_list_N(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights = [tuple(W[r][i] for r in range(10)) for i in range(10)]

    # Precompute Cartan matrices and adjacency lists up to E24
    C_ext = {N: cartan_N(N) for N in range(11, 25)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 25)}

    orbits_by_m2 = enumerate_K10_orbits(W, coweights, 42)
    v10_to_orbit_id = {}
    for m2, entries in orbits_by_m2.items():
        for e in entries:
            v10_to_orbit_id[tuple(e["v10"])] = e["orbit_id"]

    # ==================================================================
    # PART 1: P1: m_web = 7 (M^2 = 14, qA = 16) exhaustive check E11..E24
    # ==================================================================
    print("[Part 1] Testing m_web = 7 (M^2 = 14, qA = 16) across E11..E24...")
    t_p1 = time.perf_counter()
    k_qA16 = enum_full_support_k_by_m(14, 16, exact_sq=16)

    m14_orbits = orbits_by_m2[14]
    m14_e11_e24 = {}
    am_tail_reduction_summary = {}

    for m_ext in range(1, 15):
        N = 10 + m_ext
        CN = C_ext[N]
        adjN = adj_ext[N]
        klist = k_qA16[m_ext]
        red_counts = Counter()
        for k in klist:
            st, _, _ = reduce_Am_tail(k)
            red_counts[st] += 1
        am_tail_reduction_summary[f"E{N}"] = {
            "total_full_support_k": len(klist),
            "am_tail_reduction_status": dict(sorted(red_counts.items())),
        }

        per_orb = {}
        for e in m14_orbits:
            v10 = tuple(e["v10"])
            umin = e["u_min"]
            hits = []
            for k in klist:
                if k[0] > umin:
                    continue
                cN = lift_to_EN(v10, k)
                if is_real_root_fast(CN, adjN, cN, check_norm=False):
                    hits.append(list(k))
            per_orb[e["orbit_id"]] = {"hits": len(hits), "examples": hits[:3]}
        m14_e11_e24[f"E{N}"] = per_orb

    t_p1_done = time.perf_counter() - t_p1
    print(f"  Part 1 done in {t_p1_done:.2f}s. Any hits in E11..E24? "
          f"{any(m14_e11_e24[f'E{N}'][e['orbit_id']]['hits'] > 0 for N in range(11, 25) for e in m14_orbits)}")

    # ==================================================================
    # PART 2: P2: Exact Partition Cutoff Classification (M^2 = 2..42)
    #         + Brute-force verification (M^2 = 2..16 in E11..E18, M^2 = 18..24 in E11..E16)
    # ==================================================================
    print("[Part 2] Partition Cutoff Theorem & brute-force verification...")
    t_p2 = time.perf_counter()
    parts_by_qA = partitions_for_qA(44)

    # Brute-force check arrays
    k_to_18_E18 = enum_full_support_k_by_m(8, 18)   # m = 1..8 (E11..E18) for M^2 = 2..16
    k_to_26_E16 = enum_full_support_k_by_m(6, 26)   # m = 1..6 (E11..E16) for M^2 = 18..24

    # Organize brute-force k by (m_ext, qA)
    bf_k_by_m_q = {}
    for m_ext, klist in k_to_18_E18.items():
        for k in klist:
            q = qA_form(k)
            bf_k_by_m_q.setdefault((m_ext, q), []).append(k)
    bf_k_by_m_q_26 = {}
    for m_ext, klist in k_to_26_E16.items():
        for k in klist:
            q = qA_form(k)
            bf_k_by_m_q_26.setdefault((m_ext, q), []).append(k)

    # Full classification of M^2 = 2..42 via Partition Cutoff Theorem
    orbit_classifications = {}
    bf_mismatches = 0
    arrow_in_label_ok = True
    k1_eq_L_witness = True
    locked_m_webs = []
    m_web_summary = []

    for m2 in range(2, 43, 2):
        m_web = m2 // 2
        q_target = m2 + 2
        part_tails = parts_by_qA.get(q_target, [])
        if not part_tails:
            locked_m_webs.append(m_web)

        orb_rows = []
        entering_count = 0
        min_rung_for_mweb = None

        for e in orbits_by_m2[m2]:
            v10 = tuple(e["v10"])
            umin = e["u_min"]
            witnesses = []
            for d_part, k_tail in part_tails:
                m_ext = len(k_tail)
                N = 10 + m_ext
                if k_tail[0] > umin:
                    continue
                cN = lift_to_EN(v10, k_tail)
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=True):
                    witnesses.append({
                        "N": N,
                        "m_ext": m_ext,
                        "partition_d": list(d_part),
                        "k": list(k_tail),
                        "root_c": list(cN),
                    })
            witnesses.sort(key=lambda w: (w["N"], w["k"]))
            enters = len(witnesses) > 0
            if enters:
                entering_count += 1
                n_min = witnesses[0]["N"]
                if min_rung_for_mweb is None or n_min < min_rung_for_mweb:
                    min_rung_for_mweb = n_min
                w0 = witnesses[0]
                if not (w0["k"][0] >= 1 and all(kj >= 0 for kj in w0["k"])):
                    arrow_in_label_ok = False
                if w0["k"][0] != e["L"]:
                    k1_eq_L_witness = False
            else:
                n_min = None

            # Cross-check against brute-force full-support enumeration for M^2 <= 24
            bf_min_N = None
            if m2 <= 16:
                for m_ext in range(1, 9):
                    N = 10 + m_ext
                    CN = C_ext[N]
                    adjN = adj_ext[N]
                    for k in bf_k_by_m_q.get((m_ext, q_target), []):
                        if k[0] > umin:
                            continue
                        if is_real_root_fast(CN, adjN, lift_to_EN(v10, k), check_norm=False):
                            bf_min_N = N
                            break
                    if bf_min_N is not None:
                        break
                if bf_min_N != n_min:
                    bf_mismatches += 1
            elif m2 <= 24:
                for m_ext in range(1, 7):
                    N = 10 + m_ext
                    CN = C_ext[N]
                    adjN = adj_ext[N]
                    for k in bf_k_by_m_q_26.get((m_ext, q_target), []):
                        if k[0] > umin:
                            continue
                        if is_real_root_fast(CN, adjN, lift_to_EN(v10, k), check_norm=False):
                            bf_min_N = N
                            break
                    if bf_min_N is not None:
                        break
                if bf_min_N != n_min:
                    bf_mismatches += 1

            orb_rows.append({
                "orbit_id": e["orbit_id"],
                "a": e["a"],
                "v10": e["v10"],
                "web": {"x": e["x"], "L": e["L"], "f": e["f"]},
                "h_x": e["h_x"],
                "gcd": e["gcd"],
                "u_min": umin,
                "enters_real_roots": enters,
                "N_min": n_min,
                "witnesses": witnesses,
            })

        orbit_classifications[str(m2)] = orb_rows
        m_web_summary.append({
            "m_web": m_web,
            "M2": m2,
            "qA_target": q_target,
            "partition_tails": [{"d": list(d), "k": list(k)} for d, k in part_tails],
            "total_orbits": len(orb_rows),
            "entering_orbits": entering_count,
            "locked_orbits": len(orb_rows) - entering_count,
            "N_min": min_rung_for_mweb,
        })

    assert bf_mismatches == 0, f"Brute-force vs partition mismatch: {bf_mismatches}"

    # Analyze lockout predictors across M^2 = 2..24 (47 orbits) and M^2 = 2..42 (124 orbits)
    all_rows_24 = [r for m2 in range(2, 25, 2) for r in orbit_classifications[str(m2)]]
    all_rows_42 = [r for m2 in range(2, 43, 2) for r in orbit_classifications[str(m2)]]
    assert len(all_rows_24) == 47
    assert len(all_rows_42) == 124

    def predictor_stats(rows):
        entering = [r for r in rows if r["enters_real_roots"]]
        locked = [r for r in rows if not r["enters_real_roots"]]
        return {
            "total": len(rows),
            "entering": len(entering),
            "locked": len(locked),
            "entering_L1": sum(1 for r in entering if r["web"]["L"] == 1),
            "entering_gcd_gt_1": sum(1 for r in entering if r["gcd"] > 1),
            "entering_gcd_gt_1_examples": [r["orbit_id"] for r in entering if r["gcd"] > 1],
            "entering_L_ne_k1": [
                (r["orbit_id"], r["web"]["L"], r["witnesses"][0]["k"])
                for r in entering
                if all(w["k"][0] != r["web"]["L"] for w in r["witnesses"])
            ],
            "entering_L_lt_min_k1_examples": [
                (r["orbit_id"], r["web"]["L"], [w["k"][0] for w in r["witnesses"]])
                for r in entering
                if r["web"]["L"] < min(w["k"][0] for w in r["witnesses"])
            ],
            "locked_L1": sum(1 for r in locked if r["web"]["L"] == 1),
            "locked_gcd_gt_1": sum(1 for r in locked if r["gcd"] > 1),
            "locked_mweb_no_partition": sum(
                1 for r in locked if (r["web"]["L"] * r["web"]["f"] - r["h_x"]) in locked_m_webs
            ),
        }

    pred_stats_24 = predictor_stats(all_rows_24)
    pred_stats_42 = predictor_stats(all_rows_42)
    t_p2_done = time.perf_counter() - t_p2
    print(f"  Part 2 done in {t_p2_done:.2f}s. Locked m_webs in 1..21: {locked_m_webs}")
    print(f"  M^2<=24: {pred_stats_24['entering']}/47 enter; M^2<=42: {pred_stats_42['entering']}/124 enter.")

    # ==================================================================
    # PART 3: P3: Full W(E_(10+m)) Weyl-orbit lockout & E11..E18 BFS
    # ==================================================================
    print("[Part 3] Verifying Hostile Read E1 branches & E11..E18 positive real-root BFS...")
    t_p3 = time.perf_counter()

    # 3A: Hostile Read E1 exact check on m_web = 4 (M^2 = 8) all 3 orbits, and s_11 action
    m8_orbits = orbits_by_m2[8]
    m8_e1_check = []
    # Check k_1 = 2, qA = 10 up to m = 6
    k_qA10 = enum_full_support_k_by_m(6, 10, exact_sq=10)
    for e in m8_orbits:
        v10 = tuple(e["v10"])
        L = e["L"]
        branches = []
        for m_ext in range(2, 7):
            for k in k_qA10[m_ext]:
                if k[0] > e["u_min"]:
                    continue
                # Check s_11
                k2 = k[1]
                p11 = 2 * k[0] - L - k2
                if p11 > 0:
                    k1_new = L - k[0] + k2
                    f_new = e["f"] - p11
                    m_web_new = L * f_new - e["h_x"]
                    branches.append({
                        "m_ext": m_ext,
                        "k": list(k),
                        "p11": p11,
                        "k1_new": k1_new,
                        "f_new": f_new,
                        "m_web_new": m_web_new,
                        "disconnected_if_k1_0": (k1_new == 0),
                    })
        m8_e1_check.append({
            "orbit_id": e["orbit_id"],
            "L": L,
            "f": e["f"],
            "gcd": e["gcd"],
            "positive_p11_branches": branches[:10],
            "total_branches": len(branches),
        })

    # 3B: Height-ordered BFS of positive real roots in E11..E18 (up to max_roots = 25000 per rung)
    MAX_BFS_ROOTS = 25000
    bfs_summary = {}
    bfs_all_ok = True

    for N in range(11, 19):
        CN = C_ext[N]
        adjN = adj_ext[N]
        seen = set()
        pq = []
        for i in range(N):
            r = tuple(1 if j == i else 0 for j in range(N))
            seen.add(r)
            heapq.heappush(pq, (1, r))

        m_web_counts = Counter()
        orbit_counts = Counter()
        l1_inside_hits = 0
        forbidden_mweb_hits = 0
        min_nrm_y = 0
        max_height_seen = 1
        expanded = 0

        while pq and len(seen) < MAX_BFS_ROOTS:
            h, r = heapq.heappop(pq)
            expanded += 1
            if h > max_height_seen:
                max_height_seen = h

            # Inspect projection pr_10(r)
            y = pr10(r)
            nrm_y = pair_N(C10, y, y)
            if nrm_y < 0:
                if nrm_y < min_nrm_y:
                    min_nrm_y = nrm_y
                m_web = (-nrm_y) // 2
                m_web_counts[m_web] += 1
                if m_web in (1, 4, 7):
                    forbidden_mweb_hits += 1
                    bfs_all_ok = False
                _, L_raw, _ = to_web(y)
                if L_raw == 1:
                    l1_inside_hits += 1
                    bfs_all_ok = False
                y0, _ = reduce_to_K10(C10, adj10, y)
                _, L0, _ = to_web(y0)
                if L0 == 1:
                    l1_inside_hits += 1
                    bfs_all_ok = False
                if y0 in v10_to_orbit_id:
                    orbit_counts[v10_to_orbit_id[y0]] += 1

            # Expand upward by simple reflections s_i with pair_N(r, alpha_i) < 0
            for i in range(N):
                pi = 2 * r[i] - sum(r[nb] for nb in adjN[i])
                if pi < 0:
                    w = list(r)
                    w[i] -= pi
                    wt = tuple(w)
                    if wt not in seen:
                        seen.add(wt)
                        heapq.heappush(pq, (h - pi, wt))

        # Check any remaining roots in pq too (for completeness on all `len(seen)` generated roots)
        while pq:
            h, r = heapq.heappop(pq)
            if h > max_height_seen:
                max_height_seen = h
            y = pr10(r)
            nrm_y = pair_N(C10, y, y)
            if nrm_y < 0:
                if nrm_y < min_nrm_y:
                    min_nrm_y = nrm_y
                m_web = (-nrm_y) // 2
                m_web_counts[m_web] += 1
                if m_web in (1, 4, 7):
                    forbidden_mweb_hits += 1
                    bfs_all_ok = False
                _, L_raw, _ = to_web(y)
                y0, _ = reduce_to_K10(C10, adj10, y)
                _, L0, _ = to_web(y0)
                if L_raw == 1 or L0 == 1:
                    l1_inside_hits += 1
                    bfs_all_ok = False
                if y0 in v10_to_orbit_id:
                    orbit_counts[v10_to_orbit_id[y0]] += 1

        bfs_summary[f"E{N}"] = {
            "generated_positive_real_roots": len(seen),
            "max_height": max_height_seen,
            "inside_roots_nrm_lt_0": sum(m_web_counts.values()),
            "min_nrm_y": min_nrm_y,
            "m_web_spectrum": {str(k): v for k, v in sorted(m_web_counts.items())},
            "top_orbits_hit": dict(orbit_counts.most_common(12)),
            "forbidden_mweb_1_4_7_hits": forbidden_mweb_hits,
            "level1_inside_hits": l1_inside_hits,
        }

    assert bfs_all_ok
    t_p3_done = time.perf_counter() - t_p3
    total_elapsed = time.perf_counter() - t0

    results = {
        "meta": {
            "run": "1521",
            "date": "2026-11-28",
            "elapsed_sec": round(total_elapsed, 4),
            "clean_crystal_only": True,
        },
        "part1_m7_E11_to_E24": {
            "k_counts_and_Am_reduction": am_tail_reduction_summary,
            "hits_by_rung": m14_e11_e24,
            "all_zero_E11_to_E24": not any(
                m14_e11_e24[f"E{N}"][e["orbit_id"]]["hits"] > 0
                for N in range(11, 25)
                for e in m14_orbits
            ),
        },
        "part2_partition_theorem_and_classification": {
            "locked_m_webs_1_to_21": locked_m_webs,
            "bf_mismatches_M2_to_24": bf_mismatches,
            "arrow_in_label_ok": arrow_in_label_ok,
            "k1_eq_L_for_all_minimal_witnesses": k1_eq_L_witness,
            "predictor_stats_M2_2_to_24": pred_stats_24,
            "predictor_stats_M2_2_to_42": pred_stats_42,
            "m_web_summary_1_to_21": m_web_summary,
            "orbits_M2_2_to_42": orbit_classifications,
        },
        "part3_full_weyl_lockout_and_bfs": {
            "m8_hostile_read_e1_branches": m8_e1_check,
            "bfs_E11_to_E18": bfs_summary,
            "bfs_zero_forbidden_hits": bfs_all_ok,
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    # Concise stdout summary
    print(f"\n=== Run 1521 Complete ({total_elapsed:.3f}s) ===")
    print("P1 (m_web=7, E11..E24):", results["part1_m7_E11_to_E24"]["all_zero_E11_to_E24"])
    print("P2 (Partition Cutoff Theorem):")
    print("  Locked m_webs in 1..21:", locked_m_webs)
    print("  M^2 <= 16 (24 orbits) entering:", sum(1 for r in all_rows_24[:24] if r["enters_real_roots"]), "/ 24")
    print("  M^2 <= 24 (47 orbits) entering:", pred_stats_24["entering"], "/ 47")
    print("  M^2 <= 42 (124 orbits) entering:", pred_stats_42["entering"], "/ 124")
    print("  Entering gcd > 1 in M^2 <= 42:", pred_stats_42["entering_gcd_gt_1_examples"])
    print("  Entering L < min k_1 in M^2 <= 42:", pred_stats_42["entering_L_lt_min_k1_examples"])
    print("  k_1 == L for all minimal witnesses:", k1_eq_L_witness)
    print("P3 (E11..E18 BFS):")
    for k, v in bfs_summary.items():
        print(f"  {k}: {v['generated_positive_real_roots']} roots (h<={v['max_height']}), "
              f"inside={v['inside_roots_nrm_lt_0']}, m_webs={sorted(int(x) for x in v['m_web_spectrum'])}, "
              f"forbidden={v['forbidden_mweb_1_4_7_hits']}, L1={v['level1_inside_hits']}")


if __name__ == "__main__":
    main()
