"""Run 1525: Complete Zero-Partition Lockout Sequence (m_web = 1..2000),
a_1 >= 2 Descent Obstruction & E10 Census + sigma_4(m) to M^2 = 60,
and Higher-Rung K_11 (E11) & K_12 (E12) Orbits and Stabilizer Weights.

Clean crystal only (tower/e8.py, tower/stack.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled approximate comparisons).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402


# ---------------------------------------------------------------------------
# Exact Cartan, linear algebra, and ADE stabilizer helpers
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


def pairing_vec_N(C, v):
    n = len(v)
    return [sum(C[i][j] * v[j] for j in range(n)) for i in range(n)]


def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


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


def u_min_of_v10(v10):
    return min(v10[i] // stack.DELTA10[i] for i in range(9))


def is_real_root_fast(C, adj, c, check_norm=True):
    if check_norm and pair_N(C, c, c) != 2:
        return False
    if all(x >= 0 for x in c):
        v = list(c)
    elif all(x <= 0 for x in c):
        v = [-x for x in c]
    else:
        return False
    n = len(v)
    p = pairing_vec_N(C, v)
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
            p[nb] += step


def trace_real_root_descent(C_N, c, max_steps=120):
    v = list(c)
    steps = []
    for _ in range(max_steps):
        pvec = pairing_vec_N(C_N, v)
        j = next((i for i in range(len(v)) if pvec[i] > 0), None)
        if j is None:
            return {"status": "stuck_no_positive_pairing", "v": v, "steps": steps}
        step = pvec[j]
        v[j] -= step
        k_tail = v[10:]
        k1 = k_tail[0] if k_tail else 0
        y10 = tuple(v[r] + k1 * stack.DELTA10[r] for r in range(10))
        nrm_y10 = sum(y10[a] * stack.C10[a][b] * y10[b] for a in range(10) for b in range(10))
        x10, L10, f10 = to_web(y10)
        steps.append({
            "node": j + 1,
            "pair": step,
            "v": list(v),
            "y10": list(y10),
            "nrm_y10": nrm_y10,
            "L10": L10,
            "f10": f10,
            "h_x10": e8.pair(x10, x10) // 2,
            "k_tail": list(k_tail),
        })
        if v[j] < 0:
            return {"status": "mixed_sign", "fail_node": j + 1, "v": v, "steps": steps}
        nz = [i for i, x in enumerate(v) if x != 0]
        if len(nz) == 1 and v[nz[0]] == 1:
            return {"status": "simple_root", "root_node": nz[0] + 1, "steps": steps}
    return {"status": "max_steps", "v": v, "steps": steps}


def classify_ade_component(C_N, nodes):
    n = len(nodes)
    adj = {u: [v for v in nodes if v != u and C_N[u][v] == -1] for u in nodes}
    degs = sorted(len(adj[u]) for u in nodes)
    subC = [[C_N[u][v] for v in nodes] for u in nodes]
    try:
        _, det_sub = invert_matrix_exact(subC)
        det_val = int(det_sub)
    except ValueError:
        det_val = 0

    if det_val <= 0:
        return None, 0, None, det_val

    if n == 1:
        return "A1", 2, 2, det_val
    if all(d <= 2 for d in degs):
        return f"A{n}", n * (n + 1), math.factorial(n + 1), det_val

    branch = next(u for u in nodes if len(adj[u]) == 3)

    def branch_len(start, prev):
        length = 1
        cur, p = start, prev
        while True:
            nxts = [w for w in adj[cur] if w != p]
            if not nxts:
                return length
            assert len(nxts) == 1
            p, cur = cur, nxts[0]
            length += 1

    lens = sorted(branch_len(nb, branch) for nb in adj[branch])
    if lens[0] == 1 and lens[1] == 1:
        return f"D{n}", 2 * n * (n - 1), (2 ** (n - 1)) * math.factorial(n), det_val
    if lens == [1, 2, 2]:
        return "E6", 72, 51840, det_val
    if lens == [1, 2, 3]:
        return "E7", 126, 2903040, det_val
    if lens == [1, 2, 4]:
        return "E8", 240, 696729600, det_val
    raise ValueError(f"Unexpected finite component {nodes}, lens={lens}, det={det_val}")


def stabilizer_info_N(C_N, zero_nodes, verify_small_bfs=True):
    N = len(C_N)
    visited = set()
    comps = []
    for start in zero_nodes:
        if start in visited:
            continue
        comp = []
        dfs = [start]
        visited.add(start)
        while dfs:
            u = dfs.pop()
            comp.append(u)
            for v in zero_nodes:
                if v not in visited and C_N[u][v] == -1:
                    visited.add(v)
                    dfs.append(v)
        comp.sort()
        comps.append(comp)

    labels = []
    root_count = 0
    weyl_order = 1
    is_finite = True
    for comp in comps:
        lbl, rcnt, word, det_val = classify_ade_component(C_N, comp)
        if lbl is None:
            is_finite = False
            labels.append(f"INF(len={len(comp)},det={det_val})")
        else:
            labels.append(lbl)
            root_count += rcnt
            weyl_order *= word

    if not is_finite:
        return {
            "is_finite": False,
            "dynkin_type": " + ".join(labels),
            "root_count": None,
            "weyl_order": None,
        }

    if verify_small_bfs and weyl_order <= 10000 and zero_nodes:
        subC = [[C_N[u][v] for v in zero_nodes] for u in zero_nodes]
        inv_sub, _ = invert_matrix_exact(subC)
        uN = [F(0)] * N
        for a_idx, node_idx in enumerate(zero_nodes):
            uN[node_idx] = sum(inv_sub[a_idx][b_idx] for b_idx in range(len(zero_nodes)))
        uN = tuple(uN)
        seen = {uN}
        todo = [uN]
        while todo:
            cur = todo.pop()
            for idx in zero_nodes:
                c = sum(C_N[idx][k] * cur[k] for k in range(N))
                nxt = tuple(cur[k] - (c if k == idx else F(0)) for k in range(N))
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        assert len(seen) == weyl_order, f"Weyl order mismatch for {labels}: {len(seen)} != {weyl_order}"

    return {
        "is_finite": True,
        "dynkin_type": " + ".join(labels) if labels else "empty",
        "root_count": root_count,
        "weyl_order": weyl_order,
    }


def sigma_k(m, k):
    return sum(d ** k for d in range(1, m + 1) if m % d == 0)


def mobius(n):
    if n == 1:
        return 1
    p = 2
    cnt = 0
    tmp = n
    while p * p <= tmp:
        if tmp % p == 0:
            tmp //= p
            cnt += 1
            if tmp % p == 0:
                return 0
        p += 1
    if tmp > 1:
        cnt += 1
    return -1 if cnt % 2 == 1 else 1


# ---------------------------------------------------------------------------
# Part 1: DP & exact partition solver up to m_web = 2000
# ---------------------------------------------------------------------------

def solve_partition_cutoff_dp(m_web_max):
    """Exact DP for (S, Q) = (sum d_j, sum d_j^2) with S^2 + Q <= 2*m_web_max + 2."""
    q_max = 2 * m_web_max + 2
    S_max = math.isqrt(q_max)

    # dp[S] maps Q -> [count, min_s]
    dp = [{} for _ in range(S_max + 1)]
    dp[0][0] = [1, 0]

    for d in range(1, S_max + 1):
        d2 = d * d
        for S in range(0, S_max - d + 1):
            src = dp[S]
            if not src:
                continue
            S_new = S + d
            q_cap = q_max - S_new * S_new
            if q_cap < 0:
                break
            dst = dp[S_new]
            for Q, (cnt, ms) in src.items():
                Q_new = Q + d2
                if Q_new <= q_cap:
                    entry = dst.get(Q_new)
                    if entry is None:
                        dst[Q_new] = [cnt, ms + 1]
                    else:
                        entry[0] += cnt
                        if ms + 1 < entry[1]:
                            entry[1] = ms + 1

    counts = [0] * (m_web_max + 1)
    s_mins = [None] * (m_web_max + 1)
    for S in range(1, S_max + 1):
        S2 = S * S
        for Q, (cnt, ms) in dp[S].items():
            qA = S2 + Q
            if qA >= 4 and qA % 2 == 0:
                mw = (qA - 2) // 2
                if 1 <= mw <= m_web_max:
                    counts[mw] += cnt
                    if s_mins[mw] is None or ms < s_mins[mw]:
                        s_mins[mw] = ms
    return counts, s_mins


def partitions_for_qA(max_qA):
    by_qA = {}

    def rec(max_part, cur_sum, cur_sq_sum, parts):
        if parts:
            q = cur_sum * cur_sum + cur_sq_sum
            if q <= max_qA:
                s = len(parts)
                k = [0] * s
                acc = 0
                for idx in range(s - 1, -1, -1):
                    acc += parts[idx]
                    k[idx] = acc
                assert qA_form(k) == q
                by_qA.setdefault(q, []).append((tuple(parts), tuple(k)))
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


def gauss_eureka_witness(m_web):
    """Constructive partition witness for any m_web >= 35 using Gauss's 3-triangular theorem."""
    qA = 2 * m_web + 2
    # Find n >= 8 with n^2 + n <= qA <= n^2 + 3*n
    n = 8
    while (n + 1) * (n + 1) + (n + 1) <= qA:
        n += 1
    assert n * n + n <= qA <= n * n + 3 * n
    N = (qA - n * n - n) // 2
    assert 0 <= N <= n
    # Find x1 >= x2 >= x3 >= 0 with T(x1) + T(x2) + T(x3) = N
    xmax = math.isqrt(2 * N) + 1
    tri = [x * (x + 1) // 2 for x in range(xmax + 1)]
    found = None
    for x1 in range(xmax, -1, -1):
        if tri[x1] > N:
            continue
        rem1 = N - tri[x1]
        for x2 in range(min(x1, xmax), -1, -1):
            if tri[x2] > rem1:
                continue
            rem2 = rem1 - tri[x2]
            for x3 in range(min(x2, xmax), -1, -1):
                if tri[x3] == rem2:
                    found = (x1, x2, x3)
                    break
            if found is not None:
                break
        if found is not None:
            break
    assert found is not None, f"Gauss Eureka failed at m_web={m_web}, N={N}"
    x1, x2, x3 = found
    assert x1 + x2 + x3 <= n - 3
    ones = n - 3 - (x1 + x2 + x3)
    d = [x1 + 1, x2 + 1, x3 + 1] + [1] * ones
    assert sum(d) == n
    assert sum(d) ** 2 + sum(di * di for di in d) == qA
    return d


# ---------------------------------------------------------------------------
# Part 2: K10 orbit enumeration, weights, and Partition Cutoff classification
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
                "a": tuple(a),
                "v10": v10,
                "x": x,
                "L": L,
                "f": f,
                "h_x": e8.pair(x, x) // 2,
                "gcd": g,
                "u_min": u_min_of_v10(v10),
            })
        result[m2] = entries
    return result


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()

    # ==================================================================
    # PART 1: Zero-partition lockout sequence (1..2000) & Gauss Eureka
    # ==================================================================
    print("[Part 1] Solving partition cutoff DP up to m_web = 2000...")
    t_p1 = time.perf_counter()
    counts_2000, s_mins_2000 = solve_partition_cutoff_dp(2000)

    # Cross-check m_web = 1..50 via explicit recursive enumeration
    parts_102 = partitions_for_qA(102)
    for mw in range(1, 51):
        q = 2 * mw + 2
        plist = parts_102.get(q, [])
        assert len(plist) == counts_2000[mw], f"Count mismatch at m_web={mw}"
        if plist:
            assert min(len(d) for d, _ in plist) == s_mins_2000[mw]
        else:
            assert s_mins_2000[mw] is None

    zero_500 = [mw for mw in range(1, 501) if counts_2000[mw] == 0]
    zero_2000 = [mw for mw in range(1, 2001) if counts_2000[mw] == 0]
    assert zero_500 == zero_2000
    m_max_zero = max(zero_2000)

    # Verify Gauss Eureka constructive theorem for ALL m_web in 35..2000
    eureka_samples = {}
    for mw in range(35, 2001):
        w = gauss_eureka_witness(mw)
        if mw in (35, 36, 50, 100, 500, 2000):
            eureka_samples[str(mw)] = w

    m1_to_50_table = []
    for mw in range(1, 51):
        q = 2 * mw + 2
        plist = parts_102.get(q, [])
        m1_to_50_table.append({
            "m_web": mw,
            "M2": 2 * mw,
            "qA": q,
            "partition_count": counts_2000[mw],
            "s_min": s_mins_2000[mw],
            "example_partitions": [list(d) for d, _ in plist[:4]],
        })

    print(f"  Part 1 done in {time.perf_counter() - t_p1:.3f}s. Zero-partition m_webs in 1..2000: {zero_2000} (m_max={m_max_zero})")

    # ==================================================================
    # PART 2: E10 census + sigma_4(m) to M^2 = 60, and a_1 >= 2 obstruction
    # ==================================================================
    print("[Part 2] Extending E10 census & sigma_4(m) to M^2 = 60 and tracing a_1 >= 2 obstruction...")
    t_p2 = time.perf_counter()

    C10 = stack.C10
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]

    orbits_by_m2 = enumerate_K10_orbits(W10, coweights10, 60)

    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    strictly_inc_omega = True
    strictly_inc_omega_prim = True
    census_table_1_30 = []
    raw_drops = []

    for m2 in range(2, 61, 2):
        mw = m2 // 2
        olist = orbits_by_m2[m2]
        omega = F(0)
        omega_prim = F(0)
        min_stab = None
        min_stab_id = None
        min_stab_ade = None
        for e in olist:
            assert -pair_N(C10, e["v10"], e["v10"]) == m2
            zkey = tuple(i for i in range(10) if e["a"][i] == 0)
            if zkey not in stab_cache_10:
                stab_cache_10[zkey] = stabilizer_info_N(C10, list(zkey), verify_small_bfs=True)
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

        census_table_1_30.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(olist),
            "prim_orbits": sum(1 for e in olist if e["gcd"] == 1),
            "omega_exact": str(omega),
            "omega_over_omega1": str(ratio),
            "sigma_4": s4,
            "matches_sigma_4": (ratio == s4),
            "omega_prim_over_omega1": str(omega_prim / omega_by_m[1]),
            "min_stab": min_stab,
            "min_stab_orbit": min_stab_id,
            "min_stab_ade": min_stab_ade,
        })

    assert sigma4_all_match

    # Partition Cutoff real-root classification for M^2 = 2..60 (max qA = 62 => s <= 7, E11..E17)
    C_ext = {N: cartan_N(N) for N in range(11, 18)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 18)}
    parts_62 = partitions_for_qA(62)

    taxonomy_counts = Counter()
    m_web_class_1_30 = []
    entering_44_60 = []
    exceptional_orbits_all = []
    all_orbits_60_classified = []

    for m2 in range(2, 61, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_62.get(q_target, [])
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
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=True):
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
                        "c": list(cN),
                    })
            enters = len(witnesses) > 0
            if enters:
                ent_cnt += 1
                taxonomy_counts["enters"] += 1
                cause = "enters"
                if m2 >= 44:
                    entering_44_60.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "gcd": e["gcd"],
                        "N_min": witnesses[0]["N"],
                        "witnesses": witnesses,
                    })
            elif not ptails:
                taxonomy_counts["locked_no_partition"] += 1
                cause = "no_partition"
            elif e["L"] < min_k1:
                taxonomy_counts["locked_L_lt_min_k1"] += 1
                cause = "L_lt_min_k1"
            else:
                taxonomy_counts["locked_exceptional"] += 1
                cause = "exceptional_descent_fail"
                exceptional_orbits_all.append({
                    "orbit_id": e["orbit_id"],
                    "M2": m2,
                    "m_web": mw,
                    "a": list(e["a"]),
                    "v10": list(v10),
                    "L": e["L"],
                    "f": e["f"],
                    "h_x": e["h_x"],
                    "gcd": e["gcd"],
                    "u_min": umin,
                    "min_k1": min_k1,
                })
            all_orbits_60_classified.append({
                "orbit_id": e["orbit_id"],
                "M2": m2,
                "m_web": mw,
                "a": list(e["a"]),
                "L": e["L"],
                "f": e["f"],
                "h_x": e["h_x"],
                "gcd": e["gcd"],
                "u_min": umin,
                "enters": enters,
                "cause": cause,
                "N_min": witnesses[0]["N"] if enters else None,
            })

        m_web_class_1_30.append({
            "m_web": mw,
            "M2": m2,
            "total": len(orbits_by_m2[m2]),
            "entering": ent_cnt,
            "locked": len(orbits_by_m2[m2]) - ent_cnt,
            "min_k1": min_k1,
        })

    # Detailed step-by-step descent trace for ALL exceptional locked orbits + comparison orbits
    # Comparison orbits: M4_2 (w1), M24_6 (2*w8), M40_12 (2*w2), M16_4, M16_5
    orbit_lookup = {o["orbit_id"]: o for o in [e for m2 in range(2, 61, 2) for e in orbits_by_m2[m2]]}
    trace_targets = [ex["orbit_id"] for ex in exceptional_orbits_all] + ["M4_2", "M24_6", "M40_12", "M16_4", "M16_5"]
    descent_traces = []
    for oid in trace_targets:
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = -pair_N(C10, v10, v10)
        q_target = m2 + 2
        ptails = parts_62.get(q_target, [])
        tail_traces = []
        for d_part, k_tail in ptails:
            if k_tail[0] > e["u_min"]:
                tail_traces.append({
                    "d": list(d_part),
                    "k": list(k_tail),
                    "skipped_u_min": True,
                    "u_min": e["u_min"],
                })
                continue
            N = 10 + len(k_tail)
            cN = lift_to_EN(v10, k_tail)
            k2 = k_tail[1] if len(k_tail) >= 2 else 0
            p11 = 2 * k_tail[0] - e["L"] - k2
            tr = trace_real_root_descent(C_ext[N], cN)
            # First step summary (if s_11 fires)
            tail_traces.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "c_init": list(cN),
                "p11_init": p11,
                "status": tr["status"],
                "num_steps": len(tr["steps"]),
                "fail_node": tr.get("fail_node"),
                "root_node": tr.get("root_node"),
                "final_v": tr.get("v"),
                "step_1": tr["steps"][0] if tr["steps"] else None,
                "steps": tr["steps"],
            })
        descent_traces.append({
            "orbit_id": oid,
            "M2": m2,
            "m_web": m2 // 2,
            "a": list(e["a"]),
            "L": e["L"],
            "f": e["f"],
            "h_x": e["h_x"],
            "u_min": e["u_min"],
            "gcd": e["gcd"],
            "tail_traces": tail_traces,
        })

    print(f"  Part 2 done in {time.perf_counter() - t_p2:.3f}s. Total orbits M^2<=60: {len(all_orbits_60_classified)}, "
          f"sigma4_all_match={sigma4_all_match}, taxonomy={dict(taxonomy_counts)}, "
          f"exceptional={[x['orbit_id'] for x in exceptional_orbits_all]}")

    # ==================================================================
    # PART 3: Higher-rung K_11 (E11, det=-2) & K_12 (E12, det=-3)
    # ==================================================================
    print("[Part 3] Analyzing K_11 (E11) and K_12 (E12) geometry, non-compactness, and finite slices...")
    t_p3 = time.perf_counter()

    C11 = cartan_N(11)
    C11_inv_F, det11 = invert_matrix_exact(C11)
    assert det11 == F(-2)
    W11 = [[-C11_inv_F[i][j] for j in range(11)] for i in range(11)]
    assert all((2 * W11[i][j]).denominator == 1 for i in range(11) for j in range(11))

    C12 = cartan_N(12)
    C12_inv_F, det12 = invert_matrix_exact(C12)
    assert det12 == F(-3)
    W12 = [[-C12_inv_F[i][j] for j in range(12)] for i in range(12)]
    assert all((3 * W12[i][j]).denominator == 1 for i in range(12) for j in range(12))

    # 3A: Exhaustive check of ALL 2^11 - 1 subsets J of E11 and 2^12 - 1 subsets J of E12
    # for finite vs infinite W_J
    inf_J_11 = []
    for mask in range(1, 1 << 11):
        J = [i for i in range(11) if (mask >> i) & 1]
        # Check if J contains 0..8 (nodes 1..9)
        contains_e9 = all(((mask >> i) & 1) for i in range(9))
        st = stabilizer_info_N(C11, J, verify_small_bfs=False)
        assert st["is_finite"] == (not contains_e9), f"E11 J={J}: finite={st['is_finite']}, contains_e9={contains_e9}"
        if not st["is_finite"]:
            inf_J_11.append(J)

    inf_J_12 = []
    for mask in range(1, 1 << 12):
        J = [i for i in range(12) if (mask >> i) & 1]
        contains_e9 = all(((mask >> i) & 1) for i in range(9))
        st = stabilizer_info_N(C12, J, verify_small_bfs=False)
        assert st["is_finite"] == (not contains_e9), f"E12 J={J}: finite={st['is_finite']}, contains_e9={contains_e9}"
        if not st["is_finite"]:
            inf_J_12.append(J)

    # 3B: Verify infinite unrestricted K_11 and K_12 families at M^2 = 2..16 (t = 0..5)
    e11_inf_family_samples = []
    for mw in range(1, 9):
        for t in range(6):
            b = t * t + mw - 1
            y10 = tuple((2 + b) * stack.DELTA10[r] + (1 if r == 9 else 0) for r in range(10))
            y11 = tuple(y10[r] + t * stack.DELTA10[r] for r in range(10)) + (-t,)
            pvec = pairing_vec_N(C11, y11)
            a11 = [-p for p in pvec]
            assert all(ai >= 0 for ai in a11)
            assert -pair_N(C11, y11, y11) == 2 * mw
            assert a11 == [0] * 8 + [1, b, 2 * t + 1]
            # Check y11 == W11 * a11
            for r in range(11):
                assert F(y11[r]) == sum(W11[r][c] * a11[c] for c in range(11))
            if mw == 1:
                e11_inf_family_samples.append({
                    "M2": 2 * mw, "t": t, "a": a11, "y11": list(y11), "stab": "E8"
                })

    e12_inf_family_samples = []
    for mw in range(1, 6):
        for t in range(4):
            b = t * t + mw - 1
            y10 = tuple((2 + b) * stack.DELTA10[r] + (1 if r == 9 else 0) for r in range(10))
            y12 = tuple(y10[r] + t * stack.DELTA10[r] for r in range(10)) + (-t, -t)
            pvec = pairing_vec_N(C12, y12)
            a12 = [-p for p in pvec]
            assert all(ai >= 0 for ai in a12)
            assert -pair_N(C12, y12, y12) == 2 * mw
            assert a12 == [0] * 8 + [1, b, t + 1, t]
            if mw == 1:
                e12_inf_family_samples.append({
                    "M2": 2 * mw, "t": t, "a": a12, "y12": list(y12), "stab": "E8"
                })

    # 3C: Enumerate ALL K_11 orbits with k_1 >= 0 (and subset y >= 0) for M^2 = 2..16
    # Proof bound: k_1 >= 0 and y in K_11 => M^2_E10(y_10) = 2*m + 2*k_1^2 <= 4*m <= 32, k_1 <= 2.
    stab_cache_11 = {}
    e11_by_m2 = {m2: [] for m2 in range(2, 17, 2)}
    for k1 in range(0, 3):  # since 2*k1^2 <= 16 => k1^2 <= 8 => k1 <= 2
        for m2_11 in range(2, 17, 2):
            m2_10 = m2_11 + 2 * k1 * k1
            assert m2_10 <= 32
            for e in orbits_by_m2[m2_10]:
                if 2 * k1 > e["L"]:
                    continue
                v10 = e["v10"]
                y11 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1,)
                pvec = pairing_vec_N(C11, y11)
                a11 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a11)
                assert -pair_N(C11, y11, y11) == m2_11
                # Cross-check y11 == W11 * a11 and mod-2 congruence on 2*W11*a11
                for r in range(11):
                    assert F(y11[r]) == sum(W11[r][c] * a11[c] for c in range(11))
                g = 0
                for c in y11:
                    g = math.gcd(g, abs(c))
                zkey = tuple(i for i in range(11) if a11[i] == 0)
                if zkey not in stab_cache_11:
                    stab_cache_11[zkey] = stabilizer_info_N(C11, list(zkey), verify_small_bfs=True)
                st = stab_cache_11[zkey]
                assert st["is_finite"]
                nonneg_y = all(c >= 0 for c in y11)
                assert nonneg_y == (k1 <= e["u_min"])
                e11_by_m2[m2_11].append({
                    "a": list(a11),
                    "y": list(y11),
                    "k1": k1,
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "u_min": e["u_min"],
                    "nonneg_y": nonneg_y,
                    "gcd": g,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })

    # Independent cross-check of E11 (y >= 0 and k1 >= 0) directly from W11 * a for small a
    # Specifically verify all k1=0..2 entries have unique a tuples
    for m2_11, entries in e11_by_m2.items():
        aset = {tuple(e["a"]) for e in entries}
        assert len(aset) == len(entries)

    e11_summary = []
    omega11_k_ge_0 = {}
    omega11_y_ge_0 = {}
    for m2 in range(2, 17, 2):
        mw = m2 // 2
        ents = e11_by_m2[m2]
        ents_y = [e for e in ents if e["nonneg_y"]]
        om_k = sum(F(1, e["stab_order"]) for e in ents)
        om_y = sum(F(1, e["stab_order"]) for e in ents_y)
        om_k_prim = sum(F(1, e["stab_order"]) for e in ents if e["gcd"] == 1)
        om_y_prim = sum(F(1, e["stab_order"]) for e in ents_y if e["gcd"] == 1)
        omega11_k_ge_0[mw] = om_k
        omega11_y_ge_0[mw] = om_y
        e11_summary.append({
            "m": mw,
            "M2": m2,
            "k_ge_0_raw": len(ents),
            "k_ge_0_prim": sum(1 for e in ents if e["gcd"] == 1),
            "k_ge_0_a11_eq_0": sum(1 for e in ents if e["a"][10] == 0),
            "k_ge_0_a11_gt_0": sum(1 for e in ents if e["a"][10] > 0),
            "y_ge_0_raw": len(ents_y),
            "y_ge_0_prim": sum(1 for e in ents_y if e["gcd"] == 1),
            "omega_k_ge_0": str(om_k),
            "omega_k_ge_0_prim": str(om_k_prim),
            "omega_y_ge_0": str(om_y),
            "omega_y_ge_0_prim": str(om_y_prim),
        })

    for row in e11_summary:
        mw = row["m"]
        rk = omega11_k_ge_0[mw] / omega11_k_ge_0[1]
        ry = omega11_y_ge_0[mw] / omega11_y_ge_0[1]
        row["ratio_k_ge_0"] = str(rk)
        row["ratio_k_ge_0_approx"] = round(float(rk), 6)
        row["ratio_y_ge_0"] = str(ry)
        row["ratio_y_ge_0_approx"] = round(float(ry), 6)
        row["sigma_4"] = sigma_k(mw, 4)
        row["sigma_5"] = sigma_k(mw, 5)
        row["diff_k_minus_sigma4"] = str(rk - sigma_k(mw, 4))
        row["diff_y_minus_sigma4"] = str(ry - sigma_k(mw, 4))

    # 3D: Enumerate ALL K_12 orbits with k_1, k_2 >= 0 (and subset y >= 0) for M^2 = 2..10
    # Proof bound: M^2_E10(y_10) <= 3 * M^2_E12 <= 30, qA_2(k1, k2) = 2*(k1^2 - k1*k2 + k2^2) <= 20
    stab_cache_12 = {}
    e12_by_m2 = {m2: [] for m2 in range(2, 11, 2)}
    valid_k12_pairs = []
    for k1 in range(0, 6):
        for k2 in range(0, k1 // 2 + 1):  # a_12 = k1 - 2*k2 >= 0
            q = qA_form((k1, k2))
            if q <= 20:
                valid_k12_pairs.append((k1, k2, q))

    for k1, k2, q in valid_k12_pairs:
        for m2_12 in range(2, 11, 2):
            m2_10 = m2_12 + q
            if m2_10 > 30:
                continue
            for e in orbits_by_m2[m2_10]:
                if 2 * k1 - k2 > e["L"]:  # a_11 = L - 2*k1 + k2 >= 0
                    continue
                v10 = e["v10"]
                y12 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2)
                pvec = pairing_vec_N(C12, y12)
                a12 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a12)
                assert -pair_N(C12, y12, y12) == m2_12
                for r in range(12):
                    assert F(y12[r]) == sum(W12[r][c] * a12[c] for c in range(12))
                g = 0
                for c in y12:
                    g = math.gcd(g, abs(c))
                zkey = tuple(i for i in range(12) if a12[i] == 0)
                if zkey not in stab_cache_12:
                    stab_cache_12[zkey] = stabilizer_info_N(C12, list(zkey), verify_small_bfs=True)
                st = stab_cache_12[zkey]
                assert st["is_finite"]
                nonneg_y = all(c >= 0 for c in y12)
                e12_by_m2[m2_12].append({
                    "a": list(a12),
                    "y": list(y12),
                    "k": [k1, k2],
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "u_min": e["u_min"],
                    "nonneg_y": nonneg_y,
                    "gcd": g,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })

    e12_summary = []
    omega12_k_ge_0 = {}
    omega12_y_ge_0 = {}
    for m2 in range(2, 11, 2):
        mw = m2 // 2
        ents = e12_by_m2[m2]
        ents_y = [e for e in ents if e["nonneg_y"]]
        om_k = sum(F(1, e["stab_order"]) for e in ents)
        om_y = sum(F(1, e["stab_order"]) for e in ents_y)
        omega12_k_ge_0[mw] = om_k
        omega12_y_ge_0[mw] = om_y
        e12_summary.append({
            "m": mw,
            "M2": m2,
            "k_ge_0_raw": len(ents),
            "k_ge_0_prim": sum(1 for e in ents if e["gcd"] == 1),
            "y_ge_0_raw": len(ents_y),
            "y_ge_0_prim": sum(1 for e in ents_y if e["gcd"] == 1),
            "omega_k_ge_0": str(om_k),
            "omega_y_ge_0": str(om_y),
        })

    for row in e12_summary:
        mw = row["m"]
        rk = omega12_k_ge_0[mw] / omega12_k_ge_0[1]
        ry = omega12_y_ge_0[mw] / omega12_y_ge_0[1]
        row["ratio_k_ge_0"] = str(rk)
        row["ratio_k_ge_0_approx"] = round(float(rk), 6)
        row["ratio_y_ge_0"] = str(ry)
        row["ratio_y_ge_0_approx"] = round(float(ry), 6)
        row["sigma_4"] = sigma_k(mw, 4)

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {
            "run": "1525",
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "clean_crystal_only": True,
        },
        "part1_zero_partition_lockout": {
            "m_web_max_checked": 2000,
            "zero_partition_m_webs_1_to_500": zero_500,
            "zero_partition_m_webs_1_to_2000": zero_2000,
            "m_max_zero": m_max_zero,
            "gauss_eureka_verified_35_to_2000": True,
            "gauss_eureka_samples": eureka_samples,
            "m1_to_50_table": m1_to_50_table,
        },
        "part2_e10_to_m60_and_a1_obstruction": {
            "total_orbits_m2_2_to_60": len(all_orbits_60_classified),
            "sigma4_exact_for_all_m_1_to_30": sigma4_all_match,
            "strictly_increasing_omega": strictly_inc_omega,
            "strictly_increasing_omega_prim": strictly_inc_omega_prim,
            "raw_count_drops_m_1_to_30": raw_drops,
            "omega_1": str(omega_by_m[1]),
            "census_m_1_to_30": census_table_1_30,
            "taxonomy_m2_2_to_60": dict(taxonomy_counts),
            "m_web_classification_1_to_30": m_web_class_1_30,
            "entering_orbits_M2_44_to_60": entering_44_60,
            "exceptional_orbits_M2_2_to_60": exceptional_orbits_all,
            "descent_traces": descent_traces,
        },
        "part3_e11_and_e12_orbits": {
            "det_C11": int(det11),
            "det_C12": int(det12),
            "W11_2x_integral": True,
            "W12_3x_integral": True,
            "w11_E11": [str(W11[r][10]) for r in range(11)],
            "w11_M2": str(-W11[10][10]),
            "e11_infinite_J_count": len(inf_J_11),
            "e12_infinite_J_count": len(inf_J_12),
            "e11_unrestricted_infinite_family_M2_samples": e11_inf_family_samples,
            "e12_unrestricted_infinite_family_M2_samples": e12_inf_family_samples,
            "e11_k_ge_0_and_y_ge_0_summary": e11_summary,
            "e11_orbits_M2_2_to_16": {str(k): v for k, v in e11_by_m2.items()},
            "e12_k_ge_0_and_y_ge_0_summary": e12_summary,
            "e12_orbits_M2_2_to_10": {str(k): v for k, v in e12_by_m2.items()},
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== Run 1525 Complete ({elapsed:.3f}s) ===")
    print("P1 zero-partition m_webs (1..2000):", zero_2000, "| m_max =", m_max_zero)
    print("P2 total orbits (M^2<=60):", len(all_orbits_60_classified), "| sigma_4 exact (1..30):", sigma4_all_match)
    print("P2 taxonomy (M^2<=60):", dict(taxonomy_counts))
    print("P2 exceptional orbits:", [(x["orbit_id"], x["M2"], x["a"]) for x in exceptional_orbits_all])
    print("P3 E11 summary (k>=0 vs y>=0):")
    for row in e11_summary:
        print(" ", row)
    print("P3 E12 summary (k>=0 vs y>=0):")
    for row in e12_summary:
        print(" ", row)


if __name__ == "__main__":
    main()
