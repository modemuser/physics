"""Run 1520: Global W(E10) Body-Orbit Census (M^2 = 2..42),
Higher-Mass Real-Root Lockout Audit (E11..E15), and Kasner-Epoch Billiard Dynamics.

Clean crystal only (tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly labelled
approximations).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model  # noqa: E402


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


def pair_N(C, u, v):
    n = len(u)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def pairing_vec(C, v):
    n = len(v)
    return [sum(C[i][j] * v[j] for j in range(n)) for i in range(n)]


def mirror_node_N(C, idx, v):
    c = sum(C[idx][k] * v[k] for k in range(len(v)))
    return tuple(v[k] - (c if k == idx else 0) for k in range(len(v)))


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_pow(M, p):
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [list(row) for row in M]
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        p >>= 1
    return res


def mat_of_e10(fn):
    cols = [fn(tuple(1 if i == j else 0 for i in range(10))) for j in range(10)]
    return [[cols[j][i] for j in range(10)] for i in range(10)]


def preserves_c10(M):
    C10 = stack.C10
    n = 10
    mt_c = [[sum(M[k][i] * C10[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return mat_mul(mt_c, M) == C10


# ---------------------------------------------------------------------------
# Web coordinates and labels
# ---------------------------------------------------------------------------

def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def from_web(x, L, f):
    c8 = L + f
    return tuple(x[i] + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)


def half_sq8(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def m2_web(x, L, f):
    return 2 * L * f - e8.pair(x, x)


def e8_coset_kind(x):
    if all(c == 0 for c in x):
        return "zero (0)"
    if all(c % 2 == 0 for c in x):
        return "2*E8 (nonzero)"
    return "root coset (120)" if half_sq8(x) % 2 == 1 else "light coset (135)"


def sm_labels(x):
    c1, c3 = charges.colour(x)
    return {
        "colour": [c1, c3],
        "T3": str(charges.weak(x)),
        "hyper_A": str(charges.hyper_A(x)),
        "Q": str(charges.electric(x)),
    }


# ---------------------------------------------------------------------------
# Orthogonal ADE subsystem classification
# ---------------------------------------------------------------------------

def classify_ade_component(C10, nodes):
    n = len(nodes)
    adj = {u: [v for v in nodes if v != u and C10[u][v] == -1] for u in nodes}
    degs = sorted(len(adj[u]) for u in nodes)
    subC = [[C10[u][v] for v in nodes] for u in nodes]
    try:
        _, det_sub = invert_matrix_exact(subC)
        det_val = int(det_sub)
    except ValueError:
        det_val = 0

    if det_val <= 0:
        if det_val == 0 and n == 9:
            return "E9 (affine)", None
        return f"indefinite(n={n},det={det_val})", None

    if n == 1:
        return "A1", 2
    if all(d <= 2 for d in degs):
        return f"A{n}", n * (n + 1)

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
        return f"D{n}", 2 * n * (n - 1)
    if lens == [1, 2, 2]:
        return "E6", 72
    if lens == [1, 2, 3]:
        return "E7", 126
    if lens == [1, 2, 4]:
        return "E8", 240
    return f"other_finite(n={n},lens={lens})", None


def orthogonal_subsystem(C10, zero_nodes, verify_bfs=True):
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
                if v not in visited and C10[u][v] == -1:
                    visited.add(v)
                    dfs.append(v)
        comp.sort()
        comps.append(comp)

    labels = []
    formula_roots = 0
    is_finite = True
    for comp in comps:
        lbl, rcnt = classify_ade_component(C10, comp)
        labels.append(lbl)
        if rcnt is None:
            is_finite = False
        else:
            formula_roots += rcnt

    bfs_roots = formula_roots if is_finite else None
    if is_finite and verify_bfs:
        seen = set()
        todo = []
        for idx in zero_nodes:
            r = tuple(1 if j == idx else 0 for j in range(10))
            seen.add(r)
            todo.append(r)
        while todo:
            r = todo.pop()
            for idx in zero_nodes:
                w = mirror_node_N(C10, idx, r)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        bfs_roots = len(seen)
        assert bfs_roots == formula_roots, f"Mismatch {bfs_roots} != {formula_roots} for {labels}"

    return {
        "zero_nodes_1based": [i + 1 for i in zero_nodes],
        "dynkin_type": " + ".join(labels) if labels else "empty",
        "root_count": bfs_roots,
        "is_finite": is_finite,
    }


# ---------------------------------------------------------------------------
# A_m enumeration and E_(10+m) real-root test
# ---------------------------------------------------------------------------

def enum_am_vectors(m, max_sq, nonneg_only=False):
    bound = math.isqrt(max_sq)
    res = []

    def rec(idx, prev_k, cur_sq, cur_k):
        if idx == m:
            tot = cur_sq + prev_k * prev_k
            if tot <= max_sq:
                res.append((tot, tuple(cur_k)))
            return
        d_lo = 0 if (nonneg_only and idx == 0) else -bound
        for d in range(d_lo, bound + 1):
            nxt = prev_k + d if idx > 0 else d
            if nonneg_only and nxt < 0:
                continue
            nsq = cur_sq + d * d
            if nsq <= max_sq:
                cur_k.append(nxt)
                rec(idx + 1, nxt, nsq, cur_k)
                cur_k.pop()

    rec(0, 0, 0, [])
    return res


def is_real_root_N(C_N, c):
    if pair_N(C_N, c, c) != 2:
        return False
    if all(x >= 0 for x in c):
        v = list(c)
    elif all(x <= 0 for x in c):
        v = [-x for x in c]
    else:
        return False
    n = len(v)
    while True:
        nz = [i for i, x in enumerate(v) if x != 0]
        if len(nz) == 1 and v[nz[0]] == 1:
            return True
        pvec = pairing_vec(C_N, v)
        j = next((i for i in range(n) if pvec[i] > 0), None)
        if j is None:
            return False
        v[j] -= pvec[j]
        if v[j] < 0:
            return False


def trace_real_root_descent(C_N, c):
    """Return step-by-step descent trace (used to document lockout obstructions)."""
    v = list(c)
    steps = []
    for _ in range(100):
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


def lift_to_EN(v10, k):
    k1 = k[0]
    return tuple(v10[i] - k1 * stack.DELTA10[i] for i in range(10)) + tuple(k)


# ---------------------------------------------------------------------------
# Characteristic polynomials and Sturm root isolation (for T10_left(r))
# ---------------------------------------------------------------------------

def charpoly_int(M):
    n = len(M)
    coeffs = [1]
    B = [list(row) for row in M]
    for k in range(1, n + 1):
        tr = sum(B[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        if k < n:
            Bp = [[B[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
            B = mat_mul(M, Bp)
    return coeffs


def poly_eval(p, t):
    res = F(0)
    for c in p:
        res = res * t + c
    return res


def poly_div_linear(p, r):
    q = []
    acc = 0
    for c in p:
        acc = acc * r + c
        q.append(acc)
    rem = q.pop()
    return q, rem


def poly_div_exact(p, d):
    p = list(p)
    deg_p = len(p) - 1
    deg_d = len(d) - 1
    if deg_p < deg_d:
        return [0], p
    q = [0] * (deg_p - deg_d + 1)
    for i in range(deg_p - deg_d + 1):
        lead = p[i]
        q[i] = lead
        if lead != 0:
            for j in range(len(d)):
                p[i + j] -= lead * d[j]
    rem = p[deg_p - deg_d + 1:]
    while rem and rem[0] == 0:
        rem.pop(0)
    return q, rem


def poly_deriv(p):
    n = len(p) - 1
    return [p[i] * (n - i) for i in range(n)]


def poly_rem_frac(a, b):
    a = [F(x) for x in a]
    b = [F(x) for x in b]
    while b and b[0] == 0:
        b.pop(0)
    while len(a) >= len(b) and a:
        if a[0] != 0:
            fac = a[0] / b[0]
            for j in range(len(b)):
                a[j] -= fac * b[j]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def sturm_chain(p):
    chain = [[F(x) for x in p], [F(x) for x in poly_deriv(p)]]
    while len(chain[-1]) > 1:
        r = poly_rem_frac(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-x for x in r])
    return chain


def sign_changes(vals):
    nz = [v for v in vals if v != 0]
    if len(nz) <= 1:
        return 0
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))


def sturm_count(chain, a, b):
    va = [poly_eval(f, F(a)) for f in chain]
    vb = [poly_eval(f, F(b)) for f in chain]
    return sign_changes(va) - sign_changes(vb)


def poly_max_real_root(p):
    rem_p = list(p)
    for r in (1, -1):
        while True:
            q, rem = poly_div_linear(rem_p, r)
            if rem == 0:
                rem_p = q
            else:
                break
    if len(rem_p) <= 1:
        return 1.0
    bound = 1 + max(abs(c) for c in rem_p[1:])
    chain = sturm_chain(rem_p)
    n_real = sturm_count(chain, -bound, bound)

    def isolate(lo, hi, cnt):
        if cnt == 0:
            return []
        if cnt == 1:
            return [(lo, hi)]
        mid = (lo + hi) / 2
        while poly_eval(rem_p, mid) == 0:
            mid = (mid + hi) / 2
        c_left = sturm_count(chain, lo, mid)
        return isolate(lo, mid, c_left) + isolate(mid, hi, cnt - c_left)

    intervals = isolate(F(-bound), F(bound), n_real)
    roots = []
    for lo, hi in intervals:
        for _ in range(70):
            mid = (lo + hi) / 2
            v_lo = poly_eval(rem_p, lo)
            v_mid = poly_eval(rem_p, mid)
            if v_mid == 0:
                lo = hi = mid
                break
            if (v_lo > 0) != (v_mid > 0):
                hi = mid
            else:
                lo = mid
        roots.append(float((lo + hi) / 2))
    return max(roots) if roots else 1.0


def poly_str(p):
    deg = len(p) - 1
    terms = []
    for i, c in enumerate(p):
        if c == 0:
            continue
        k = deg - i
        sign = "+" if c > 0 else "-"
        ac = abs(c)
        if k == 0:
            t = f"{ac}"
        elif k == 1:
            t = "t" if ac == 1 else f"{ac}*t"
        else:
            t = f"t^{k}" if ac == 1 else f"{ac}*t^{k}"
        if not terms:
            terms.append(t if c > 0 else f"-{t}")
        else:
            terms.append(f" {sign} {t}")
    return "".join(terms) if terms else "0"


# ---------------------------------------------------------------------------
# Billiard reduction and Kasner-epoch extraction
# ---------------------------------------------------------------------------

def billiard_reduce(C10, v, strategy="min_idx", max_steps=500000):
    cur = list(v)
    seq = []
    p = pairing_vec(C10, cur)
    for _ in range(max_steps):
        if strategy == "min_idx":
            idx = next((i for i in range(10) if p[i] > 0), None)
        elif strategy == "max_idx":
            idx = next((i for i in range(9, -1, -1) if p[i] > 0), None)
        elif strategy == "max_pair":
            pos = [i for i in range(10) if p[i] > 0]
            idx = max(pos, key=lambda i: (p[i], -i)) if pos else None
        else:
            raise ValueError(strategy)
        if idx is None:
            return {
                "v0": tuple(cur),
                "bounces": len(seq),
                "seq": seq,
                "e9_bounces": sum(1 for s in seq if s <= 9),
                "s10_bounces": sum(1 for s in seq if s == 10),
            }
        c = p[idx]
        cur[idx] -= c
        for j in range(10):
            if C10[j][idx] != 0:
                p[j] -= c * C10[j][idx]
        seq.append(idx + 1)
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


def kasner_epochs(seq):
    """Split bounce sequence by s_10 (10) into E9 epoch lengths."""
    epochs = []
    cur = 0
    for s in seq:
        if s == 10:
            epochs.append(cur)
            cur = 0
        else:
            cur += 1
    epochs.append(cur)
    return epochs


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    C10 = stack.C10
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights = [tuple(W[r][i] for r in range(10)) for i in range(10)]

    # ==================================================================
    # PART 1: Complete global W(E10) body-orbit census for M^2 = 2..42
    # ==================================================================
    M2_MAX = 42
    orbits_by_m2 = {m2: [] for m2 in range(2, M2_MAX + 1, 2)}
    a_cur = [0] * 10

    def backtrack_a(idx):
        if idx == 9:
            if sum(a_cur[:9]) == 0:
                return
            m2_9 = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(9) for j in range(9))
            if m2_9 > M2_MAX:
                return
            lin = 2 * sum(a_cur[i] * W[i][9] for i in range(9))
            max_a10 = (M2_MAX - m2_9) // lin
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
            if m2_part > M2_MAX:
                break
            backtrack_a(idx + 1)
            val += 1
        a_cur[idx] = 0

    backtrack_a(0)

    w9_v = coweights[8]
    coweight_L = [to_web(w)[1] for w in coweights]
    detailed_orbits_m2_le_20 = {}
    census_summary = []
    orth_cache = {}
    total_orbits_42 = 0
    total_prim_42 = 0
    all_finite_ade = True

    for m2 in range(2, M2_MAX + 1, 2):
        olist = sorted(orbits_by_m2[m2], key=lambda a: (
            sum(a[i] * coweight_L[i] for i in range(10)),
            a,
        ))
        prim_cnt = 0
        nonprim_cnt = 0
        gcd_hist = Counter()
        new_corners = []
        ade_types = Counter()
        level1_count = 0
        entries_m2 = []

        for orb_idx, a in enumerate(olist):
            v10 = tuple(sum(a[i] * coweights[i][r] for i in range(10)) for r in range(10))
            assert -pair_N(C10, v10, v10) == m2
            x, L, f = to_web(v10)
            g = 0
            for c in v10:
                g = math.gcd(g, abs(c))
            gcd_hist[g] += 1
            if g == 1:
                prim_cnt += 1
            else:
                nonprim_cnt += 1
            if L == 1:
                level1_count += 1
            for i in range(9):
                if a[i] == 1 and all(a[j] == 0 for j in range(10) if j != i):
                    new_corners.append(f"w_{i+1}")

            zkey = tuple(i for i in range(10) if a[i] == 0)
            if zkey not in orth_cache:
                orth_cache[zkey] = orthogonal_subsystem(C10, list(zkey), verify_bfs=True)
            orth = orth_cache[zkey]
            if not orth["is_finite"]:
                all_finite_ade = False
            ade_types[f"{orth['dynkin_type']}({orth['root_count']})"] += 1

            if m2 <= 20:
                p_w9 = -pair_N(C10, w9_v, v10)
                cosh2_w9 = F(p_w9 * p_w9, 2 * m2)
                dist_w9 = math.acosh(math.sqrt(float(cosh2_w9))) if cosh2_w9 > 1 else 0.0
                entries_m2.append({
                    "orbit_id": f"M{m2}_{orb_idx + 1}",
                    "a": list(a),
                    "v10": list(v10),
                    "web": {"x": list(x), "L": L, "f": f},
                    "h_x": half_sq8(x),
                    "gcd": g,
                    "primitive": (g == 1),
                    "x_coset": e8_coset_kind(x),
                    "orth": orth,
                    "cosh2_from_w9": str(cosh2_w9),
                    "dist_from_w9_approx": round(dist_w9, 8),
                })

        if m2 <= 20:
            detailed_orbits_m2_le_20[str(m2)] = entries_m2

        total_orbits_42 += len(olist)
        total_prim_42 += prim_cnt
        census_summary.append({
            "M2": m2,
            "m_web": m2 // 2,
            "total": len(olist),
            "primitive": prim_cnt,
            "non_primitive": nonprim_cnt,
            "gcd_hist": {str(k): v for k, v in sorted(gcd_hist.items())},
            "new_corners": new_corners,
            "level1_orbits": level1_count,
            "ade_types": dict(sorted(ade_types.items())),
        })

    # Verify CRY-297 counts for M^2 = 2..16
    assert [row["total"] for row in census_summary[:8]] == [1, 2, 2, 3, 3, 4, 3, 6]
    assert all_finite_ade

    # Detect non-monotonic drops and plateaus
    drops = []
    plateaus = []
    for idx in range(1, len(census_summary)):
        prev = census_summary[idx - 1]
        cur = census_summary[idx]
        if cur["total"] < prev["total"]:
            drops.append({"from_M2": prev["M2"], "to_M2": cur["M2"], "from": prev["total"], "to": cur["total"]})
        elif cur["total"] == prev["total"]:
            plateaus.append({"from_M2": prev["M2"], "to_M2": cur["M2"], "count": cur["total"]})

    # ==================================================================
    # PART 2: Real-root lockout audit (M^2 = 2..20 in E11..E15 + level-1)
    # ==================================================================
    C_ext = {N: cartan_N(N) for N in range(11, 16)}
    am_by_m_sq = {}
    for m_ext in range(1, 6):
        vecs = enum_am_vectors(m_ext, 22, nonneg_only=False)
        by_sq = {}
        for sq, k in vecs:
            by_sq.setdefault(sq, []).append(k)
        am_by_m_sq[m_ext] = by_sq

    real_root_audit = []
    first_entry_by_mweb = {}
    arrow_in_label_all_ok = True

    for m2 in range(2, 21, 2):
        m_web = m2 // 2
        target_sq = m2 + 2
        entries = detailed_orbits_m2_le_20[str(m2)]
        per_m_summary = {"m_web": m_web, "M2": m2, "total_orbits": len(entries)}
        rung_counts = {f"E{N}": 0 for N in range(11, 16)}
        first_rung = None

        for e in entries:
            v10 = tuple(e["v10"])
            ext_real = {}
            for N in range(11, 16):
                m_ext = N - 10
                CN = C_ext[N]
                hits = []
                for k in am_by_m_sq[m_ext].get(target_sq, []):
                    cN = lift_to_EN(v10, k)
                    if is_real_root_N(CN, cN):
                        hits.append(list(k))
                        if not (k[0] >= 1 and all(kj >= 0 for kj in k)):
                            arrow_in_label_all_ok = False
                hits.sort()
                ext_real[f"E{N}"] = {
                    "count": len(hits),
                    "example_k": hits[:3],
                }
                if hits:
                    rung_counts[f"E{N}"] += 1
                    if first_rung is None or N < first_rung:
                        first_rung = N
            e["ext_real_roots"] = ext_real

        per_m_summary["orbits_entering"] = rung_counts
        per_m_summary["first_entry_rung"] = f"E{first_rung}" if first_rung else "none (up to E15)"
        real_root_audit.append(per_m_summary)
        first_entry_by_mweb[str(m_web)] = per_m_summary["first_entry_rung"]

    # Document M14_3 + (3, 1, 2, 1) obstruction in E14, plus E16..E18 check for m_web = 7
    m14_3_v10 = tuple(detailed_orbits_m2_le_20["14"][2]["v10"])
    m14_3_trace_3121 = trace_real_root_descent(C_ext[14], lift_to_EN(m14_3_v10, (3, 1, 2, 1)))

    m14_higher_check = {}
    for N in (16, 17, 18):
        m_ext = N - 10
        CN = cartan_N(N)
        k_nonneg = [k for sq, k in enum_am_vectors(m_ext, 16, nonneg_only=True) if sq == 16 and 1 <= k[0] <= 3]
        hits_by_orb = {}
        for e in detailed_orbits_m2_le_20["14"]:
            v10 = tuple(e["v10"])
            hits = [list(k) for k in k_nonneg if is_real_root_N(CN, lift_to_EN(v10, k))]
            hits_by_orb[e["orbit_id"]] = {"count": len(hits), "example_k": hits[:3]}
        m14_higher_check[f"E{N}"] = hits_by_orb

    # Level-1 (0, 1, m) check for m = 1..21 in E11..E15
    am_nonneg_44 = {}
    for m_ext in range(1, 6):
        vecs = enum_am_vectors(m_ext, 44, nonneg_only=True)
        by_sq = {}
        for sq, k in vecs:
            by_sq.setdefault(sq, []).append(k)
        am_nonneg_44[m_ext] = by_sq

    level1_audit = []
    for m in range(1, 22):
        v10 = from_web((0,) * 8, 1, m)
        target_sq = 2 * m + 2
        counts = {}
        for N in range(11, 16):
            m_ext = N - 10
            CN = C_ext[N]
            cnt = 0
            for k in am_nonneg_44[m_ext].get(target_sq, []):
                if is_real_root_N(CN, lift_to_EN(v10, k)):
                    cnt += 1
            counts[f"E{N}"] = cnt
        level1_audit.append({"m": m, "M2": 2 * m, "counts": counts})
    assert all(all(v == 0 for v in row["counts"].values()) for row in level1_audit)

    # ==================================================================
    # PART 3: Kasner-epoch billiard dynamics (T10, D10, T10_left(r))
    # ==================================================================
    F9_idx = [2, 1, 4, 6, 8]    # 1-based: 3, 2, 5, 7, 9
    G9_idx = [0, 3, 5, 7]       # 1-based: 1, 4, 6, 8
    F10_idx = [2, 1, 4, 6, 8]
    G10_idx = [0, 3, 5, 7, 9]

    M_F9 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for idx in F9_idx:
        M_F9 = mat_mul(mat_of_e10(lambda v, idx=idx: mirror_node_N(C10, idx, v)), M_F9)
    M_G9 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for idx in G9_idx:
        M_G9 = mat_mul(mat_of_e10(lambda v, idx=idx: mirror_node_N(C10, idx, v)), M_G9)
    M_T9 = mat_mul(M_G9, M_F9)
    M_s10 = mat_of_e10(lambda v: mirror_node_N(C10, 9, v))
    M_T10 = mat_mul(M_s10, M_T9)
    M_T9_30 = mat_pow(M_T9, 30)
    M_D10 = mat_mul(M_s10, M_T9_30)
    assert preserves_c10(M_T10) and preserves_c10(M_D10)

    v_start = from_web((0,) * 8, 1, 1)  # w_9
    v_interior = tuple(sum(coweights[i][r] for i in range(10)) for r in range(10))  # a = (1,...,1)

    # (a) T10^n on (0, 1, 1) for n = 1..40
    t10_traj = []
    cur = v_start
    prev_L = 0
    for n in range(1, 41):
        cur = mat_vec(M_T10, cur)
        r_min = billiard_reduce(C10, cur, "min_idx")
        r_steep = billiard_reduce(C10, cur, "max_pair")
        assert r_min["v0"] == v_start and r_min["bounces"] == r_steep["bounces"]
        ep_min = kasner_epochs(r_min["seq"])
        ep_steep = kasner_epochs(r_steep["seq"])
        L_n = r_min["bounces"]
        x_n, Ln, fn = to_web(cur)
        t10_traj.append({
            "n": n,
            "L_n": L_n,
            "delta_L": L_n - prev_L,
            "L_over_n_approx": round(L_n / n, 6),
            "web_L_f": [Ln, fn],
            "h_x": half_sq8(x_n),
            "min_idx_e9_s10": [r_min["e9_bounces"], r_min["s10_bounces"]],
            "steepest_e9_s10": [r_steep["e9_bounces"], r_steep["s10_bounces"]],
            "min_idx_epochs": ep_min,
            "steepest_epochs": ep_steep,
        })
        prev_L = L_n

    # (b) D10^n on (0, 1, 1) for n = 1..10
    d10_traj = []
    cur = v_start
    prev_L = 0
    for n in range(1, 11):
        cur = mat_vec(M_D10, cur)
        r_min = billiard_reduce(C10, cur, "min_idx")
        r_steep = billiard_reduce(C10, cur, "max_pair")
        assert r_min["v0"] == v_start and r_min["bounces"] == r_steep["bounces"]
        ep_min = kasner_epochs(r_min["seq"])
        L_n = r_min["bounces"]
        d10_traj.append({
            "n": n,
            "L_n": L_n,
            "delta_L": L_n - prev_L,
            "min_idx_e9_s10": [r_min["e9_bounces"], r_min["s10_bounces"]],
            "steepest_e9_s10": [r_steep["e9_bounces"], r_steep["s10_bounces"]],
            "min_idx_epochs": ep_min,
        })
        prev_L = L_n

    # (c) 240-root scan of T10_left(r) = s_{p(r)} * T9
    sm = standard_model.build()
    sm_by_idx = {r["i"]: r for r in sm["rows"]}
    poly_groups = {}
    for idx_r, r in enumerate(e8.ROOTS):
        p_r = from_web(r, 1, 0)  # h(r) = 1 => h(r) - 1 = 0
        assert pair_N(C10, p_r, p_r) == 2
        M_sp = mat_of_e10(lambda v, pr=p_r: tuple(v[k] - pair_N(C10, v, pr) * pr[k] for k in range(10)))
        M_T = mat_mul(M_sp, M_T9)
        cp = tuple(charpoly_int(M_T))
        if cp not in poly_groups:
            poly_groups[cp] = {
                "poly": list(cp),
                "poly_str": poly_str(cp),
                "lambda_approx": poly_max_real_root(cp),
                "roots": [],
            }
        poly_groups[cp]["roots"].append(idx_r)

    assert len(poly_groups) == 59
    sorted_polys = sorted(poly_groups.values(), key=lambda d: d["lambda_approx"])

    # Select representative roots: Lehmer min (70=a_e, 60=a_u included), plus low/high/max
    # Also check r_lehmer, a_e (idx 70), a_u (idx 60), r_max, and two intermediate roots
    idx_lehmer = sorted_polys[0]["roots"][0]
    idx_low_mid = sorted_polys[10]["roots"][0]
    idx_ae = 70
    idx_au = 60
    idx_high_mid = sorted_polys[45]["roots"][0]
    idx_max = sorted_polys[-1]["roots"][0]

    reps = [
        ("T10_raw (x0=0)", (0,) * 8, None, M_T10),
        ("r_lehmer", e8.ROOTS[idx_lehmer], idx_lehmer, None),
        ("r_poly11", e8.ROOTS[idx_low_mid], idx_low_mid, None),
        ("a_e (idx 70)", e8.ROOTS[idx_ae], idx_ae, None),
        ("a_u (idx 60)", e8.ROOTS[idx_au], idx_au, None),
        ("r_poly46", e8.ROOTS[idx_high_mid], idx_high_mid, None),
        ("r_max", e8.ROOTS[idx_max], idx_max, None),
    ]

    t10_left_runs = []
    N_LEFT_STEPS = 25
    for label, r_vec, r_idx, M_override in reps:
        if M_override is None:
            p_r = from_web(r_vec, 1, 0)
            M_sp = mat_of_e10(lambda v, pr=p_r: tuple(v[k] - pair_N(C10, v, pr) * pr[k] for k in range(10)))
            M_op = mat_mul(M_sp, M_T9)
        else:
            M_op = M_override
        assert preserves_c10(M_op)
        cp = charpoly_int(M_op)
        lam = poly_max_real_root(cp)
        cox_len_op = billiard_reduce(C10, mat_vec(M_op, v_interior), "min_idx")["bounces"]

        cur = v_start
        prev_L = 0
        steps = []
        for n in range(1, N_LEFT_STEPS + 1):
            cur = mat_vec(M_op, cur)
            r_min = billiard_reduce(C10, cur, "min_idx")
            assert r_min["v0"] == v_start
            ep = kasner_epochs(r_min["seq"])
            L_n = r_min["bounces"]
            x_n, Ln, fn = to_web(cur)
            steps.append({
                "n": n,
                "L_n": L_n,
                "delta_L": L_n - prev_L,
                "e9": r_min["e9_bounces"],
                "s10": r_min["s10_bounces"],
                "epochs": ep,
                "log_Lf_approx": round(math.log(Ln + fn), 6),
            })
            prev_L = L_n

        # Epoch stats at final step n=25
        final_ep = steps[-1]["epochs"]
        sm_info = sm_by_idx[r_idx] if r_idx is not None else None
        t10_left_runs.append({
            "label": label,
            "root_idx": r_idx,
            "root": list(r_vec),
            "sm_mem": sm_info["mem"] if (sm_info and sm_info["mem"]) else (sm_info["g"] if sm_info else "zero"),
            "sm_group": sm_info["g"] if sm_info else "zero",
            "lambda_approx": round(lam, 9),
            "log_lambda_approx": round(math.log(lam), 6),
            "coxeter_length_M": cox_len_op,
            "L_at_25": steps[-1]["L_n"],
            "delta_L_last5": [s["delta_L"] for s in steps[-5:]],
            "L_over_n_at_25_approx": round(steps[-1]["L_n"] / N_LEFT_STEPS, 4),
            "s10_at_25": steps[-1]["s10"],
            "e9_at_25": steps[-1]["e9"],
            "final_epochs": final_ep,
            "epoch_len_hist": dict(sorted(Counter(final_ep).items())),
            "steps": steps,
        })

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {"run": 1520, "elapsed_sec": elapsed, "det_C10": int(det10)},
        "part1_census_M2_to_42": {
            "total_orbits": total_orbits_42,
            "total_primitive": total_prim_42,
            "all_finite_ade": all_finite_ade,
            "drops": drops,
            "plateaus": plateaus,
            "by_M2": census_summary,
        },
        "part2_real_root_audit": {
            "summary_M2_2_to_20": real_root_audit,
            "first_entry_by_mweb": first_entry_by_mweb,
            "arrow_in_label_all_ok": arrow_in_label_all_ok,
            "m14_3_trace_3121_E14": m14_3_trace_3121,
            "m14_E16_to_E18_nonneg_k1_le_3": m14_higher_check,
            "level1_0_1_m_audit_1_to_21": level1_audit,
            "orbits_M2_2_to_20": detailed_orbits_m2_le_20,
        },
        "part3_kasner_billiard": {
            "T10_n_1_to_40": t10_traj,
            "D10_n_1_to_10": d10_traj,
            "T10_left_59_polys_count": len(sorted_polys),
            "T10_left_min_lambda_approx": round(sorted_polys[0]["lambda_approx"], 9),
            "T10_left_max_lambda_approx": round(sorted_polys[-1]["lambda_approx"], 9),
            "T10_left_representatives": t10_left_runs,
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(results, fp, indent=2)

    print(f"Run 1520 finished in {elapsed}s")
    print(f"\nPart 1: W(E10) orbits M^2 = 2..42: total={total_orbits_42}, primitive={total_prim_42}, all_finite_ade={all_finite_ade}")
    for row in census_summary:
        nc = ", ".join(row["new_corners"]) if row["new_corners"] else "-"
        print(f"  M^2={row['M2']:2d} (m={row['m_web']:2d}): total={row['total']:2d}, prim={row['primitive']:2d}, nonprim={row['non_primitive']:2d}, lvl1={row['level1_orbits']}, new={nc:4s}, ADEs={list(row['ade_types'].keys())}")
    print("Drops:", drops)
    print("Plateaus:", plateaus)

    print("\nPart 2: Real-root audit M^2 = 2..20 in E11..E15 (arrow_in_label_ok =", arrow_in_label_all_ok, "):")
    for row in real_root_audit:
        oc = row["orbits_entering"]
        print(f"  m_web={row['m_web']:2d} (M^2={row['M2']:2d}, orbs={row['total_orbits']:2d}): E11={oc['E11']}, E12={oc['E12']}, E13={oc['E13']}, E14={oc['E14']}, E15={oc['E15']} | first={row['first_entry_rung']}")
    print("M^2=14 (3,1,2,1) E14 trace:", m14_3_trace_3121)
    print("M^2=14 in E16..E18:", m14_higher_check)
    print("Level-1 (0,1,m) m=1..21 any hit?:", any(any(v > 0 for v in r["counts"].values()) for r in level1_audit))

    print("\nPart 3a: T10^n on (0,1,1) n=1..40:")
    for s in t10_traj:
        if s["n"] <= 15 or s["n"] >= 30 or s["n"] in (20, 25):
            print(f"  n={s['n']:2d}: L={s['L_n']:3d}, dL={s['delta_L']:2d}, (L,f)={s['web_L_f']}, min_e9/s10={s['min_idx_e9_s10']}, steep_e9/s10={s['steepest_e9_s10']}, epochs={s['min_idx_epochs']}")

    print("\nPart 3b: D10^n on (0,1,1) n=1..10:")
    for s in d10_traj:
        print(f"  n={s['n']:2d}: L={s['L_n']:4d}, dL={s['delta_L']:3d}, min_e9/s10={s['min_idx_e9_s10']}, steep_e9/s10={s['steepest_e9_s10']}, epochs={s['min_idx_epochs']}")

    print("\nPart 3c: T10_left(r)^n (n=1..25) across representative roots:")
    for r in t10_left_runs:
        print(f"  {r['label']:16s} (mem={r['sm_mem']:6s}) lam={r['lambda_approx']:.6f}, l(M)={r['coxeter_length_M']:3d}, L(25)={r['L_at_25']:4d}, dL_last5={r['delta_L_last5']}, s10(25)={r['s10_at_25']:3d}, e9(25)={r['e9_at_25']:4d}, ep_hist={r['epoch_len_hist']}")


if __name__ == "__main__":
    main()
