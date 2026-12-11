"""Run 1515: Exact E10 fundamental Weyl chamber K_10, hyperbolic billiard bounces,
and global W(E10) body orbit census for M^2 = 2..16.

Clean crystal only (tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for approximate H^9 distances,
clearly labelled).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack  # noqa: E402


# ---------------------------------------------------------------------------
# Linear algebra helpers (exact integers and Fractions)
# ---------------------------------------------------------------------------

def invert_matrix_exact(M):
    """Exact inverse and determinant of a square integer/Fraction matrix."""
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
    inv = [row[n:] for row in aug]
    return inv, det


def cartan_N(n):
    """Cartan matrix C_N for E_N (N >= 8): E8 + closing node 9 + chain 10..N."""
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
    """Vector of pairings (pair(v, alpha_1), ..., pair(v, alpha_N)) = C * v."""
    n = len(v)
    return [sum(C[i][j] * v[j] for j in range(n)) for i in range(n)]


def mirror_node_N(C, idx, v):
    """Reflect v in simple root alpha_{idx+1} (0-based idx)."""
    c = sum(C[idx][k] * v[k] for k in range(len(v)))
    return tuple(v[k] - (c if k == idx else 0) for k in range(len(v)))


def mirror_root_N(C, r, v):
    """Reflect v in any square-2 root r."""
    c = pair_N(C, v, r)
    return tuple(a - c * b for a, b in zip(v, r))


def to_web(v10):
    """Convert 10-node coefficient tuple to (x, L, f)."""
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def from_web(x, L, f):
    """Convert (x, L, f) to 10-node coefficient tuple."""
    c8 = L + f
    return tuple(x[i] + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)


def half_sq8(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def m2_web(x, L, f):
    return 2 * L * f - e8.pair(x, x)


def sm_labels(x):
    """Put-in Standard Model readings on E8 vector x (tower/charges.py)."""
    c1, c3 = charges.colour(x)
    return {
        "colour": [c1, c3],
        "T3": str(charges.weak(x)),
        "hyper_A": str(charges.hyper_A(x)),
        "Q": str(charges.electric(x)),
    }


def e8_coset_kind(x):
    """Classify x in E8 / 2*E8 by norm mod 4 and zero status (using E8 mod 2)."""
    if all(c == 0 for c in x):
        return "zero (0)"
    if all(c % 2 == 0 for c in x):
        return "2*E8 (nonzero)"
    h = half_sq8(x)
    if h % 2 == 1:
        return "root coset (120)"
    return "light coset (135)"


# ---------------------------------------------------------------------------
# Subdiagram Dynkin classification and direct Weyl-closure root count
# ---------------------------------------------------------------------------

def classify_ade_component(C10, nodes):
    """Classify a connected subset of nodes of E10 (0-based indices) into ADE or non-finite."""
    n = len(nodes)
    adj = {u: [v for v in nodes if v != u and C10[u][v] == -1] for u in nodes}
    degs = sorted(len(adj[u]) for u in nodes)
    subC = [[C10[u][v] for v in nodes] for u in nodes]
    # Compute determinant safely (may be 0 for affine E9)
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
    # Must have one branch node of degree 3 (since E10 is a tree with one degree-3 node)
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


def orthogonal_subsystem(C10, zero_nodes):
    """Compute connected components, Dynkin label, and direct Weyl-BFS root count."""
    visited = set()
    comps = []
    zset = set(zero_nodes)
    for start in zero_nodes:
        if start in visited:
            continue
        comp = []
        stack_dfs = [start]
        visited.add(start)
        while stack_dfs:
            u = stack_dfs.pop()
            comp.append(u)
            for v in zero_nodes:
                if v not in visited and C10[u][v] == -1:
                    visited.add(v)
                    stack_dfs.append(v)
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

    # Direct Weyl-reflection closure over simple roots in zero_nodes (only if finite)
    bfs_roots = None
    if is_finite:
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
        "components": [[i + 1 for i in c] for c in comps],
        "root_count": bfs_roots,
        "is_finite": is_finite,
    }


# ---------------------------------------------------------------------------
# E_(10+m) real-root reachability (mirror-13-to-15.md criterion)
# ---------------------------------------------------------------------------

def am_norm(k):
    """A_m(k) = k_1^2 + (k_1 - k_2)^2 + ... + k_m^2."""
    if not k:
        return 0
    total = k[0] ** 2 + k[-1] ** 2
    for i in range(len(k) - 1):
        total += (k[i] - k[i + 1]) ** 2
    return total


def enum_am_vectors(m, max_sq):
    """All integer tuples k of length m with A_m(k) <= max_sq."""
    # Since A_m(k) = k_1^2 + (k_1-k_2)^2 + ... + k_m^2 <= max_sq,
    # each step difference d_i = k_i - k_{i+1} (and k_1, k_m) has d^2 <= max_sq.
    bound = math.isqrt(max_sq)
    res = []

    def rec(idx, prev_k, cur_sq, cur_k):
        if idx == m:
            tot = cur_sq + prev_k * prev_k
            if tot <= max_sq:
                res.append((tot, tuple(cur_k)))
            return
        for d in range(-bound, bound + 1):
            nxt = prev_k + d if idx > 0 else d
            nsq = cur_sq + d * d
            if nsq <= max_sq:
                cur_k.append(nxt)
                rec(idx + 1, nxt, nsq, cur_k)
                cur_k.pop()

    rec(0, 0, 0, [])
    return res


def is_real_root_N(C_N, c):
    """Exact Kac-Moody real-root test: square=2, same sign, descends to simple root."""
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


def lift_to_EN(v10, k):
    """Convert (v10, k_1..k_m) to N-node simple-root coordinates."""
    # c[:10] = v10 + k_1 * omega, where omega = -DELTA10
    k1 = k[0]
    return tuple(v10[i] - k1 * stack.DELTA10[i] for i in range(10)) + tuple(k)


# ---------------------------------------------------------------------------
# Billiard reduction to K_10
# ---------------------------------------------------------------------------

def billiard_reduce(C10, v, strategy="min_idx", max_steps=200000):
    """Bounce forward timelike v inside K_10 using simple mirrors s_1..s_10."""
    cur = tuple(v)
    seq = []
    for _ in range(max_steps):
        p = pairing_vec(C10, cur)
        pos = [i for i in range(10) if p[i] > 0]
        if not pos:
            return {
                "v0": cur,
                "bounces": len(seq),
                "seq": seq,
                "e9_bounces": sum(1 for s in seq if s <= 9),
                "s10_bounces": sum(1 for s in seq if s == 10),
            }
        if strategy == "min_idx":
            idx = pos[0]
        elif strategy == "max_idx":
            idx = pos[-1]
        elif strategy == "max_pair":
            idx = max(pos, key=lambda i: (p[i], -i))
        else:
            raise ValueError(strategy)
        cur = mirror_node_N(C10, idx, cur)
        seq.append(idx + 1)
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()

    C10 = stack.C10
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1), f"Expected det(C10) = -1, got {det10}"

    # W = -C10^{-1}
    W = []
    for i in range(10):
        row = []
        for j in range(10):
            val = -C10_inv_F[i][j]
            assert val.denominator == 1
            iv = int(val)
            assert iv >= 0
            row.append(iv)
        W.append(row)

    # Verify non-negativity pattern and CRY-272 diagonals
    for i in range(10):
        for j in range(10):
            if i == 9 and j == 9:
                assert W[i][j] == 0
            else:
                assert W[i][j] > 0

    # Fundamental coweights w_i (columns of W = -C10^{-1})
    coweights = []
    expected_m2 = [4, 10, 18, 42, 30, 20, 12, 6, 2, 0]
    for i in range(10):
        w = tuple(W[r][i] for r in range(10))
        p = pairing_vec(C10, w)
        assert p == [(-1 if r == i else 0) for r in range(10)]
        m2 = -pair_N(C10, w, w)
        assert m2 == expected_m2[i] == W[i][i]
        x, L, f = to_web(w)
        if i < 9:
            assert L == f == stack.DELTA[i]
        else:
            assert (x, L, f) == ((0,) * 8, 0, 1)
        coweights.append({
            "node": i + 1,
            "v10": list(w),
            "web": {"x": list(x), "L": L, "f": f},
            "h_x": half_sq8(x),
            "M2": m2,
            "x_coset": e8_coset_kind(x),
            "sm_on_x": sm_labels(x),
        })

    # Verify W_ij == -pair10(w_i, w_j)
    for i in range(10):
        wi = tuple(coweights[i]["v10"])
        for j in range(10):
            wj = tuple(coweights[j]["v10"])
            assert -pair_N(C10, wi, wj) == W[i][j]

    # ------------------------------------------------------------------
    # Part 1: Exact global W(E10) body-orbit census for M^2 = 2..16
    # ------------------------------------------------------------------
    M2_MAX = 16
    orbits_by_m2 = {m2: [] for m2 in range(2, M2_MAX + 1, 2)}

    a_cur = [0] * 10

    def backtrack_a(idx):
        if idx == 9:
            if sum(a_cur[:9]) == 0:
                return  # M^2 = 0 light vectors a_10 * deltaV
            m2_9 = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(9) for j in range(9))
            if m2_9 > M2_MAX:
                return
            lin = 2 * sum(a_cur[i] * W[i][9] for i in range(9))
            assert lin > 0
            max_a10 = (M2_MAX - m2_9) // lin
            for a10 in range(max_a10 + 1):
                a_cur[9] = a10
                m2 = m2_9 + lin * a10
                assert 2 <= m2 <= M2_MAX and m2 % 2 == 0
                orbits_by_m2[m2].append(tuple(a_cur))
            a_cur[9] = 0
            return

        # Quick lower bound on partial quadratic form (since all W >= 0)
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

    # Precompute C11, C12, C13 and all A_m vectors with sq <= 18
    C_ext = {11: cartan_N(11), 12: cartan_N(12), 13: cartan_N(13)}
    am_by_m_sq = {}
    for m_ext in (1, 2, 3):
        vecs = enum_am_vectors(m_ext, M2_MAX + 2)
        by_sq = {}
        for sq, k in vecs:
            by_sq.setdefault(sq, []).append(k)
        am_by_m_sq[m_ext] = by_sq

    # Self-test real_root_N against mirror-13-to-15.md
    assert is_real_root_N(C_ext[11], lift_to_EN(tuple(coweights[7]["v10"]), (2,)))  # (r,2,2) in E11
    assert not is_real_root_N(C_ext[11], lift_to_EN(tuple(coweights[8]["v10"]), (2,)))  # (0,1,1)
    assert is_real_root_N(C_ext[12], lift_to_EN(tuple(coweights[0]["v10"]), (2, 1)))  # (x_h2,2,2) in E12

    # Build full metadata for every orbit in M^2 = 2..16
    detailed_orbits = {}
    summary_counts = {}
    for m2 in range(2, M2_MAX + 1, 2):
        olist = sorted(orbits_by_m2[m2], key=lambda a: (
            sum(a[i] * coweights[i]["web"]["L"] for i in range(10)),
            a,
        ))
        entries = []
        for orb_idx, a in enumerate(olist):
            v10 = tuple(sum(a[i] * coweights[i]["v10"][r] for i in range(10)) for r in range(10))
            assert pairing_vec(C10, v10) == [-x for x in a]
            assert -pair_N(C10, v10, v10) == m2
            x, L, f = to_web(v10)
            assert m2_web(x, L, f) == m2
            g = 0
            for c in v10:
                g = math.gcd(g, abs(c))
            zero_nodes = [i for i in range(10) if a[i] == 0]
            orth = orthogonal_subsystem(C10, zero_nodes)

            # E11, E12, E13 real-root reachability
            ext_real = {}
            target_am_sq = m2 + 2
            for N in (11, 12, 13):
                m_ext = N - 10
                CN = C_ext[N]
                k_hits = []
                for k in am_by_m_sq[m_ext].get(target_am_sq, []):
                    cN = lift_to_EN(v10, k)
                    if is_real_root_N(CN, cN):
                        k_hits.append(list(k))
                ext_real[f"E{N}"] = {
                    "count": len(k_hits),
                    "example_k": sorted(k_hits)[:3],
                    "all_positive_k": all(all(kj >= 0 for kj in k) for k in k_hits),
                }

            # H^9 distance from w_9 = (0, 1, 1)
            w9_v = tuple(coweights[8]["v10"])
            p_w9 = -pair_N(C10, w9_v, v10)
            assert p_w9 == L + f
            cosh2_w9 = F(p_w9 * p_w9, 2 * m2)
            dist_w9 = math.acosh(math.sqrt(float(cosh2_w9))) if cosh2_w9 > 1 else 0.0

            entries.append({
                "orbit_id": f"M{m2}_{orb_idx + 1}",
                "a": list(a),
                "v10": list(v10),
                "web": {"x": list(x), "L": L, "f": f},
                "h_x": half_sq8(x),
                "gcd": g,
                "primitive": (g == 1),
                "x_coset": e8_coset_kind(x),
                "sm_on_x": sm_labels(x),
                "orth": orth,
                "ext_real_roots": ext_real,
                "cosh2_from_w9": str(cosh2_w9),
                "dist_from_w9_approx": round(dist_w9, 8),
            })
        detailed_orbits[str(m2)] = entries
        summary_counts[str(m2)] = {
            "total": len(entries),
            "primitive": sum(1 for e in entries if e["primitive"]),
            "E11_real": sum(1 for e in entries if e["ext_real_roots"]["E11"]["count"] > 0),
            "E12_real": sum(1 for e in entries if e["ext_real_roots"]["E12"]["count"] > 0),
            "E13_real": sum(1 for e in entries if e["ext_real_roots"]["E13"]["count"] > 0),
        }

    # Check CRY-266 box L*f <= 7 match
    cry266_box = {}
    for m2 in (2, 4, 6, 8):
        in_box = [e for e in detailed_orbits[str(m2)] if e["web"]["L"] * e["web"]["f"] <= 7]
        cry266_box[str(m2)] = {
            "global_count": len(detailed_orbits[str(m2)]),
            "in_box_Lf_le_7": len(in_box),
            "missed": len(detailed_orbits[str(m2)]) - len(in_box),
        }

    # Map orbit_id by chamber label tuple `a`
    orbit_lookup = {
        tuple(e["a"]): e["orbit_id"]
        for entries in detailed_orbits.values()
        for e in entries
    }

    # ------------------------------------------------------------------
    # Part 2: Exact E10 billiard bounce dynamics
    # ------------------------------------------------------------------
    billiard_cases = []

    def record_billiard(label, group, v10):
        x, L, f = to_web(v10)
        m2 = -pair_N(C10, v10, v10)
        r_min = billiard_reduce(C10, v10, "min_idx")
        r_max = billiard_reduce(C10, v10, "max_idx")
        r_steep = billiard_reduce(C10, v10, "max_pair")
        assert r_min["v0"] == r_max["v0"] == r_steep["v0"], f"Non-unique {label}"
        v0 = r_min["v0"]
        a0 = tuple(-c for c in pairing_vec(C10, v0))
        assert all(ai >= 0 for ai in a0)
        x0, L0, f0 = to_web(v0)
        oid = orbit_lookup.get(a0, "M>16")
        orth0 = orthogonal_subsystem(C10, [i for i in range(10) if a0[i] == 0])
        billiard_cases.append({
            "label": label,
            "group": group,
            "start_web": {"x": list(x), "L": L, "f": f},
            "M2": m2,
            "v0_chamber_a": list(a0),
            "v0_web": {"x": list(x0), "L": L0, "f": f0},
            "orbit_id": oid,
            "orth_dynkin": orth0["dynkin_type"],
            "orth_roots": orth0["root_count"],
            "bounces_min_idx": r_min["bounces"],
            "bounces_max_idx": r_max["bounces"],
            "bounces_steepest": r_steep["bounces"],
            "steepest_e9_s10": [r_steep["e9_bounces"], r_steep["s10_bounces"]],
            "steepest_seq_head": r_steep["seq"][:30],
            "steepest_seq_tail": r_steep["seq"][-15:] if r_steep["bounces"] > 30 else [],
            "min_idx_seq_head": r_min["seq"][:30],
        })

    # (a) CRY-266 Fibonacci boost B_body = s_{a1} s_{a2} on (0,1,1), (0,1,2), (0,2,1), (x_h2,2,2)
    r0 = e8.node(0)  # (1,0,0,0,0,0,0,0)
    a1_vec = from_web(r0, 0, 1)
    a2_vec = from_web(e8.neg(r0), 1, 0)
    assert pair_N(C10, a1_vec, a1_vec) == 2 and pair_N(C10, a2_vec, a2_vec) == 2
    assert pair_N(C10, a1_vec, a2_vec) == -3

    def apply_B_body(v):
        return mirror_root_N(C10, a1_vec, mirror_root_N(C10, a2_vec, v))

    cur = from_web((0,) * 8, 1, 1)
    for k in range(1, 6):
        cur = apply_B_body(cur)
        record_billiard(f"Fib_boost^{k} on (0,1,1)", "fibonacci_boost_M2", cur)

    for name, start_v in [
        ("(0,1,2)", from_web((0,) * 8, 1, 2)),
        ("(0,2,1)", from_web((0,) * 8, 2, 1)),
        ("w1=(x_h2,2,2)", tuple(coweights[0]["v10"])),
    ]:
        cur = start_v
        for k in range(1, 4):
            cur = apply_B_body(cur)
            record_billiard(f"Fib_boost^{k} on {name}", "fibonacci_boost_M4", cur)

    # (b) T10 = G10 * F10 and D10 = s_10 * T9^30 on (0,1,1)
    F10_idx = [2, 1, 4, 6, 8]  # 1-based: 3, 2, 5, 7, 9
    G10_idx = [0, 3, 5, 7, 9]  # 1-based: 1, 4, 6, 8, 10
    F9_idx = [2, 1, 4, 6, 8]
    G9_idx = [0, 3, 5, 7]

    def apply_half(idxs, v):
        for idx in idxs:
            v = mirror_node_N(C10, idx, v)
        return v

    def apply_T10(v):
        return apply_half(G10_idx, apply_half(F10_idx, v))

    def apply_T9(v):
        return apply_half(G9_idx, apply_half(F9_idx, v))

    def apply_D10(v):
        for _ in range(30):
            v = apply_T9(v)
        return mirror_node_N(C10, 9, v)

    cur = from_web((0,) * 8, 1, 1)
    for step in range(1, 11):
        cur = apply_T10(cur)
        if step in (1, 2, 3, 5, 10):
            record_billiard(f"T10^{step} on (0,1,1)", "T10_step", cur)

    cur = from_web((0,) * 8, 1, 1)
    for step in range(1, 4):
        cur = apply_D10(cur)
        record_billiard(f"D10^{step} on (0,1,1)", "D10_step", cur)

    # (c) run 1509 scattering outcomes and total-momentum vectors
    # Compton from B = (0,1,1) + gamma(r0, 0, m) -> B' = (r0 - a', 1, h(r0 - a') + 1)
    rep_by_pair = {}
    for a_p in e8.ROOTS:
        p = e8.pair(r0, a_p)
        if p not in rep_by_pair:
            rep_by_pair[p] = a_p
    for p in (2, 1, 0, -1, -2):
        dx = e8.sub(r0, rep_by_pair[p])
        h_dx = half_sq8(dx)
        record_billiard(f"1509_Compton_M2 pair={p} (h={h_dx})", "run1509_compton", from_web(dx, 1, h_dx + 1))

    # Compton from B = (0,2,1) + gamma(r0, 0, m) -> B' = (r0 - a', 2, 1 + h/2)
    for p in (2, 0, -2):
        dx = e8.sub(r0, rep_by_pair[p])
        h_dx = half_sq8(dx)
        assert h_dx % 2 == 0
        record_billiard(f"1509_Compton_M4_first pair={p} (h={h_dx})", "run1509_compton", from_web(dx, 2, 1 + h_dx // 2))

    # Construct explicit x_h2, x_h3, x_h4_non2E8 from mutually orthogonal simple nodes {1, 2, 5, 7}
    orth_roots = [e8.node(0), e8.node(1), e8.node(4), e8.node(6)]
    for i in range(4):
        for j in range(i + 1, 4):
            assert e8.pair(orth_roots[i], orth_roots[j]) == 0
    x_h2 = e8.add(orth_roots[0], orth_roots[1])
    x_h3 = e8.add(x_h2, orth_roots[2])
    x_h4_non2E8 = e8.add(x_h3, orth_roots[3])
    assert half_sq8(x_h2) == 2 and half_sq8(x_h3) == 3 and half_sq8(x_h4_non2E8) == 4
    assert not all(c % 2 == 0 for c in x_h4_non2E8)
    x_h4_2r = e8.scale(2, orth_roots[0])
    assert half_sq8(x_h4_2r) == 4

    for lbl, x2 in [
        ("h=0 (0)", (0,) * 8),
        ("h=1 (r0)", r0),
        ("h=2 (x_h2)", x_h2),
        ("h=3 (x_h3)", x_h3),
        ("h=4 (2*r0)", x_h4_2r),
        ("h=4 (non-2E8)", x_h4_non2E8),
    ]:
        h2 = half_sq8(x2)
        record_billiard(f"1509_B1+B2_tot {lbl}", "run1509_two_body_tot", from_web(x2, 2, h2 + 2))

    # (d) run 1500 E11 s_b web part at g=0, d=2, 4: (x + d*r0, 2*d + 1, 5*d/2 - 1)
    x_g0 = next(r for r in e8.ROOTS if e8.pair(r, r0) == 0)  # d=2, g=0
    record_billiard("1500_E11_sb (d=2, g=0, M2=30)", "run1500_sb", from_web(e8.add(x_g0, e8.scale(2, r0)), 5, 4))
    x_g0_d4 = e8.add(x_g0, orth_roots[2]) if e8.pair(orth_roots[2], r0) == 0 else None
    if x_g0_d4 is None or half_sq8(x_g0_d4) != 2:
        # find any two orthogonal roots both orthogonal to r0
        r_perp = [r for r in e8.ROOTS if e8.pair(r, r0) == 0]
        u1 = r_perp[0]
        u2 = next(r for r in r_perp if e8.pair(r, u1) == 0)
        x_g0_d4 = e8.add(u1, u2)
    assert half_sq8(x_g0_d4) == 2 and e8.pair(x_g0_d4, r0) == 0
    record_billiard("1500_E11_sb (d=4, g=0, M2=126)", "run1500_sb", from_web(e8.add(x_g0_d4, e8.scale(4, r0)), 9, 9))

    # ------------------------------------------------------------------
    # Part 3: Hyperbolic H^9 geometry of K_10
    # ------------------------------------------------------------------
    # Dihedral angles between walls alpha_i^perp (i=1..10)
    dihedral_counts = Counter()
    for i in range(10):
        for j in range(i + 1, 10):
            if C10[i][j] == 0:
                dihedral_counts["pi/2"] += 1
            elif C10[i][j] == -1:
                dihedral_counts["pi/3"] += 1
            else:
                dihedral_counts[f"other({C10[i][j]})"] += 1

    # Vertex links for all 10 vertices w_1..w_10
    vertex_links = []
    for i in range(10):
        rem = [j for j in range(10) if j != i]
        sub = orthogonal_subsystem(C10, rem)
        vertex_links.append({
            "corner": f"w_{i + 1}",
            "M2": coweights[i]["M2"],
            "kind": "finite timelike vertex" if i < 9 else "ideal lightlike cusp",
            "link_dynkin": sub["dynkin_type"],
            "link_finite": sub["is_finite"],
            "link_roots": sub["root_count"],
        })

    # 9 x 9 H^9 distance matrix between w_1..w_9
    h9_cosh2 = []
    h9_dist = []
    min_pair = None
    max_pair = None
    for i in range(9):
        row_c2 = []
        row_d = []
        for j in range(9):
            c2 = F(W[i][j] * W[i][j], W[i][i] * W[j][j])
            d = 0.0 if i == j else math.acosh(math.sqrt(float(c2)))
            row_c2.append(str(c2))
            row_d.append(round(d, 8))
            if i < j:
                if min_pair is None or c2 < min_pair[0]:
                    min_pair = (c2, d, i + 1, j + 1)
                if max_pair is None or c2 > max_pair[0]:
                    max_pair = (c2, d, i + 1, j + 1)
        h9_cosh2.append(row_c2)
        h9_dist.append(row_d)

    # Nearest H^9 neighbours to w_9 = (0, 1, 1) across:
    # (1) M^2 = 2 lattice vectors up to L + f <= 6
    m2_2_shells = []
    for sum_lf in range(2, 7):
        cnt = 0
        for L in range(1, sum_lf):
            f = sum_lf - L
            h = L * f - 1
            if h >= 0:
                # r(h) for h = 0..8
                cnt += 1 if h == 0 else 240 * stack.sigma3(h)
        cosh2 = F(sum_lf * sum_lf, 4)
        m2_2_shells.append({
            "L_plus_f": sum_lf,
            "cosh_d": str(F(sum_lf, 2)),
            "cosh2_d": str(cosh2),
            "v2": str(1 - F(1, cosh2)) if cosh2 > 1 else "0",
            "dist_approx": round(math.acosh(sum_lf / 2.0), 8),
            "vector_count": cnt,
        })

    # (2) Closest nonzero inside vectors to (0,1,1) across ALL M^2 <= 16
    # By exact proof: for h >= 1, cosh2 >= 1 + 1/8 = 9/8.
    # For h = 0, L*f = m <= 8 (m=1..8), cosh2 = (L+f)^2 / (4m).
    all_inside_nearest = []
    for m in range(1, 9):
        for L in range(1, m + 1):
            if m % L != 0:
                continue
            f = m // L
            if L == f:
                continue  # proportional to (0,1,1), distance 0
            c2 = F((L + f) ** 2, 4 * m)
            all_inside_nearest.append((c2, m, L, f, 0))
    # Also include smallest h >= 1 cases reaching 9/8 (m=8, L=3, f=3, h=1 -> cosh2 = 36/32 = 9/8)
    all_inside_nearest.append((F(9, 8), 8, 3, 3, 1))
    all_inside_nearest.sort(key=lambda t: (t[0], t[1], t[2]))
    nearest_h0_table = [
        {
            "M2": 2 * m,
            "L": L,
            "f": f,
            "h_x": h,
            "cosh2_d": str(c2),
            "v2": str(1 - F(1, c2)),
            "dist_approx": round(math.acosh(math.sqrt(float(c2))), 8),
        }
        for c2, m, L, f, h in all_inside_nearest[:12]
    ]

    # (3) Chamber orbits ranked by H^9 distance from w_9
    chamber_by_dist = sorted(
        [e for entries in detailed_orbits.values() for e in entries],
        key=lambda e: (F(e["cosh2_from_w9"]), e["web"]["L"] + e["web"]["f"]),
    )

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {"run": 1515, "elapsed_sec": elapsed, "det_C10": int(det10)},
        "W_matrix": W,
        "coweights": coweights,
        "orbit_summary_counts": summary_counts,
        "cry266_box_comparison": cry266_box,
        "orbits_by_M2": detailed_orbits,
        "billiard_cases": billiard_cases,
        "h9_geometry": {
            "dihedral_counts": dict(dihedral_counts),
            "vertex_links": vertex_links,
            "w1_to_w9_cosh2": h9_cosh2,
            "w1_to_w9_dist_approx": h9_dist,
            "min_corner_pair": {"cosh2": str(min_pair[0]), "dist_approx": round(min_pair[1], 8), "corners": [min_pair[2], min_pair[3]]},
            "max_corner_pair": {"cosh2": str(max_pair[0]), "dist_approx": round(max_pair[1], 8), "corners": [max_pair[2], max_pair[3]]},
            "m2_2_shells_from_w9": m2_2_shells,
            "nearest_inside_M2_le_16_to_w9": nearest_h0_table,
            "nearest_chamber_orbits_to_w9": [
                {
                    "orbit_id": e["orbit_id"],
                    "M2": m2_web(e["web"]["x"], e["web"]["L"], e["web"]["f"]),
                    "a": e["a"],
                    "web": e["web"],
                    "cosh2_from_w9": e["cosh2_from_w9"],
                    "dist_from_w9_approx": e["dist_from_w9_approx"],
                }
                for e in chamber_by_dist[:12]
            ],
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(results, fp, indent=2)

    # Concise stdout summary for verification
    print(f"Run 1515 finished in {elapsed}s; det(C10)={int(det10)}")
    print("W = -C10^{-1} diagonal:", [W[i][i] for i in range(10)])
    print("\nGlobal W(E10) orbit counts (M^2 = 2..16):")
    for m2 in range(2, 17, 2):
        sc = summary_counts[str(m2)]
        print(f"  M^2={m2:2d}: total={sc['total']:2d}, prim={sc['primitive']:2d}, E11={sc['E11_real']}, E12={sc['E12_real']}, E13={sc['E13_real']}")

    print("\nAll orbits M^2 = 2..16:")
    for m2 in range(2, 17, 2):
        for e in detailed_orbits[str(m2)]:
            er = e["ext_real_roots"]
            print(
                f"  {e['orbit_id']:7s} a={e['a']} (L,f)=({e['web']['L']},{e['web']['f']}) "
                f"h={e['h_x']:2d} gcd={e['gcd']} orth={e['orth']['dynkin_type']:14s}({e['orth']['root_count']:3d}) "
                f"E11/12/13=({er['E11']['count']},{er['E12']['count']},{er['E13']['count']}) "
                f"d(w9)={e['dist_from_w9_approx']:.5f}"
            )

    print("\nBilliard reductions:")
    for bc in billiard_cases:
        print(
            f"  {bc['label']:36s} M2={bc['M2']:3d} -> {bc['orbit_id']:7s} a={bc['v0_chamber_a']} "
            f"bounces(min/max/steep)=({bc['bounces_min_idx']}/{bc['bounces_max_idx']}/{bc['bounces_steepest']}) "
            f"e9/s10={bc['steepest_e9_s10']}"
        )

    print("\nH^9 corner min/max:", results["h9_geometry"]["min_corner_pair"], results["h9_geometry"]["max_corner_pair"])
    print("Nearest M^2<=16 inside to (0,1,1):", nearest_h0_table[:5])


if __name__ == "__main__":
    main()
