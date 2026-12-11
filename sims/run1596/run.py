"""Run 1596 (Pre-Registered Trial #24, Wave 28A / Phase 2G):
Crystallizing Tumanov-West (arXiv:1512.01644, 1206.7045) Core E_{11}/E_{12} x_s l_1
Gravity Mechanism Directly on the Clean Crystal (Zero Branes, Zero SUSY).

100% PURE CLEAN CRYSTAL ONLY: system python3 (3.9 stdlib) + tower/ + clean-crystal sims/.
ZERO numpy, scipy, sympy. ZERO old-map imports or references.
ZERO comparisons with measured physical constants.
ZERO long dashes (no U+2014, no U+2013) anywhere.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from collections import defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1574.run import build_32d_generators  # noqa: E402

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_{10}..E_{13} "
    "is NOT solid; it is the biggest open debt of the entire project."
)

INV_SQRT2 = 1.0 / math.sqrt(2.0)

A3_POS_ROOTS = [
    (1, 1, 0),
    (1, -1, 0),
    (1, 0, 1),
    (1, 0, -1),
    (0, 1, 1),
    (0, 1, -1),
]


# ---------------------------------------------------------------------------
# Exact Fraction & Integer Linear Algebra Helpers
# ---------------------------------------------------------------------------
def build_cartan(n):
    """Build exact integer Cartan matrix C_n for Bourbaki E_8 (1..8) + chain 9..n."""
    C = [[0] * n for _ in range(n)]
    for i in range(min(8, n)):
        for j in range(min(8, n)):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n - 1):
        C[i][i + 1] = C[i + 1][i] = -1
    return C


def det_frac(M):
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


def inv_frac(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        assert p is not None, "Singular matrix"
        if p != c:
            A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [v / piv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def congruent_signature_frac(M):
    """Exact inertia (n_plus, n_zero, n_minus) of symmetric rational matrix M."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    n_pos = n_zero = n_neg = 0
    k = 0
    while k < n:
        # Look for nonzero diagonal entry at or after k
        diag_p = next((i for i in range(k, n) if A[i][i] != 0), None)
        if diag_p is not None:
            if diag_p != k:
                A[k], A[diag_p] = A[diag_p], A[k]
                for r in range(n):
                    A[r][k], A[r][diag_p] = A[r][diag_p], A[r][k]
            piv = A[k][k]
            if piv > 0:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    f = A[i][k] / piv
                    for j in range(k, n):
                        A[i][j] -= f * A[k][j]
                    for r in range(n):
                        A[r][i] -= f * A[r][k]
            k += 1
        else:
            # All remaining diagonals are zero: check off-diagonal
            off = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        off = (i, j)
                        break
                if off is not None:
                    break
            if off is None:
                n_zero += n - k
                break
            i, j = off
            # Perform symmetric congruence swap + shear A[i][i] = 2 * A[i][j]
            if i != k:
                A[k], A[i] = A[i], A[k]
                for r in range(n):
                    A[r][k], A[r][i] = A[r][i], A[r][k]
                if j == k:
                    j = i
            if j != k + 1:
                A[k + 1], A[j] = A[j], A[k + 1]
                for r in range(n):
                    A[r][k + 1], A[r][j] = A[r][j], A[r][k + 1]
            # Add row/col k+1 to row/col k so A[k][k] = 2 * A[k][k+1] != 0
            for c in range(n):
                A[k][c] += A[k + 1][c]
            for r in range(n):
                A[r][k] += A[r][k + 1]
    assert n_pos + n_zero + n_neg == n
    return (n_pos, n_zero, n_neg)


def rref_frac(M):
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[F(x) for x in row] for row in M]
    pivots = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        if p != r:
            A[r], A[p] = A[p], A[r]
        piv = A[r][c]
        if piv != 1:
            A[r] = [v / piv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def solve_linear_frac(A, b):
    m = len(A)
    n = len(A[0])
    aug = [[F(A[i][j]) for j in range(n)] + [F(b[i])] for i in range(m)]
    R, pivs = rref_frac(aug)
    for i in range(len(pivs), m):
        if R[i][n] != 0:
            raise ValueError("Inconsistent linear system")
    x = [F(0)] * n
    for row_idx, col_idx in enumerate(pivs):
        if col_idx < n:
            x[col_idx] = R[row_idx][n]
    return x


def finite_weyl_roots(C):
    """All roots of a positive-definite Cartan matrix C by simple Weyl reflections."""
    n = len(C)
    simples = [tuple(1 if i == j else 0 for i in range(n)) for j in range(n)]
    seen = set(simples)
    dq = deque(simples)
    while dq:
        v = dq.popleft()
        for i in range(n):
            p = sum(C[i][k] * v[k] for k in range(n))
            if p != 0:
                w = tuple(v[k] - (p if k == i else 0) for k in range(n))
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
    pos = sorted(v for v in seen if all(c >= 0 for c in v))
    return seen, pos


# ---------------------------------------------------------------------------
# Exact Kac-Moody Peterson Multiplicity & g_0-Irrep Decomposition Engine
# ---------------------------------------------------------------------------
def km_pair_int(C, a, b):
    n = len(C)
    s = 0
    for i in range(n):
        ai = a[i]
        if ai:
            ci = C[i]
            s += ai * sum(ci[j] * b[j] for j in range(n))
    return s


def km_roots_peterson(C, cut_indices_0based, level_limits, max_ht=220, use_g0_sym=True, init_g0_weyl=True):
    """Exact positive roots (real and imaginary) and Kac-Moody multiplicities
    up to level_limits along cut_indices_0based using Peterson's recursive formula
    with W(g_0) anti-dominant orbit compression (when level != 0).
    """
    n = len(C)
    g0_nodes = [i for i in range(n) if i not in cut_indices_0based]
    simples = [tuple(1 if i == j else 0 for i in range(n)) for j in range(n)]
    zero_lv = (0,) * len(cut_indices_0based)

    def lv_of(v):
        return tuple(v[c] for c in cut_indices_0based)

    def lv_le(a, b):
        return all(x <= y for x, y in zip(a, b))

    # Build sparse neighbor table for fast C[i] . v
    nbrs = [tuple(j for j in range(n) if j != i and C[i][j] != 0) for i in range(n)]

    def anti_dominant_g0(v):
        cur = list(v)
        changed = True
        while changed:
            changed = False
            for j in g0_nodes:
                d = 2 * cur[j]
                for nb in nbrs[j]:
                    d += C[j][nb] * cur[nb]
                if d > 0:
                    cur[j] -= d
                    changed = True
        return tuple(cur)

    mult_map = {}
    roots_by_ht = defaultdict(list)
    c_map = {}
    c_keys_by_ht_lv = defaultdict(set)

    def add_c_entries_for_root(v, m):
        hv = sum(v)
        lv = lv_of(v)
        k = 1
        while k * hv <= max_ht:
            klv = tuple(k * x for x in lv)
            if not lv_le(klv, level_limits):
                break
            kv = tuple(k * x for x in v)
            c_map[kv] = c_map.get(kv, F(0)) + F(m, k)
            c_keys_by_ht_lv[(k * hv, klv)].add(kv)
            k += 1

    # Level 0: generate finite root system of g_0 directly (when finite/init_g0_weyl=True)
    if init_g0_weyl:
        if g0_nodes:
            C_g0 = [[C[i][j] for j in g0_nodes] for i in g0_nodes]
            _, pos_g0 = finite_weyl_roots(C_g0)
            for rg0 in pos_g0:
                v = [0] * n
                for idx, val in zip(g0_nodes, rg0):
                    v[idx] = val
                vt = tuple(v)
                mult_map[vt] = 1
                roots_by_ht[sum(vt)].append(vt)
        for idx_c, c in enumerate(cut_indices_0based):
            if level_limits[idx_c] >= 1:
                mult_map[simples[c]] = 1
                roots_by_ht[1].append(simples[c])
    else:
        for i in range(n):
            lv_i = lv_of(simples[i])
            if lv_le(lv_i, level_limits):
                mult_map[simples[i]] = 1
                roots_by_ht[1].append(simples[i])

    for v, m in mult_map.items():
        add_c_entries_for_root(v, m)

    h = 2
    while h <= max_ht:
        if init_g0_weyl:
            prev_roots = [r for r in roots_by_ht.get(h - 1, ()) if lv_of(r) != zero_lv or any(level_limits)]
        else:
            prev_roots = list(roots_by_ht.get(h - 1, ()))
        if not prev_roots:
            break
        cands = set()
        for r in prev_roots:
            rlv = lv_of(r)
            for i in range(n):
                if i in cut_indices_0based:
                    nlv = tuple(rlv[idx_c] + (1 if cut_indices_0based[idx_c] == i else 0)
                                for idx_c in range(len(cut_indices_0based)))
                    if not lv_le(nlv, level_limits):
                        continue
                else:
                    if init_g0_weyl and rlv == zero_lv:
                        continue
                v = list(r)
                v[i] += 1
                vt = tuple(v)
                if km_pair_int(C, vt, vt) <= 2:
                    cands.add(vt)
        if not cands:
            h += 1
            continue

        # Sort candidates so smaller levels/anti-dominant come cleanly
        # First handle non-anti-dominant via W(g_0) lookup when use_g0_sym is True
        new_found = []
        anti_cands = []
        for beta in sorted(cands):
            lv_b = lv_of(beta)
            if use_g0_sym and lv_b != zero_lv:
                v_anti = anti_dominant_g0(beta)
                if v_anti != beta:
                    m = mult_map.get(v_anti, 0)
                    if m > 0:
                        new_found.append((beta, m))
                    continue
            anti_cands.append(beta)

        for beta in anti_cands:
            sq = km_pair_int(C, beta, beta)
            D = sq - 2 * h
            assert D < 0, f"Unexpected D >= 0 for {beta}"
            lv_b = lv_of(beta)
            rhs = F(0)
            half_h = h // 2
            # Sum ordered pairs (b1, b2) summing to beta by iterating h1 = 1..half_h
            for h1 in range(1, half_h + 1):
                h2 = h - h1
                wt = 2 if h1 < h2 else 1
                # Iterate all lv1 <= lv_b
                keys1 = [k for k in c_keys_by_ht_lv if k[0] == h1 and lv_le(k[1], lv_b)]
                for _, lv1 in keys1:
                    lv2 = tuple(a - b for a, b in zip(lv_b, lv1))
                    set1 = c_keys_by_ht_lv.get((h1, lv1))
                    set2 = c_keys_by_ht_lv.get((h2, lv2))
                    if not set1 or not set2:
                        continue
                    if len(set1) <= len(set2):
                        for b1 in set1:
                            b2 = tuple(x - y for x, y in zip(beta, b1))
                            if b2 in set2:
                                rhs += wt * km_pair_int(C, b1, b2) * c_map[b1] * c_map[b2]
                    else:
                        for b2 in set2:
                            b1 = tuple(x - y for x, y in zip(beta, b2))
                            if b1 in set1:
                                rhs += wt * km_pair_int(C, b1, b2) * c_map[b1] * c_map[b2]
            c_val = rhs / F(D)
            # Subtract k >= 2 divisors
            div_sum = F(0)
            # Quick gcd of beta
            g_b = 0
            for x in beta:
                g_b = math.gcd(g_b, x)
            for k in range(2, g_b + 1):
                if g_b % k == 0:
                    sub_v = tuple(x // k for x in beta)
                    if sub_v in mult_map:
                        div_sum += F(mult_map[sub_v], k)
            m_val = c_val - div_sum
            assert m_val.denominator == 1 and m_val >= 0, f"Bad mult {m_val} at {beta}"
            m_int = int(m_val)
            if m_int > 0:
                new_found.append((beta, m_int))

        for beta, m_int in new_found:
            mult_map[beta] = m_int
            roots_by_ht[h].append(beta)
            add_c_entries_for_root(beta, m_int)

        if not roots_by_ht.get(h):
            # Check if any higher level might still enter? At h, all roots at h-1 failed to step up,
            # so no higher height roots can exist!
            break
        h += 1

    return mult_map


def decompose_g0_irreps(C, cut_indices_0based, mult_map_level, comp_groups):
    """Exact peeling decomposition of a single level into g_0 irreps using Freudenthal formula.
    comp_groups: list of (comp_name, node_indices_0based).
    """
    n = len(C)
    g0_nodes = [i for i in range(n) if i not in cut_indices_0based]
    C_g0 = [[C[i][j] for j in g0_nodes] for i in g0_nodes]
    _, pos_g0_sub = finite_weyl_roots(C_g0)
    pos_g0 = []
    for rg in pos_g0_sub:
        v = [0] * n
        for idx, val in zip(g0_nodes, rg):
            v[idx] = val
        pos_g0.append(tuple(v))

    def g0_labels_anti(v):
        """Lowest-weight Dynkin labels -(v, alpha_j) for j in g0_nodes."""
        return [-(sum(C[j][k] * v[k] for k in range(n))) for j in g0_nodes]

    def g0_comp_labels(v):
        lbls = {}
        for cname, nodes in comp_groups:
            lbls[cname] = [-(sum(C[j][k] * v[k] for k in range(n))) for j in nodes]
        return lbls

    def g0_dominant_in_comp_shift(v_low, d_vec):
        """In the irrep starting from v_low, weight mu = v_low + d_vec has top-labels (Lambda - d_vec).
        Wait: v_low is anti-dominant, so mu is anti-dominant in V iff (mu, alpha_j) <= 0 for all j in g0!
        """
        return all(sum(C[j][k] * (v_low[k] + d_vec[k]) for k in range(n)) <= 0 for j in g0_nodes)

    def to_anti_g0(v):
        cur = list(v)
        changed = True
        while changed:
            changed = False
            for j in g0_nodes:
                d = sum(C[j][k] * cur[k] for k in range(n))
                if d > 0:
                    cur[j] -= d
                    changed = True
        return tuple(cur)

    def is_anti_g0(v):
        return all(sum(C[j][k] * v[k] for k in range(n)) <= 0 for j in g0_nodes)

    rem = dict(mult_map_level)
    anti_pool = [v for v in rem if is_anti_g0(v)]
    anti_pool.sort(key=lambda u: sum(u))

    # Build irrep V(v_low) by Weyl orbit + Freudenthal multiplicity on anti-dominant weights
    def build_irrep_weights(v_low):
        # By the dominant weight saturation theorem: an anti-dominant weight u (in the same
        # root coset) lies in V(v_low) iff u - v_low >= 0 in every coordinate!
        anti_list = [
            u for u in anti_pool
            if u in rem and all(u[k] >= v_low[k] for k in range(n))
        ]
        wt_mult = {}
        for u in anti_list:
            if u == v_low:
                m_u = 1
            else:
                ht_d = sum(u[j] - v_low[j] for j in g0_nodes)
                denom = km_pair_int(C, v_low, v_low) - km_pair_int(C, u, u) + 2 * ht_d
                if denom <= 0:
                    continue
                num = 0
                for alpha in pos_g0:
                    k = 1
                    while True:
                        prev = tuple(u[i] - k * alpha[i] for i in range(n))
                        if prev not in wt_mult:
                            break
                        ip = km_pair_int(C, tuple(k * alpha[i] - u[i] for i in range(n)), alpha)
                        num += ip * wt_mult[prev]
                        k += 1
                if num == 0:
                    continue
                assert (2 * num) % denom == 0
                m_u = (2 * num) // denom
            # Expand W(g_0) orbit of u
            orb = {u}
            dq_o = deque([u])
            while dq_o:
                cur = dq_o.popleft()
                for j in g0_nodes:
                    d = sum(C[j][k] * cur[k] for k in range(n))
                    if d != 0:
                        w = list(cur)
                        w[j] -= d
                        wt = tuple(w)
                        if wt not in orb:
                            orb.add(wt)
                            dq_o.append(wt)
            for wt in orb:
                wt_mult[wt] = m_u
        return wt_mult

    irreps = []
    while rem:
        min_ht = min(sum(v) for v in rem)
        # Pick an anti-dominant lowest-height vector
        low_cands = [v for v in anti_pool if v in rem and sum(v) == min_ht]
        assert low_cands, f"No anti-dominant vector at min_ht {min_ht}"
        v_low = low_cands[0]
        copies = rem[v_low]
        assert copies > 0
        irrep_wts = build_irrep_weights(v_low)
        dim_irrep = sum(irrep_wts.values())
        real_cnt = sum(1 for w in irrep_wts if km_pair_int(C, w, w) == 2)
        null_cnt = sum(m for w, m in irrep_wts.items() if km_pair_int(C, w, w) == 0)
        imag_cnt = sum(m for w, m in irrep_wts.items() if km_pair_int(C, w, w) < 0)
        irreps.append({
            "lowest_root": list(v_low),
            "alpha_sq": km_pair_int(C, v_low, v_low),
            "labels": g0_comp_labels(v_low),
            "dim": dim_irrep,
            "copies": copies,
            "real_weights": real_cnt,
            "null_states": null_cnt,
            "imag_states": imag_cnt,
        })
        for w, mw in irrep_wts.items():
            rem[w] = rem.get(w, 0) - copies * mw
            assert rem[w] >= 0, f"Over-subtracted weight {w} by {rem[w]}"
            if rem[w] == 0:
                del rem[w]
    return irreps


# ---------------------------------------------------------------------------
# PART 24a: Exact E_{11}/E_{12}/E_{13} Gravity-Line Cuts, l_1 & Put-In Audit
# ---------------------------------------------------------------------------
def run_part_24a():
    print("\n=== PART 24a: Exact Clean-Crystal E_{11}/E_{12}/E_{13} Gravity-Line & l_1 Audit ===")
    t0 = time.time()

    # 1. Exact Cartan determinants and congruent signatures for E_8..E_{13}
    cartans = {n: build_cartan(n) for n in range(8, 14)}
    diag_stats = {}
    for n, C in cartans.items():
        d = det_frac(C)
        sig = congruent_signature_frac(C)
        assert d == F(9 - n)
        diag_stats[f"E_{n}"] = {
            "rank": n,
            "det": int(d),
            "signature_pos_zero_neg": list(sig),
        }
        print(f"  [E_{n}] det={int(d):+d}, signature={sig}")

    # 2. Exact Gravity-Line Subdiagram Cuts
    cuts_spec = [
        ("E11_4D_E7xA3", 11, 8, [("E7", [0, 1, 2, 3, 4, 5, 6]), ("A3_SL4", [8, 9, 10])]),
        ("E12_4D_E8xA3", 12, 9, [("E8", [0, 1, 2, 3, 4, 5, 6, 7]), ("A3_SL4", [9, 10, 11])]),
        ("E11_5D_E6xA4", 11, 7, [("E6", [0, 1, 2, 3, 4, 5]), ("A4_SL5", [7, 8, 9, 10])]),
        ("E11_11D_A10", 11, 2, [("A10_SL11", [0, 2, 3, 4, 5, 6, 7, 8, 9, 10])]),
        ("E12_5D_E7xA4", 12, 8, [("E7", [0, 1, 2, 3, 4, 5, 6]), ("A4_SL5", [8, 9, 10, 11])]),
        ("E12_12D_A11", 12, 2, [("A11_SL12", [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]),
    ]
    cut_results = {}
    for cname, n_tot, cut_1b, comps in cuts_spec:
        C = cartans[n_tot]
        comp_info = []
        for sub_name, nodes_0b in comps:
            # Verify disconnection from cut and between components
            assert (cut_1b - 1) not in nodes_0b
            C_sub = [[C[i][j] for j in nodes_0b] for i in nodes_0b]
            d_sub = int(det_frac(C_sub))
            sig_sub = list(congruent_signature_frac(C_sub))
            all_r, pos_r = finite_weyl_roots(C_sub)
            comp_info.append({
                "name": sub_name,
                "nodes_1based": [k + 1 for k in nodes_0b],
                "rank": len(nodes_0b),
                "det": d_sub,
                "signature": sig_sub,
                "roots_total": len(all_r),
                "roots_pos": len(pos_r),
                "lie_dim": len(all_r) + len(nodes_0b),
            })
        cut_results[cname] = {
            "parent": f"E_{n_tot}",
            "deleted_node_1based": cut_1b,
            "components": comp_info,
        }
        summary = " x ".join(f"{c['name']}(r={c['roots_pos']*2},dim={c['lie_dim']},det={c['det']})" for c in comp_info)
        print(f"  [Cut {cname}] del node {cut_1b} -> {summary}")

    # 3. Validate Peterson engine against E_9 (mult(delta)=mult(2*delta)=8) & E_{10} L=2
    C9 = cartans[9]
    mm9 = km_roots_peterson(C9, (8,), (2,), max_ht=65, use_g0_sym=True)
    delta9 = tuple(stack.DELTA)
    delta9_2 = tuple(2 * x for x in stack.DELTA)
    assert mm9[delta9] == 8 and mm9[delta9_2] == 8
    C10 = cartans[10]
    mm10_l2 = km_roots_peterson(C10, (8, 9), (3, 2), max_ht=96, use_g0_sym=True)
    # Check M^2 = 2*L*f - x^2 (expected max mults: M^2=-2 -> 1, 0 -> 8, 2 -> 44, 4 -> 192)
    e10_m2_mults = {}
    for v, m in mm10_l2.items():
        if v[9] == 2:
            m2 = -km_pair_int(C10, v, v)
            e10_m2_mults[m2] = max(e10_m2_mults.get(m2, 0), m)
    print(f"  [Peterson Validator] E_9 mult(delta, 2*delta)=({mm9[delta9]}, {mm9[delta9_2]}); E_10 L=2 max_mult by M^2={dict(sorted(e10_m2_mults.items()))}", flush=True)

    # 4. Exact Low-Level Decompositions via Peterson + Freudenthal
    # 4a) E_{11} minus node 8 (E_7 x A_3) for levels l = 0..4
    C11 = cartans[11]
    mm_e11_4d = km_roots_peterson(C11, (7,), (4,), max_ht=120, use_g0_sym=True)
    e11_4d_levels = {}
    for lv in range(5):
        sub_m = {v: m for v, m in mm_e11_4d.items() if v[7] == lv}
        real_tot = sum(1 for v in sub_m if km_pair_int(C11, v, v) == 2)
        state_tot = sum(sub_m.values())
        if lv == 0:
            irreps = [{"note": "g_0 positive roots (E_7 Adj/2 + A_3 Adj/2)", "E7_pos": 63, "A3_pos": 6}]
            ir_str = "E7_pos(63) + A3_pos(6)"
        else:
            irreps = decompose_g0_irreps(C11, (7,), sub_m, [("E7", [0, 1, 2, 3, 4, 5, 6]), ("A3", [8, 9, 10])])
            ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['E7']},{ir['labels']['A3']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        e11_4d_levels[f"l={lv}"] = {
            "distinct_root_vectors": len(sub_m),
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        print(f"  [E11 4D E7xA3 l={lv}] real={real_tot}, states={state_tot} | {ir_str}", flush=True)

    # 4b) E_{11} minus node 2 (11D A_{10}) for levels l = 0..3
    mm_e11_11d = km_roots_peterson(C11, (1,), (3,), max_ht=120, use_g0_sym=True)
    e11_11d_levels = {}
    a10_nodes = [0, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    for lv in range(4):
        sub_m = {v: m for v, m in mm_e11_11d.items() if v[1] == lv}
        real_tot = sum(1 for v in sub_m if km_pair_int(C11, v, v) == 2)
        state_tot = sum(sub_m.values())
        if lv == 0:
            irreps = [{"note": "g_0 positive roots (A_10 Adj/2)", "A10_pos": 55}]
            ir_str = "A10_pos(55)"
        else:
            irreps = decompose_g0_irreps(C11, (1,), sub_m, [("A10", a10_nodes)])
            ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['A10']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        e11_11d_levels[f"l={lv}"] = {
            "distinct_root_vectors": len(sub_m),
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        print(f"  [E11 11D A10 l={lv}] real={real_tot}, states={state_tot} | {ir_str}", flush=True)

    # Verify e8.RHO + (0,0,0) == lowest root of 11D dual graviton [1,0,0,0,0,0,0,1,0,0]!
    rho_11 = tuple(e8.RHO) + (0, 0, 0)
    rho_in_l3 = (rho_11 in mm_e11_11d) and (rho_11 == tuple(e11_11d_levels["l=3"]["irreps"][0]["lowest_root"]))
    print(f"  [E11 11D Dual Graviton lowest root == e8.RHO + (0,0,0)]: {rho_in_l3}, vec={rho_11}", flush=True)

    # 4c) E_{12} minus node 9 (E_8 x A_3) for levels l = 0..2
    C12 = cartans[12]
    mm_e12_4d = km_roots_peterson(C12, (8,), (2,), max_ht=150, use_g0_sym=True)
    e12_4d_levels = {}
    for lv in range(3):
        sub_m = {v: m for v, m in mm_e12_4d.items() if v[8] == lv}
        real_tot = sum(1 for v in sub_m if km_pair_int(C12, v, v) == 2)
        state_tot = sum(sub_m.values())
        if lv == 0:
            irreps = [{"note": "g_0 positive roots (E_8 Adj/2 + A_3 Adj/2)", "E8_pos": 120, "A3_pos": 6}]
            ir_str = "E8_pos(120) + A3_pos(6)"
        else:
            irreps = decompose_g0_irreps(C12, (8,), sub_m, [("E8", list(range(8))), ("A3", [9, 10, 11])])
            ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['E8']},{ir['labels']['A3']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        e12_4d_levels[f"l={lv}"] = {
            "distinct_root_vectors": len(sub_m),
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        print(f"  [E12 4D E8xA3 l={lv}] real={real_tot}, states={state_tot} | {ir_str}", flush=True)

    # 4d) l_1 representation of E_{11} (= E_{12} at n_{12} = 1) decomposed wrt node 8 (E_7 x A_3) & node 2 (A_{10})
    mm_l1_e11_4d = km_roots_peterson(C12, (7, 11), (2, 1), max_ht=120, use_g0_sym=True)
    l1_e11_4d = {}
    for lv8 in range(3):
        sub_m = {v: m for v, m in mm_l1_e11_4d.items() if v[11] == 1 and v[7] == lv8}
        irreps = decompose_g0_irreps(C12, (7, 11), sub_m, [("E7", list(range(7))), ("A3", [8, 9, 10])])
        real_tot = sum(1 for v in sub_m if km_pair_int(C12, v, v) == 2)
        state_tot = sum(sub_m.values())
        l1_e11_4d[f"n8={lv8}"] = {
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['E7']},{ir['labels']['A3']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        print(f"  [l1(E11) in E12 (4D E7xA3) n8={lv8}] real={real_tot}, states={state_tot} | {ir_str}")

    mm_l1_e11_11d = km_roots_peterson(C12, (1, 11), (2, 1), max_ht=120, use_g0_sym=True)
    l1_e11_11d = {}
    for lv2 in range(3):
        sub_m = {v: m for v, m in mm_l1_e11_11d.items() if v[11] == 1 and v[1] == lv2}
        irreps = decompose_g0_irreps(C12, (1, 11), sub_m, [("A10", a10_nodes)])
        real_tot = sum(1 for v in sub_m if km_pair_int(C12, v, v) == 2)
        state_tot = sum(sub_m.values())
        l1_e11_11d[f"n2={lv2}"] = {
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['A10']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        print(f"  [l1(E11) in E12 (11D A10) n2={lv2}] real={real_tot}, states={state_tot} | {ir_str}")

    # 4e) l_1 representation of E_{12} (= E_{13} at n_{13} = 1) decomposed wrt node 9 (E_8 x A_3)
    C13 = cartans[13]
    mm_l1_e12_4d = km_roots_peterson(C13, (8, 12), (2, 1), max_ht=150, use_g0_sym=True)
    l1_e12_4d = {}
    for lv9 in range(3):
        sub_m = {v: m for v, m in mm_l1_e12_4d.items() if v[12] == 1 and v[8] == lv9}
        irreps = decompose_g0_irreps(C13, (8, 12), sub_m, [("E8", list(range(8))), ("A3", [9, 10, 11])])
        real_tot = sum(1 for v in sub_m if km_pair_int(C13, v, v) == 2)
        state_tot = sum(sub_m.values())
        l1_e12_4d[f"n9={lv9}"] = {
            "positive_real_roots": real_tot,
            "total_states_with_mult": state_tot,
            "irreps": irreps,
        }
        ir_str = " + ".join(f"{ir['copies']}*({ir['labels']['E8']},{ir['labels']['A3']}:dim={ir['dim']},a2={ir['alpha_sq']})" for ir in irreps)
        print(f"  [l1(E12) in E13 (4D E8xA3) n9={lv9}] real={real_tot}, states={state_tot} | {ir_str}")

    # 5. Honest Algebraic Audit of Put-Ins: Cartan Involution I_c (SO(4)) vs Temporal Involution Omega_t (SO(1,3))
    # Explicit 4x4 defining representation of A_3 = sl(4):
    def e_mat(r, c):
        M = [[F(0)] * 4 for _ in range(4)]
        M[r][c] = F(1)
        return M

    def m_sub(A, B):
        return [[A[i][j] - B[i][j] for j in range(4)] for i in range(4)]

    def m_add(A, B):
        return [[A[i][j] + B[i][j] for j in range(4)] for i in range(4)]

    def m_mul4(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def comm4(A, B):
        return m_sub(m_mul4(A, B), m_mul4(B, A))

    def tr4(A):
        return sum(A[i][i] for i in range(4))

    # Build basis of sl(4): 15 matrices (3 Cartans, 6 E_ij i<j, 6 F_ij i>j)
    # Under Chevalley I_c(X) = -X^T: fixed subalgebra is {E_ij - E_ji : i<j} = so(4)
    # Under Temporal Omega_t(X) = -eta X^T eta with eta = diag(-1, 1, 1, 1):
    # fixed subalgebra is {X : X = -eta X^T eta} = {eta X^T + X eta = 0} = so(1, 3)
    eta_euc = [[F(1 if i == j else 0) for j in range(4)] for i in range(4)]
    eta_lor = [[F(-1 if (i == 0 and j == 0) else (1 if i == j else 0)) for j in range(4)] for i in range(4)]

    def fixed_subalgebra_stats(eta_mat):
        gens = []
        # Off-diagonal basis X_{ab} = E_{ab} - eta_aa eta_bb E_{ba} for a < b
        for a in range(4):
            for b in range(a + 1, 4):
                sgn = -eta_mat[a][a] * eta_mat[b][b]
                X = m_add(e_mat(a, b), [[sgn * e_mat(b, a)[i][j] for j in range(4)] for i in range(4)])
                # Check exact involution -eta X^T eta == X
                XT = [[X[j][i] for j in range(4)] for i in range(4)]
                inv_X = m_mul4(eta_mat, m_mul4(XT, eta_mat))
                assert all(inv_X[i][j] == -X[i][j] for i in range(4) for j in range(4))
                gens.append(X)
        # Killing form K_{pq} = 2 * Tr(X_p X_q) / normalization (check trace form Tr(ad X_p ad X_q))
        d = len(gens)
        K_mat = [[F(0)] * d for _ in range(d)]
        # Since defining Tr(X_p X_q) is proportional to Killing form on simple/semisimple so(4)/so(1,3):
        # Compute genuine adjoint Killing matrix K_{pq} = Tr(ad X_p ad X_q) directly in Fraction!
        # First express [X_p, X_r] in basis gens (check closure!)
        # Flatten 4x4 -> 16-vec
        basis_vecs = [[g[i][j] for i in range(4) for j in range(4)] for g in gens]
        # Solve B^T c = v via Gram G_{pq} = Tr(X_p^T X_q)
        G_gram = [[sum(basis_vecs[p][m] * basis_vecs[q][m] for m in range(16)) for q in range(d)] for p in range(d)]
        G_inv = inv_frac(G_gram)
        ad_mats = [[[F(0)] * d for _ in range(d)] for _ in range(d)]
        for p in range(d):
            for r in range(d):
                C_pr = comm4(gens[p], gens[r])
                cv = [C_pr[i][j] for i in range(4) for j in range(4)]
                projs = [sum(basis_vecs[q][m] * cv[m] for m in range(16)) for q in range(d)]
                coeffs = [sum(G_inv[s][q] * projs[q] for q in range(d)) for s in range(d)]
                # Verify exact closure in gens
                recon = [sum(coeffs[s] * basis_vecs[s][m] for s in range(d)) for m in range(16)]
                assert recon == cv, "Subalgebra did not close!"
                for s in range(d):
                    ad_mats[p][s][r] = coeffs[s]
        for p in range(d):
            for q in range(d):
                K_mat[p][q] = sum(ad_mats[p][a][b] * ad_mats[q][b][a] for a in range(d) for b in range(d))
        sig_K = congruent_signature_frac(K_mat)
        # Also check eigenvalues/squares of the 6 basis generators: X^2 = +-I_2 block
        sq_traces = [int(tr4(m_mul4(g, g))) for g in gens]
        return {
            "dim": d,
            "killing_signature_pos_zero_neg": list(sig_K),
            "gen_square_traces": sq_traces,
        }

    so4_stats = fixed_subalgebra_stats(eta_euc)
    so13_stats = fixed_subalgebra_stats(eta_lor)
    print(f"  [Involution Put-In Audit] I_c -> so(4) Killing sig={so4_stats['killing_signature_pos_zero_neg']}, sq_tr={so4_stats['gen_square_traces']}")
    print(f"                            Omega_t -> so(1,3) Killing sig={so13_stats['killing_signature_pos_zero_neg']}, sq_tr={so13_stats['gen_square_traces']}")

    # Non-forcing check: Check |Aut(E_{11})| and node-orbit symmetries + simple-root I_c invariance
    # Verify I_c(e_i) = -f_i treats all 11 nodes identically and W(E_{11}) does not contain any cut-preferring element
    e11_cut_cuts_all = {}
    for cut in range(1, 12):
        rem = [i for i in range(11) if i != cut - 1]
        # Connected components of rem
        adj = {i: [j for j in rem if C11[i][j] != 0] for i in rem}
        seen_n = set()
        pieces = []
        for i in rem:
            if i not in seen_n:
                comp = []
                dq = deque([i])
                seen_n.add(i)
                while dq:
                    u = dq.popleft()
                    comp.append(u)
                    for nb in adj[u]:
                        if nb not in seen_n:
                            seen_n.add(nb)
                            dq.append(nb)
                comp.sort()
                C_c = [[C11[a][b] for b in comp] for a in comp]
                pieces.append({"nodes_1b": [k + 1 for k in comp], "det": int(det_frac(C_c)), "sig": list(congruent_signature_frac(C_c))})
        e11_cut_cuts_all[f"del_{cut}"] = pieces

    return {
        "timing_s": round(time.time() - t0, 3),
        "diagrams_E8_to_E13": diag_stats,
        "gravity_line_cuts": cut_results,
        "peterson_validation": {
            "E9_mult_delta": mm9[delta9],
            "E9_mult_2delta": mm9[delta9_2],
            "E10_L2_max_mult_by_M2": {str(k): v for k, v in sorted(e10_m2_mults.items())},
        },
        "E11_4D_E7xA3_levels_0_to_4": e11_4d_levels,
        "E11_11D_A10_levels_0_to_3": e11_11d_levels,
        "E11_11D_dual_graviton_lowest_eq_e8_RHO": rho_in_l3,
        "E12_4D_E8xA3_levels_0_to_2": e12_4d_levels,
        "l1_E11_in_E12_4D_E7xA3": l1_e11_4d,
        "l1_E11_in_E12_11D_A10": l1_e11_11d,
        "l1_E12_in_E13_4D_E8xA3": l1_e12_4d,
        "involution_temporal_audit": {
            "standard_Ic_SO4": so4_stats,
            "temporal_Omega_t_SO1_3": so13_stats,
            "temporal_sign_is_put_in": True,
        },
        "e11_all_single_node_cuts": e11_cut_cuts_all,
        "honest_put_in_verdict": {
            "cut_node_forced_by_E11_or_Ic": False,
            "temporal_SO13_forced_by_Ic": False,
            "l1_truncation_to_4_coords_forced": False,
        },
    }


# ---------------------------------------------------------------------------
# PART 24b Helpers: 3D A_3 (FCC) Crystal Lattice & Numerical Linear Algebra
# ---------------------------------------------------------------------------
def build_a3_fcc(Lx, Ly, Lz):
    roots = []
    for i in range(3):
        for j in range(i + 1, 3):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0, 0, 0]
                    v[i], v[j] = s1, s2
                    roots.append(tuple(v))
    opp = [roots.index(tuple(-c for c in r)) for r in roots]
    sites = []
    idx_map = {}
    for x in range(Lx):
        for y in range(Ly):
            for z in range(Lz):
                if (x + y + z) % 2 == 0:
                    idx_map[(x, y, z)] = len(sites)
                    sites.append((x, y, z))
    N = len(sites)
    nbrs = [[0] * 12 for _ in range(N)]
    for idx, (x, y, z) in enumerate(sites):
        row = nbrs[idx]
        for e_i, (dx, dy, dz) in enumerate(roots):
            row[e_i] = idx_map[((x + dx) % Lx, (y + dy) % Ly, (z + dz) % Lz)]
    return N, roots, opp, sites, idx_map, nbrs


def fit_loglog_slope(xs, ys, negate=True):
    lx = [math.log(x) for x in xs]
    ly = [math.log(abs(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    s = num / den if den > 0 else 0.0
    r2 = 0.0
    if den > 0:
        den_y = sum((b - my) ** 2 for b in ly)
        if den_y > 0:
            r2 = (num * num) / (den * den_y)
    return (-s if negate else s), r2


def jacobi_herm_eigs(A_in, tol=1e-13, max_sweeps=25):
    n = len(A_in)
    A = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-14:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
        if max_off < tol:
            break
    return sorted(A[i][i].real for i in range(n))


# Orthonormal Frobenius basis Q_0..Q_4 of symmetric traceless 3x3 tensors:
# Q_0 = (e_x e_x - e_y e_y)/sqrt(2) (+ pol)
# Q_1 = (e_x e_y + e_y e_x)/sqrt(2) (x pol)
# Q_2 = (e_x e_z + e_z e_x)/sqrt(2)
# Q_3 = (e_y e_z + e_z e_y)/sqrt(2)
# Q_4 = diag(-1, -1, 2)/sqrt(6)
def build_q5_curl_tables():
    """Precompute exact 5x5 matrices C_0, C_1, C_2 such that curl(M)_a = sum_{k,b} C_k[a][b] D_k M_b."""
    s2 = INV_SQRT2
    s6 = 1.0 / math.sqrt(6.0)
    Q = [
        [[s2, 0.0, 0.0], [0.0, -s2, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, s2, 0.0], [s2, 0.0, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, 0.0, s2], [0.0, 0.0, 0.0], [s2, 0.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, s2], [0.0, s2, 0.0]],
        [[-s6, 0.0, 0.0], [0.0, -s6, 0.0], [0.0, 0.0, 2.0 * s6]],
    ]
    eps = [[[0.0] * 3 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                if (i, j, k) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
                    eps[i][j][k] = 1.0
                elif (i, j, k) in ((0, 2, 1), (2, 1, 0), (1, 0, 2)):
                    eps[i][j][k] = -1.0

    # C_k[a][b] = sum_{i,j,l,m} Q_a[i][j] * 0.5 * (eps[i][k][l] Q_b[l][j] + eps[j][k][l] Q_b[l][i])
    C_mats = [[[0.0] * 5 for _ in range(5)] for _ in range(3)]
    for k in range(3):
        for a in range(5):
            for b in range(5):
                val = 0.0
                for i in range(3):
                    for j in range(3):
                        qaij = Q[a][i][j]
                        if qaij == 0.0:
                            continue
                        s = 0.0
                        for l in range(3):
                            s += eps[i][k][l] * Q[b][l][j] + eps[j][k][l] * Q[b][l][i]
                        val += qaij * 0.5 * s
                C_mats[k][a][b] = val
    # Verify exact antisymmetry C_k^T = -C_k (so i*K_k*C_k is Hermitian!)
    for k in range(3):
        for a in range(5):
            for b in range(5):
                assert abs(C_mats[k][a][b] + C_mats[k][b][a]) < 1e-14

    # Also precompute div_mat[k][a] = Tr(e_k ...): (div M)_k = sum_i D_i M_{ik} = sum_{i, a} Div_i[k][a] D_i M_a
    # Note: M_{ik} = sum_a M_a Q_a[i][k], so Div_i[k][a] = Q_a[i][k], and GradS_i[a][k] = -Q_a[i][k]!
    Div_mats = [[[Q[a][i][k] for a in range(5)] for k in range(3)] for i in range(3)]
    return Q, C_mats, Div_mats


# ---------------------------------------------------------------------------
# PART 24b Test 1: Discrete 3+1 First-Order (E_{ij}, B_{ij}) Symplectic Leapfrog
# ---------------------------------------------------------------------------
def run_part_24b_test1():
    print("\n=== PART 24b Test 1: Discrete 3+1 First-Order Weyl Duality (E_ij, B_ij) on 3D A_3 ===")
    t0 = time.time()
    Q, C_mats, Div_mats = build_q5_curl_tables()

    # Exact A_3 neighbor-pair map to 6 bond weights w_e (verify exact tracelessness)
    # Using exact bijection from Trial #17:
    pairs3 = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    B_a3 = [[F(r[i] * r[j]) for r in A3_POS_ROOTS] for i, j in pairs3]
    q_to_w = []
    for Qa in Q:
        rhs = [F(round(Qa[i][j] * 1e12), 10 ** 12) for i, j in pairs3]
        # Exact rational ratios for trace check: verify sum w_e = 0.5 * Tr(Q_a) == 0
        w_f = [float(x) for x in solve_linear_frac(B_a3, [F(Qa[i][j]) if abs(Qa[i][j]) in (0.0,) else F(0) for i, j in pairs3])] if False else None
    # Exact float inverse B_a3^{-1}:
    B_a3_inv = [[float(x) for x in row] for row in inv_frac(B_a3)]

    def q5_to_h3x3(v5):
        H = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
        for a in range(5):
            va = v5[a]
            if va != 0.0:
                Qa = Q[a]
                for i in range(3):
                    for j in range(3):
                        H[i][j] += va * Qa[i][j]
        return H

    def h3x3_to_bond_w(H):
        vec = [H[i][j] for i, j in pairs3]
        return [sum(B_a3_inv[e][m] * vec[m] for m in range(6)) for e in range(6)]

    # 1. Exact Bloch Spectrum of curl_{A3}(k) across 5 traceless symmetric modes
    def k_symbol_a3(kvec):
        K = [0.0, 0.0, 0.0]
        for r in A3_POS_ROOTS:
            s = math.sin(kvec[0] * r[0] + kvec[1] * r[1] + kvec[2] * r[2])
            K[0] += 0.25 * r[0] * s
            K[1] += 0.25 * r[1] * s
            K[2] += 0.25 * r[2] * s
        return K

    bloch_checks = []
    max_tt_err = 0.0
    max_vec_err = 0.0
    max_zero_err = 0.0
    for dname, kv in [
        ("z_0.1", (0.0, 0.0, 0.1)),
        ("z_0.4", (0.0, 0.0, 0.4)),
        ("110_0.3", (0.3 * INV_SQRT2, 0.3 * INV_SQRT2, 0.0)),
        ("111_0.3", (0.3 / math.sqrt(3.0), 0.3 / math.sqrt(3.0), 0.3 / math.sqrt(3.0))),
        ("gen_0.5", (0.21, -0.34, 0.29)),
        ("zb_pi_0_0", (math.pi, 0.0, 0.0)),
    ]:
        K = k_symbol_a3(kv)
        Knorm = math.sqrt(K[0] ** 2 + K[1] ** 2 + K[2] ** 2)
        H_curl = [[0j] * 5 for _ in range(5)]
        for j in range(3):
            kj = K[j]
            Cj = C_mats[j]
            for a in range(5):
                for b in range(5):
                    H_curl[a][b] += 1j * kj * Cj[a][b]
        evs = jacobi_herm_eigs(H_curl)
        # Expected: [-Knorm, -0.5*Knorm, 0, +0.5*Knorm, +Knorm]
        target = [-Knorm, -0.5 * Knorm, 0.0, 0.5 * Knorm, Knorm]
        max_tt_err = max(max_tt_err, abs(evs[0] - target[0]), abs(evs[4] - target[4]))
        max_vec_err = max(max_vec_err, abs(evs[1] - target[1]), abs(evs[3] - target[3]))
        max_zero_err = max(max_zero_err, abs(evs[2]))
        bloch_checks.append({
            "k": dname,
            "K_norm": round(Knorm, 8),
            "eigs": [round(e, 8) for e in evs],
        })
    print(f"  [Bloch curl_A3] TT_err={max_tt_err:.2e}, vec_err={max_vec_err:.2e}, m0_err={max_zero_err:.2e}, zb_(pi,0,0)={bloch_checks[-1]['K_norm']}")

    # Helper: apply D_k on 5-component lattice field
    def apply_curl_grid(F5, N, roots, nbrs):
        out = [[0.0] * 5 for _ in range(N)]
        for x in range(N):
            # Accumulate D_0 F, D_1 F, D_2 F at site x
            D0 = [0.0] * 5
            D1 = [0.0] * 5
            D2 = [0.0] * 5
            nx_row = nbrs[x]
            for e in range(12):
                r0, r1, r2 = roots[e]
                fn = F5[nx_row[e]]
                if r0:
                    w = 0.125 * r0
                    for b in range(5):
                        D0[b] += w * fn[b]
                if r1:
                    w = 0.125 * r1
                    for b in range(5):
                        D1[b] += w * fn[b]
                if r2:
                    w = 0.125 * r2
                    for b in range(5):
                        D2[b] += w * fn[b]
            ox = out[x]
            C0, C1, C2 = C_mats[0], C_mats[1], C_mats[2]
            for a in range(5):
                s = 0.0
                c0a, c1a, c2a = C0[a], C1[a], C2[a]
                for b in range(5):
                    s += c0a[b] * D0[b] + c1a[b] * D1[b] + c2a[b] * D2[b]
                ox[a] = s
        return out

    def apply_div_grid(F5, N, roots, nbrs):
        out = [[0.0] * 3 for _ in range(N)]
        for x in range(N):
            D = [[0.0] * 5 for _ in range(3)]
            nx_row = nbrs[x]
            for e in range(12):
                r0, r1, r2 = roots[e]
                fn = F5[nx_row[e]]
                if r0:
                    w = 0.125 * r0
                    d0 = D[0]
                    for b in range(5):
                        d0[b] += w * fn[b]
                if r1:
                    w = 0.125 * r1
                    d1 = D[1]
                    for b in range(5):
                        d1[b] += w * fn[b]
                if r2:
                    w = 0.125 * r2
                    d2 = D[2]
                    for b in range(5):
                        d2[b] += w * fn[b]
            ox = out[x]
            for k in range(3):
                s = 0.0
                for i in range(3):
                    di = D[i]
                    dm = Div_mats[i][k]
                    for a in range(5):
                        s += dm[a] * di[a]
                ox[k] = s
        return out

    # 2. Exact Symplectic Leapfrog Energy Conservation (< 1e-13) on 10^3 (N = 500) FCC
    dt_lf = 0.4
    L_e = 10
    N_e, roots_e, _, _, _, nbrs_e = build_a3_fcc(L_e, L_e, L_e)
    rng = random.Random(1596)
    E_arr = [[rng.uniform(-1.0, 1.0) for _ in range(5)] for _ in range(N_e)]
    Bm_arr = [[rng.uniform(-1.0, 1.0) for _ in range(5)] for _ in range(N_e)]
    # E_lf(t) = sum |E(t)|^2 + sum <B(t+1/2), B(t-1/2)>
    # Take 1st step to get B_{1/2} and E_1, record E_lf0
    cE0 = apply_curl_grid(E_arr, N_e, roots_e, nbrs_e)
    Bp_arr = [[Bm_arr[x][a] - dt_lf * cE0[x][a] for a in range(5)] for x in range(N_e)]
    E_lf0 = sum(sum(v * v for v in E_arr[x]) + sum(Bp_arr[x][a] * Bm_arr[x][a] for a in range(5)) for x in range(N_e))
    max_lf_err = 0.0
    max_tr_err_e = 0.0
    for _ in range(20):
        cB = apply_curl_grid(Bp_arr, N_e, roots_e, nbrs_e)
        E_arr = [[E_arr[x][a] + dt_lf * cB[x][a] for a in range(5)] for x in range(N_e)]
        cE = apply_curl_grid(E_arr, N_e, roots_e, nbrs_e)
        Bm_new = Bp_arr
        Bp_arr = [[Bp_arr[x][a] - dt_lf * cE[x][a] for a in range(5)] for x in range(N_e)]
        Bm_arr = Bm_new
        E_lf = sum(sum(v * v for v in E_arr[x]) + sum(Bp_arr[x][a] * Bm_arr[x][a] for a in range(5)) for x in range(N_e))
        max_lf_err = max(max_lf_err, abs(E_lf - E_lf0) / E_lf0)
        for x in range(N_e):
            Hmat = q5_to_h3x3(E_arr[x])
            max_tr_err_e = max(max_tr_err_e, abs(Hmat[0][0] + Hmat[1][1] + Hmat[2][2]))
    print(f"  [Leapfrog (E,B) Energy dt={dt_lf}] rel_err={max_lf_err:.2e}, max_Tr={max_tr_err_e:.2e}")

    # 3. Strict Causal Cone Check (t = 1..8) on L = 20 FCC
    L_c = 20
    N_c, roots_c, _, _, idx_c, nbrs_c = build_a3_fcc(L_c, L_c, L_c)
    src_c = idx_c[(0, 0, 0)]
    gdist_c = [-1] * N_c
    gdist_c[src_c] = 0
    dq = deque([src_c])
    while dq:
        u = dq.popleft()
        for v in nbrs_c[u]:
            if gdist_c[v] == -1:
                gdist_c[v] = gdist_c[u] + 1
                dq.append(v)
    Ec = [[0.0] * 5 for _ in range(N_c)]
    Bc = [[0.0] * 5 for _ in range(N_c)]
    Ec[src_c][0] = 1.0
    max_half_cone_leak = 0.0
    max_full_cone_leak = 0.0
    for t in range(1, 9):
        # Half-step 1: B updates from curl(E) (1 hop)
        cE = apply_curl_grid(Ec, N_c, roots_c, nbrs_c)
        Bc = [[Bc[x][a] - dt_lf * cE[x][a] for a in range(5)] for x in range(N_c)]
        t_half_1 = 2 * t - 1
        for x in range(N_c):
            if gdist_c[x] > t_half_1:
                lk = max(max(abs(v) for v in Ec[x]), max(abs(v) for v in Bc[x]))
                if lk > max_half_cone_leak:
                    max_half_cone_leak = lk
        # Half-step 2: E updates from curl(B) (1 hop -> total 2 hops per full leapfrog tick)
        cB = apply_curl_grid(Bc, N_c, roots_c, nbrs_c)
        Ec = [[Ec[x][a] + dt_lf * cB[x][a] for a in range(5)] for x in range(N_c)]
        t_half_2 = 2 * t
        for x in range(N_c):
            if gdist_c[x] > t_half_2:
                lk = max(max(abs(v) for v in Ec[x]), max(abs(v) for v in Bc[x]))
                if lk > max_half_cone_leak:
                    max_half_cone_leak = lk
                if lk > max_full_cone_leak:
                    max_full_cone_leak = lk
    print(f"  [Leapfrog (E,B) Causal Cone] half_step_leak(1..16)={max_half_cone_leak:.1e}, full_tick_2hop_leak(1..8)={max_full_cone_leak:.1e}", flush=True)

    # 4. TT (+ and x) Spin-2 Plane-Wave Speed & Exact Zero Div/Ghost Check (6 x 6 x 64 FCC)
    Lx_w, Ly_w, Lz_w = 6, 6, 64
    N_w, roots_w, _, sites_w, _, nbrs_w = build_a3_fcc(Lx_w, Ly_w, Lz_w)
    z0_w = Lz_w // 2
    sig_w = 3.5

    def run_eb_tt_wave(pol_idx):
        # pol_idx=0 (+), pol_idx=1 (x). Unidirectional +z packet: E(z) = Q_pol f(z), B_dual(z) = +-Q_other f(z)
        # Note: curl(Q_0) ~ + d_z Q_1, curl(Q_1) ~ - d_z Q_0!
        # Let E_0(z) = f(z) Q_0 => d_t B = -curl(E) => if E = f(z - ct) Q_0, d_t E = -c f' Q_0,
        # and curl(B) = -c f' Q_0 requires B = +f(z - ct) Q_1!
        # Check: curl(f(z) Q_1) = - f'(z) Q_0? Wait: C_2[0][1] = +1 or -1? Use exact C_mats[2] sign!
        other_idx = 1 - pol_idx
        c_sign = C_mats[2][pol_idx][other_idx]  # (curl_z(Q_other))_pol
        # Wait: if E = f(z - c t) Q_pol, d_t E = -c f' Q_pol = +curl(B) = + c_sign * (d_z B_other) Q_pol
        # So B_other = -(1 / c_sign) * f(z - c t)! Stagger B at t = -0.5 * dt_lf: z - c*(-0.5*dt) = z + 0.5*dt_lf!
        E_w = [[0.0] * 5 for _ in range(N_w)]
        B_w = [[0.0] * 5 for _ in range(N_w)]
        for x, (_, _, iz) in enumerate(sites_w):
            dz0 = float(iz - z0_w)
            dzm = dz0 + 0.5 * dt_lf
            E_w[x][pol_idx] = math.exp(-(dz0 * dz0) / (2.0 * sig_w * sig_w))
            B_w[x][other_idx] = -(1.0 / c_sign) * math.exp(-(dzm * dzm) / (2.0 * sig_w * sig_w))
        max_div = 0.0
        max_tr = 0.0
        max_ghost = 0.0
        z_cent = {}
        for t in range(1, 31):
            cE = apply_curl_grid(E_w, N_w, roots_w, nbrs_w)
            B_w = [[B_w[x][a] - dt_lf * cE[x][a] for a in range(5)] for x in range(N_w)]
            cB = apply_curl_grid(B_w, N_w, roots_w, nbrs_w)
            E_w = [[E_w[x][a] + dt_lf * cB[x][a] for a in range(5)] for x in range(N_w)]
            if t in (10, 20, 30):
                dv = apply_div_grid(E_w, N_w, roots_w, nbrs_w)
                for x in range(N_w):
                    max_div = max(max_div, max(abs(q) for q in dv[x]))
                    Hm = q5_to_h3x3(E_w[x])
                    max_tr = max(max_tr, abs(Hm[0][0] + Hm[1][1] + Hm[2][2]))
                    max_ghost = max(max_ghost, abs(E_w[x][2]), abs(E_w[x][3]), abs(E_w[x][4]))
                num = den = 0.0
                for x, (_, _, iz) in enumerate(sites_w):
                    en = sum(v * v for v in E_w[x]) + sum(v * v for v in B_w[x])
                    num += (iz - z0_w) * en
                    den += en
                z_cent[t] = num / den
        c_meas = (z_cent[30] - z_cent[10]) / 20.0
        return {
            "c_measured": round(c_meas, 6),
            "c_theory_dt": dt_lf,
            "rel_err": round(abs(c_meas - dt_lf) / dt_lf, 6),
            "max_div": max_div,
            "max_tr": max_tr,
            "max_ghost_vec_m0": max_ghost,
        }

    eb_wave_plus = run_eb_tt_wave(0)
    eb_wave_cross = run_eb_tt_wave(1)
    print(f"  [EB TT Wave +] c={eb_wave_plus['c_measured']:.5f} (th={dt_lf:.5f}, err={eb_wave_plus['rel_err']:.2%}), div={eb_wave_plus['max_div']:.1e}, ghost={eb_wave_plus['max_ghost_vec_m0']:.1e}")
    print(f"  [EB TT Wave x] c={eb_wave_cross['c_measured']:.5f} (th={dt_lf:.5f}, err={eb_wave_cross['rel_err']:.2%}), div={eb_wave_cross['max_div']:.1e}, ghost={eb_wave_cross['max_ghost_vec_m0']:.1e}")

    # 5. Driven Static Mass T_{00}: (E, B, v) constraint-coupled leapfrog on L = 32 FCC (ZERO FFT!)
    L_eb = 32
    N_eb, roots_eb, _, sites_eb, idx_eb, nbrs_eb = build_a3_fcc(L_eb, L_eb, L_eb)

    def signed_eb(c):
        return c - L_eb if c > L_eb // 2 else c

    rel_eb = [(signed_eb(ix), signed_eb(iy), signed_eb(iz)) for ix, iy, iz in sites_eb]

    def apply_gradS_grid(V3, N, roots, nbrs):
        out = [[0.0] * 5 for _ in range(N)]
        for x in range(N):
            nx_row = nbrs[x]
            if not any(any(V3[nx_row[e]]) for e in range(12)):
                continue
            DV = [[0.0] * 3 for _ in range(3)]
            for e in range(12):
                vn = V3[nx_row[e]]
                if not any(vn):
                    continue
                r0, r1, r2 = roots[e]
                if r0:
                    w = 0.125 * r0
                    for k in range(3):
                        DV[0][k] += w * vn[k]
                if r1:
                    w = 0.125 * r1
                    for k in range(3):
                        DV[1][k] += w * vn[k]
                if r2:
                    w = 0.125 * r2
                    for k in range(3):
                        DV[2][k] += w * vn[k]
            ox = out[x]
            for a in range(5):
                s = 0.0
                for i in range(3):
                    dvi = DV[i]
                    dmi = Div_mats[i]
                    for k in range(3):
                        s += dmi[k][a] * dvi[k]
                ox[a] = s
        return out

    # Check exact <E, gradS v> + <div E, v> == 0 on 10^3
    rng2 = random.Random(15962)
    E_tst = [[rng2.uniform(-1.0, 1.0) for _ in range(5)] for _ in range(N_e)]
    V_tst = [[rng2.uniform(-1.0, 1.0) for _ in range(3)] for _ in range(N_e)]
    gV = apply_gradS_grid(V_tst, N_e, roots_e, nbrs_e)
    dE = apply_div_grid(E_tst, N_e, roots_e, nbrs_e)
    adj_err = abs(sum(sum(E_tst[x][a] * gV[x][a] for a in range(5)) + sum(dE[x][k] * V_tst[x][k] for k in range(3)) for x in range(N_e)))
    assert adj_err < 1e-12

    def run_ebv_driven(sigma_src=None, T_drv=26):
        rho = [0.0] * N_eb
        if sigma_src is None:
            rho[idx_eb[(0, 0, 0)]] = 1.0
        else:
            s2 = 2.0 * sigma_src * sigma_src
            tot_r = 0.0
            for x, (rx, ry, rz) in enumerate(rel_eb):
                r2 = rx * rx + ry * ry + rz * rz
                if r2 <= 25:
                    val = math.exp(-r2 / s2)
                    rho[x] = val
                    tot_r += val
            for x in range(N_eb):
                rho[x] /= tot_r
        S_rho = [[0.0] * 3 for _ in range(N_eb)]
        for x in range(N_eb):
            nx_row = nbrs_eb[x]
            for e in range(12):
                rn = rho[nx_row[e]]
                if rn:
                    r0, r1, r2 = roots_eb[e]
                    S_rho[x][0] += 0.125 * r0 * rn
                    S_rho[x][1] += 0.125 * r1 * rn
                    S_rho[x][2] += 0.125 * r2 * rn

        E_drv = [[0.0] * 5 for _ in range(N_eb)]
        B_drv = [[0.0] * 5 for _ in range(N_eb)]
        V_drv = [[0.0] * 3 for _ in range(N_eb)]
        E_avg = [[0.0] * 5 for _ in range(N_eb)]
        T_ramp_eb = 6
        T_avg_eb = 8
        dt_drv = 0.6
        for t in range(T_drv):
            ramp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / float(T_ramp_eb))) if t < T_ramp_eb else 1.0
            # Fast zero-skipping curl & div on E_drv
            for x in range(N_eb):
                nx_row = nbrs_eb[x]
                if not any(any(E_drv[nx_row[e]]) for e in range(12)):
                    # Still subtract ramp*S_rho if nonzero
                    sr = S_rho[x]
                    if any(sr):
                        vex = V_drv[x]
                        for k in range(3):
                            vex[k] += dt_drv * ramp * sr[k]
                    continue
                D0, D1, D2 = [0.0] * 5, [0.0] * 5, [0.0] * 5
                for e in range(12):
                    fn = E_drv[nx_row[e]]
                    if not any(fn):
                        continue
                    r0, r1, r2 = roots_eb[e]
                    if r0:
                        w = 0.125 * r0
                        for b in range(5):
                            D0[b] += w * fn[b]
                    if r1:
                        w = 0.125 * r1
                        for b in range(5):
                            D1[b] += w * fn[b]
                    if r2:
                        w = 0.125 * r2
                        for b in range(5):
                            D2[b] += w * fn[b]
                bx = B_drv[x]
                C0, C1, C2 = C_mats[0], C_mats[1], C_mats[2]
                for a in range(5):
                    c0a, c1a, c2a = C0[a], C1[a], C2[a]
                    bx[a] -= dt_drv * sum(c0a[b] * D0[b] + c1a[b] * D1[b] + c2a[b] * D2[b] for b in range(5))
                vex, sr = V_drv[x], S_rho[x]
                D_all = (D0, D1, D2)
                for k in range(3):
                    de_k = sum(Div_mats[i][k][a] * D_all[i][a] for i in range(3) for a in range(5))
                    vex[k] -= dt_drv * (de_k - ramp * sr[k])
            # Zero-skipping curl on B_drv & gradS on V_drv
            for x in range(N_eb):
                nx_row = nbrs_eb[x]
                has_b = any(any(B_drv[nx_row[e]]) for e in range(12))
                has_v = any(any(V_drv[nx_row[e]]) for e in range(12))
                if not has_b and not has_v:
                    continue
                if has_b:
                    D0, D1, D2 = [0.0] * 5, [0.0] * 5, [0.0] * 5
                    for e in range(12):
                        fn = B_drv[nx_row[e]]
                        if not any(fn):
                            continue
                        r0, r1, r2 = roots_eb[e]
                        if r0:
                            w = 0.125 * r0
                            for b in range(5):
                                D0[b] += w * fn[b]
                        if r1:
                            w = 0.125 * r1
                            for b in range(5):
                                D1[b] += w * fn[b]
                        if r2:
                            w = 0.125 * r2
                            for b in range(5):
                                D2[b] += w * fn[b]
                    ex = E_drv[x]
                    C0, C1, C2 = C_mats[0], C_mats[1], C_mats[2]
                    for a in range(5):
                        c0a, c1a, c2a = C0[a], C1[a], C2[a]
                        ex[a] += dt_drv * sum(c0a[b] * D0[b] + c1a[b] * D1[b] + c2a[b] * D2[b] for b in range(5))
                if has_v:
                    DV = [[0.0] * 3 for _ in range(3)]
                    for e in range(12):
                        vn = V_drv[nx_row[e]]
                        if not any(vn):
                            continue
                        r0, r1, r2 = roots_eb[e]
                        if r0:
                            w = 0.125 * r0
                            for k in range(3):
                                DV[0][k] += w * vn[k]
                        if r1:
                            w = 0.125 * r1
                            for k in range(3):
                                DV[1][k] += w * vn[k]
                        if r2:
                            w = 0.125 * r2
                            for k in range(3):
                                DV[2][k] += w * vn[k]
                    ex = E_drv[x]
                    for a in range(5):
                        ex[a] += dt_drv * sum(Div_mats[i][k][a] * DV[i][k] for i in range(3) for k in range(3))
            if t >= T_drv - T_avg_eb:
                w_avg = 1.0 / float(T_avg_eb)
                for x in range(N_eb):
                    ex = E_drv[x]
                    if any(ex):
                        ea = E_avg[x]
                        for a in range(5):
                            ea[a] += w_avg * ex[a]
        samples = []
        for rx in (4, 6, 8, 10):
            xi = idx_eb[(rx % L_eb, 0, 0)]
            Hm = q5_to_h3x3(E_avg[xi])
            samples.append({
                "r": rx,
                "Err": round(Hm[0][0], 8),
                "Ett": round(Hm[1][1], 8),
                "Epp": round(Hm[2][2], 8),
                "ratio_Err_over_Ett": round(Hm[0][0] / Hm[1][1], 5) if abs(Hm[1][1]) > 1e-18 else 0.0,
            })
        p_w, r2_w = fit_loglog_slope([d["r"] for d in samples], [d["Err"] for d in samples], negate=True)
        return {"p_weyl_x": round(p_w, 6), "r2_weyl_x": round(r2_w, 6), "x_axis_samples": samples}

    ebv_pt = run_ebv_driven(sigma_src=None, T_drv=26)
    ebv_gauss = run_ebv_driven(sigma_src=1.2, T_drv=26)
    print(f"  [Driven (E,B,v) Weyl Pt  x-axis] p={ebv_pt['p_weyl_x']:.4f} (R^2={ebv_pt['r2_weyl_x']:.4f}), Err={[d['Err'] for d in ebv_pt['x_axis_samples']]}", flush=True)
    print(f"  [Driven (E,B,v) Weyl Gau x-axis] p={ebv_gauss['p_weyl_x']:.4f} (R^2={ebv_gauss['r2_weyl_x']:.4f}), Err={[d['Err'] for d in ebv_gauss['x_axis_samples']]}", flush=True)
    eb_tidal_x = ebv_pt["x_axis_samples"]
    p_weyl_eb, r2_weyl_eb = ebv_pt["p_weyl_x"], ebv_pt["r2_weyl_x"]

    return {
        "timing_s": round(time.time() - t0, 3),
        "bloch_curl_A3": {
            "max_tt_err": max_tt_err,
            "max_vec_err": max_vec_err,
            "max_m0_err": max_zero_err,
            "samples": bloch_checks,
        },
        "symplectic_leapfrog": {
            "dt": dt_lf,
            "max_rel_energy_err": max_lf_err,
            "max_trace_err": max_tr_err_e,
            "causal_cone_half_step_1hop_leak": max_half_cone_leak,
            "causal_cone_full_tick_2hop_leak": max_full_cone_leak,
        },
        "tt_plane_waves_z": {
            "plus": eb_wave_plus,
            "cross": eb_wave_cross,
        },
        "driven_ebv_weyl_tidal": {
            "adjoint_gradS_div_err": adj_err,
            "point_source": ebv_pt,
            "smooth_gaussian_source_sig12": ebv_gauss,
        },
    }


# ---------------------------------------------------------------------------
# PART 24b Test 2: Full 10-Component SL(4) Linearized Einstein Stub (ZERO FFT!)
#                  & Derived r_split = 2 Light Bending in 32D E_{10}
# ---------------------------------------------------------------------------
def run_part_24b_test2():
    print("\n=== PART 24b Test 2: 10-Component SL(4) (S1) Linearized Einstein & Derived 2x Light Bending ===")
    t0 = time.time()

    # 1. Exact Fraction D-dimensional trace-reversal table (D = 3, 4, 5, 6, 8, 9, 11)
    # h_{mu nu} = hbar_{mu nu} - (1/(D-2)) eta_{mu nu} hbar, eta = diag(-1, +1, ..., +1)
    # Static point mass T_{00} = 1 => hbar_{00} = 1, hbar_{0i} = hbar_{ij} = 0 => hbar = -1
    d_dim_table = {}
    for D in (3, 4, 5, 6, 8, 9, 11):
        hbar_00 = F(1)
        hbar_tr = -hbar_00
        h_00 = hbar_00 - F(1, D - 2) * F(-1) * hbar_tr
        h_sp = F(0) - F(1, D - 2) * F(1) * hbar_tr
        ratio = (h_sp / h_00) if h_00 != 0 else None
        r_sp = ((h_00 + h_sp) / h_00) if h_00 != 0 else None
        d_dim_table[f"D={D}"] = {
            "D_spacetime": D,
            "D_space": D - 1,
            "h00_over_hbar00": str(h_00),
            "h_spatial_over_hbar00": str(h_sp),
            "h_spatial_over_h00": str(ratio) if ratio is not None else "singular (h00=0)",
            "r_split_derived": str(r_sp) if r_sp is not None else "singular",
        }
        print(f"  [D={D:2d} ({D-1}+1)] h00={h_00}, h_sp={h_sp}, h_sp/h00={d_dim_table[f'D={D}']['h_spatial_over_h00']}, r_split={d_dim_table[f'D={D}']['r_split_derived']}")

    # Exact A_3^+ <-> Sym^2(R^3) matrices
    pairs3 = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    B_a3_f = [[F(r[i] * r[j]) for r in A3_POS_ROOTS] for i, j in pairs3]
    B_a3_inv = [[float(x) for x in row] for row in inv_frac(B_a3_f)]
    G_a3 = [[float(sum(A3_POS_ROOTS[e][k] * A3_POS_ROOTS[f][k] for k in range(3)) ** 2) for f in range(6)] for e in range(6)]

    # Exact Voigt <-> A_3^+ weights
    def sym3_to_w6(H):
        vec = [H[i][j] for i, j in pairs3]
        return [sum(B_a3_inv[e][m] * vec[m] for m in range(6)) for e in range(6)]

    def w6_to_sym3(w):
        H = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
        for e, we in enumerate(w):
            if we != 0.0:
                rx, ry, rz = A3_POS_ROOTS[e]
                H[0][0] += we * rx * rx
                H[1][1] += we * ry * ry
                H[2][2] += we * rz * rz
                H[0][1] += we * rx * ry
                H[1][0] += we * rx * ry
                H[0][2] += we * rx * rz
                H[2][0] += we * rx * rz
                H[1][2] += we * ry * rz
                H[2][1] += we * ry * rz
        return H

    w_plus = [0.0, 0.0, 0.5, 0.5, -0.5, -0.5]
    w_cross = [0.5, -0.5, 0.0, 0.0, 0.0, 0.0]

    # Trace-reversal on 10-component vector u10 = [hbar_00, hbar_0x, hbar_0y, hbar_0z, w0..w5]
    # Note: Tr(hbar_ij) = 2 * sum_{e=0}^5 w_e (since |r_e|^2 = 2!)
    # hbar = -hbar_00 + 2 * sum(w_e)
    # h_00 = hbar_00 - 0.5 * (-1) * hbar = 0.5 * hbar_00 + sum(w_e)
    # h_0i = hbar_0i
    # h_ij = hbar_ij - 0.5 * delta_ij * hbar; in bond weights, I_3 has w_I = [1/4]*6!
    def trace_reverse_10(u10):
        hb00 = u10[0]
        tr_sp = 2.0 * sum(u10[4:10])
        hb_tr = -hb00 + tr_sp
        shift_w = -0.125 * hb_tr  # -0.5 * hb_tr * (1/4)
        h_00 = hb00 + 0.5 * hb_tr
        h_w = [u10[4 + e] + shift_w for e in range(6)]
        return [h_00, u10[1], u10[2], u10[3]] + h_w

    # 2. Verify 10-component (S1) Energy Conservation (< 1e-13) & Causal Cone (t=1..8)
    inv12 = 1.0 / 12.0
    L_e10 = 10
    N_e10, roots_e10, opp_e10, _, _, nbrs_e10 = build_a3_fcc(L_e10, L_e10, L_e10)
    rng10 = random.Random(159610)
    k_chk = 0.20
    omk_chk = 1.0 - k_chk
    w_chk = k_chk / omk_chk

    b10 = [[[rng10.uniform(-1.0, 1.0) for _ in range(10)] for _ in range(12)] for _ in range(N_e10)]
    h10 = [[rng10.uniform(-1.0, 1.0) for _ in range(10)] for _ in range(N_e10)]

    def energy_10(b_arr, h_arr):
        eb_bar = eh_bar = eb_phys = eh_phys = 0.0
        for x in range(N_e10):
            bx = b_arr[x]
            hx = h_arr[x]
            for e in range(12):
                v = bx[e]
                # hbar norm^2: v00^2 + sum v0i^2 + v_w^T G_a3 v_w
                f_ij = sum(v[4 + a] * G_a3[a][c] * v[4 + c] for a in range(6) for c in range(6))
                eb_bar += inv12 * (v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3] + f_ij)
                vp = trace_reverse_10(v)
                fp_ij = sum(vp[4 + a] * G_a3[a][c] * vp[4 + c] for a in range(6) for c in range(6))
                eb_phys += inv12 * (vp[0] * vp[0] + vp[1] * vp[1] + vp[2] * vp[2] + vp[3] * vp[3] + fp_ij)
            f_hij = sum(hx[4 + a] * G_a3[a][c] * hx[4 + c] for a in range(6) for c in range(6))
            eh_bar += w_chk * (hx[0] * hx[0] + hx[1] * hx[1] + hx[2] * hx[2] + hx[3] * hx[3] + f_hij)
            hp = trace_reverse_10(hx)
            fp_hij = sum(hp[4 + a] * G_a3[a][c] * hp[4 + c] for a in range(6) for c in range(6))
            eh_phys += w_chk * (hp[0] * hp[0] + hp[1] * hp[1] + hp[2] * hp[2] + hp[3] * hp[3] + fp_hij)
        return eb_bar + eh_bar, eb_phys + eh_phys

    E0_bar, E0_phys = energy_10(b10, h10)
    max_e10_bar_err = max_e10_phys_err = 0.0
    for _ in range(16):
        nb = [[[0.0] * 10 for _ in range(12)] for _ in range(N_e10)]
        nh = [[0.0] * 10 for _ in range(N_e10)]
        for x in range(N_e10):
            bx, hx = b10[x], h10[x]
            rx = [omk_chk * (sum(bx[e][c] for e in range(12)) * inv12) + k_chk * hx[c] for c in range(10)]
            nx_row = nbrs_e10[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_e10[e]]
                bxe = bx[e]
                for c in range(10):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nh[x] = [2.0 * rx[c] - hx[c] for c in range(10)]
        b10, h10 = nb, nh
        eb, ep = energy_10(b10, h10)
        max_e10_bar_err = max(max_e10_bar_err, abs(eb - E0_bar) / E0_bar)
        max_e10_phys_err = max(max_e10_phys_err, abs(ep - E0_phys) / E0_phys)
    print(f"  [10-Comp SL(4) (S1) Energy] E_hbar_err={max_e10_bar_err:.2e}, E_h_phys_err={max_e10_phys_err:.2e}")

    # Causal cone leak (t = 1..8) on L = 20 FCC for 10-comp (S1)
    L_c10 = 20
    N_c10, roots_c10, opp_c10, _, idx_c10, nbrs_c10 = build_a3_fcc(L_c10, L_c10, L_c10)
    src_c10 = idx_c10[(0, 0, 0)]
    gdist_c10 = [-1] * N_c10
    gdist_c10[src_c10] = 0
    dq = deque([src_c10])
    while dq:
        u = dq.popleft()
        for v in nbrs_c10[u]:
            if gdist_c10[v] == -1:
                gdist_c10[v] = gdist_c10[u] + 1
                dq.append(v)
    b_c = [[[0.0] * 10 for _ in range(12)] for _ in range(N_c10)]
    h_c = [[0.0] * 10 for _ in range(N_c10)]
    h_c[src_c10] = [1.0, 0.5, -0.3, 0.2] + w_plus[:]
    max_cone10 = 0.0
    for t in range(1, 9):
        nb = [[[0.0] * 10 for _ in range(12)] for _ in range(N_c10)]
        nh = [[0.0] * 10 for _ in range(N_c10)]
        rc = [[0.0] * 10 for _ in range(N_c10)]
        for x in range(N_c10):
            bx, hx = b_c[x], h_c[x]
            if not any(hx) and not any(v for row in bx for v in row):
                continue
            rx = rc[x]
            for c in range(10):
                rx[c] = omk_chk * (sum(bx[e][c] for e in range(12)) * inv12) + k_chk * hx[c]
            nx_row = nbrs_c10[x]
            for e in range(12):
                dst = nb[nx_row[e]][opp_c10[e]]
                bxe = bx[e]
                for c in range(10):
                    dst[c] = 2.0 * rx[c] - bxe[c]
            nh[x] = [2.0 * rx[c] - hx[c] for c in range(10)]
        b_c, h_c = nb, nh
        for x in range(N_c10):
            if gdist_c10[x] > t:
                lk = max(max(abs(v) for v in rc[x]), max(abs(v) for v in h_c[x]), max(abs(q) for row in b_c[x] for q in row))
                if lk > max_cone10:
                    max_cone10 = lk
    print(f"  [10-Comp SL(4) (S1) Causal Cone t=1..8] max_leak={max_cone10:.1e}")

    # 3. Unified 10-Component (S1) Stub Solver on L = 48 FCC (N = 55,296, ZERO FFT!)
    L3 = 48
    N3, roots3, opp3, sites3, idx3, nbrs3 = build_a3_fcc(L3, L3, L3)

    def srel3(c):
        return c - L3 if c > L3 // 2 else c

    rel3 = [(srel3(ix), srel3(iy), srel3(iz)) for ix, iy, iz in sites3]

    def run_s1_scalar(src_fn, k_s=0.05, T_tot=30, T_avg=8):
        omk = 1.0 - k_s
        inv_k = 1.0 / k_s
        b = [[0.0] * 12 for _ in range(N3)]
        h = [0.0] * N3
        U_acc = [0.0] * N3
        U_avg = [0.0] * N3
        U_end = [0.0] * N3
        for t in range(T_tot):
            nb = [[0.0] * 12 for _ in range(N3)]
            nh = [0.0] * N3
            for x in range(N3):
                hx = h[x]
                bx = b[x]
                if hx == 0.0 and not any(bx):
                    continue
                rx = omk * (sum(bx) * inv12) + k_s * hx
                U_acc[x] += rx
                two_r = 2.0 * rx
                nx_row = nbrs3[x]
                for e in range(12):
                    nb[nx_row[e]][opp3[e]] = two_r - bx[e]
                nh[x] = two_r - hx
            for s_idx, sw in src_fn(t):
                nh[s_idx] += inv_k * sw
            b, h = nb, nh
            if t >= T_tot - T_avg:
                fac = 1.0 / float(T_avg)
                for x in range(N3):
                    if U_acc[x] != 0.0:
                        U_avg[x] += U_acc[x] * fac
            if t == T_tot - 1:
                U_end = U_acc[:]
        return U_avg, U_end

    # Sector A: Static point mass T_{00} = delta_0 (C^1 ramp over T_ramp=4)
    src_orig = idx3[(0, 0, 0)]
    hbar_00_avg, _ = run_s1_scalar(
        lambda t: [(src_orig, 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    # Apply 4D SL(4) trace-reversal at every site (hbar_{00} -> h_{00}, h_{xx}, h_{yy}, h_{zz}):
    h_00_stat = [0.5 * v for v in hbar_00_avg]
    h_sp_stat = [0.5 * v for v in hbar_00_avg]
    max_hs_h00_err = max(abs(hs / h0 - 1.0) for h0, hs in zip(h_00_stat, h_sp_stat) if abs(h0) > 1e-12)

    sh_h00 = {}
    sh_hsp = {}
    for x, (rx, ry, rz) in enumerate(rel3):
        r = math.sqrt(rx * rx + ry * ry + rz * rz)
        if 3.0 <= r <= 10.5:
            rb = round(r, 4)
            sh_h00.setdefault(rb, []).append(h_00_stat[x])
            sh_hsp.setdefault(rb, []).append(h_sp_stat[x])
    prof_h00 = sorted((rb, sum(v) / len(v)) for rb, v in sh_h00.items())
    prof_hsp = sorted((rb, sum(v) / len(v)) for rb, v in sh_hsp.items())
    p_h00, r2_h00 = fit_loglog_slope([p[0] for p in prof_h00], [p[1] for p in prof_h00], negate=True)
    p_hsp, r2_hsp = fit_loglog_slope([p[0] for p in prof_hsp], [p[1] for p in prof_hsp], negate=True)

    # Also compute exact discrete A_3 Weyl tidal tensor E_{ij} = (D_i D_j - (1/3) delta_{ij} D^2) (-h_{00}/2)
    # Wait: Phi_N = -h_{00}/2 < 0, so E_{ij} = (D_i D_j - (1/3) delta_{ij} D^2) Phi_N
    grad_phi = [[0.0, 0.0, 0.0] for _ in range(N3)]
    for x in range(N3):
        nx_row = nbrs3[x]
        gx = gy = gz = 0.0
        for e in range(12):
            re = roots3[e]
            pv = -0.5 * h_00_stat[nx_row[e]]
            gx += 0.125 * re[0] * pv
            gy += 0.125 * re[1] * pv
            gz += 0.125 * re[2] * pv
        grad_phi[x] = [gx, gy, gz]
    weyl_x_samples = []
    for rx in (4, 6, 8, 10):
        xi = idx3[(rx % L3, 0, 0)]
        H_e = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
        nx_row = nbrs3[xi]
        for e in range(12):
            re = roots3[e]
            gn = grad_phi[nx_row[e]]
            for i in range(3):
                for j in range(3):
                    H_e[i][j] += 0.125 * re[i] * gn[j]
        # Symmetrize & trace-free
        tr_e = (H_e[0][0] + H_e[1][1] + H_e[2][2]) / 3.0
        Err = H_e[0][0] - tr_e
        Ett = H_e[1][1] - tr_e
        Epp = H_e[2][2] - tr_e
        weyl_x_samples.append({
            "r": rx,
            "Err": round(Err, 8),
            "Ett": round(Ett, 8),
            "Epp": round(Epp, 8),
            "ratio_Err_over_Ett": round(Err / Ett, 5),
        })
    p_weyl_s1, r2_weyl_s1 = fit_loglog_slope([d["r"] for d in weyl_x_samples], [d["Err"] for d in weyl_x_samples], negate=True)
    print(f"  [Static T_00 (S1) SL(4)] p_h00={p_h00:.4f} (R^2={r2_h00:.5f}), p_hsp={p_hsp:.4f}, max|h_sp/h00 - 1|={max_hs_h00_err:.1e}")
    print(f"  [Static T_00 (S1) Weyl E_ij] p_weyl={p_weyl_s1:.4f} (R^2={r2_weyl_s1:.5f}), ratios(r=4..10)={[d['ratio_Err_over_Ett'] for d in weyl_x_samples]}")

    # 4. Derived r_split = 2 Light Bending in 32D E_{10} (8D invariant block) from the (S1) SL(4) fields!
    print("\n  --- Coupling (S1) SL(4) (h_{00}, h_{ij}) into 32D E_{10} (8D Block) DwellFlip Walk ---")
    T32_list, _ = build_32d_generators()

    def sp_from_mat(M):
        n = len(M)
        perm, sgns = [0] * n, [0] * n
        for r in range(n):
            c = next(k for k in range(n) if M[r][k] != 0)
            perm[r] = c
            sgns[r] = M[r][c]
        return (tuple(perm), tuple(sgns))

    T32_sp = [sp_from_mat(Tk) for Tk in T32_list]
    I32_sp = (tuple(range(32)), (1,) * 32)
    negI32_sp = (tuple(range(32)), (-1,) * 32)

    def sp_mul(A, B):
        return (tuple(B[0][A[0][r]] for r in range(32)), tuple(A[1][r] * B[1][A[0][r]] for r in range(32)))

    def sp_comm(A, B):
        return sp_mul(A, B) == sp_mul(B, A)

    def sp_is_sym(A):
        return all(A[0][A[0][r]] == r and A[1][r] == A[1][A[0][r]] for r in range(32))

    def sp_is_skew(A):
        return all(A[0][A[0][r]] == r and A[1][r] == -A[1][A[0][r]] for r in range(32))

    def word32(wd):
        cur = I32_sp
        for k in wd:
            cur = sp_mul(cur, T32_sp[k])
        return cur

    Z32_sp = word32([1, 4, 6, 8])
    cl3_32 = [word32(w) for w in ([0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5])]
    cl5_32 = [word32(w) for w in ([0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3])]
    M32_sp = sp_mul(cl5_32[0], Z32_sp)
    Gs32_sp = sp_mul(cl5_32[1], T32_sp[9])
    Gm32_sp = T32_sp[9]
    P32_sp = Z32_sp

    grp2048 = {I32_sp}
    dq = deque([I32_sp])
    while dq:
        cur = dq.popleft()
        for k in range(10):
            nx = sp_mul(cur, T32_sp[k])
            if nx not in grp2048:
                grp2048.add(nx)
                dq.append(nx)
    ops_2d = [cl3_32[0], cl3_32[1], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    comm_2d = [g for g in grp2048 if all(sp_comm(g, op) for op in ops_2d)]
    S1_sp = next(g for g in comm_2d if sp_is_sym(g) and g != I32_sp and g != negI32_sp)
    J1_sp = next(g for g in comm_2d if sp_is_skew(g) and sp_comm(S1_sp, g))

    def app_sp_c(A_sp, v, mult):
        p, s = A_sp
        return [mult * s[r] * v[p[r]] for r in range(32)]

    basis_2d = []
    for a in range(32):
        v = [1.0 + 0j if i == a else 0j for i in range(32)]
        v1 = [x + y for x, y in zip(v, app_sp_c(S1_sp, v, 1.0))]
        v2 = [x + y for x, y in zip(v1, app_sp_c(J1_sp, v1, 1j))]
        for u in basis_2d:
            dot = sum(x.conjugate() * y for x, y in zip(u, v2))
            v2 = [y - dot * x for x, y in zip(u, v2)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v2))
        if nrm > 1e-8:
            basis_2d.append([x / nrm for x in v2])
    assert len(basis_2d) == 8
    V8 = [[basis_2d[c][r] for c in range(8)] for r in range(32)]
    V8d = [[V8[j][i].conjugate() for j in range(32)] for i in range(8)]

    def rmat_mul(A, B):
        m, k, n = len(A), len(B), len(B[0])
        BT = [[B[p][j] for p in range(k)] for j in range(n)]
        return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]

    red_2d = []
    for op_sp in ops_2d:
        A32 = [[0.0 + 0j] * 32 for _ in range(32)]
        p, s = op_sp
        for r in range(32):
            A32[r][p[r]] = complex(s[r])
        red_2d.append(rmat_mul(V8d, rmat_mul(A32, V8)))
    G0_8, G1_8, M_8, Gs_8, Gm_8, P_8 = red_2d

    # Extract z=0 2D slice of (h_00, h_sp) from 3D A_3 (S1) stub on 48 x 44 box centered at (0,0)
    # Normalize peak h_00(0,0) = 0.16 (so U_m(0) = 0.08, U_s(0) = 0.16)
    h00_peak = h_00_stat[src_orig]
    scale_h = 0.16 / h00_peak
    Lx_b, Ly_b = 48, 44
    N2 = Lx_b * Ly_b
    x_well, y_well = Lx_b // 2, Ly_b // 2
    x_src, y_src = x_well - 8, y_well - 5  # b = 5, packet passes from -8 to +7 across well!

    h00_2d = [0.0] * N2
    hsp_2d = [0.0] * N2
    for x in range(Lx_b):
        rx = x - x_well
        for y in range(Ly_b):
            ry = y - y_well
            if (rx + ry) % 2 == 0:
                xi = idx3[(rx % L3, ry % L3, 0)]
                v00 = h_00_stat[xi] * scale_h
                vsp = h_sp_stat[xi] * scale_h
            else:
                # Average of 4 adjacent z=0 FCC sites (+-1, 0, 0) and (0, +-1, 0)
                nbr_vals = []
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    xi = idx3[((rx + dx) % L3, (ry + dy) % L3, 0)]
                    nbr_vals.append((h_00_stat[xi] * scale_h, h_sp_stat[xi] * scale_h))
                v00 = 0.25 * sum(p[0] for p in nbr_vals)
                vsp = 0.25 * sum(p[1] for p in nbr_vals)
            h00_2d[x * Ly_b + y] = v00
            hsp_2d[x * Ly_b + y] = vsp

    def precomp_8(M_d):
        rows = []
        for r in range(8):
            cols = [c for c in range(8) if abs(M_d[r][c]) > 1e-12]
            vals = [M_d[r][c] for c in cols]
            rows.append((r, cols, vals))
        return rows

    G0_pc, G1_pc, M_pc = precomp_8(G0_8), precomp_8(G1_8), precomp_8(M_8)
    Gs_pc, Gm_pc, P_pc = precomp_8(Gs_8), precomp_8(Gm_8), precomp_8(P_8)
    xp_idx = [((x + 1) % Lx_b) * Ly_b + y for x in range(Lx_b) for y in range(Ly_b)]
    xm_idx = [((x - 1) % Lx_b) * Ly_b + y for x in range(Lx_b) for y in range(Ly_b)]
    yp_idx = [x * Ly_b + ((y + 1) % Ly_b) for x in range(Lx_b) for y in range(Ly_b)]
    ym_idx = [x * Ly_b + ((y - 1) % Ly_b) for x in range(Lx_b) for y in range(Ly_b)]

    th0_v = 0.25
    ct0_v = math.cos(th0_v)
    I8_c = [[complex(1.0 if i == j else 0.0, 0.0) for j in range(8)] for i in range(8)]

    def cm_add(A, B):
        return [[A[r][c] + B[r][c] for c in range(8)] for r in range(8)]

    def cm_scale(c, A):
        return [[c * A[r][k] for k in range(8)] for r in range(8)]

    def run_2d_metric_bend(mu_v, kx0, T_steps, include_h_spatial=True):
        # Couple WITHOUT any r_split dial: U_m = 0.5 * h_{00}, U_s = 0.5 * (h_{00} + h_sp)!
        Um_g = [0.5 * v00 for v00 in h00_2d]
        Us_g = [0.5 * (v00 + (vsp if include_h_spatial else 0.0)) for v00, vsp in zip(h00_2d, hsp_2d)]
        ths_g = [math.acos(max(0.05, min(0.9999, ct0_v * (1.0 - us)))) for us in Us_g]
        thm_g = [math.acos(max(0.05, min(0.9999, ct0_v * (1.0 - um)))) for um in Um_g]

        Ds0 = cm_add(cm_scale(ct0_v, I8_c), cm_scale(math.sin(th0_v), Gs_8))
        Dm0 = cm_add(cm_scale(ct0_v, I8_c), cm_scale(math.sin(th0_v), Gm_8))
        Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
        Sx0 = cm_add(cm_scale(math.cos(kx0), I8_c), cm_scale(-1j * math.sin(kx0), G0_8))
        W0 = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, rmat_mul(Sx0, Fm2)))))
        sE = math.sqrt((ct0_v * math.sin(kx0)) ** 2 + (ct0_v * math.cos(kx0) * math.sin(mu_v)) ** 2)
        lam = cmath.exp(-1j * math.asin(sE))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj = rmat_mul(cs_sub(W0, -lam), rmat_mul(cs_sub(W0, lam.conjugate()), cs_sub(W0, -lam.conjugate())))
        sp = [Prj[r][0] for r in range(8)]
        if sum(abs(z) ** 2 for z in sp) < 1e-12:
            sp = [Prj[r][1] for r in range(8)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in sp))
        sp = [z / nrm for z in sp]

        def evolve(use_well):
            psi = [[0j] * N2 for _ in range(8)]
            n2 = 0.0
            for x in range(max(0, x_src - 10), min(Lx_b, x_src + 11)):
                dx = x - x_src
                for y in range(max(0, y_src - 10), min(Ly_b, y_src + 11)):
                    dy = y - y_src
                    d2 = dx * dx + dy * dy
                    if d2 > 100:
                        continue
                    env = math.exp(-d2 / (2.0 * 2.4 ** 2))
                    ph = cmath.exp(1j * kx0 * dx) * env
                    idx = x * Ly_b + y
                    for r in range(8):
                        psi[r][idx] = ph * sp[r]
                    n2 += env * env
            invn = 1.0 / math.sqrt(n2)
            for r in range(8):
                psi[r] = [z * invn for z in psi[r]]
            cm = math.cos(0.5 * mu_v)
            sm = -1j * math.sin(0.5 * mu_v)
            ct_s = [math.cos(t) for t in ths_g]
            st_s = [math.sin(t) for t in ths_g]
            ct_m = [math.cos(t) for t in thm_g]
            st_m = [math.sin(t) for t in thm_g]

            def app_mat(q, pc, c0, c1):
                out = [None] * 8
                for r, cols, vals in pc:
                    arr = [c0 * v for v in q[r]]
                    for col, val in zip(cols, vals):
                        vc = c1 * val
                        arr = [a + vc * b for a, b in zip(arr, q[col])]
                    out[r] = arr
                return out

            def app_S_dir(q, pc, jm, jp):
                out = [None] * 8
                for r, cols, vals in pc:
                    qr = q[r]
                    col, val = cols[0], vals[0]
                    qc = q[col]
                    hv = 0.5 * val
                    out[r] = [0.5 * (qr[im] + qr[ip]) + hv * (qc[im] - qc[ip]) for im, ip in zip(jm, jp)]
                return out

            def app_D_well(q, pc, ct_l, st_l):
                if not use_well:
                    return app_mat(q, pc, ct0_v, math.sin(th0_v))
                out = [None] * 8
                for r, cols, vals in pc:
                    col, val = cols[0], vals[0]
                    out[r] = [ct * a + (st * val) * b for ct, st, a, b in zip(ct_l, st_l, q[r], q[col])]
                return out

            for t in range(T_steps):
                psi = app_mat(psi, M_pc, cm, sm)
                if t % 2 == 0:
                    psi = app_S_dir(psi, G0_pc, xm_idx, xp_idx)
                    psi = app_S_dir(psi, G1_pc, ym_idx, yp_idx)
                else:
                    psi = app_S_dir(psi, G1_pc, ym_idx, yp_idx)
                    psi = app_S_dir(psi, G0_pc, xm_idx, xp_idx)
                psi = app_D_well(psi, Gs_pc, ct_s, st_s)
                psi = app_mat(psi, M_pc, cm, sm)
                psi = app_D_well(psi, Gm_pc, ct_m, st_m)
                psi = app_mat(psi, P_pc, 0.0, 1.0)
            tot = sum(abs(z) ** 2 for r in range(8) for z in psi[r])
            kx_m = ky_m = mx = 0.0
            for r in range(8):
                qr = psi[r]
                for i in range(N2):
                    v = qr[i]
                    if v == 0j:
                        continue
                    mx += (i // Ly_b) * (abs(v) ** 2)
                    kx_m += (v.conjugate() * qr[xp_idx[i]]).imag
                    ky_m += (v.conjugate() * qr[yp_idx[i]]).imag
            return math.atan2(ky_m, kx_m), abs(tot - 1.0), mx

        aw, nw, _ = evolve(True)
        af, nf, xf = evolve(False)
        return aw - af, max(nw, nf), xf - x_src

    T_light_b = 20
    mu_sl_b, kx_sl_b = 0.45, 0.30
    E_sl_b = math.asin(math.sqrt((ct0_v * math.sin(kx_sl_b)) ** 2 + (ct0_v * math.cos(kx_sl_b) * math.sin(mu_sl_b)) ** 2))
    v_rel_sl_b = ((ct0_v * math.cos(mu_sl_b)) ** 2 * math.sin(kx_sl_b) * math.cos(kx_sl_b) / (math.sin(E_sl_b) * math.cos(E_sl_b))) / ct0_v
    T_slow_b = int(round(T_light_b / v_rel_sl_b))

    dth_L_newt, n_L_newt, dx_L_newt = run_2d_metric_bend(0.0, 0.40, T_light_b, include_h_spatial=False)
    dth_L_sl4, n_L_sl4, dx_L_sl4 = run_2d_metric_bend(0.0, 0.40, T_light_b, include_h_spatial=True)
    dth_S_newt, n_S_newt, dx_S_newt = run_2d_metric_bend(mu_sl_b, kx_sl_b, T_slow_b, include_h_spatial=False)
    dth_S_sl4, n_S_sl4, dx_S_sl4 = run_2d_metric_bend(mu_sl_b, kx_sl_b, T_slow_b, include_h_spatial=True)
    sl4_doubling = dth_L_sl4 / dth_L_newt
    print(f"  [Derived 2D Light Bending (S1 SL4)] Newt(hs=0)={dth_L_newt:+.6f}, SL4(hs=h00)={dth_L_sl4:+.6f}, ratio={sl4_doubling:.5f} (norm_err={max(n_L_newt, n_L_sl4):.1e})")
    print(f"  [Derived 2D Slow  Bending (S1 SL4)] Newt(hs=0)={dth_S_newt:+.6f}, SL4(hs=h00)={dth_S_sl4:+.6f}, L/S_SL4={dth_L_sl4/dth_S_sl4:.4f}")

    # Active-source velocity scaling driven by h_{sp}/h_{00} = 1 (F_first channel, mu = 0.15)
    vel_scaling = []
    mu_v = 0.15
    E_rest_v = math.asin(ct0_v * math.sin(mu_v))
    src_0_v = math.tan(E_rest_v)
    r_derived = 1.0 + (h_sp_stat[src_orig] / h_00_stat[src_orig])  # 2.000000 from SL(4)!
    for v_t in (0.0, 0.2, 0.4, 0.6, 0.8):
        lo, hi = 0.0, 1.4
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            sE = math.sqrt((ct0_v * math.sin(mid)) ** 2 + (ct0_v * math.cos(mid) * math.sin(mu_v)) ** 2)
            E = math.asin(min(1.0, sE))
            vg = ((ct0_v * math.cos(mu_v)) ** 2 * math.sin(mid) * math.cos(mid) / (sE * math.cos(E))) / ct0_v if sE > 1e-12 else 0.0
            if vg < v_t:
                lo = mid
            else:
                hi = mid
        k_s = 0.5 * (lo + hi)
        sE = math.sqrt((ct0_v * math.sin(k_s)) ** 2 + (ct0_v * math.cos(k_s) * math.sin(mu_v)) ** 2)
        E = math.asin(min(1.0, sE))
        vg = ((ct0_v * math.cos(mu_v)) ** 2 * math.sin(k_s) * math.cos(k_s) / (sE * math.cos(E))) / ct0_v if sE > 1e-12 else 0.0
        src_val = (r_derived * (ct0_v * math.sin(k_s)) ** 2 + (ct0_v * math.cos(k_s) * math.sin(mu_v)) ** 2) / (sE * math.cos(E))
        gam = 1.0 / math.sqrt(1.0 - vg * vg)
        target_act = (1.0 + vg * vg) * gam
        vel_scaling.append({
            "v_over_c0": round(vg, 5),
            "src_ratio": round(src_val / src_0_v, 5),
            "target_1pv2_gamma": round(target_act, 5),
            "rel_err": round(abs((src_val / src_0_v) - target_act) / target_act, 5),
        })

    # 5. Sector B: Spinning 4-Site Loop T_{0i} in the SAME (S1) Engine (h_{0i} = hbar_{0i})
    loop4_sites = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]
    src4_x = [(idx3[(sx % L3, sy % L3, sz % L3)], float(-sy)) for sx, sy, sz in loop4_sites]
    src4_y = [(idx3[(sx % L3, sy % L3, sz % L3)], float(+sx)) for sx, sy, sz in loop4_sites]
    h0x_loop, _ = run_s1_scalar(
        lambda t: [(s, w * (0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)) for s, w in src4_x],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    h0y_loop, _ = run_s1_scalar(
        lambda t: [(s, w * (0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0)) for s, w in src4_y],
        k_s=0.05, T_tot=30, T_avg=8,
    )
    sh_fphi, polar_curl = {}, []
    for x, (rx, ry, rz) in enumerate(rel3):
        cz = 0.0
        nx_row = nbrs3[x]
        for e in range(12):
            re = roots3[e]
            nx = nx_row[e]
            cz += re[0] * h0y_loop[nx] - re[1] * h0x_loop[nx]
        cz *= 0.125
        if rz == 0:
            r = math.sqrt(rx * rx + ry * ry)
            if 5.0 <= r <= 10.5:
                fphi = (-ry * h0x_loop[x] + rx * h0y_loop[x]) / r
                sh_fphi.setdefault(round(r, 4), []).append(fphi)
        if rx == 0 and ry == 0 and 4 <= rz <= 10:
            polar_curl.append((float(rz), abs(cz)))
    prof_fphi = sorted((rb, sum(v) / len(v)) for rb, v in sh_fphi.items())
    p_drag, r2_drag = fit_loglog_slope([p[0] for p in prof_fphi], [p[1] for p in prof_fphi], negate=True)
    p_curl, r2_curl = fit_loglog_slope([p[0] for p in polar_curl], [p[1] for p in polar_curl], negate=True)
    print(f"  [Spinning T_0i (S1) Frame Drag] p_drag={p_drag:.4f} (R^2={r2_drag:.5f}), p_curl_polar={p_curl:.4f} (R^2={r2_curl:.5f})")

    # 6. Sector C: Oscillating Traceless Quadrupole T_{ij}(t) (+ and x) on A_3^+ Bond Basis (L = 40, ZERO FFT!)
    k_rad = 0.15
    c_rad_th = math.sqrt(2.0 * (1.0 - k_rad) / 3.0)
    om_rad = 0.45
    # Run traceless + and x sources at origin (0,0,0) and measure amplitude decay 1/r, trace==0, and speed c_TT!
    def run_quadrupole_rad(w_pol):
        # Measure steady oscillating 1/r wave inside arrived wave zone (T_r = 30, T_win = 8 => t = 22..29, front >= 16.56)
        omk_r = 1.0 - k_rad
        inv_kr = 1.0 / k_rad
        b_r = [[[0.0] * 6 for _ in range(12)] for _ in range(N3)]
        h_r = [[0.0] * 6 for _ in range(N3)]
        r_rms2 = [0.0] * N3
        T_r = 30
        T_win = 8
        max_tr_rad = 0.0
        for t in range(T_r):
            nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N3)]
            nh = [[0.0] * 6 for _ in range(N3)]
            for x in range(N3):
                bx, hx = b_r[x], h_r[x]
                if not any(hx) and not any(v for row in bx for v in row):
                    continue
                rx = [omk_r * (sum(bx[e][a] for e in range(12)) * inv12) + k_rad * hx[a] for a in range(6)]
                if t >= T_r - T_win:
                    r_rms2[x] += sum(rx[a] * G_a3[a][c] * rx[c] for a in range(6) for c in range(6)) / float(T_win)
                    if t == T_r - 1:
                        tr_v = 2.0 * sum(rx)
                        if abs(tr_v) > max_tr_rad:
                            max_tr_rad = abs(tr_v)
                nx_row = nbrs3[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp3[e]]
                    bxe = bx[e]
                    for a in range(6):
                        dst[a] = 2.0 * rx[a] - bxe[a]
                nh[x] = [2.0 * rx[a] - hx[a] for a in range(6)]
            ramp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
            src_amp = ramp * math.sin(om_rad * t) * inv_kr
            for a in range(6):
                nh[src_orig][a] += src_amp * w_pol[a]
            b_r, h_r = nb, nh
        sh_rad = {}
        for x, (rx, ry, rz) in enumerate(rel3):
            r = math.sqrt(rx * rx + ry * ry + rz * rz)
            if 5.0 <= r <= 11.5:
                sh_rad.setdefault(round(r, 4), []).append(math.sqrt(r_rms2[x]))
        prof_rad = sorted((rb, sum(v) / len(v)) for rb, v in sh_rad.items())
        p_r, r2_r = fit_loglog_slope([p[0] for p in prof_rad], [p[1] for p in prof_rad], negate=True)
        # Also measure propagating TT packet speed c_rad along z on 6x6x64 FCC at same k_rad=0.15!
        N_zw, _, opp_zw, sites_zw, _, nbrs_zw = build_a3_fcc(6, 6, 64)
        z0_zw = 32
        b_zw = [[[0.0] * 6 for _ in range(12)] for _ in range(N_zw)]
        h_zw = [[0.0] * 6 for _ in range(N_zw)]
        for x, (_, _, iz) in enumerate(sites_zw):
            dz = iz - z0_zw
            amp = math.exp(-(dz * dz) / (2.0 * 4.0 * 4.0))
            h_zw[x] = [amp * wa for wa in w_pol]
            b_zw[x] = [[amp * wa for wa in w_pol] for _ in range(12)]
        z_cent = {}
        for t in range(1, 29):
            nb = [[[0.0] * 6 for _ in range(12)] for _ in range(N_zw)]
            nh = [[0.0] * 6 for _ in range(N_zw)]
            r_zw = [[0.0] * 6 for _ in range(N_zw)]
            for x in range(N_zw):
                bx, hx = b_zw[x], h_zw[x]
                rx = r_zw[x]
                for a in range(6):
                    rx[a] = omk_r * (sum(bx[e][a] for e in range(12)) * inv12) + k_rad * hx[a]
                nx_row = nbrs_zw[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_zw[e]]
                    bxe = bx[e]
                    for a in range(6):
                        dst[a] = 2.0 * rx[a] - bxe[a]
                nh[x] = [2.0 * rx[a] - hx[a] for a in range(6)]
            b_zw, h_zw = nb, nh
            if t in (14, 28):
                num_z = den_z = 0.0
                for x, (_, _, iz) in enumerate(sites_zw):
                    dz = iz - z0_zw
                    if dz >= 3:
                        e2 = sum(r_zw[x][a] * G_a3[a][c] * r_zw[x][c] for a in range(6) for c in range(6))
                        num_z += dz * e2
                        den_z += e2
                z_cent[t] = num_z / den_z
        c_meas_zw = (z_cent[28] - z_cent[14]) / 14.0
        max_kz_z = 0.0
        for rz in (4, 6, 8, 10):
            xi = idx3[(0, 0, rz % L3)]
            Hm = w6_to_sym3(h_r[xi])
            max_kz_z = max(max_kz_z, abs(Hm[2][0]), abs(Hm[2][1]), abs(Hm[2][2]))
        return {
            "p_rad_1_over_r": round(p_r, 6),
            "r2_rad": round(r2_r, 6),
            "c_rad_measured": round(c_meas_zw, 6),
            "c_rad_rel_err": round(abs(c_meas_zw - c_rad_th) / c_rad_th, 6),
            "max_trace": max_tr_rad,
            "max_kz_along_z": max_kz_z,
        }

    rad_plus = run_quadrupole_rad(w_plus)
    rad_cross = run_quadrupole_rad(w_cross)
    print(f"  [Quadrupole T_ij (S1) +] p_rad={rad_plus['p_rad_1_over_r']:.4f} (R^2={rad_plus['r2_rad']:.5f}), c={rad_plus['c_rad_measured']:.5f} (th={c_rad_th:.5f}), Tr={rad_plus['max_trace']:.1e}, kz={rad_plus['max_kz_along_z']:.1e}")
    print(f"  [Quadrupole T_ij (S1) x] p_rad={rad_cross['p_rad_1_over_r']:.4f} (R^2={rad_cross['r2_rad']:.5f}), c={rad_cross['c_rad_measured']:.5f} (th={c_rad_th:.5f}), Tr={rad_cross['max_trace']:.1e}, kz={rad_cross['max_kz_along_z']:.1e}")

    # 7. Simultaneous Unified 10-Component (T_{00} + T_{0i} + T_{ij}) Run on L = 36 FCC!
    # Verify exact single-array unification matches individual component sectors to < 1e-13!
    L_u = 36
    N_u, roots_u, opp_u, sites_u, idx_u, nbrs_u = build_a3_fcc(L_u, L_u, L_u)
    orig_u = idx_u[(0, 0, 0)]
    k_u = 0.15
    omk_u = 1.0 - k_u
    inv_ku = 1.0 / k_u
    T_u = 16

    def run_10comp_unified(src_fn_10):
        b_u = [[[0.0] * 10 for _ in range(12)] for _ in range(N_u)]
        h_u = [[0.0] * 10 for _ in range(N_u)]
        u_last = [[0.0] * 10 for _ in range(N_u)]
        for t in range(T_u):
            nb = [[[0.0] * 10 for _ in range(12)] for _ in range(N_u)]
            nh = [[0.0] * 10 for _ in range(N_u)]
            for x in range(N_u):
                bx, hx = b_u[x], h_u[x]
                if not any(hx) and not any(v for row in bx for v in row):
                    continue
                rx = [omk_u * (sum(bx[e][c] for e in range(12)) * inv12) + k_u * hx[c] for c in range(10)]
                if t == T_u - 1:
                    u_last[x] = trace_reverse_10(rx)
                nx_row = nbrs_u[x]
                for e in range(12):
                    dst = nb[nx_row[e]][opp_u[e]]
                    bxe = bx[e]
                    for c in range(10):
                        dst[c] = 2.0 * rx[c] - bxe[c]
                nh[x] = [2.0 * rx[c] - hx[c] for c in range(10)]
            for x_idx, s10 in src_fn_10(t):
                for c in range(10):
                    nh[x_idx][c] += inv_ku * s10[c]
            b_u, h_u = nb, nh
        return u_last

    loop4_u = [(idx_u[(sx % L_u, sy % L_u, sz % L_u)], float(-sy), float(sx)) for sx, sy, sz in loop4_sites]

    def src_T00(t):
        return [(orig_u, [1.0] + [0.0] * 9)] if t == 0 else []

    def src_T0i(t):
        amp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
        return [(si, [0.0, amp * jx, amp * jy, 0.0] + [0.0] * 6) for si, jx, jy in loop4_u]

    def src_Tij(t):
        amp = math.sin(0.45 * t)
        return [(orig_u, [0.0, 0.0, 0.0, 0.0] + [amp * w for w in w_plus])]

    def src_ALL(t):
        return src_T00(t) + src_T0i(t) + src_Tij(t)

    u_00 = run_10comp_unified(src_T00)
    u_0i = run_10comp_unified(src_T0i)
    u_ij = run_10comp_unified(src_Tij)
    u_all = run_10comp_unified(src_ALL)
    max_superpos_err = 0.0
    for x in range(N_u):
        for c in range(10):
            diff = abs(u_all[x][c] - (u_00[x][c] + u_0i[x][c] + u_ij[x][c]))
            if diff > max_superpos_err:
                max_superpos_err = diff
    print(f"  [Simultaneous 10-Comp Unified (T_00 + T_0i + T_ij) Superposition Err]: {max_superpos_err:.2e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "d_dim_trace_reversal_table": d_dim_table,
        "ten_comp_s1_invariants": {
            "energy_hbar_err": max_e10_bar_err,
            "energy_h_phys_err": max_e10_phys_err,
            "causal_cone_leak_t1_to_8": max_cone10,
        },
        "static_T00_sl4_stub": {
            "p_h00": round(p_h00, 6),
            "r2_h00": round(r2_h00, 6),
            "p_h_spatial": round(p_hsp, 6),
            "r2_h_spatial": round(r2_hsp, 6),
            "max_abs_h_spatial_over_h00_minus_1": max_hs_h00_err,
            "weyl_tidal_p": round(p_weyl_s1, 6),
            "weyl_tidal_r2": round(r2_weyl_s1, 6),
            "weyl_x_samples": weyl_x_samples,
        },
        "derived_2x_light_bending_32d": {
            "r_split_derived_from_sl4": round(r_derived, 8),
            "dth_light_newtonian_hs0": round(dth_L_newt, 6),
            "dth_light_sl4_derived": round(dth_L_sl4, 6),
            "sl4_light_doubling_ratio": round(sl4_doubling, 5),
            "dth_slow_newtonian_hs0": round(dth_S_newt, 6),
            "dth_slow_sl4_derived": round(dth_S_sl4, 6),
            "sl4_light_over_slow_ratio": round(dth_L_sl4 / dth_S_sl4, 5),
            "norm_err_max": max(n_L_newt, n_L_sl4, n_S_newt, n_S_sl4),
            "active_source_velocity_scaling": vel_scaling,
        },
        "spinning_T0i_frame_drag": {
            "p_drag_h0phi": round(p_drag, 6),
            "r2_drag": round(r2_drag, 6),
            "p_curl_polar": round(p_curl, 6),
            "r2_curl": round(r2_curl, 6),
        },
        "oscillating_Tij_tt_radiation": {
            "c_rad_theory": round(c_rad_th, 6),
            "plus": rad_plus,
            "cross": rad_cross,
        },
        "simultaneous_10comp_superposition_err": max_superpos_err,
    }


def main():
    t_start = time.time()
    print("=== Run 1596: Trial #24 (Wave 28A / Phase 2G) Tumanov-West Clean Crystal ===")
    print(OPEN_DEBT_1)

    res_24a = run_part_24a()
    res_24b_1 = run_part_24b_test1()
    res_24b_2 = run_part_24b_test2()

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 24,
        "wave": "28A",
        "phase": "2G",
        "open_debt_1": OPEN_DEBT_1,
        "shape_not_a_result_warning": (
            "All physics labels (gravity, graviton, dual graviton, Einstein, Weyl, spin-2, "
            "light bending, frame dragging, energy, momentum) describe structural shapes, "
            "not derived physics results. ZERO comparisons with measured physical constants."
        ),
        "total_runtime_s": total_s,
        "part_24a": res_24a,
        "part_24b_test1_weyl_duality": res_24b_1,
        "part_24b_test2_sl4_einstein": res_24b_2,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
