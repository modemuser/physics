"""Run 1507: Why node 6 keeps firing (C_N for N = 8..18) and auditing 2/9 across the clean crystal.

Clean crystal ONLY: tower.e8, tower.stack, tower.charges, tower.standard_model, tower.wires, tower.days.
Pure Python 3.9 stdlib (fractions.Fraction, math, itertools, collections, json).
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")
from tower import e8, stack, charges, standard_model, wires, days  # noqa: E402


def frac_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Exact matrix, polynomial, and linear algebra helpers (pure stdlib + Fraction)
# ---------------------------------------------------------------------------

def zeros(r, c):
    return [[F(0) for _ in range(c)] for _ in range(r)]


def eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, m, c = len(A), len(A[0]), len(B[0])
    out = zeros(r, c)
    for i in range(r):
        for k in range(m):
            aik = A[i][k]
            if aik == 0:
                continue
            for j in range(c):
                out[i][j] += aik * B[k][j]
    return out


def mat_vec(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A)))


def mat_pow(A, p):
    n = len(A)
    res = eye(n)
    base = [[F(x) for x in row] for row in A]
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def rref(M):
    """Exact RREF over Q. Returns (R, pivots)."""
    A = [[F(x) for x in row] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        p = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if p is None:
            continue
        if p != r:
            A[r], A[p] = A[p], A[r]
        inv_p = F(1) / A[r][c]
        A[r] = [x * inv_p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    return A, pivots


def nullspace(M):
    """Exact rational basis of {v : M v = 0}."""
    R, pivs = rref(M)
    cols = len(M[0])
    piv_set = set(pivs)
    free = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fcol in free:
        v = [F(0)] * cols
        v[fcol] = F(1)
        for row_idx, pcol in enumerate(pivs):
            v[pcol] = -R[row_idx][fcol]
        basis.append(tuple(v))
    return basis


def solve_square(A, b):
    n = len(A)
    aug = [[F(A[i][j]) for j in range(n)] + [F(b[i])] for i in range(n)]
    R, pivs = rref(aug)
    assert len(pivs) == n and pivs == list(range(n))
    return tuple(R[i][n] for i in range(n))


def det(M):
    return e8.det(M)


def inertia(G):
    """Exact congruence diagonalization of symmetric matrix G over Q. Returns (pos, zero, neg)."""
    n = len(G)
    A = [[F(G[i][j]) for j in range(n)] for i in range(n)]
    diag = []
    for k in range(n):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is not None:
                if A[swap][swap] != 0:
                    A[k], A[swap] = A[swap], A[k]
                    for r in range(n):
                        A[r][k], A[r][swap] = A[r][swap], A[r][k]
                else:
                    for j in range(n):
                        A[k][j] += A[swap][j]
                    for i in range(n):
                        A[i][k] += A[i][swap]
            else:
                # Check if another off-diagonal in submatrix >= k is nonzero
                found = None
                for r in range(k, n):
                    for c in range(r + 1, n):
                        if A[r][c] != 0:
                            found = (r, c)
                            break
                    if found:
                        break
                if found is not None:
                    r, c = found
                    if r != k:
                        A[k], A[r] = A[r], A[k]
                        for x in range(n):
                            A[x][k], A[x][r] = A[x][r], A[x][k]
                        if c == k:
                            c = r
                    for x in range(n):
                        A[k][x] += A[c][x]
                    for x in range(n):
                        A[x][k] += A[x][c]
        d = A[k][k]
        diag.append(d)
        if d == 0:
            continue
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / d
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
                for r in range(k, n):
                    A[r][i] -= f * A[r][k]
    return (sum(1 for x in diag if x > 0), sum(1 for x in diag if x == 0), sum(1 for x in diag if x < 0))


def charpoly_int(M):
    """Exact characteristic polynomial det(tI - M) via Faddeev-LeVerrier, descending powers."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    coeffs = [F(1)]
    B = eye(n)
    for k in range(1, n + 1):
        MB = mat_mul(A, B)
        tr = sum(MB[i][i] for i in range(n))
        ck = -tr / k
        coeffs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            # Verify Cayley-Hamilton
            Z = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
            assert all(Z[i][j] == 0 for i in range(n) for j in range(n))
    return coeffs


def poly_divmod(p, q):
    p = [F(x) for x in p]
    q = [F(x) for x in q]
    while len(q) > 1 and q[0] == 0:
        q.pop(0)
    if len(p) < len(q):
        return [F(0)], p
    rem = list(p)
    quo = [F(0)] * (len(p) - len(q) + 1)
    for i in range(len(quo)):
        c = rem[i] / q[0]
        quo[i] = c
        if c != 0:
            for j in range(len(q)):
                rem[i + j] -= c * q[j]
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    return quo, rem


_CYC_CACHE = {}


def cyclotomic(n):
    if n in _CYC_CACHE:
        return _CYC_CACHE[n]
    for d in range(1, n + 1):
        if n % d != 0 or d in _CYC_CACHE:
            continue
        p = [F(1)] + [F(0)] * (d - 1) + [F(-1)]
        for k in range(1, d):
            if d % k == 0:
                p, rem = poly_divmod(p, _CYC_CACHE[k])
                assert all(x == 0 for x in rem)
        _CYC_CACHE[d] = p
    return _CYC_CACHE[n]


def factor_cyclotomics(p, max_k=60):
    rem = list(p)
    cycs = []
    for k in range(1, max_k + 1):
        phi = cyclotomic(k)
        while len(rem) >= len(phi):
            q, r = poly_divmod(rem, phi)
            if all(x == 0 for x in r):
                cycs.append(k)
                rem = q
            else:
                break
    return cycs, rem


def poly_eval_matrix(p, M):
    n = len(M)
    acc = zeros(n, n)
    for c in p:
        acc = mat_mul(acc, M)
        if c != 0:
            for i in range(n):
                acc[i][i] += c
    return acc


def poly_str(p):
    deg = len(p) - 1
    terms = []
    for i, c in enumerate(p):
        if c == 0:
            continue
        power = deg - i
        num = int(c) if c.denominator == 1 else c
        sign = "+" if c > 0 else "-"
        ac = abs(num)
        if power == 0:
            t = f"{ac}"
        elif power == 1:
            t = "t" if ac == 1 else f"{ac}t"
        else:
            t = f"t^{power}" if ac == 1 else f"{ac}t^{power}"
        if not terms:
            terms.append(t if c > 0 else "-" + t)
        else:
            terms.append(f" {sign} {t}")
    return "".join(terms) if terms else "0"


# ---------------------------------------------------------------------------
# Diagram C_N helpers
# ---------------------------------------------------------------------------

def cartan_N(N):
    C = [[0] * N for _ in range(N)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, N):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def form_N(C, u, v=None):
    v = u if v is None else v
    n = len(C)
    return sum(F(u[i]) * F(C[i][j]) * F(v[j]) for i in range(n) for j in range(n))


def mirror_mat(C, idx):
    n = len(C)
    M = eye(n)
    for j in range(n):
        M[idx][j] -= F(C[idx][j])
    return M


def bipartite_turn(C):
    N = len(C)
    # 1-based F_N = {2, 3, 5, 7, 9, 11, 13, 15, 17}, G_N = {1, 4, 6, 8, 10, 12, 14, 16, 18}
    F_idx = [i for i in range(N) if (i + 1) in {2, 3, 5, 7, 9, 11, 13, 15, 17}]
    G_idx = [i for i in range(N) if (i + 1) in {1, 4, 6, 8, 10, 12, 14, 16, 18}]
    for grp in (F_idx, G_idx):
        for a in grp:
            for b in grp:
                if a != b:
                    assert C[a][b] == 0
    M_F = eye(N)
    for i in F_idx:
        M_F = mat_mul(mirror_mat(C, i), M_F)
    M_G = eye(N)
    for i in G_idx:
        M_G = mat_mul(mirror_mat(C, i), M_G)
    T = mat_mul(M_G, M_F)
    return T, M_F, M_G, [i + 1 for i in F_idx], [i + 1 for i in G_idx]


def connected_components_sub(C, kept_indices):
    """Find connected components (0-based indices) of subdiagram induced by kept_indices."""
    rem = set(kept_indices)
    comps = []
    while rem:
        start = min(rem)
        rem.remove(start)
        stack_dfs = [start]
        comp = [start]
        while stack_dfs:
            u = stack_dfs.pop()
            for v in sorted(list(rem)):
                if C[u][v] != 0:
                    rem.remove(v)
                    stack_dfs.append(v)
                    comp.append(v)
        comps.append(sorted(comp))
    return comps


def identify_component(C, comp):
    """Identify Dynkin type, determinant, inertia, Coxeter number h, and Coxeter charpoly of a component."""
    m = len(comp)
    subC = [[C[i][j] for j in comp] for i in comp]
    d = int(det(subC))
    iner = inertia(subC)
    degs = sorted(sum(1 for j in range(m) if i != j and subC[i][j] != 0) for i in range(m))
    is_finite = (iner == (m, 0, 0))
    if m == 1:
        name = "A1"
        h = 2
    elif max(degs) <= 2:
        # Must be A_m (since subdiagram of a tree has no cycles)
        name = f"A{m}"
        h = m + 1
    else:
        # Tree with a degree-3 node
        branch_idx = next(i for i in range(m) if sum(1 for j in range(m) if i != j and subC[i][j] != 0) == 3)
        # Compute arm lengths from branch_idx
        arms = []
        for nb in [j for j in range(m) if j != branch_idx and subC[branch_idx][j] != 0]:
            cnt = 0
            cur, prev = nb, branch_idx
            while cur is not None:
                cnt += 1
                nxts = [j for j in range(m) if j != cur and j != prev and subC[cur][j] != 0]
                if not nxts:
                    cur = None
                else:
                    assert len(nxts) == 1
                    prev, cur = cur, nxts[0]
            arms.append(cnt)
        arms.sort()
        if arms[:2] == [1, 1]:
            name = f"D{m}"
            h = 2 * (m - 1) if is_finite else None
        elif arms[:2] == [1, 2]:
            if m == 6:
                name, h = "E6", 12
            elif m == 7:
                name, h = "E7", 18
            elif m == 8:
                name, h = "E8", 30
            elif m == 9:
                name, h = "E9 (affine, not finite)", None
            else:
                name, h = f"E{m} (indefinite, not finite)", None
        else:
            name, h = f"Tree(arms={arms})", None

    cycs = []
    if is_finite:
        # Compute bipartite Coxeter element on subC
        # 2-colour the tree comp
        col = {0: 0}
        q = [0]
        while q:
            u = q.pop(0)
            for v in range(m):
                if v != u and subC[u][v] != 0 and v not in col:
                    col[v] = 1 - col[u]
                    q.append(v)
        part0 = [i for i in range(m) if col[i] == 0]
        part1 = [i for i in range(m) if col[i] == 1]
        M0 = eye(m)
        for i in part0:
            M0 = mat_mul(mirror_mat(subC, i), M0)
        M1 = eye(m)
        for i in part1:
            M1 = mat_mul(mirror_mat(subC, i), M1)
        Tc = mat_mul(M1, M0)
        # Verify order == h
        assert mat_pow(Tc, h) == eye(m)
        for div in range(1, h):
            if h % div == 0:
                assert mat_pow(Tc, div) != eye(m)
        cp = charpoly_int(Tc)
        cycs, rem = factor_cyclotomics(cp, max_k=h)
        assert rem == [F(1)]

    return {
        "nodes_1based": [i + 1 for i in comp],
        "size": m,
        "type": name,
        "det": d,
        "inertia": list(iner),
        "finite": is_finite,
        "coxeter_h": h,
        "coxeter_cycs": cycs,
    }


# ---------------------------------------------------------------------------
# PART A: Why Node 6 keeps firing across E8..E18
# ---------------------------------------------------------------------------

def run_part_a():
    print("\n=== PART A: NODE DELETIONS, T_N CYCLOTOMIC POCKETS (N=8..18), AND s_1..s_9 ON 128/112 ===")

    # A1: All 1-node deletions j=1..N across N=8..18
    deletions = {}
    same_h_matches = []
    shared_cyc_matches = []
    node6_seq = []

    for N in range(8, 19):
        CN = cartan_N(N)
        del_N = []
        for j in range(1, N + 1):
            kept = [i for i in range(N) if i != (j - 1)]
            comps = connected_components_sub(CN, kept)
            comp_info = [identify_component(CN, c) for c in comps]
            all_finite = all(c["finite"] for c in comp_info)
            total_det = 1
            for c in comp_info:
                total_det *= c["det"]

            finite_hs = [c["coxeter_h"] for c in comp_info if c["finite"]]
            # Pairwise matching finite Coxeter numbers (between distinct components)
            h_pairs = []
            cyc_overlaps = []
            for a in range(len(comp_info)):
                for b in range(a + 1, len(comp_info)):
                    ca, cb = comp_info[a], comp_info[b]
                    if ca["finite"] and cb["finite"]:
                        if ca["coxeter_h"] == cb["coxeter_h"]:
                            h_pairs.append((ca["type"], cb["type"], ca["coxeter_h"]))
                        overlap = sorted(set(ca["coxeter_cycs"]) & set(cb["coxeter_cycs"]))
                        if overlap:
                            cyc_overlaps.append({
                                "comp_a": ca["type"],
                                "comp_b": cb["type"],
                                "h_a": ca["coxeter_h"],
                                "h_b": cb["coxeter_h"],
                                "gcd_h": math.gcd(ca["coxeter_h"], cb["coxeter_h"]),
                                "shared_cycs": overlap,
                                "node10_in_finite_comp": any(10 in comp["nodes_1based"] for comp in (ca, cb)),
                            })

            rec = {
                "deleted_node": j,
                "components": comp_info,
                "all_finite": all_finite,
                "product_det": total_det,
                "matching_h_pairs": h_pairs,
                "shared_cyc_pairs": cyc_overlaps,
            }
            del_N.append(rec)
            if h_pairs:
                same_h_matches.append({
                    "N": N,
                    "deleted_node": j,
                    "components": [c["type"] for c in comp_info],
                    "all_finite": all_finite,
                    "h_match": h_pairs,
                    "product_det": total_det,
                    "node10_present": (N >= 10 and j != 10),
                })
            if cyc_overlaps:
                shared_cyc_matches.append({
                    "N": N,
                    "deleted_node": j,
                    "overlaps": cyc_overlaps,
                })
            if j == 6:
                c_d5 = comp_info[0]
                c_am = comp_info[1]
                assert c_d5["type"] == "D5" and c_d5["coxeter_h"] == 8 and c_d5["det"] == 4
                node6_seq.append({
                    "N": N,
                    "pieces": f"D5 + {c_am['type']}",
                    "det_D5": 4,
                    "det_A": c_am["det"],
                    "total_det": total_det,
                    "h_D5": 8,
                    "h_A": c_am["coxeter_h"],
                    "gcd_h": math.gcd(8, c_am["coxeter_h"]),
                    "shared_cycs": sorted(set(c_d5["coxeter_cycs"]) & set(c_am["coxeter_cycs"])),
                    "node10_in_A": (N >= 10),
                })
        deletions[str(N)] = del_N

    print("1-node deletions with matching finite Coxeter number h (N=8..18):")
    for m in same_h_matches:
        print(f"  N={m['N']}, drop node {m['deleted_node']}: {m['components']}, det={m['product_det']}, match={m['h_match']}, node10={m['node10_present']}")

    print("\n1-node deletions with ANY shared cyclotomic factor between 2 finite pieces (N=8..18):")
    for sc in shared_cyc_matches:
        print(f"  N={sc['N']}, drop node {sc['deleted_node']}: {sc['overlaps']}")

    print("\nNode 6 deletion sequence (N=8..18):")
    for row in node6_seq:
        print(f"  N={row['N']:2d}: {row['pieces']:10s} det={row['total_det']:2d} (4*{row['det_A']:2d}), h=(8, {row['h_A']:2d}), gcd={row['gcd_h']}, shared_cycs={row['shared_cycs']}")

    # A2: Exact charpolys and cyclotomic turning subspaces of T_N for N=8..18
    t_n_table = []
    for N in range(8, 19):
        CN = cartan_N(N)
        TN, _, _, F_nodes, G_nodes = bipartite_turn(CN)
        cp = charpoly_int(TN)
        cycs, rem = factor_cyclotomics(cp, max_k=60)
        unique_cycs = sorted(set(cycs))

        subspaces = []
        for k in unique_cycs:
            phi = cyclotomic(k)
            Kmat = poly_eval_matrix(phi, TN)
            basis = nullspace(Kmat)
            dim = len(basis)
            # Gram matrix under C_N
            G_sub = [[form_N(CN, u, v) for v in basis] for u in basis]
            iner = inertia(G_sub)
            # Which nodes (1-based) are identically 0 on basis?
            zero_nodes = [i + 1 for i in range(N) if all(b[i] == 0 for b in basis)]
            # Which nodes are orthogonal to basis?
            orth_nodes = []
            for i in range(N):
                ei = tuple(F(1 if m == i else 0) for m in range(N))
                if all(form_N(CN, b, ei) == 0 for b in basis):
                    orth_nodes.append(i + 1)
            # Nonzero (L, f) for N >= 10 in (x, L, f; k_1..k_m) coords:
            # L = c[9], f_web = (c[8] - k_1 * (-1)) - c[9] = c[8] - c[9] + (c[10] if N >= 11 else 0)
            if N >= 10:
                has_L = any(b[9] != 0 for b in basis)
                has_f_raw = any((b[8] - b[9]) != 0 for b in basis)
                has_f_web = any((b[8] - b[9] + (b[10] if N >= 11 else 0)) != 0 for b in basis)
            elif N == 9:
                has_L = False
                has_f_raw = any(b[8] != 0 for b in basis)
                has_f_web = has_f_raw
            else:
                has_L = False
                has_f_raw = False
                has_f_web = False

            # Check surviving components when deleting zero_nodes
            kept = [i for i in range(N) if (i + 1) not in zero_nodes]
            comps = connected_components_sub(CN, kept)
            comp_types = [identify_component(CN, c)["type"] for c in comps]

            subspaces.append({
                "Phi_k": k,
                "mult": cycs.count(k),
                "dim": dim,
                "signature": list(iner),
                "zero_nodes": zero_nodes,
                "orth_nodes": orth_nodes,
                "comp_types_on_support": comp_types,
                "nonzero_L": has_L,
                "nonzero_f_web": has_f_web,
                "nonzero_f_raw_c9_minus_c10": has_f_raw,
                "nonzero_L_or_f_web": (has_L or has_f_web),
            })

        det_CN = int(det(CN))
        iner_CN = list(inertia(CN))
        t_n_table.append({
            "N": N,
            "det_CN": det_CN,
            "inertia_CN": iner_CN,
            "cycs": cycs,
            "remainder_deg": len(rem) - 1,
            "remainder_poly": poly_str(rem),
            "subspaces": subspaces,
        })
        print(f"\nT_{N} (det={det_CN}, cycs={cycs}, rem_deg={len(rem)-1}):")
        for s in subspaces:
            print(f"  Phi_{s['Phi_k']:2d} (dim={s['dim']}, sig={s['signature']}): zero_nodes={s['zero_nodes']}, orth_nodes={s['orth_nodes']}, comps={s['comp_types_on_support']}, L!=0:{s['nonzero_L']}, f_web!=0:{s['nonzero_f_web']}")

    # A3: Action of s_1..s_8 and s_9 inside E8 on 128 matter+mirror vs 112 non-matter
    SM = standard_model.build()
    matter_128 = {v for v in e8.ROOTS if SM["COPY"].get(v) is not None}
    nonmatter_112 = set(e8.ROOTS) - matter_128
    assert len(matter_128) == 128 and len(nonmatter_112) == 112

    key_ms = (0, 1, 0, 0, 1, 0, 0, 0)
    odd_by_key = {v for v in e8.ROOTS if e8.pair(v, key_ms) % 2 != 0}
    assert odd_by_key == matter_128

    # Verify 112 is a closed D8 root subsystem
    d8_closure = set()
    for a in nonmatter_112:
        for b in nonmatter_112:
            d8_closure.add(e8.mirror_root(a, b))
    assert d8_closure == nonmatter_112

    # Find simple system of D8 (the 112 roots)
    g_func = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
    pos_112 = [v for v in nonmatter_112 if sum(a * b for a, b in zip(v, g_func)) > 0]
    pset_112 = set(pos_112)
    simple_112 = [v for v in pos_112 if not any(e8.sub(v, w) in pset_112 for w in pos_112)]
    assert len(simple_112) == 8
    d8_cartan = [[e8.pair(u, v) for v in simple_112] for u in simple_112]
    assert int(det(d8_cartan)) == 4

    mirror_cut_rows = []
    for j in range(1, 10):
        if j <= 8:
            root_j = e8.node(j - 1)
            fn = lambda v, jj=j - 1: e8.mirror_node(jj, v)
            label = f"s_{j} (node {j})"
        else:
            root_j = e8.THETA
            fn = lambda v: e8.mirror_root(e8.THETA, v)
            label = "s_9 (THETA)"

        in_128_or_112 = "128 (matter+mirror)" if root_j in matter_128 else "112 (non-matter)"
        pair_key = e8.pair(key_ms, root_j)

        c_128_to_128 = 0
        c_128_to_112 = 0
        c_112_to_128 = 0
        c_112_to_112 = 0
        fixed_128 = 0
        fixed_112 = 0
        for v in e8.ROOTS:
            w = fn(v)
            if v in matter_128:
                if w == v:
                    fixed_128 += 1
                if w in matter_128:
                    c_128_to_128 += 1
                else:
                    c_128_to_112 += 1
            else:
                if w == v:
                    fixed_112 += 1
                if w in matter_128:
                    c_112_to_128 += 1
                else:
                    c_112_to_112 += 1

        row = {
            "mirror": label,
            "j": j,
            "root": list(root_j),
            "root_side": in_128_or_112,
            "pair_with_e2_plus_e5": pair_key,
            "pair_mod_2": pair_key % 2,
            "128_to_128": c_128_to_128,
            "128_to_112": c_128_to_112,
            "112_to_128": c_112_to_128,
            "112_to_112": c_112_to_112,
            "total_crossing_cut": c_128_to_112 + c_112_to_128,
            "fixed_in_128": fixed_128,
            "fixed_in_112": fixed_112,
        }
        mirror_cut_rows.append(row)

    print("\nAction of s_1..s_9 on 128 (matter+mirror) vs 112 (non-matter = D8):")
    for r in mirror_cut_rows:
        print(f"  {r['mirror']:14s}: side={r['root_side']:19s}, (k, r)={r['pair_with_e2_plus_e5']:2d}, 128->128={r['128_to_128']:3d}, 128->112={r['128_to_112']:2d}, 112->128={r['112_to_128']:2d}, 112->112={r['112_to_112']:3d}, fixed=({r['fixed_in_128']},{r['fixed_in_112']})")

    # Check which SM kinds sit in D5 (storey 5), A3 (blind(5)), 112 (D8), and 128 (S+)
    d5_set = set(e8.storey(5))
    a3_set = set(e8.blind(5))
    assert d5_set.issubset(nonmatter_112) and a3_set.issubset(nonmatter_112)
    assert len(d5_set) == 40 and len(a3_set) == 12
    # Check what e_6 is in SM
    r_e6 = e8.node(5)
    row_e6 = next(r for r in SM["rows"] if e8.ROOTS[r["i"]] == r_e6)
    print(f"Node 6 in SM: {row_e6['name']} (copy={row_e6['cp']}, member={row_e6['mem']}, Q={row_e6['Q']}, Y={row_e6['Y']})")

    return {
        "one_node_deletions_matching_h": same_h_matches,
        "one_node_deletions_shared_cycs": shared_cyc_matches,
        "node6_sequence_N8_to_18": node6_seq,
        "T_N_cyclotomics_N8_to_18": t_n_table,
        "all_deletions_N8_to_18": deletions,
        "mirrors_on_128_vs_112": mirror_cut_rows,
        "d8_112_det": int(det(d8_cartan)),
        "node6_sm_name": row_e6["name"],
    }


# ---------------------------------------------------------------------------
# PART B: Auditing 2/9 across the clean crystal
# ---------------------------------------------------------------------------

def run_part_b():
    print("\n=== PART B: AUDITING 2/9 ACROSS THE CLEAN CRYSTAL ===")

    C8 = [[F(x) for x in row] for row in e8.CARTAN]
    C9 = [[F(x) for x in row] for row in stack.C9]
    C10 = [[F(x) for x in row] for row in stack.C10]
    THETA = tuple(F(x) for x in e8.THETA)

    def pair8(u, v):
        return sum(u[i] * C8[i][j] * v[j] for i in range(8) for j in range(8))

    def gram8(vecs):
        return [[pair8(u, v) for v in vecs] for u in vecs]

    def proj_sq(v, B):
        """Squared norm of orthogonal projection of v onto subspace with basis B."""
        G_B = gram8(B)
        rhs = [pair8(v, b) for b in B]
        coeffs = solve_square(G_B, rhs)
        p = tuple(sum(coeffs[m] * B[m][i] for m in range(len(B))) for i in range(8))
        return pair8(p, p), p

    # B1: All 256 orientations (cuts) of EDGES9
    EDGES9 = e8.EDGES + [(0, 8)]  # 0 = closing node, 1..8 = E8 nodes

    def topo9(orient):
        nodes = list(range(9))
        succ = {n: [] for n in nodes}
        indeg = {n: 0 for n in nodes}
        for (a, b), o in zip(EDGES9, orient):
            u, w = (a, b) if o else (b, a)
            succ[u].append(w)
            indeg[w] += 1
        order = []
        ready = sorted(n for n in nodes if indeg[n] == 0)
        while ready:
            n = ready.pop(0)
            order.append(n)
            for w in succ[n]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    ready.append(w)
        assert len(order) == 9
        return order

    # Mirror matrix on E10 for node j (0 = closing node (idx 8 in C10), 1..8 = E8 nodes (idx 0..7 in C10))
    S10 = {0: mirror_mat(C10, 8)}
    for j in range(1, 9):
        S10[j] = mirror_mat(C10, j - 1)

    all_orients = list(itertools.product((0, 1), repeat=8))
    assert len(all_orients) == 256

    radii_profiles = Counter()
    theta_proj_profiles = Counter()
    charpoly_profiles = Counter()
    T_day_set = set()
    sample_cuts = {}

    I8 = eye(8)
    for orient in all_orients:
        order = topo9(orient)
        # Apply mirrors in order: M9_10 = prod S10[j]
        M10 = eye(10)
        for j in order:
            M10 = mat_mul(S10[j], M10)

        # Extract W (8x8 on L=0) and t (E8 part of M10(0, L=1, f=-1) = e_10)
        W_cols = []
        for k in range(8):
            ek = tuple(F(1 if i == k else 0) for i in range(10))
            img = mat_vec(M10, ek)
            # stack.xpart on 10-vector: v[:8] - v[8]*THETA
            xk = tuple(img[i] - img[8] * THETA[i] for i in range(8))
            W_cols.append(xk)
        W = [[W_cols[j][i] for j in range(8)] for i in range(8)]

        e10_img = mat_vec(M10, (F(0),) * 9 + (F(1),))
        t_vec = tuple(e10_img[i] - e10_img[8] * THETA[i] for i in range(8))
        assert pair8(t_vec, t_vec) == 2

        # Compute T_day = (M10^30)(e10) E8 part
        M10_30 = mat_pow(M10, 30)
        day_img = mat_vec(M10_30, (F(0),) * 9 + (F(1),))
        T_day = tuple(day_img[i] - day_img[8] * THETA[i] for i in range(8))
        assert pair8(T_day, T_day) == 30
        assert mat_vec(W, T_day) == T_day
        T_day_set.add(T_day)

        cpW = charpoly_int(W)
        cycs, rem = factor_cyclotomics(cpW, max_k=30)
        assert rem == [F(1)]
        charpoly_profiles[tuple(cycs)] += 1

        # Project t_vec onto T_day^perp
        t_dot_T = pair8(t_vec, T_day)
        assert t_dot_T in (-1, 1)
        t_perp = tuple(t_vec[i] - (t_dot_T / F(30)) * T_day[i] for i in range(8))

        # Solve (I - W) p_centre = t_perp with (p_centre, T_day) = 0
        I_minus_W = [[I8[i][j] - W[i][j] for j in range(8)] for i in range(8)]
        row_T = [sum(T_day[i] * C8[i][j] for i in range(8)) for j in range(8)]
        aug = [I_minus_W[i] + [t_perp[i]] for i in range(8)] + [row_T + [F(0)]]
        R_aug, pivs_aug = rref(aug)
        assert pivs_aug == list(range(8))
        p_centre = tuple(R_aug[i][8] for i in range(8))
        assert pair8(p_centre, T_day) == 0

        # Subspaces Phi_2, Phi_3, Phi_5
        B2 = nullspace(poly_eval_matrix(cyclotomic(2), W))
        B3 = nullspace(poly_eval_matrix(cyclotomic(3), W))
        B5 = nullspace(poly_eval_matrix(cyclotomic(5), W))
        assert len(B2) == 1 and len(B3) == 2 and len(B5) == 4

        r2_sq, _ = proj_sq(p_centre, B2)
        r3_sq, _ = proj_sq(p_centre, B3)
        r5_sq, _ = proj_sq(p_centre, B5)
        tot_sq = pair8(p_centre, p_centre)
        assert r2_sq + r3_sq + r5_sq == tot_sq

        t2_sq, _ = proj_sq(THETA, B2)
        t3_sq, _ = proj_sq(THETA, B3)
        t5_sq, _ = proj_sq(THETA, B5)

        prof = (r2_sq, r3_sq, r5_sq, tot_sq)
        radii_profiles[prof] += 1
        theta_proj_profiles[(t2_sq, t3_sq, t5_sq)] += 1

        # Save bipartite and out-from-hub examples
        T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
        T_hub = (3, 6, 8, 15, 10, 6, 3, 1)
        T_int = tuple(int(x) for x in T_day)
        if T_int == T_bip or T_int == T_hub:
            key_name = "bipartite_F_first" if T_int == T_bip else "out_from_hub"
            sample_cuts[key_name] = {
                "order": order,
                "T_day": list(T_int),
                "t_vec": [int(x) for x in t_vec],
                "r2_sq": frac_str(r2_sq),
                "r3_sq": frac_str(r3_sq),
                "r5_sq": frac_str(r5_sq),
                "total_sq": frac_str(tot_sq),
                "theta_proj_sq": [frac_str(t2_sq), frac_str(t3_sq), frac_str(t5_sq)],
            }

    assert len(T_day_set) == 256
    print("Across all 256 orientations (cuts) of EDGES9:")
    print("  Distinct W charpolys:", {str(list(k)): v for k, v in charpoly_profiles.items()})
    print("  Distinct (r2^2, r3^2, r5^2, tot^2) of p(0):", {tuple(frac_str(x) for x in k): v for k, v in radii_profiles.items()})
    print("  Distinct |P_k(THETA)|^2 on (Phi_2, Phi_3, Phi_5):", {tuple(frac_str(x) for x in k): v for k, v in theta_proj_profiles.items()})

    # Also check how |P_5(THETA)|^2 splits across the two golden-ratio 2-planes of Phi_5 on bipartite cut
    # On Phi_5, (W + W^-1)^2 + (W + W^-1) - I = 0, eigenvalues phi_1, phi_2 = (-1 +- sqrt(5))/2
    # Wait: let's check (W + W^-1) acting on P_5(THETA) vs P_5(p_centre)!
    # If P_5(THETA) splits equally (2/5 and 2/5), then |P_5(THETA)|^2 = 4/5 and |(W + W^-1) P_5(THETA)|^2?
    # Note (W + W^-1)^2 + (W + W^-1) - I = 0 has roots 2 cos(2pi/5) = (sqrt(5)-1)/2 and 2 cos(4pi/5) = -(sqrt(5)+1)/2.
    # Let S = W + W^-1. Then (S P_5(u), P_5(u)) = (2 cos 2pi/5)*a + (2 cos 4pi/5)*b.
    # If a == b = 2/5, then (S P_5(u), P_5(u)) = (2 cos 2pi/5 + 2 cos 4pi/5)*(2/5) = (-1)*(2/5) = -2/5! (rational!)
    # Let's check exact rational value of (S P_5(THETA), P_5(THETA)) and (S P_5(p_centre), P_5(p_centre))!
    M10_bip = eye(10)
    for j in sample_cuts["bipartite_F_first"]["order"]:
        M10_bip = mat_mul(S10[j], M10_bip)
    W_bip_cols = []
    for k in range(8):
        ek = tuple(F(1 if i == k else 0) for i in range(10))
        img = mat_vec(M10_bip, ek)
        W_bip_cols.append(tuple(img[i] - img[8] * THETA[i] for i in range(8)))
    W_bip = [[W_bip_cols[j][i] for j in range(8)] for i in range(8)]
    W_bip_inv = mat_pow(W_bip, 29)
    assert mat_mul(W_bip, W_bip_inv) == I8
    B5_bip = nullspace(poly_eval_matrix(cyclotomic(5), W_bip))
    _, u5_th = proj_sq(THETA, B5_bip)
    Su5_th = tuple(a + b for a, b in zip(mat_vec(W_bip, u5_th), mat_vec(W_bip_inv, u5_th)))
    s_dot_u5 = pair8(Su5_th, u5_th)
    print(f"  Phi_5 split check on THETA: |u5|^2 = {frac_str(pair8(u5_th, u5_th))}, ((W+W^-1)u5, u5) = {frac_str(s_dot_u5)}")

    # B2: CRY-268 ((1 - cos^2)/4 = 2/9 at cos = 1/3) and stack.shares
    cry268_table = []
    for hgt in range(1, 7):
        for m in range(0, hgt + 1):
            g = hgt - m
            c = F(g - m, g + m)
            val = (1 - c * c) / 4
            sh = stack.shares(stack.run_of(m, hgt))
            assert val == F(m * g, hgt * hgt) == sh["product"]
            assert c == -sh["mean"] or c == sh["mean"]
            cry268_table.append({
                "height": hgt,
                "level_m": m,
                "frame_g": g,
                "cos": frac_str(c),
                "one_minus_cos2_over_4": frac_str(val),
                "m_g_over_hgt2": frac_str(F(m * g, hgt * hgt)),
                "stack_shares_product": frac_str(sh["product"]),
            })

    # B3: CRY-270 (E8 / 3 E8 cosets and level-3 bowl)
    # Fast integer pairing using precomputed C8_v rows
    C8_int = [[int(x) for x in row] for row in e8.CARTAN]

    def dual8(v):
        return (
            2 * v[0] - v[2],
            2 * v[1] - v[3],
            -v[0] + 2 * v[2] - v[3],
            -v[1] - v[2] + 2 * v[3] - v[4],
            -v[3] + 2 * v[4] - v[5],
            -v[4] + 2 * v[5] - v[6],
            -v[5] + 2 * v[6] - v[7],
            -v[6] + 2 * v[7],
        )

    def dot8(a, b):
        return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3] + a[4]*b[4] + a[5]*b[5] + a[6]*b[6] + a[7]*b[7]

    S0 = {(0,) * 8}
    S1 = list(e8.ROOTS)
    S1_duals = [(r, dual8(r)) for r in S1]
    assert len(S1) == 240
    S2 = set()
    for a, da in S1_duals:
        for b in S1:
            if dot8(da, b) == 0:
                S2.add(e8.add(a, b))
    assert len(S2) == 2160
    S3 = set()
    for v in S2:
        dv = dual8(v)
        for r in S1:
            if dot8(dv, r) == 0:
                S3.add(e8.add(v, r))
    for a, da in S1_duals:
        for r in S1:
            if dot8(da, r) == 1:
                S3.add(e8.add(a, r))
    assert len(S3) == 6720
    S4 = set()
    for v in S3:
        dv = dual8(v)
        for r in S1:
            if dot8(dv, r) == 0:
                S4.add(e8.add(v, r))
    for v in S2:
        dv = dual8(v)
        for r in S1:
            if dot8(dv, r) == 1:
                S4.add(e8.add(v, r))
    for r in S1:
        S4.add(e8.scale(2, r))
    assert len(S4) == 17520

    # Verify all S_k have exact square 2*k
    for k, Sk in [(0, S0), (1, S1), (2, S2), (3, S3), (4, S4)]:
        assert all(dot8(v, dual8(v)) == 2 * k for v in Sk)

    # Check all 6561 cosets of E8 / 3*E8
    coset_min_sq = {}
    for sq, Sk in [(0, S0), (2, S1), (4, S2), (6, S3), (8, S4)]:
        for v in Sk:
            key = tuple(c % 3 for c in v)
            if key not in coset_min_sq:
                coset_min_sq[key] = sq
    assert len(coset_min_sq) == 6561
    min_sq_counts = Counter(coset_min_sq.values())
    print("  E8 / 3 E8 coset minimum squares:", dict(sorted(min_sq_counts.items())))
    tilt_sq_counts = {frac_str(F(sq, 9)): cnt for sq, cnt in sorted(min_sq_counts.items())}
    print("  E8 / 3 E8 level-3 minimum tilt squares:", tilt_sq_counts)

    # B4: Check E12 Phi_3 plane and single A_2 projections of all 240 E8 roots
    C12 = cartan_N(12)
    T12, _, _, _, _ = bipartite_turn(C12)
    B_e12_phi3 = nullspace(poly_eval_matrix(cyclotomic(3), T12))
    assert len(B_e12_phi3) == 2
    G_e12_phi3 = [[form_N(C12, u, v) for v in B_e12_phi3] for u in B_e12_phi3]

    e12_phi3_root_projs = Counter()
    for r in e8.ROOTS:
        r12 = tuple(F(x) for x in r) + (F(0), F(0), F(0), F(0))
        rhs = [form_N(C12, r12, b) for b in B_e12_phi3]
        coeffs = solve_square(G_e12_phi3, rhs)
        proj = tuple(sum(coeffs[m] * B_e12_phi3[m][i] for m in range(2)) for i in range(12))
        sq = form_N(C12, proj, proj)
        e12_phi3_root_projs[frac_str(sq)] += 1
    print("  E8 root squared projections onto E12_Phi3:", dict(sorted(e12_phi3_root_projs.items())))

    # Also check E12 simple roots e_1..e_12 onto E12_Phi3
    e12_simple_projs = {}
    for j in range(12):
        ej = tuple(F(1 if i == j else 0) for i in range(12))
        rhs = [form_N(C12, ej, b) for b in B_e12_phi3]
        coeffs = solve_square(G_e12_phi3, rhs)
        proj = tuple(sum(coeffs[m] * B_e12_phi3[m][i] for m in range(2)) for i in range(12))
        e12_simple_projs[j + 1] = frac_str(form_N(C12, proj, proj))
    print("  E12 simple roots e_1..e_12 squared projections onto E12_Phi3:", e12_simple_projs)

    # Single A2 projections (colour {e_1, e_3} and blind(6) {e_8, -THETA})
    A2_col = [tuple(F(x) for x in e8.node(0)), tuple(F(x) for x in e8.node(2))]
    A2_blind6 = [tuple(F(x) for x in e8.node(7)), tuple(F(x) for x in e8.CLOSING)]
    a2_col_projs = Counter(frac_str(proj_sq(tuple(F(x) for x in r), A2_col)[0]) for r in e8.ROOTS)
    a2_b6_projs = Counter(frac_str(proj_sq(tuple(F(x) for x in r), A2_blind6)[0]) for r in e8.ROOTS)
    print("  E8 root squared projections onto A2 (colour {1,3}):", dict(sorted(a2_col_projs.items())))
    print("  E8 root squared projections onto A2 (blind(6)):", dict(sorted(a2_b6_projs.items())))

    return {
        "cuts_256": {
            "total_cuts": len(all_orients),
            "distinct_T_day_vectors": len(T_day_set),
            "charpoly_W_counts": {str(list(k)): v for k, v in charpoly_profiles.items()},
            "p_centre_radii_counts": {str(tuple(frac_str(x) for x in k)): v for k, v in radii_profiles.items()},
            "theta_proj_sq_counts": {str(tuple(frac_str(x) for x in k)): v for k, v in theta_proj_profiles.items()},
            "sample_cuts": sample_cuts,
            "phi5_split_dot_check": frac_str(s_dot_u5),
        },
        "cry268_light_directions": cry268_table,
        "cry270_e8_mod_3": {
            "total_cosets": len(coset_min_sq),
            "min_sq_counts": {str(k): v for k, v in sorted(min_sq_counts.items())},
            "min_tilt_sq_counts": tilt_sq_counts,
        },
        "e12_phi3_root_projections": dict(sorted(e12_phi3_root_projs.items())),
        "e12_phi3_simple_projections": e12_simple_projs,
        "a2_colour_root_projections": dict(sorted(a2_col_projs.items())),
        "a2_blind6_root_projections": dict(sorted(a2_b6_projs.items())),
    }


def main():
    t0 = time.time()
    res_a = run_part_a()
    res_b = run_part_b()
    elapsed = round(time.time() - t0, 3)
    out = {
        "run": "1507",
        "elapsed_seconds": elapsed,
        "part_a": res_a,
        "part_b": res_b,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {elapsed}s.")


if __name__ == "__main__":
    main()
