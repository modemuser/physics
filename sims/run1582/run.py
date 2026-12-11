"""Run 1582 (Pre-Registered Trial #10): Open Debt #1 - The Step From the One to E_8.

Clean crystal only. Pure Python 3.9 stdlib (fractions, math, itertools, collections, json)
plus tower/ (e8, stack, sixteen, wires). Exact integer and Fraction arithmetic throughout;
floats used ONLY for approximate display of Salem/stretch eigenvalues (clearly labeled).
"""

import sys
import os
import json
import math
import time
import itertools
from collections import defaultdict, Counter, deque
from fractions import Fraction

sys.path.insert(0, '<local-path>')
from tower import e8, stack, sixteen, wires


# ---------------------------------------------------------------------------
# Exact linear algebra, determinants, symmetric signature, charpoly
# ---------------------------------------------------------------------------

def exact_det(M):
    """Exact determinant of integer/Fraction square matrix."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        p = A[c][c]
        d *= p
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / p
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
    return d


def symmetric_signature_and_det(M):
    """Exact inertia (n_pos, n_zero, n_neg) and det of a symmetric matrix over Q."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    n_pos = 0
    n_zero = 0
    n_neg = 0
    det = Fraction(1)
    k = 0
    while k < n:
        # Look for a nonzero diagonal entry
        piv = next((i for i in range(k, n) if A[i][i] != 0), None)
        if piv is not None:
            if piv != k:
                A[k], A[piv] = A[piv], A[k]
                for row in A:
                    row[k], row[piv] = row[piv], row[k]
            p = A[k][k]
            det *= p
            if p > 0:
                n_pos += 1
            else:
                n_neg += 1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    f = A[r][k] / p
                    for c in range(k + 1, n):
                        A[r][c] -= f * A[k][c]
            k += 1
        else:
            # All diagonals in [k..n-1] are 0; find nonzero off-diagonal
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        found = (i, j)
                        break
                if found is not None:
                    break
            if found is None:
                n_zero += (n - k)
                det = Fraction(0)
                break
            i, j = found
            # Swap i -> k, j -> k+1 symmetrically
            if i != k:
                A[k], A[i] = A[i], A[k]
                for row in A:
                    row[k], row[i] = row[i], row[k]
                if j == k:
                    j = i
            if j != k + 1:
                A[k + 1], A[j] = A[j], A[k + 1]
                for row in A:
                    row[k + 1], row[j] = row[j], row[k + 1]
            b = A[k][k + 1]
            assert A[k][k] == 0 and A[k + 1][k + 1] == 0 and b != 0
            det *= (-b * b)
            n_pos += 1
            n_neg += 1
            for r in range(k + 2, n):
                rk = A[r][k]
                rk1 = A[r][k + 1]
                if rk != 0 or rk1 != 0:
                    for c in range(k + 2, n):
                        A[r][c] -= (rk * A[k + 1][c] + rk1 * A[k][c]) / b
            k += 2
    assert n_pos + n_zero + n_neg == n
    return (n_pos, n_zero, n_neg), det


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    inner = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(inner)) for j in range(m)] for i in range(n)]


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_pow(A, p):
    n = len(A)
    res = mat_eye(n)
    base = [row[:] for row in A]
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        p >>= 1
        if p:
            base = mat_mul(base, base)
    return res


def charpoly_int(D):
    """Exact characteristic polynomial det(xI - D) = sum_{k=0}^n coeff[k] x^{n-k},
    returned as list [c_0=1, c_1, ..., c_n] of ints, via Faddeev-LeVerrier."""
    n = len(D)
    if n == 0:
        return [1]
    coeffs = [1]
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            M = mat_eye(n)
        else:
            DM = mat_mul(D, M)
            c_prev = coeffs[-1]
            M = [[DM[i][j] + (c_prev if i == j else 0) for j in range(n)] for i in range(n)]
        DM_new = mat_mul(D, M)
        tr = sum(DM_new[i][i] for i in range(n))
        assert tr % k == 0
        c_k = -tr // k
        coeffs.append(c_k)
    # Verify Cayley-Hamilton
    DM_last = mat_mul(D, M)
    c_last = coeffs[-1]
    for i in range(n):
        for j in range(n):
            assert DM_last[i][j] + (c_last if i == j else 0) == 0
    return coeffs


def poly_eval(coeffs, x):
    """Evaluate sum coeffs[k] * x^{deg-k}."""
    val = Fraction(0)
    xf = Fraction(x)
    for c in coeffs:
        val = val * xf + c
    return val


def poly_divmod(num, den):
    """Exact polynomial division in Q[x], high-degree first."""
    num = [Fraction(c) for c in num]
    den = [Fraction(c) for c in den]
    while len(den) > 1 and den[0] == 0:
        den.pop(0)
    if len(num) < len(den):
        return [Fraction(0)], num
    quot = []
    rem = num[:]
    lead = den[0]
    for i in range(len(num) - len(den) + 1):
        q = rem[i] / lead
        quot.append(q)
        if q != 0:
            for j in range(len(den)):
                rem[i + j] -= q * den[j]
    rem = rem[len(num) - len(den) + 1:]
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    if not rem:
        rem = [Fraction(0)]
    return quot, rem


def cyclotomic_poly(m):
    """Exact cyclotomic polynomial Phi_m(x), high-degree first."""
    # x^m - 1
    p = [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(-1)]
    for d in range(1, m):
        if m % d == 0:
            p, r = poly_divmod(p, cyclotomic_poly(d))
            assert all(x == 0 for x in r)
    return [int(c) for c in p]


CYCLO_CACHE = {m: cyclotomic_poly(m) for m in range(1, 61)}


def strip_cyclotomics(coeffs):
    """Divide out all Phi_m(x) (1 <= m <= 60) and record their multiplicities."""
    p = [Fraction(c) for c in coeffs]
    factors = {}
    for m in range(1, 61):
        phi = CYCLO_CACHE[m]
        if len(p) - 1 < len(phi) - 1:
            continue
        cnt = 0
        while True:
            q, r = poly_divmod(p, phi)
            if all(x == 0 for x in r):
                p = q
                cnt += 1
            else:
                break
        if cnt:
            factors[m] = cnt
    cofactor = [int(c) for c in p]
    return factors, cofactor


def poly_deriv(coeffs):
    deg = len(coeffs) - 1
    return [coeffs[i] * (deg - i) for i in range(deg)]


def sturm_real_roots_above_one(coeffs):
    """Exact count and 50-bit rational brackets of real roots strictly > 1 using Sturm sequence."""
    # Make square-free first via Euclidean GCD in Q[x]
    def poly_gcd(a, b):
        a = [Fraction(x) for x in a]
        b = [Fraction(x) for x in b]
        while any(x != 0 for x in b):
            _, r = poly_divmod(a, b)
            a, b = b, r
        while len(a) > 1 and a[0] == 0:
            a.pop(0)
        lead = a[0]
        return [x / lead for x in a]

    p = [Fraction(c) for c in coeffs]
    while len(p) > 1 and p[0] == 0:
        p.pop(0)
    if len(p) <= 1:
        return []
    dp = poly_deriv(p)
    g = poly_gcd(p, dp)
    sf, r = poly_divmod(p, g)
    assert all(x == 0 for x in r)
    if len(sf) <= 1:
        return []

    # Sturm chain
    chain = [sf, poly_deriv(sf)]
    while len(chain[-1]) > 1:
        _, rem = poly_divmod(chain[-2], chain[-1])
        if all(x == 0 for x in rem):
            break
        chain.append([-x for x in rem])

    def var_at(x):
        vals = [poly_eval(f, x) for f in chain]
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    # Cauchy bound for roots
    lead = abs(sf[0])
    hi = Fraction(1) + max(abs(c) / lead for c in sf[1:])
    if hi <= 1:
        return []
    # Nudge left endpoint slightly > 1 if 1 is a root
    eps_start = Fraction(1)
    if poly_eval(sf, Fraction(1)) == 0:
        # Factor out (x-1)
        sf, r = poly_divmod(sf, [1, -1])
        assert all(x == 0 for x in r)
        return sturm_real_roots_above_one(sf)

    total = var_at(eps_start) - var_at(hi)
    if total == 0:
        return []

    # Isolate intervals recursively
    def isolate(lo, hi, vlo, vhi):
        cnt = vlo - vhi
        if cnt == 0:
            return []
        if cnt == 1:
            return [(lo, hi)]
        mid = (lo + hi) / 2
        if poly_eval(sf, mid) == 0:
            # Split cleanly around exact rational root mid
            # Nudge out by dividing (x - mid)
            return [(mid, mid)] + isolate(lo, mid - Fraction(1, 10**12), vlo, var_at(mid - Fraction(1, 10**12))) + isolate(mid + Fraction(1, 10**12), hi, var_at(mid + Fraction(1, 10**12)), vhi)
        vmid = var_at(mid)
        return isolate(lo, mid, vlo, vmid) + isolate(mid, hi, vmid, vhi)

    intervals = isolate(eps_start, hi, var_at(eps_start), var_at(hi))
    roots_info = []
    for a, b in intervals:
        if a == b:
            roots_info.append((a, b, float(a)))
            continue
        fa = poly_eval(sf, a)
        for _ in range(55):
            m = (a + b) / 2
            fm = poly_eval(sf, m)
            if fm == 0:
                a = b = m
                break
            if (fa > 0) == (fm > 0):
                a, fa = m, fm
            else:
                b = m
        roots_info.append((a, b, float((a + b) / 2)))
    return sorted(roots_info, key=lambda t: t[2], reverse=True)


# ---------------------------------------------------------------------------
# Graph & Tree Generators + Invariants
# ---------------------------------------------------------------------------

def generate_unlabeled_trees(max_n):
    """Generate ALL non-isomorphic unlabeled trees for N = 1..max_n.
    Uses canonical rooted tree multiset construction and forgets the root,
    deduplicating via complete unrooted invariant min_r canon(T, r).
    """
    # rooted[n] = list of tuples (can_str, child_subtrees_tuple)
    rooted = {1: [("()", ())]}
    for n in range(2, max_n + 1):
        res = []
        # Partition n-1 into sizes s_1 <= s_2 <= ...
        def gen_parts(rem, min_s, cur):
            if rem == 0:
                res.append(tuple(cur))
                return
            for s in range(min_s, rem + 1):
                for idx in range(len(rooted[s])):
                    if cur and cur[-1][0] == s and cur[-1][1] > idx:
                        continue
                    cur.append((s, idx))
                    gen_parts(rem - s, s, cur)
                    cur.pop()
        gen_parts(n - 1, 1, [])
        level = []
        for choice in res:
            children = [rooted[s][idx] for s, idx in choice]
            children.sort(key=lambda x: x[0])
            can = "(" + "".join(c[0] for c in children) + ")"
            level.append((can, tuple(c[1] for c in children)))
        # Sort and deduplicate just in case
        seen = {}
        for can, tree_rep in level:
            seen[can] = tree_rep
        rooted[n] = sorted(seen.items(), key=lambda x: x[0])

    def build_adj(can_node):
        """Convert nested parenthesis canonical string to adjacency list."""
        adj = []
        stack_idx = []
        for ch in can_node:
            if ch == '(':
                u = len(adj)
                adj.append([])
                if stack_idx:
                    p = stack_idx[-1]
                    adj[p].append(u)
                    adj[u].append(p)
                stack_idx.append(u)
            elif ch == ')':
                stack_idx.pop()
        return adj

    def unrooted_canon(adj):
        n = len(adj)
        def rcan(u, parent):
            parts = sorted(rcan(v, u) for v in adj[u] if v != parent)
            return "(" + "".join(parts) + ")"
        return min(rcan(r, -1) for r in range(n))

    trees_by_n = {}
    for n in range(1, max_n + 1):
        by_canon = {}
        for can_str, _ in rooted[n]:
            adj = build_adj(can_str)
            uc = unrooted_canon(adj)
            if uc not in by_canon:
                edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
                by_canon[uc] = edges
        trees_by_n[n] = [(uc, by_canon[uc]) for uc in sorted(by_canon)]
    return trees_by_n


def canonical_graph_id(n, edges):
    """Exact canonical adjacency bitmask invariant for small unlabeled graphs (n <= 7)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    # Refine vertex partitions iteratively (color refinement / WL-1)
    colors = [len(adj[u]) for u in range(n)]
    for _ in range(n):
        sigs = [
            (colors[u], tuple(sorted(colors[v] for v in adj[u])))
            for u in range(n)
        ]
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new_colors = [uniq[s] for s in sigs]
        if new_colors == colors:
            break
        colors = new_colors
    groups = defaultdict(list)
    for u, c in enumerate(colors):
        groups[c].append(u)
    buckets = [groups[c] for c in sorted(groups)]

    # Search permutations consistent with color buckets
    best = None
    def gen_perms(b_idx, cur_perm):
        nonlocal best
        if b_idx == len(buckets):
            # Evaluate upper-triangular bitmask
            pos = [0] * n
            for new_i, old_u in enumerate(cur_perm):
                pos[old_u] = new_i
            bits = []
            for i in range(n):
                for j in range(i + 1, n):
                    bits.append(1 if (cur_perm[j] in adj[cur_perm[i]]) else 0)
            t = tuple(bits)
            if best is None or t < best:
                best = t
            return
        for perm in itertools.permutations(buckets[b_idx]):
            gen_perms(b_idx + 1, cur_perm + list(perm))
    gen_perms(0, [])
    return best


def generate_connected_graphs(max_n=7):
    """Generate ALL non-isomorphic connected simple graphs for N = 1..max_n."""
    graphs = {1: [((), [])]}
    for n in range(2, max_n + 1):
        seen = {}
        for _, prev_edges in graphs[n - 1]:
            for mask in range(1, 1 << (n - 1)):
                new_edges = list(prev_edges)
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        new_edges.append((u, n - 1))
                cid = canonical_graph_id(n, new_edges)
                if cid not in seen:
                    seen[cid] = new_edges
        graphs[n] = [(cid, seen[cid]) for cid in sorted(seen)]
    return graphs


def cartan_from_edges(n, edges):
    C = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, v in edges:
        C[u][v] = C[v][u] = -1
    return C


def bipartite_coloring(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if color[v] == -1:
                color[v] = 1 - color[u]
                q.append(v)
            elif color[v] == color[u]:
                return None  # Not bipartite
    return color


def reflection_matrix(C, i):
    n = len(C)
    S = mat_eye(n)
    for j in range(n):
        S[i][j] -= C[i][j]
    return S


def bipartite_coxeter(C, color):
    """Return F, G, D = G * F (F = prod_{color=0} s_i, G = prod_{color=1} s_i)."""
    n = len(C)
    F = mat_eye(n)
    G = mat_eye(n)
    for i in range(n):
        S = reflection_matrix(C, i)
        if color[i] == 0:
            F = mat_mul(S, F)
        else:
            G = mat_mul(S, G)
    D = mat_mul(G, F)
    return F, G, D


def f2_quadratic_invariants(n, edges):
    """Compute exact F_2 symplectic & quadratic form invariants:
    omega(x, y) = sum_{edges} (x_u y_v + x_v y_u) mod 2
    q(x) = (sum_i x_i + sum_{edges} x_u x_v) mod 2
    """
    adj_mask = [0] * n
    for u, v in edges:
        adj_mask[u] |= (1 << v)
        adj_mask[v] |= (1 << u)

    # Radical dimension of A over F_2 via Gaussian elimination
    rows = adj_mask[:]
    rank = 0
    for col in range(n):
        piv = next((r for r in range(rank, n) if (rows[r] >> col) & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(n):
            if r != rank and ((rows[r] >> col) & 1):
                rows[r] ^= rows[rank]
        rank += 1
    rad_dim = n - rank

    # Evaluate q across all 2^n vectors and find radical vectors directly
    # (N <= 11 -> 2^N <= 2048, super fast and 100% exact)
    q0_cnt = 0
    q1_cnt = 0
    rad_q_vals = set()
    for mask in range(1 << n):
        lin = bin(mask).count("1") & 1
        quad = 0
        for u, v in edges:
            if ((mask >> u) & 1) and ((mask >> v) & 1):
                quad ^= 1
        qv = lin ^ quad
        if qv == 0:
            q0_cnt += 1
        else:
            q1_cnt += 1
        # Check if mask is in radical of omega
        is_rad = True
        for i in range(n):
            if bin(mask & adj_mask[i]).count("1") & 1:
                is_rad = False
                break
        if is_rad:
            rad_q_vals.add(qv)

    q_on_rad_zero = (rad_q_vals == {0})
    arf = None
    if rad_dim == 0:
        assert n % 2 == 0
        expected_plus = (1 << (n - 1)) + (1 << (n // 2 - 1))
        expected_minus = (1 << (n - 1)) - (1 << (n // 2 - 1))
        if q0_cnt == expected_plus and q1_cnt == expected_minus:
            arf = 0
        elif q0_cnt == expected_minus and q1_cnt == expected_plus:
            arf = 1
        else:
            raise AssertionError(f"Unexpected quadratic counts: {q0_cnt}, {q1_cnt}")

    return {
        "n": n,
        "rad_dim": rad_dim,
        "q_on_rad_zero": q_on_rad_zero,
        "q0_count": q0_cnt,
        "q1_count": q1_cnt,
        "arf": arf,
    }


def identify_ade_tree(n, edges):
    """Identify if tree is A_n, D_n, E_6, E_7, E_8 (finite) or affine tilde_D_n, E_6/7/8, or E_10/E_11."""
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u].append(v)
        adj[v].append(u)
    max_d = max(deg) if deg else 0
    deg3_nodes = [u for u in range(n) if deg[u] == 3]
    deg4_nodes = [u for u in range(n) if deg[u] == 4]
    if n == 1:
        return "A_1"
    if max_d <= 2:
        return f"A_{n}"
    if max_d == 4 and len(deg4_nodes) == 1 and len(deg3_nodes) == 0 and n == 5:
        return "tilde_D_4"
    if max_d == 3 and len(deg3_nodes) == 2 and n >= 6:
        # Check if both branch nodes have two leaves
        ok = True
        for b in deg3_nodes:
            leaf_nbrs = sum(1 for v in adj[b] if deg[v] == 1)
            if leaf_nbrs != 2:
                ok = False
        if ok:
            return f"tilde_D_{n-1}"
    if max_d == 3 and len(deg3_nodes) == 1:
        hub = deg3_nodes[0]
        arms = []
        for nbr in adj[hub]:
            # Walk down arm
            prev, cur = hub, nbr
            length = 1
            while True:
                nxts = [w for w in adj[cur] if w != prev]
                if not nxts:
                    break
                prev, cur = cur, nxts[0]
                length += 1
            arms.append(length)
        arms.sort()
        if arms[0] == 1 and arms[1] == 1:
            return f"D_{n}"
        if arms == [1, 2, 2]:
            return "E_6"
        if arms == [1, 2, 3]:
            return "E_7"
        if arms == [1, 2, 4]:
            return "E_8"
        if arms == [2, 2, 2]:
            return "tilde_E_6"
        if arms == [1, 3, 3]:
            return "tilde_E_7"
        if arms == [1, 2, 5]:
            return "tilde_E_8(E_9)"
        if arms == [1, 2, 6]:
            return "E_10"
        if arms == [1, 2, 7]:
            return "E_11"
        return f"T({arms[0]},{arms[1]},{arms[2]})"
    return f"tree(n={n},maxd={max_d},d3={len(deg3_nodes)},d4={len(deg4_nodes)})"


def finite_weyl_order_component(m, comp_edges):
    """Return |W| if connected graph on m vertices is spherical ADE, else None."""
    if m == 1:
        return 2
    if m == 2:
        return 6 if len(comp_edges) == 1 else None
    # Cycle check: tree iff len(comp_edges) == m - 1
    if len(comp_edges) != m - 1:
        return None
    name = identify_ade_tree(m, comp_edges)
    if name.startswith("A_"):
        k = int(name[2:])
        return math.factorial(k + 1)
    if name.startswith("D_"):
        k = int(name[2:])
        return (1 << (k - 1)) * math.factorial(k)
    if name == "E_6":
        return 51840
    if name == "E_7":
        return 2903040
    if name == "E_8":
        return 696729600
    return None


def serre_orbifold_euler_char(n, edges):
    """Exact Serre orbifold Euler characteristic chi(W) = sum_{J spherical} (-1)^|J| / |W_J|."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    total = Fraction(0)
    spherical_count = 0
    for mask in range(1 << n):
        verts = [i for i in range(n) if (mask >> i) & 1]
        if not verts:
            total += Fraction(1)
            spherical_count += 1
            continue
        # Find connected components of induced subgraph on verts
        vset = set(verts)
        seen = set()
        w_order = 1
        ok = True
        for start in verts:
            if start in seen:
                continue
            comp = []
            q = deque([start])
            seen.add(start)
            while q:
                u = q.popleft()
                comp.append(u)
                for v in adj[u]:
                    if v in vset and v not in seen:
                        seen.add(v)
                        q.append(v)
            idx_map = {u: idx for idx, u in enumerate(comp)}
            c_edges = [
                (idx_map[u], idx_map[v])
                for u in comp for v in adj[u]
                if v in idx_map and idx_map[u] < idx_map[v]
            ]
            ord_c = finite_weyl_order_component(len(comp), c_edges)
            if ord_c is None:
                ok = False
                break
            w_order *= ord_c
        if ok:
            spherical_count += 1
            sign = -1 if (len(verts) & 1) else 1
            total += Fraction(sign, w_order)
    return total, spherical_count


def analyze_tree(n, edges):
    C = cartan_from_edges(n, edges)
    sig, det = symmetric_signature_and_det(C)
    det_int = int(det)
    n_pos, n_zero, n_neg = sig
    if n_neg == 0 and n_zero == 0:
        sig_kind = "pos_def"
    elif n_neg == 0 and n_zero == 1:
        sig_kind = "affine"
    elif n_neg == 1 and n_zero == 0:
        sig_kind = "lorentzian"
    elif n_neg == 1 and n_zero >= 1:
        sig_kind = "deg_lorentzian"
    else:
        sig_kind = "higher_indef"

    color = bipartite_coloring(n, edges)
    _, _, D = bipartite_coxeter(C, color)
    cp = charpoly_int(D)
    # Check palindromic property of tree Coxeter charpoly
    is_palindromic = (cp == list(reversed(cp)))
    assert is_palindromic, f"Unexpected non-palindromic tree charpoly: {cp}"

    cyclo_factors, cofactor = strip_cyclotomics(cp)
    finite_order = None
    if sig_kind == "pos_def":
        I = mat_eye(n)
        P = [row[:] for row in D]
        for k in range(1, 100):
            if P == I:
                finite_order = k
                break
            P = mat_mul(P, D)
    dyn_kind = "elliptic" if finite_order is not None else ("affine" if sig_kind == "affine" else "hyperbolic")

    roots_gt1 = sturm_real_roots_above_one(cofactor) if len(cofactor) > 1 else []
    max_stretch = roots_gt1[0][2] if roots_gt1 else 1.0

    f2 = f2_quadratic_invariants(n, edges)
    chi_w, sph_cnt = serre_orbifold_euler_char(n, edges) if n <= 10 else (None, None)

    return {
        "n": n,
        "name": identify_ade_tree(n, edges),
        "edges": edges,
        "sig": list(sig),
        "sig_kind": sig_kind,
        "det": det_int,
        "abs_det_1": abs(det_int) == 1,
        "dyn_kind": dyn_kind,
        "coxeter_order": finite_order,
        "charpoly": cp,
        "cyclo_factors": cyclo_factors,
        "cofactor": cofactor,
        "num_roots_gt1": len(roots_gt1),
        "max_stretch_approx": max_stretch,
        "max_stretch_bracket": [str(roots_gt1[0][0]), str(roots_gt1[0][1])] if roots_gt1 else None,
        "f2": f2,
        "chi_W": str(chi_w) if chi_w is not None else None,
        "spherical_subsets": sph_cnt,
    }


# ---------------------------------------------------------------------------
# Part 1: Clean-Crystal Audit & Node-Order Permutations
# ---------------------------------------------------------------------------

def audit_e8_chain_and_orders():
    dets = [int(e8.storey_det(n)) for n in range(1, 9)]
    det_e9 = int(exact_det(stack.C9))
    det_e10 = int(exact_det(stack.C10))
    storey_counts = [len(e8.storey(n)) for n in range(9)]
    slab_counts = [len(e8.slab(n)) for n in range(1, 9)]
    target_slabs = [2, 2, 4, 12, 20, 32, 54, 114]
    assert slab_counts == target_slabs

    # Check all 8! = 40320 node orderings
    # Optimization: prune prefixes! If prefix [p0..pk] has wrong root count, skip all (7-k)! completions.
    # Precompute bitmask of nodes used by each root
    root_masks = []
    for r in e8.ROOTS:
        m = 0
        for i in range(8):
            if r[i] != 0:
                m |= (1 << i)
        root_masks.append(m)

    target_cum = [2, 4, 8, 20, 40, 72, 126, 240]
    matching_perms = []

    def dfs(depth, used_mask, perm):
        if depth > 0:
            cnt = sum(1 for rm in root_masks if (rm & used_mask) == rm)
            if cnt != target_cum[depth - 1]:
                return
        if depth == 8:
            matching_perms.append(tuple(perm))
            return
        for nxt in range(8):
            if not ((used_mask >> nxt) & 1):
                perm.append(nxt)
                dfs(depth + 1, used_mask | (1 << nxt), perm)
                perm.pop()

    dfs(0, 0, [])

    # Classify each of the matching perms by induced Cartan matrix isomorphism at every prefix
    bourbaki_types = ["A_1", "A_1xA_1", "A_2xA_1", "A_4", "D_5", "E_6", "E_7", "E_8"]

    def prefix_signature(perm_prefix):
        k = len(perm_prefix)
        edges = []
        for a in range(k):
            for b in range(a + 1, k):
                if e8.CARTAN[perm_prefix[a]][perm_prefix[b]] == -1:
                    edges.append((a, b))
        # Connected components
        adj = [[] for _ in range(k)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        seen = set()
        comps = []
        for s in range(k):
            if s in seen:
                continue
            comp = []
            q = deque([s])
            seen.add(s)
            while q:
                u = q.popleft()
                comp.append(u)
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        q.append(v)
            imap = {u: idx for idx, u in enumerate(comp)}
            cedges = [(imap[u], imap[v]) for u in comp for v in adj[u] if imap[u] < imap[v]]
            comps.append(identify_ade_tree(len(comp), cedges))
        return "x".join(sorted(comps))

    prefix_profiles = Counter()
    exact_bourbaki_chain_perms = []
    for p in matching_perms:
        prof = tuple(prefix_signature(p[:k]) for k in range(1, 9))
        prefix_profiles[prof] += 1
        if prof == tuple(prefix_signature(tuple(range(k))) for k in range(1, 9)):
            exact_bourbaki_chain_perms.append([i + 1 for i in p])

    # Verify E8 automorphism group size (graph automorphisms of Bourbaki E8)
    e8_edges = set((a - 1, b - 1) for a, b in e8.EDGES) | set((b - 1, a - 1) for a, b in e8.EDGES)
    aut_count = 0
    for p in itertools.permutations(range(8)):
        ok = True
        for i in range(8):
            for j in range(i + 1, 8):
                if ((p[i], p[j]) in e8_edges) != ((i, j) in e8_edges):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            aut_count += 1

    # Check how many of the 32 permutations preserve the exact Bourbaki adjacency matrix at each node
    exact_bourbaki_mat_perms = []
    for p in matching_perms:
        ok = True
        for i in range(8):
            for j in range(8):
                if e8.CARTAN[p[i]][p[j]] != e8.CARTAN[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            exact_bourbaki_mat_perms.append([i + 1 for i in p])

    # Group the 32 permutations by which subsets (storeys) S_1..S_8 they form
    storey_set_chains = set(tuple(frozenset(p[:k]) for k in range(1, 9)) for p in matching_perms)
    # Count distinct ordered 8x8 Cartan matrices among the 32 permutations
    ordered_cartan_mats = set(
        tuple(tuple(e8.CARTAN[p[i]][p[j]] for j in range(8)) for i in range(8))
        for p in matching_perms
    )

    return {
        "dets_E1_to_E8": dets,
        "det_E9": det_e9,
        "det_E10": det_e10,
        "storey_counts_E0_to_E8": storey_counts,
        "slab_counts_E1_to_E8": slab_counts,
        "total_permutations": 40320,
        "matching_slab_count_perms": len(matching_perms),
        "distinct_storey_set_chains": len(storey_set_chains),
        "distinct_ordered_cartan_mats": len(ordered_cartan_mats),
        "exact_bourbaki_mat_perms_1based": exact_bourbaki_mat_perms,
        "all_32_perms_1based": [[i + 1 for i in p] for p in matching_perms],
        "aut_E8_size": aut_count,
        "prefix_profile_counts": {" | ".join(k): v for k, v in prefix_profiles.items()},
        "exact_bourbaki_chain_perms_1based": exact_bourbaki_chain_perms,
    }


# ---------------------------------------------------------------------------
# Part 2(c): Closure Chain (Gamma -> Gamma_aff -> Gamma_hyp) on Pos-Def Trees
# ---------------------------------------------------------------------------

def test_closure_chain_on_posdef(trees_by_n):
    """Test conditions (i)-(iv) on every positive-definite tree for N = 1..10."""
    posdef_trees = []
    for n in range(1, 11):
        for _, edges in trees_by_n[n]:
            C = cartan_from_edges(n, edges)
            sig, det = symmetric_signature_and_det(C)
            if sig == (n, 0, 0):
                posdef_trees.append((n, edges, int(det)))

    results = []
    for n, edges, det in posdef_trees:
        name = identify_ade_tree(n, edges)
        f2_g = f2_quadratic_invariants(n, edges)
        cond_i = (det == 1)
        cond_ii = (n % 2 == 0 and f2_g["rad_dim"] == 0 and f2_g["arf"] == 0)

        # Find ALL single-vertex extensions Gamma -> Gamma_aff with det = 0, sig = (n, 1, 0)
        # Try attaching to 1 vertex (tree) OR any subset of vertices (including cycles)
        tree_aff_exts = []
        cycle_aff_exts = []
        for mask in range(1, 1 << n):
            nbrs = [u for u in range(n) if (mask >> u) & 1]
            ext_edges = list(edges) + [(u, n) for u in nbrs]
            C_aff = cartan_from_edges(n + 1, ext_edges)
            sig_aff, det_aff = symmetric_signature_and_det(C_aff)
            if sig_aff == (n, 1, 0) and det_aff == 0:
                f2_aff = f2_quadratic_invariants(n + 1, ext_edges)
                # Check if U_{n+1} keeps spinor in same SO(2^{n/2})
                same_so = (cond_ii and f2_aff["rad_dim"] == 1 and f2_aff["q_on_rad_zero"])
                # Now attach v_{n+2} to v_{n+1} (or any single node of Gamma_aff)
                hyp_exts = []
                for attach_u in range(n + 1):
                    hyp_edges = list(ext_edges) + [(attach_u, n + 1)]
                    C_hyp = cartan_from_edges(n + 2, hyp_edges)
                    sig_hyp, det_hyp = symmetric_signature_and_det(C_hyp)
                    if sig_hyp == (n + 1, 0, 1):
                        f2_hyp = f2_quadratic_invariants(n + 2, hyp_edges)
                        bcol = bipartite_coloring(n + 2, hyp_edges)
                        stretch = None
                        salem_unique = False
                        chi_hyp = None
                        if bcol is not None:
                            _, _, D_hyp = bipartite_coxeter(C_hyp, bcol)
                            cp_hyp = charpoly_int(D_hyp)
                            _, cof = strip_cyclotomics(cp_hyp)
                            rts = sturm_real_roots_above_one(cof) if len(cof) > 1 else []
                            salem_unique = (len(rts) == 1)
                            stretch = rts[0][2] if rts else None
                        if n + 2 <= 10:
                            chi_val, _ = serre_orbifold_euler_char(n + 2, hyp_edges)
                            chi_hyp = str(chi_val)
                        hyp_exts.append({
                            "attach_to_node": attach_u,
                            "attached_to_closing": (attach_u == n),
                            "det_hyp": int(det_hyp),
                            "arf_hyp": f2_hyp["arf"],
                            "rad_dim_hyp": f2_hyp["rad_dim"],
                            "salem_unique": salem_unique,
                            "stretch_approx": stretch,
                            "chi_W_hyp": chi_hyp,
                        })
                rec = {
                    "nbrs_of_closing": nbrs,
                    "is_tree": len(nbrs) == 1,
                    "f2_aff_rad_dim": f2_aff["rad_dim"],
                    "f2_aff_q_rad_zero": f2_aff["q_on_rad_zero"],
                    "cond_iii_same_SO": same_so,
                    "hyp_extensions_count": len(hyp_exts),
                    "hyp_from_closing_node": [h for h in hyp_exts if h["attached_to_closing"]],
                }
                if len(nbrs) == 1:
                    tree_aff_exts.append(rec)
                else:
                    cycle_aff_exts.append(rec)

        results.append({
            "name": name,
            "n": n,
            "det": det,
            "f2_rad_dim": f2_g["rad_dim"],
            "f2_arf": f2_g["arf"],
            "cond_i_unimodular": cond_i,
            "cond_ii_SO_spinor": cond_ii,
            "tree_aff_count": len(tree_aff_exts),
            "cycle_aff_count": len(cycle_aff_exts),
            "cond_iii_tree": any(r["cond_iii_same_SO"] for r in tree_aff_exts),
            "cond_iii_any_graph": any(r["cond_iii_same_SO"] for r in tree_aff_exts + cycle_aff_exts),
            "cond_iv_tree_hyp": any(
                r["cond_iii_same_SO"] and any(
                    h["attached_to_closing"] and h["det_hyp"] == -1 and h["arf_hyp"] == 0
                    for h in r["hyp_from_closing_node"]
                )
                for r in tree_aff_exts
            ),
            "tree_aff_exts": tree_aff_exts,
            "cycle_aff_exts": cycle_aff_exts[:2],  # sample if many
        })
    return results


# ---------------------------------------------------------------------------
# Part 3: Binary Self-Dual Codes (n = 1..8) -> H_8 -> Construction A E_8
# ---------------------------------------------------------------------------

def gf2_rref(rows, n):
    """Row-reduced echelon form of bitmasks in F_2^n."""
    basis = []
    pivs = []
    for r in rows:
        x = r
        for b, p in zip(basis, pivs):
            if (x >> p) & 1:
                x ^= b
        if x != 0:
            # Highest set bit or lowest set bit
            p = (x & -x).bit_length() - 1
            # Eliminate p from existing basis
            for idx in range(len(basis)):
                if (basis[idx] >> p) & 1:
                    basis[idx] ^= x
            # Insert sorted by p
            basis.append(x)
            pivs.append(p)
            pairs = sorted(zip(pivs, basis))
            pivs = [a for a, _ in pairs]
            basis = [b for _, b in pairs]
    return tuple(basis)


def enumerate_self_dual_binary_codes():
    """Exhaustively enumerate ALL self-dual (C = C^perp) binary linear codes for n = 1..8,
    classifying Type I (singly-even) vs Type II (doubly-even: wt % 4 == 0).
    """
    summary = {}
    all_type2_n8 = []
    for n in range(1, 9):
        if n % 2 == 1:
            summary[n] = {"self_dual_total": 0, "type_I": 0, "type_II": 0, "note": "odd n cannot satisfy dim C = n/2"}
            continue
        k = n // 2
        all1 = (1 << n) - 1
        # Every self-dual binary code contains all1 and all codewords have even weight
        even_vecs = [v for v in range(1, 1 << n) if (bin(v).count("1") % 2 == 0) and v != all1]
        # Recursive search for orthogonal basis of size k starting with all1
        found_bases = set()

        def search(basis, span):
            if len(basis) == k:
                found_bases.add(gf2_rref(basis, n))
                return
            last = basis[-1] if len(basis) > 1 else 0
            for v in even_vecs:
                if v <= last or v in span:
                    continue
                # Must be minimal in its coset v + span (no element < v in coset)
                if any((v ^ s) < v for s in span):
                    continue
                # Must be orthogonal to all elements of basis
                if any((bin(v & b).count("1") & 1) for b in basis):
                    continue
                new_span = set(span)
                for s in span:
                    new_span.add(s ^ v)
                search(basis + [v], new_span)

        search([all1], {0, all1})

        type1 = []
        type2 = []
        for b in sorted(found_bases):
            # Generate full code
            code = [0]
            for g in b:
                code += [c ^ g for c in code]
            weights = [bin(c).count("1") for c in code]
            if all(w % 4 == 0 for w in weights):
                type2.append((b, sorted(code)))
            else:
                type1.append((b, sorted(code)))
        summary[n] = {
            "self_dual_total": len(found_bases),
            "type_I": len(type1),
            "type_II": len(type2),
        }
        if n == 8:
            all_type2_n8 = type2

    # Check S_8 permutation equivalence of all 30 Type II codes at n = 8
    ref_code = set(all_type2_n8[0][1])
    # Permute bitmasks by perm p in S_8
    orbit_sizes = 0
    matched_codes = set()
    aut_size = 0
    for p in itertools.permutations(range(8)):
        # map each codeword in ref_code
        mapped = set()
        for c in ref_code:
            m = 0
            for i in range(8):
                if (c >> i) & 1:
                    m |= (1 << p[i])
            mapped.add(m)
        if mapped == ref_code:
            aut_size += 1
        matched_codes.add(frozenset(mapped))

    target_sets = set(frozenset(c) for _, c in all_type2_n8)
    single_s8_orbit = (matched_codes == target_sets)

    return summary, all_type2_n8, single_s8_orbit, aut_size


def verify_hamming_to_e8_and_weil16(H8_codewords):
    """Construct Construction-A lattice L(H_8), its 240 roots, explicit Bourbaki E_8 simple
    basis, Euclidean isometry to D_8 + S^+, and L / 2L invariants vs Weil16 / TitsShift.
    """
    # Pick a clean standard extended Hamming [8, 4, 4] code from the 30 (e.g. standard generator)
    # Use the first of the 30, or pick one whose generators are standard:
    # Let's check the codewords of H8_codewords[0]
    H8 = sorted(H8_codewords[0][1])
    assert len(H8) == 16
    wt_counts = Counter(bin(c).count("1") for c in H8)
    assert wt_counts == {0: 1, 4: 14, 8: 1}

    # Construction-A scaled lattice L = {x in Z^8 : x mod 2 in H8}
    # with inner product <x, y> = (x . y) / 2.
    def pair_L(x, y):
        s = sum(a * b for a, b in zip(x, y))
        assert s % 2 == 0
        return s // 2

    roots_16 = []
    for i in range(8):
        for sgn in (2, -2):
            v = [0] * 8
            v[i] = sgn
            roots_16.append(tuple(v))

    roots_224 = []
    for c in H8:
        if bin(c).count("1") == 4:
            idxs = [i for i in range(8) if (c >> i) & 1]
            for sgns in itertools.product((1, -1), repeat=4):
                v = [0] * 8
                for idx, sg in zip(idxs, sgns):
                    v[idx] = sg
                roots_224.append(tuple(v))

    roots_L = roots_16 + roots_224
    assert len(roots_L) == 240 and len(set(roots_L)) == 240
    for r in roots_L:
        assert pair_L(r, r) == 2
        assert sum(((a % 2) << i) for i, a in enumerate(r)) in H8

    # Check closure under reflection and inner products in Z
    rset_L = set(roots_L)
    for r in roots_L[:20]:
        for s in roots_L:
            p = pair_L(r, s)
            assert p in (-2, -1, 0, 1, 2)
            refl_s = tuple(s[k] - p * r[k] for k in range(8))
            assert refl_s in rset_L

    # Find an explicit ordered 8-tuple of simple roots in roots_L whose Gram matrix == e8.CARTAN
    # Build recursively by greedy backtracking matching e8.CARTAN!
    # First orient signs and match adjacency of Bourbaki E_8: 0-2-3-1, 3-4-5-6-7
    order_search = [3, 2, 0, 1, 4, 5, 6, 7]  # start at hub node 4 (idx 3)
    # Fix node 3 (idx 3) = roots_L[0] (W(E8) acts transitively on roots!)
    by_pair_with = defaultdict(list)
    chosen = [None] * 8
    chosen[3] = roots_L[0]

    def find_basis(step):
        if step == 8:
            return True
        idx = order_search[step]
        prev_idxs = order_search[:step]
        for cand in roots_L:
            if all(pair_L(cand, chosen[j]) == e8.CARTAN[idx][j] for j in prev_idxs):
                chosen[idx] = cand
                if find_basis(step + 1):
                    return True
                chosen[idx] = None
        return False

    assert find_basis(1), "Failed to find Bourbaki simple root basis in L(H_8)"
    gram = [[pair_L(chosen[i], chosen[j]) for j in range(8)] for i in range(8)]
    assert gram == e8.CARTAN
    assert int(exact_det(gram)) == 1

    # Verify EVERY root in roots_L is an integer linear combination of chosen[0..7]
    # Invert integer matrix B where columns are chosen[0..7]: wait, express r in basis chosen via C^{-1} * (<r, chosen_j>)!
    # Wait: if r = sum c_i chosen_i, then <r, chosen_j> = sum_i c_i C_{ij}, so c = C^{-1} p!
    # Compute C_inv over integers (since det(C) = 1!)
    def inv_int_mat(M):
        n = len(M)
        A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for c in range(n):
            piv = next(r for r in range(c, n) if A[r][c] != 0)
            A[c], A[piv] = A[piv], A[c]
            p = A[c][c]
            A[c] = [x / p for x in A[c]]
            for r in range(n):
                if r != c and A[r][c] != 0:
                    f = A[r][c]
                    A[r] = [A[r][k] - f * A[c][k] for k in range(2 * n)]
        return [[int(A[i][n + j]) for j in range(n)] for i in range(n)]

    C_inv = inv_int_mat(e8.CARTAN)
    mapped_to_e8 = []
    for r in roots_L:
        pvec = [pair_L(r, chosen[j]) for j in range(8)]
        cvec = tuple(sum(C_inv[i][j] * pvec[j] for j in range(8)) for i in range(8))
        assert e8.is_root(cvec)
        mapped_to_e8.append(cvec)
    assert set(mapped_to_e8) == e8.ROOTSET

    # Also verify explicit isometry to D_8 + S^+ (CRY-059 8-wire coordinates in tower/wires.py? Let's build standard D_8 + S^+)
    # Wait: in D_8 + S^+ (240 roots = 112 (+-e_i +- e_j) + 128 (+-1/2)^8 with even # of minus signs):
    # Check using an explicit 2x2 block orthogonal transform R = (1/sqrt(2)) * block_diag([[1,1],[1,-1]], ...)
    # On L(H_8) (which represents (1/sqrt(2)) * x in R^8), applying R = (1/sqrt(2)) * B gives (1/2) * B * x!
    # Let's check if (1/2) * B * x (with B = block_diag of 4 copies of [[1, 1], [1, -1]], possibly with column/sign tweaks on H_8!) lands directly in D_8 + S^+!
    # Actually let's check our specific H8 first: what are the 4 weight-4 generators of H8[0]?
    # Better: map chosen[0..7] -> standard D_8 + S^+ simple roots directly!
    d8_simple = [
        (1, -1, 0, 0, 0, 0, 0, 0),    # wait: let's match e8.CARTAN in D_8 + S^+!
    ]
    # Standard D_8 + S^+ simple roots in Bourbaki E_8 order (nodes 1..8):
    # Wait: let's search or construct standard D_8+S^+ roots directly and verify Cartan!
    d8s_roots = []
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (1, -1):
                for s2 in (1, -1):
                    v = [Fraction(0)] * 8
                    v[i] = Fraction(s1)
                    v[j] = Fraction(s2)
                    d8s_roots.append(tuple(v))
    for sgns in itertools.product((Fraction(1, 2), Fraction(-1, 2)), repeat=8):
        if sum(1 for x in sgns if x < 0) % 2 == 0:
            d8s_roots.append(sgns)
    assert len(d8s_roots) == 240

    def dot_d8s(u, v):
        return int(sum(a * b for a, b in zip(u, v)))

    # Map chosen[0..7] to a Bourbaki simple system in d8s_roots
    d8_chosen = [None] * 8
    d8_chosen[3] = d8s_roots[0]
    def find_d8_basis(step):
        if step == 8:
            return True
        idx = order_search[step]
        prev_idxs = order_search[:step]
        for cand in d8s_roots:
            if all(dot_d8s(cand, d8_chosen[j]) == e8.CARTAN[idx][j] for j in prev_idxs):
                d8_chosen[idx] = cand
                if find_d8_basis(step + 1):
                    return True
                d8_chosen[idx] = None
        return False
    assert find_d8_basis(1)

    # Check how the 16 + 224 roots of L(H_8) map to the 112 + 128 split in D_8 + S^+ under this isometry
    split_16 = Counter()
    split_224 = Counter()
    for r in roots_16:
        pvec = [pair_L(r, chosen[j]) for j in range(8)]
        cvec = [sum(C_inv[i][j] * pvec[j] for j in range(8)) for i in range(8)]
        y = tuple(sum(cvec[i] * d8_chosen[i][k] for i in range(8)) for k in range(8))
        kind = "D8_112" if y[0].denominator == 1 else "S+_128"
        split_16[kind] += 1
    for r in roots_224:
        pvec = [pair_L(r, chosen[j]) for j in range(8)]
        cvec = [sum(C_inv[i][j] * pvec[j] for j in range(8)) for i in range(8)]
        y = tuple(sum(cvec[i] * d8_chosen[i][k] for i in range(8)) for k in range(8))
        kind = "D8_112" if y[0].denominator == 1 else "S+_128"
        split_224[kind] += 1

    # Also test L(H_8) / 2 L(H_8) F_2^8 structure!
    # Map any x in L(H_8) to its E_8 simple root coords mod 2 (8-bit mask in F_2^8)
    def to_e8_mod2(x):
        pvec = [pair_L(x, chosen[j]) for j in range(8)]
        cvec = [sum(C_inv[i][j] * pvec[j] for j in range(8)) for i in range(8)]
        m = 0
        for i in range(8):
            if cvec[i] % 2 != 0:
                m |= (1 << i)
        return m

    # Image of H_8 (as {0, 1}^8 vectors in L(H_8)) inside E_8 / 2 E_8
    h8_cosets = []
    for c in H8:
        vec = tuple(1 if ((c >> i) & 1) else 0 for i in range(8))
        h8_cosets.append(to_e8_mod2(vec))
    assert len(set(h8_cosets)) == 16

    # Image of 2 Z^8 inside E_8 / 2 E_8
    twoz_vecs = [tuple(2 if ((m >> i) & 1) else 0 for i in range(8)) for m in range(256)]
    twoz_cosets = sorted(set(to_e8_mod2(v) for v in twoz_vecs))
    assert len(twoz_cosets) == 16

    # Compute q_8 and omega_8 on E_8 / 2 E_8 (using Bourbaki E_8 edges)
    e8_edges_0 = [(a - 1, b - 1) for a, b in e8.EDGES]
    def q8_mask(m):
        lin = bin(m).count("1") & 1
        quad = 0
        for u, v in e8_edges_0:
            if ((m >> u) & 1) and ((m >> v) & 1):
                quad ^= 1
        return lin ^ quad

    def om8_mask(m1, m2):
        res = 0
        for u, v in e8_edges_0:
            res ^= (((m1 >> u) & (m2 >> v)) ^ ((m1 >> v) & (m2 >> u))) & 1
        return res

    h8_q = Counter(q8_mask(m) for m in h8_cosets)
    twoz_q = Counter(q8_mask(m) for m in twoz_cosets)
    h8_pairs_om = Counter(om8_mask(a, b) for a in h8_cosets for b in h8_cosets)
    twoz_pairs_om = Counter(om8_mask(a, b) for a in twoz_cosets for b in twoz_cosets)

    # Radical of omega_8 restricted to H_8 cosets
    h8_rad = [a for a in h8_cosets if all(om8_mask(a, b) == 0 for b in h8_cosets)]
    # Note: H8 lifted as {0,1}^8 vectors in L is NOT closed under L-addition mod 2L (x +_Z y != x XOR y mod 2L)!
    # Check closure of h8_cosets under F_2 XOR in E_8 / 2 E_8:
    h8_xor_closure = set(h8_cosets)
    changed = True
    while changed:
        changed = False
        cur = list(h8_xor_closure)
        for a in cur:
            for b in cur:
                if (a ^ b) not in h8_xor_closure:
                    h8_xor_closure.add(a ^ b)
                    changed = True

    # Check P_F = alpha_2 + alpha_5 (indices 1, 4 -> mask (1<<1)|(1<<4) = 18)
    # and the all-1 vector of H_8 inside E_8 / 2 E_8
    all1_coset = to_e8_mod2((1, 1, 1, 1, 1, 1, 1, 1))
    pf_mask = (1 << 1) | (1 << 4)
    all1_root_split = Counter(om8_mask(all1_coset, to_e8_mod2(r)) for r in roots_L)
    pf_root_split = Counter(om8_mask(pf_mask, to_e8_mod2(r)) for r in roots_L)

    # Check how Weil16 / TitsShift F_8 and G_8 compare with 2 Z^8 / 2 L
    # F8 = {1, 2, 4, 6} (0-based), G8 = {0, 3, 5, 7} (0-based)
    F8_masks = [
        sum((bit << idx) for bit, idx in zip(bits, [1, 2, 4, 6]))
        for bits in itertools.product((0, 1), repeat=4)
    ]
    G8_masks = [
        sum((bit << idx) for bit, idx in zip(bits, [0, 3, 5, 7]))
        for bits in itertools.product((0, 1), repeat=4)
    ]
    F8_q = Counter(q8_mask(m) for m in F8_masks)
    G8_q = Counter(q8_mask(m) for m in G8_masks)
    assert F8_q == {0: 8, 1: 8} and G8_q == {0: 8, 1: 8}
    assert all(om8_mask(a, b) == 0 for a in F8_masks for b in F8_masks)
    assert all(om8_mask(a, b) == 0 for a in G8_masks for b in G8_masks)

    # Note: twoz_cosets ALSO has q = {0: 8, 1: 8} and omega = 0!
    # Find a complementary 4D Lagrangian subspace to twoz_cosets inside E_8 / 2 E_8!
    # Verify H_8's role: H_8 gives F_2^4 (16 codewords) = the 16 states, and 2Z^8/2L is a 4D Lagrangian!
    # Also check how many roots of L(H_8) map to P_F = -1 matter (64 + 64 = 128) vs commuting (112)
    # Using tower/sixteen.py directly on mapped_to_e8!
    sixteen_set = set(sixteen.UP) | set(sixteen.DOWN)
    # Wait: CRY-286 P_F splits all 240 roots into 112 (pair8(r, kMatter) even) vs 128 (odd)
    # Check parity of pair(r_e8, (0,1,0,0,1,0,0,0))
    k_matter = (0, 1, 0, 0, 1, 0, 0, 0)
    pf_16_split = Counter(e8.pair(r, k_matter) % 2 for r in mapped_to_e8)

    return {
        "H8_weights": dict(wt_counts),
        "roots_L_count": len(roots_L),
        "roots_16_count": len(roots_16),
        "roots_224_count": len(roots_224),
        "det_L_basis": int(exact_det(gram)),
        "exact_Bourbaki_E8_Cartan_matched": (gram == e8.CARTAN),
        "16_plus_224_image_in_D8_plus_S+": {
            "from_16": dict(split_16),
            "from_224": dict(split_224),
        },
        "mod_2L_structure": {
            "H8_cosets_count": len(set(h8_cosets)),
            "H8_xor_closure_size_in_E8mod2E8": len(h8_xor_closure),
            "H8_q_counts": dict(h8_q),
            "H8_omega_pairs": dict(h8_pairs_om),
            "H8_radical_size": len(h8_rad),
            "all1_coset_q": q8_mask(all1_coset),
            "2Z8_cosets_count": len(twoz_cosets),
            "2Z8_q_counts": dict(twoz_q),
            "2Z8_omega_pairs": dict(twoz_pairs_om),
            "F8_q_counts": dict(F8_q),
            "G8_q_counts": dict(G8_q),
            "all1_coset_root_split_0_vs_1": dict(all1_root_split),
            "PF_coset_root_split_0_vs_1": dict(pf_root_split),
            "PF_240_roots_mod2": dict(pf_16_split),
        },
    }


def main():
    t0 = time.time()
    print("=== RUN 1582: Open Debt #1 (The Step From the One to E_8) ===")

    # Part 1
    p1 = audit_e8_chain_and_orders()
    print("\n[Part 1] E_0..E_10 Audit & Permutations:")
    print("  det(E_1..E_8):", p1["dets_E1_to_E8"], "det(E_9):", p1["det_E9"], "det(E_10):", p1["det_E10"])
    print("  Matching slab-count permutations of E_8:", p1["matching_slab_count_perms"], "/ 40320")
    print("  Distinct nested storey-subset chains:", p1["distinct_storey_set_chains"])
    print("  Distinct ordered 8x8 Cartan matrices among 32:", p1["distinct_ordered_cartan_mats"])
    print("  Exact Bourbaki-Cartan-preserving perms:", p1["exact_bourbaki_mat_perms_1based"])
    print("  Aut(E_8) size:", p1["aut_E8_size"])
    print("  Prefix Cartan-type profiles among the 32 permutations:")
    for k, v in p1["prefix_profile_counts"].items():
        print(f"    {v:2d}x : {k}")

    # Part 2: Generate trees N = 1..11 & connected graphs N = 1..7
    trees_by_n = generate_unlabeled_trees(11)
    tree_counts = {n: len(trees_by_n[n]) for n in range(1, 12)}
    print("\n[Part 2] Tree counts N=1..11:", tree_counts, "(sum 1..10 =", sum(tree_counts[n] for n in range(1, 11)), ")")
    assert [tree_counts[n] for n in range(1, 12)] == [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235]

    conn_graphs = generate_connected_graphs(7)
    conn_counts = {n: len(conn_graphs[n]) for n in range(1, 8)}
    print("  Connected graph counts N=1..7:", conn_counts, "(sum =", sum(conn_counts.values()), ")")
    assert [conn_counts[n] for n in range(1, 8)] == [1, 1, 2, 6, 21, 112, 853]

    # Check cycle obstruction on all 996 connected graphs N = 1..7
    cycle_graphs = 0
    cycle_posdef = 0
    cycle_affine = []
    for n in range(1, 8):
        for _, edges in conn_graphs[n]:
            if len(edges) >= n:  # has cycle
                cycle_graphs += 1
                C = cartan_from_edges(n, edges)
                sig, det = symmetric_signature_and_det(C)
                if sig[2] == 0 and sig[1] == 0:
                    cycle_posdef += 1
                elif sig[2] == 0 and sig[1] == 1:
                    cycle_affine.append((n, len(edges), int(det)))
    print(f"  Cycle graphs N=1..7: {cycle_graphs}, pos_def={cycle_posdef}, affine={cycle_affine}")

    # Analyze all 200 trees N = 1..10
    all_tree_analyses = []
    for n in range(1, 11):
        for _, edges in trees_by_n[n]:
            all_tree_analyses.append(analyze_tree(n, edges))

    # Also check N = 11 trees for unimodularity and signature
    n11_unimod = []
    for _, edges in trees_by_n[11]:
        C = cartan_from_edges(11, edges)
        sig, det = symmetric_signature_and_det(C)
        if abs(int(det)) == 1:
            n11_unimod.append((identify_ade_tree(11, edges), list(sig), int(det)))
    print("  N=11 unimodular trees (must be empty since N=11 is odd):", n11_unimod)

    # Census counts across the 200 trees N=1..10
    census = {
        "total_trees_N1_10": len(all_tree_analyses),
        "pos_def": sum(1 for t in all_tree_analyses if t["sig_kind"] == "pos_def"),
        "affine": sum(1 for t in all_tree_analyses if t["sig_kind"] == "affine"),
        "lorentzian": sum(1 for t in all_tree_analyses if t["sig_kind"] == "lorentzian"),
        "deg_lorentzian": sum(1 for t in all_tree_analyses if t["sig_kind"] == "deg_lorentzian"),
        "higher_indef": sum(1 for t in all_tree_analyses if t["sig_kind"] == "higher_indef"),
        "det_eq_plus1": sum(1 for t in all_tree_analyses if t["det"] == 1),
        "det_eq_minus1": sum(1 for t in all_tree_analyses if t["det"] == -1),
        "det_eq_0": sum(1 for t in all_tree_analyses if t["det"] == 0),
        "abs_det_1": sum(1 for t in all_tree_analyses if t["abs_det_1"]),
        "pos_def_and_unimodular": sum(1 for t in all_tree_analyses if t["sig_kind"] == "pos_def" and t["abs_det_1"]),
        "lorentzian_and_unimodular": sum(1 for t in all_tree_analyses if t["sig_kind"] == "lorentzian" and t["abs_det_1"]),
        "n_even": sum(1 for t in all_tree_analyses if t["n"] % 2 == 0),
        "f2_nondeg_rad0": sum(1 for t in all_tree_analyses if t["f2"]["rad_dim"] == 0),
        "f2_arf_0": sum(1 for t in all_tree_analyses if t["f2"]["arf"] == 0),
        "f2_arf_1": sum(1 for t in all_tree_analyses if t["f2"]["arf"] == 1),
        "pos_def_and_arf_0": sum(1 for t in all_tree_analyses if t["sig_kind"] == "pos_def" and t["f2"]["arf"] == 0),
        "lorentzian_unimodular_and_arf_0": sum(1 for t in all_tree_analyses if t["sig_kind"] == "lorentzian" and t["abs_det_1"] and t["f2"]["arf"] == 0),
        "chi_W_eq_0": sum(1 for t in all_tree_analyses if t["chi_W"] == "0"),
        "lorentzian_and_chi_W_eq_0": sum(1 for t in all_tree_analyses if t["sig_kind"] == "lorentzian" and t["chi_W"] == "0"),
    }
    print("\n  [Census across ALL 200 trees N=1..10]:")
    for k, v in census.items():
        print(f"    {k:34s}: {v}")

    print("\n  [All trees N=1..10 with |det(C)| == 1]:")
    for t in all_tree_analyses:
        if t["abs_det_1"]:
            print(
                f"    n={t['n']:2d} {t['name']:18s} sig={t['sig']} det={t['det']:2d} "
                f"dyn={t['dyn_kind']:10s} arf={t['f2']['arf']} chiW={t['chi_W']} "
                f"stretch={t['max_stretch_approx']:.8f}"
            )

    print("\n  [All Lorentzian trees N=1..10 with det == -1 OR smallest stretches]:")
    lor_trees = [t for t in all_tree_analyses if t["sig_kind"] == "lorentzian"]
    lor_trees_sorted = sorted(lor_trees, key=lambda x: x["max_stretch_approx"])
    for t in lor_trees_sorted[:15]:
        print(
            f"    n={t['n']:2d} {t['name']:18s} det={t['det']:4d} arf={t['f2']['arf']} "
            f"rad={t['f2']['rad_dim']} chiW={t['chi_W']:12s} stretch={t['max_stretch_approx']:.8f}"
        )

    print("\n  [Per-N Tree Census N=1..10]:")
    for n in range(1, 11):
        sub = [t for t in all_tree_analyses if t["n"] == n]
        print(
            f"    N={n:2d}: total={len(sub):3d} pos_def={sum(1 for t in sub if t['sig_kind']=='pos_def'):2d} "
            f"affine={sum(1 for t in sub if t['sig_kind']=='affine'):2d} "
            f"lor={sum(1 for t in sub if t['sig_kind']=='lorentzian'):3d} "
            f"unimod={sum(1 for t in sub if t['abs_det_1']):1d} "
            f"rad0={sum(1 for t in sub if t['f2']['rad_dim']==0):2d} "
            f"arf0={sum(1 for t in sub if t['f2']['arf']==0):2d} "
            f"chiW0={sum(1 for t in sub if t['chi_W']=='0'):2d}"
        )

    print("\n  [All 9 affine trees N=1..10]:")
    for t in all_tree_analyses:
        if t["sig_kind"] == "affine":
            print(f"    n={t['n']:2d} {t['name']:18s} rad={t['f2']['rad_dim']} q_rad_0={t['f2']['q_on_rad_zero']} chiW={t['chi_W']}")

    print("\n  [All Lorentzian trees N=1..10 with chi_W == 0]:")
    for t in all_tree_analyses:
        if t["sig_kind"] == "lorentzian" and t["chi_W"] == "0":
            print(
                f"    n={t['n']:2d} {t['name']:24s} det={t['det']:4d} arf={t['f2']['arf']} "
                f"rad={t['f2']['rad_dim']} stretch={t['max_stretch_approx']:.8f}"
            )

    print("\n  [All ADE trees N=1..10 and their F_2 / Coxeter / closure invariants]:")
    closure_res = test_closure_chain_on_posdef(trees_by_n)
    for r in closure_res:
        print(
            f"    {r['name']:5s} n={r['n']:2d} det={r['det']:2d} rad={r['f2_rad_dim']} arf={str(r['f2_arf']):4s} "
            f"(i)={str(r['cond_i_unimodular']):5s} (ii)={str(r['cond_ii_SO_spinor']):5s} "
            f"tree_aff={r['tree_aff_count']} cyc_aff={r['cycle_aff_count']} "
            f"(iii)_tree={str(r['cond_iii_tree']):5s} (iii)_any={str(r['cond_iii_any_graph']):5s} "
            f"(iv)_tree_hyp={str(r['cond_iv_tree_hyp']):5s}"
        )

    # Check ALL N=10 trees' chi_W and E_10 specifically
    e10_rec = next(t for t in all_tree_analyses if t["name"] == "E_10")
    e9_rec = next(t for t in all_tree_analyses if t["name"] == "tilde_E_8(E_9)")
    print("\n  [E_9 & E_10 exact checks]:")
    print("    E_9: det=", e9_rec["det"], "sig=", e9_rec["sig"], "chi_W=", e9_rec["chi_W"], "charpoly=", e9_rec["charpoly"])
    print("    E_10: det=", e10_rec["det"], "sig=", e10_rec["sig"], "chi_W=", e10_rec["chi_W"],
          "arf=", e10_rec["f2"]["arf"], "charpoly=", e10_rec["charpoly"], "cofactor=", e10_rec["cofactor"],
          "stretch=", f"{e10_rec['max_stretch_approx']:.12f}")

    # Part 3: Binary codes n = 1..8 -> H_8 -> E_8
    code_summary, type2_n8, single_s8_orbit, aut_h8 = enumerate_self_dual_binary_codes()
    print("\n[Part 3] Self-dual binary linear codes n=1..8:")
    for n in range(1, 9):
        print(f"  n={n}: {code_summary[n]}")
    print(f"  n=8 Type II S_8 single orbit? {single_s8_orbit}, |Aut(H_8)| = {aut_h8} (8!/|Aut| = {40320 // aut_h8})")

    h8_bridge = verify_hamming_to_e8_and_weil16(type2_n8)
    print("  H_8 -> L(H_8) -> E_8 exact verification:")
    print("    H_8 weights:", h8_bridge["H8_weights"])
    print("    L(H_8) roots:", h8_bridge["roots_L_count"], "(16 + 224), det =", h8_bridge["det_L_basis"])
    print("    Matched Bourbaki e8.CARTAN:", h8_bridge["exact_Bourbaki_E8_Cartan_matched"])
    print("    16 + 224 in D_8 + S^+ (112 + 128):", h8_bridge["16_plus_224_image_in_D8_plus_S+"])
    print("    L/2L structure:", h8_bridge["mod_2L_structure"])

    elapsed = time.time() - t0
    print(f"\nCompleted in {elapsed:.3f}s")

    out = {
        "meta": {"trial": 10, "run": 1582, "elapsed_sec": round(elapsed, 3)},
        "part1_audit": p1,
        "part2_census": {
            "tree_counts_N1_11": tree_counts,
            "connected_graph_counts_N1_7": conn_counts,
            "cycle_obstruction_N1_7": {
                "cycle_graphs": cycle_graphs,
                "pos_def": cycle_posdef,
                "affine_cycles": cycle_affine,
            },
            "N11_unimodular_trees": n11_unimod,
            "summary_N1_10": census,
            "unimodular_trees_N1_10": [t for t in all_tree_analyses if t["abs_det_1"]],
            "lorentzian_trees_top15_smallest_stretch": lor_trees_sorted[:15],
            "ade_trees_and_closure": closure_res,
            "all_trees_N1_10": all_tree_analyses,
        },
        "part3_binary_coding_route": {
            "self_dual_codes_N1_8": code_summary,
            "n8_type2_single_S8_orbit": single_s8_orbit,
            "aut_H8_size": aut_h8,
            "H8_to_E8_bridge": h8_bridge,
        },
    }
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)
    print("Saved <local-path>")


if __name__ == "__main__":
    main()
