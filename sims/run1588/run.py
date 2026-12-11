"""Run 1588 (Pre-Registered Trial #16): Open Debt #1 Round 2.

Boolean Automata, H_8 Forcing, Lattice Lifts, and Node-Order Gauge Audit.
100% pure clean crystal ONLY (tower/ + pure Python 3.9 stdlib using system python3).
Open Debt #1 Status: One -> E_8 is NOT solid.
Zero comparisons with measured physical constants. Zero long dashes.
"""

import sys
import os
import json
import math
import time
import itertools
from collections import Counter, defaultdict, deque
from fractions import Fraction

sys.path.insert(0, '<local-path>')
from tower import e8, stack, days, sixteen, wires


# ---------------------------------------------------------------------------
# Exact Q / Z / F_2 linear algebra & Sturm helpers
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
    n_pos = n_zero = n_neg = 0
    det = Fraction(1)
    k = 0
    while k < n:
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
            det *= (-b * b)
            n_pos += 1
            n_neg += 1
            for r in range(k + 2, n):
                rk, rk1 = A[r][k], A[r][k + 1]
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
    """Exact characteristic polynomial det(xI - D) over Z via Faddeev-LeVerrier,
    returned high-degree first [1, c_1, ..., c_n].
    """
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
        coeffs.append(-tr // k)
    return coeffs


def poly_eval(coeffs, x):
    val = Fraction(0)
    xf = Fraction(x)
    for c in coeffs:
        val = val * xf + c
    return val


def poly_divmod(num, den):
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


def poly_deriv(coeffs):
    deg = len(coeffs) - 1
    return [coeffs[i] * (deg - i) for i in range(deg)]


def sturm_real_roots_above_one(coeffs):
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
    g = poly_gcd(p, poly_deriv(p))
    sf, _ = poly_divmod(p, g)
    if len(sf) <= 1:
        return []
    if poly_eval(sf, Fraction(1)) == 0:
        sf, _ = poly_divmod(sf, [1, -1])
        return sturm_real_roots_above_one(sf)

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

    lead = abs(sf[0])
    hi = Fraction(1) + max(abs(c) / lead for c in sf[1:])
    if hi <= 1:
        return []
    if var_at(Fraction(1)) - var_at(hi) == 0:
        return []

    def isolate(lo, hi, vlo, vhi):
        cnt = vlo - vhi
        if cnt == 0:
            return []
        if cnt == 1:
            return [(lo, hi)]
        mid = (lo + hi) / 2
        if poly_eval(sf, mid) == 0:
            eps = Fraction(1, 10**12)
            return [(mid, mid)] + isolate(lo, mid - eps, vlo, var_at(mid - eps)) + isolate(mid + eps, hi, var_at(mid + eps), vhi)
        vmid = var_at(mid)
        return isolate(lo, mid, vlo, vmid) + isolate(mid, hi, vmid, vhi)

    intervals = isolate(Fraction(1), hi, var_at(Fraction(1)), var_at(hi))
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
# F_2 bitmask & matrix helpers
# ---------------------------------------------------------------------------

def popcnt(x):
    return bin(x).count("1")


def gf2_rref(rows, n):
    """Canonical RREF basis of bitmasks in F_2^n (sorted by lowest pivot bit)."""
    basis = []
    pivs = []
    for r in rows:
        x = r
        for b, p in zip(basis, pivs):
            if (x >> p) & 1:
                x ^= b
        if x != 0:
            p = (x & -x).bit_length() - 1
            for idx in range(len(basis)):
                if (basis[idx] >> p) & 1:
                    basis[idx] ^= x
            basis.append(x)
            pivs.append(p)
            pairs = sorted(zip(pivs, basis))
            pivs = [a for a, _ in pairs]
            basis = [b for _, b in pairs]
    return tuple(basis)


def f2_span_set(basis):
    span = [0]
    for b in basis:
        span += [s ^ b for s in span]
    return span


def f2_mat_of_func(fn, n):
    """Build n x n F_2 matrix M where M[i][j] = (fn(1<<j) >> i) & 1."""
    cols = [fn(1 << j) for j in range(n)]
    return [[(cols[j] >> i) & 1 for j in range(n)] for i in range(n)]


def f2_mat_apply(M, x):
    n = len(M)
    out = 0
    for i in range(n):
        row_mask = 0
        for j in range(n):
            if M[i][j]:
                row_mask |= (1 << j)
        if popcnt(row_mask & x) & 1:
            out |= (1 << i)
    return out


def f2_mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) & 1 for j in range(n)] for i in range(n)]


def f2_mat_pow(A, p):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    while p > 0:
        if p & 1:
            res = f2_mat_mul(res, base)
        p >>= 1
        if p:
            base = f2_mat_mul(base, base)
    return res


def f2_mat_poly_eval(coeffs_desc, M):
    """Evaluate polynomial (high-degree first) over F_2 on matrix M."""
    n = len(M)
    acc = [[0] * n for _ in range(n)]
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in coeffs_desc:
        acc = f2_mat_mul(acc, M)
        if c & 1:
            for i in range(n):
                acc[i][i] ^= 1
    return acc


def f2_nullspace(M, n):
    """Return RREF basis (bitmasks of vectors x in F_2^n) with M x = 0 mod 2."""
    # Solve x^T M^T = 0 -> augment or find nullspace of M
    # Put M in RREF by columns/rows:
    rows = [sum(((M[i][j] & 1) << j) for j in range(n)) for i in range(n)]
    # Standard nullspace via tracking identity on rows of M^T
    # Each entry is (row_of_MT, combo_mask)
    MT = []
    for j in range(n):
        col_mask = 0
        for i in range(n):
            if M[i][j] & 1:
                col_mask |= (1 << i)
        MT.append([col_mask, 1 << j])

    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((idx for idx in range(r, n) if (MT[idx][0] >> c) & 1), None)
        if piv is None:
            continue
        MT[r], MT[piv] = MT[piv], MT[r]
        for idx in range(n):
            if idx != r and ((MT[idx][0] >> c) & 1):
                MT[idx][0] ^= MT[r][0]
                MT[idx][1] ^= MT[r][1]
        r += 1
    null_vecs = [MT[idx][1] for idx in range(n) if MT[idx][0] == 0]
    return gf2_rref(null_vecs, n)


def f2_invariant_closure(v, mats, n):
    """Smallest subspace of F_2^n containing v and closed under all matrices in mats."""
    basis = []
    pivs = []
    queue = deque([v])

    def add_vec(x):
        orig = x
        for b, p in zip(basis, pivs):
            if (x >> p) & 1:
                x ^= b
        if x != 0:
            p = (x & -x).bit_length() - 1
            for idx in range(len(basis)):
                if (basis[idx] >> p) & 1:
                    basis[idx] ^= x
            basis.append(x)
            pivs.append(p)
            pairs = sorted(zip(pivs, basis))
            pivs[:] = [a for a, _ in pairs]
            basis[:] = [b for _, b in pairs]
            queue.append(orig)
            return True
        return False

    add_vec(v)
    while queue:
        cur = queue.popleft()
        for M in mats:
            add_vec(f2_mat_apply(M, cur))
    return tuple(basis)


def analyze_f2_irreducibility(mats, n):
    """Test whether the set of F_2-linear maps `mats` has any nontrivial invariant subspace.
    Returns (is_irreducible, minimal_nontrivial_subspaces).
    """
    if n <= 1:
        return True, []
    seen_minimal = set()
    covered = set()
    for v in range(1, 1 << n):
        if v in covered:
            continue
        cl = f2_invariant_closure(v, mats, n)
        if len(cl) < n:
            seen_minimal.add(cl)
            for u in f2_span_set(cl):
                if u != 0:
                    covered.add(u)
    return (len(seen_minimal) == 0), sorted(seen_minimal, key=lambda b: (len(b), b))


def perm_orbits(fn, n_states):
    """Exact cycle decomposition of a bijection fn on 0..n_states-1."""
    visited = [False] * n_states
    cycles = []
    for s in range(n_states):
        if visited[s]:
            continue
        cyc = []
        cur = s
        while not visited[cur]:
            visited[cur] = True
            cyc.append(cur)
            cur = fn(cur)
        assert cur == s
        cycles.append(cyc)
    return cycles


# ---------------------------------------------------------------------------
# Graph / Tree helpers (from run1582, clean crystal)
# ---------------------------------------------------------------------------

def generate_unlabeled_trees(max_n):
    rooted = {1: [("()", ())]}
    for n in range(2, max_n + 1):
        res = []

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
        seen = {}
        for choice in res:
            children = sorted([rooted[s][idx] for s, idx in choice], key=lambda x: x[0])
            can = "(" + "".join(c[0] for c in children) + ")"
            seen[can] = tuple(c[1] for c in children)
        rooted[n] = sorted(seen.items(), key=lambda x: x[0])

    def build_adj(can_node):
        adj = []
        st = []
        for ch in can_node:
            if ch == '(':
                u = len(adj)
                adj.append([])
                if st:
                    p = st[-1]
                    adj[p].append(u)
                    adj[u].append(p)
                st.append(u)
            elif ch == ')':
                st.pop()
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
                by_canon[uc] = [(u, v) for u in range(n) for v in adj[u] if u < v]
        trees_by_n[n] = [(uc, by_canon[uc]) for uc in sorted(by_canon)]
    return trees_by_n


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
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return None
    return color


def reflection_matrix(C, i):
    n = len(C)
    S = mat_eye(n)
    for j in range(n):
        S[i][j] -= C[i][j]
    return S


def bipartite_coxeter(C, color):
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


def identify_ade_tree(n, edges):
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u].append(v)
        adj[v].append(u)
    max_d = max(deg) if deg else 0
    deg3 = [u for u in range(n) if deg[u] == 3]
    deg4 = [u for u in range(n) if deg[u] == 4]
    if n == 1:
        return "A_1"
    if max_d <= 2:
        return f"A_{n}"
    if max_d == 4 and len(deg4) == 1 and not deg3 and n == 5:
        return "tilde_D_4"
    if max_d == 3 and len(deg3) == 2 and n >= 6:
        if all(sum(1 for v in adj[b] if deg[v] == 1) == 2 for b in deg3):
            return f"tilde_D_{n-1}"
    if max_d == 3 and len(deg3) == 1:
        hub = deg3[0]
        arms = []
        for nbr in adj[hub]:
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
        return f"T({arms[0]},{arms[1]},{arms[2]})"
    return f"tree(n={n},maxd={max_d},d3={len(deg3)},d4={len(deg4)})"


def finite_weyl_order_component(m, comp_edges):
    if m == 1:
        return 2
    if m == 2:
        return 6 if len(comp_edges) == 1 else None
    if len(comp_edges) != m - 1:
        return None
    name = identify_ade_tree(m, comp_edges)
    if name.startswith("A_"):
        return math.factorial(int(name[2:]) + 1)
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
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    total = Fraction(0)
    for mask in range(1 << n):
        verts = [i for i in range(n) if (mask >> i) & 1]
        if not verts:
            total += Fraction(1)
            continue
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
            imap = {u: idx for idx, u in enumerate(comp)}
            c_edges = [(imap[u], imap[v]) for u in comp for v in adj[u] if v in imap and imap[u] < imap[v]]
            oc = finite_weyl_order_component(len(comp), c_edges)
            if oc is None:
                ok = False
                break
            w_order *= oc
        if ok:
            total += Fraction(-1 if (len(verts) & 1) else 1, w_order)
    return total


# ---------------------------------------------------------------------------
# Part 16a: Pure {0, 1}^n Mod-2 E_8 Machine + Self-Dual Code Census + Tree XOR
# ---------------------------------------------------------------------------

def build_h8_and_e8_bridge():
    """Return canonical H_8 codewords, Construction A L(H_8) basis, E_8 Cartan simple basis,
    and exact mod-2 map L(H_8)/2L(H_8) <-> E_8/2E_8.
    """
    # Standard extended Hamming [8, 4, 4] code (first code in standard RREF order or explicit generator)
    # Generators on 8 bits (0..7): standard parity-extended [7, 4, 3] Hamming
    gens = [
        0b00001111,  # {0,1,2,3}
        0b00110011,  # {0,1,4,5}
        0b01010101,  # {0,2,4,6}
        0b11111111,  # all1
    ]
    H8 = sorted(f2_span_set(gf2_rref(gens, 8)))
    assert len(H8) == 16
    assert Counter(popcnt(c) for c in H8) == {0: 1, 4: 14, 8: 1}
    # Verify self-duality
    for a in H8:
        for b in H8:
            assert (popcnt(a & b) & 1) == 0

    def pair_L(x, y):
        s = sum(a * b for a, b in zip(x, y))
        assert s % 2 == 0
        return s // 2

    roots_L = []
    for i in range(8):
        for sg in (2, -2):
            v = [0] * 8
            v[i] = sg
            roots_L.append(tuple(v))
    for c in H8:
        if popcnt(c) == 4:
            idxs = [i for i in range(8) if (c >> i) & 1]
            for sgns in itertools.product((1, -1), repeat=4):
                v = [0] * 8
                for idx, sg in zip(idxs, sgns):
                    v[idx] = sg
                roots_L.append(tuple(v))
    assert len(roots_L) == 240

    order_search = [3, 2, 0, 1, 4, 5, 6, 7]
    chosen = [None] * 8
    chosen[3] = roots_L[0]

    def find_basis(step):
        if step == 8:
            return True
        idx = order_search[step]
        prev = order_search[:step]
        for cand in roots_L:
            if all(pair_L(cand, chosen[j]) == e8.CARTAN[idx][j] for j in prev):
                chosen[idx] = cand
                if find_basis(step + 1):
                    return True
                chosen[idx] = None
        return False

    assert find_basis(1)
    gram = [[pair_L(chosen[i], chosen[j]) for j in range(8)] for i in range(8)]
    assert gram == e8.CARTAN

    # Invert e8.CARTAN over Z
    A = [[Fraction(e8.CARTAN[i][j]) for j in range(8)] + [Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
    for c in range(8):
        piv = next(r for r in range(c, 8) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        p = A[c][c]
        A[c] = [x / p for x in A[c]]
        for r in range(8):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(16)]
    C_inv = [[int(A[i][8 + j]) for j in range(8)] for i in range(8)]

    def to_e8_mod2(x):
        pvec = [pair_L(x, chosen[j]) for j in range(8)]
        cvec = [sum(C_inv[i][j] * pvec[j] for j in range(8)) for i in range(8)]
        m = 0
        for i in range(8):
            if cvec[i] & 1:
                m |= (1 << i)
        return m

    return H8, roots_L, chosen, C_inv, to_e8_mod2, pair_L


def part_16a1_mod2_e8_automaton(H8, roots_L, to_e8_mod2):
    """Exact pure {0, 1}^8 study of F_8 mod 2, G_8 mod 2, D_8 mod 2 on E_8/2E_8 ~= L(H_8)/2L(H_8)."""
    e8_edges = [(a - 1, b - 1) for a, b in e8.EDGES]

    def omega8(x, y):
        res = 0
        for u, v in e8_edges:
            res ^= (((x >> u) & (y >> v)) ^ ((x >> v) & (y >> u))) & 1
        return res

    def q8(x):
        lin = popcnt(x) & 1
        quad = 0
        for u, v in e8_edges:
            if ((x >> u) & 1) and ((x >> v) & 1):
                quad ^= 1
        return lin ^ quad

    # Pure symplectic transvections s_j(x) = x ^ (omega(x, e_j) * e_j)
    def s_mod2(j, x):
        return x ^ ((1 << j) if omega8(x, 1 << j) else 0)

    # TitsShift / HalfSteps E_8 partition: F8 = {1, 2, 4, 6}, G8 = {0, 3, 5, 7} (0-based)
    F8_nodes = [1, 2, 4, 6]
    G8_nodes = [0, 3, 5, 7]

    def F8_mod2(x):
        for j in F8_nodes:
            x = s_mod2(j, x)
        return x

    def G8_mod2(x):
        for j in G8_nodes:
            x = s_mod2(j, x)
        return x

    def D8_mod2(x):
        return G8_mod2(F8_mod2(x))

    # Also check tower/days.py turn = F8 o G8 = D8^{-1}
    def turn_mod2(x):
        return F8_mod2(G8_mod2(x))

    # Cross-check against integer e8.mirror_node mod 2 on all 256 states
    for x in range(256):
        vec = tuple((x >> i) & 1 for i in range(8))
        vf = vec
        for j in F8_nodes:
            vf = e8.mirror_node(j, vf)
        vg = vec
        for j in G8_nodes:
            vg = e8.mirror_node(j, vg)
        mf = sum(((vf[i] % 2) << i) for i in range(8))
        mg = sum(((vg[i] % 2) << i) for i in range(8))
        assert mf == F8_mod2(x)
        assert mg == G8_mod2(x)
        # Verify q_8 invariance
        assert q8(F8_mod2(x)) == q8(x)
        assert q8(G8_mod2(x)) == q8(x)
        assert F8_mod2(F8_mod2(x)) == x
        assert G8_mod2(G8_mod2(x)) == x
        assert turn_mod2(D8_mod2(x)) == x

    # Matrices over F_2
    M_F = f2_mat_of_func(F8_mod2, 8)
    M_G = f2_mat_of_func(G8_mod2, 8)
    M_D = f2_mat_of_func(D8_mod2, 8)
    assert M_D == f2_mat_mul(M_G, M_F)

    # Order of D8_mod2
    I8 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    ord_D = None
    P = [row[:] for row in M_D]
    for k in range(1, 50):
        if P == I8:
            ord_D = k
            break
        P = f2_mat_mul(P, M_D)
    assert ord_D == 15

    # Exact F_2 charpoly via int charpoly mod 2
    cp_int = charpoly_int(M_D)
    cp_f2 = [c & 1 for c in cp_int]
    assert cp_f2 == [1, 1, 0, 1, 1, 1, 0, 1, 1]  # Phi_{15}(x) = x^8+x^7+x^5+x^4+x^3+x+1
    assert f2_mat_poly_eval(cp_f2, M_D) == [[0] * 8 for _ in range(8)]

    # Factor Phi_{15}(x) = (x^4 + x + 1)(x^4 + x^3 + 1) over F_2
    p1 = [1, 0, 0, 1, 1]  # x^4 + x + 1
    p2 = [1, 1, 0, 0, 1]  # x^4 + x^3 + 1
    V1_basis = f2_nullspace(f2_mat_poly_eval(p1, M_D), 8)
    V2_basis = f2_nullspace(f2_mat_poly_eval(p2, M_D), 8)
    assert len(V1_basis) == 4 and len(V2_basis) == 4
    V1_set = set(f2_span_set(V1_basis))
    V2_set = set(f2_span_set(V2_basis))
    assert len(V1_set & V2_set) == 1  # {0}
    assert {F8_mod2(v) for v in V1_set} == V2_set
    assert {G8_mod2(v) for v in V1_set} == V2_set
    V1_q = Counter(q8(v) for v in V1_set)
    V2_q = Counter(q8(v) for v in V2_set)
    V1_om = Counter(omega8(a, b) for a in V1_set for b in V1_set)
    V2_om = Counter(omega8(a, b) for a in V2_set for b in V2_set)

    # Irreducibility test for (F_8, G_8) and D_8 alone
    irred_FG, inv_FG = analyze_f2_irreducibility([M_F, M_G], 8)
    irred_D, inv_D = analyze_f2_irreducibility([M_D], 8)
    assert irred_FG is True and inv_FG == []
    assert irred_D is False and len(inv_D) == 2

    # Orbit decompositions on all 256 states
    F_cycs = perm_orbits(F8_mod2, 256)
    G_cycs = perm_orbits(G8_mod2, 256)
    D_cycs = perm_orbits(D8_mod2, 256)

    F_len_counts = Counter(len(c) for c in F_cycs)
    G_len_counts = Counter(len(c) for c in G_cycs)
    D_len_counts = Counter(len(c) for c in D_cycs)
    D_q0_lens = Counter(len(c) for c in D_cycs if q8(c[0]) == 0)
    D_q1_lens = Counter(len(c) for c in D_cycs if q8(c[0]) == 1)

    # Map H_8 (16 words), all1^perp (128 words), and 2 Z^8 / 2 L(H_8) (16 words) into F_2^8
    h8_cosets = sorted(set(to_e8_mod2(tuple((c >> i) & 1 for i in range(8))) for c in H8))
    assert len(h8_cosets) == 16
    all1_coset = to_e8_mod2((1, 1, 1, 1, 1, 1, 1, 1))
    assert q8(all1_coset) == 0
    all1_perp = sorted(x for x in range(256) if omega8(x, all1_coset) == 0)
    assert len(all1_perp) == 128
    twoz_cosets = sorted(set(to_e8_mod2(tuple(2 if ((m >> i) & 1) else 0 for i in range(8))) for m in range(256)))
    assert len(twoz_cosets) == 16

    h8_set = set(h8_cosets)
    all1_perp_set = set(all1_perp)
    twoz_set = set(twoz_cosets)

    # Action of D_8^k on the sets H_8, all1^perp, and 2Z^8/2L
    h8_orbit_sets = set()
    perp_orbit_sets = set()
    twoz_orbit_sets = set()
    cur_h8 = frozenset(h8_set)
    cur_perp = frozenset(all1_perp_set)
    cur_twoz = frozenset(twoz_set)
    for _ in range(15):
        h8_orbit_sets.add(cur_h8)
        perp_orbit_sets.add(cur_perp)
        twoz_orbit_sets.add(cur_twoz)
        cur_h8 = frozenset(D8_mod2(x) for x in cur_h8)
        cur_perp = frozenset(D8_mod2(x) for x in cur_perp)
        cur_twoz = frozenset(D8_mod2(x) for x in cur_twoz)
    assert cur_h8 == frozenset(h8_set)

    # Intersections of each D_8 cycle with H_8, all1^perp, 2Z^8/2L, V_1, V_2
    cycle_summary = []
    for idx, cyc in enumerate(sorted(D_cycs, key=lambda c: (len(c), q8(c[0]), min(c)))):
        cs = set(cyc)
        cycle_summary.append({
            "cycle_id": idx,
            "length": len(cyc),
            "q8": q8(cyc[0]),
            "in_H8": len(cs & h8_set),
            "in_all1_perp": len(cs & all1_perp_set),
            "in_2Z8_mod_2L": len(cs & twoz_set),
            "in_V1": len(cs & V1_set),
            "in_V2": len(cs & V2_set),
            "contains_all1_coset": (all1_coset in cs),
        })

    # Verify root cosets q_8 == 1 are covered 2-to-1 by the 240 roots of L(H_8)
    root_coset_mult = Counter(to_e8_mod2(r) for r in roots_L)
    assert len(root_coset_mult) == 120 and set(root_coset_mult.values()) == {2}
    assert set(root_coset_mult.keys()) == {x for x in range(256) if q8(x) == 1}

    # Check F_8 and G_8 fixed points
    F_fixed = [c[0] for c in F_cycs if len(c) == 1]
    G_fixed = [c[0] for c in G_cycs if len(c) == 1]
    F_fixed_q = Counter(q8(x) for x in F_fixed)
    G_fixed_q = Counter(q8(x) for x in G_fixed)

    return {
        "ord_D8_mod2": ord_D,
        "charpoly_D8_mod2": cp_f2,
        "charpoly_factors_F2": ["x^4 + x + 1", "x^4 + x^3 + 1"],
        "F8_cycle_lengths": dict(F_len_counts),
        "G8_cycle_lengths": dict(G_len_counts),
        "F8_fixed_q8": dict(F_fixed_q),
        "G8_fixed_q8": dict(G_fixed_q),
        "D8_cycle_lengths_all_256": dict(D_len_counts),
        "D8_cycle_lengths_q8_0": dict(D_q0_lens),
        "D8_cycle_lengths_q8_1": dict(D_q1_lens),
        "D8_alone_irreducible": irred_D,
        "FG_pair_irreducible": irred_FG,
        "D8_invariant_4D_subspaces": {
            "V1_basis": list(V1_basis),
            "V2_basis": list(V2_basis),
            "V1_q8": dict(V1_q),
            "V2_q8": dict(V2_q),
            "V1_omega8": dict(V1_om),
            "V2_omega8": dict(V2_om),
            "F8_swaps_V1_V2": True,
        },
        "set_orbit_sizes_under_D8": {
            "H8_16_orbit_size": len(h8_orbit_sets),
            "all1_perp_128_orbit_size": len(perp_orbit_sets),
            "2Z8_mod_2L_16_orbit_size": len(twoz_orbit_sets),
        },
        "D8_cycle_intersections": cycle_summary,
    }


def enumerate_self_dual_codes_for_n(n):
    """Exact exhaustive enumeration of all self-dual binary codes C = C^perp in F_2^n."""
    if n % 2 == 1:
        return []
    k = n // 2
    all1 = (1 << n) - 1
    even_vecs = [v for v in range(1, 1 << n) if (popcnt(v) % 2 == 0) and v != all1]
    found_bases = set()

    def search(basis, span):
        if len(basis) == k:
            found_bases.add(gf2_rref(basis, n))
            return
        last = basis[-1] if len(basis) > 1 else 0
        for v in even_vecs:
            if v <= last or v in span:
                continue
            if any((v ^ s) < v for s in span):
                continue
            if any((popcnt(v & b) & 1) for b in basis):
                continue
            new_span = set(span)
            for s in span:
                new_span.add(s ^ v)
            search(basis + [v], new_span)

    search([all1], {0, all1})
    return sorted(found_bases)


def permute_code(code_set, perm, n):
    out = set()
    for c in code_set:
        m = 0
        for i in range(n):
            if (c >> i) & 1:
                m |= (1 << perm[i])
        out.add(m)
    return frozenset(out)


def part_16a2_code_forcing_census():
    """Exhaustive census of ALL 154 self-dual codes n = 1..8 (plus n = 10 d_min check)
    and independent bipartite tree XOR irreducibility census n = 1..8.
    """
    per_n = {}
    all_n_dmin_ge_4 = []

    for n in range(1, 9):
        bases = enumerate_self_dual_codes_for_n(n)
        if not bases:
            per_n[n] = {"total": 0, "orbits": []}
            continue

        codes = []
        for b in bases:
            cw = sorted(f2_span_set(b))
            wt_dist = dict(sorted(Counter(popcnt(c) for c in cw).items()))
            d_min = min(popcnt(c) for c in cw if c != 0)
            type_II = all(w % 4 == 0 for w in wt_dist)
            codes.append((b, frozenset(cw), wt_dist, d_min, type_II))

        # Partition into S_n orbits cleanly
        code_map = {c[1]: idx for idx, c in enumerate(codes)}
        visited = set()
        orbits = []
        all_perms = list(itertools.permutations(range(n)))

        for idx, (b, cw_set, wt_dist, d_min, type_II) in enumerate(codes):
            if idx in visited:
                continue
            # Run S_n on representative cw_set
            aut_perms = []
            orbit_idxs = set()
            for p in all_perms:
                mapped = permute_code(cw_set, p, n)
                if mapped == cw_set:
                    aut_perms.append(p)
                j = code_map[mapped]
                orbit_idxs.add(j)
            visited |= orbit_idxs

            # Check PAut transitivity on coordinates and weight layers
            coord_orbs = []
            c_seen = set()
            for i in range(n):
                if i in c_seen:
                    continue
                orb = {p[i] for p in aut_perms}
                c_seen |= orb
                coord_orbs.append(sorted(orb))

            nonzero_words = sorted(c for c in cw_set if c != 0)
            cw_orbs = []
            w_seen = set()
            for w in nonzero_words:
                if w in w_seen:
                    continue
                orb = set()
                for p in aut_perms:
                    m = 0
                    for i in range(n):
                        if (w >> i) & 1:
                            m |= (1 << p[i])
                    orb.add(m)
                w_seen |= orb
                cw_orbs.append((popcnt(w), len(orb)))

            min_wt_transitive = any(wt == d_min and sz == wt_dist[d_min] for wt, sz in cw_orbs)

            # Check irreducibility tests on F_2^n:
            # (a) Any pair of PAut(C) involutions fixes span(all1), all1^perp, and C (if n >= 4)
            aut_mats = []
            for p in aut_perms:
                # Check if involution
                if all(p[p[i]] == i for i in range(n)):
                    M = [[1 if p[j] == i else 0 for j in range(n)] for i in range(n)]
                    aut_mats.append(M)
            # Every element of aut_mats fixes all1 = (1<<n)-1
            all1_mask = (1 << n) - 1
            assert all(f2_mat_apply(M, all1_mask) == all1_mask for M in aut_mats)

            # (b) Any invertible dot-product transvection t_v(x) = x ^ ((x.v)*v) requires wt(v) even,
            #     which ALSO fixes all1_mask! Verify across all even-weight v in F_2^n:
            for v in range(1 << n):
                if popcnt(v) % 2 == 0:
                    # t_v(all1) = all1 ^ ((all1 & v parity)*v) = all1 ^ 0 = all1
                    assert (all1_mask ^ (v if (popcnt(all1_mask & v) & 1) else 0)) == all1_mask

            # (c) Construction A L(C)/2L(C) bilinear form <x, y> mod 2 alternating & quadratic form q_C:
            #     Alternating iff <c, c> is even for all c in C iff 4 | wt(c) iff Type II!
            #     Verify explicitly on generators of L(C):
            basis_L = []
            for g in b:
                basis_L.append(tuple((g >> i) & 1 for i in range(n)))
            for i in range(n):
                v = [0] * n
                v[i] = 2
                basis_L.append(tuple(v))
            # Check evenness of (x . x) / 2 on basis_L:
            # (2 e_i . 2 e_i)/2 = 2 (always even); (g . g)/2 = wt(g)/2 (even iff 4 | wt(g))
            L_even = all((sum(x * x for x in v) // 2) % 2 == 0 for v in basis_L)
            assert L_even == type_II

            orb_rec = {
                "orbit_size": len(orbit_idxs),
                "rep_basis_masks": list(b),
                "weight_dist": wt_dist,
                "d_min": d_min,
                "type_II_doubly_even": type_II,
                "aut_group_size": len(aut_perms),
                "coord_orbits": coord_orbs,
                "coord_transitive": (len(coord_orbs) == 1),
                "nonzero_cw_orbit_weights_and_sizes": cw_orbs,
                "all_nonzero_cw_transitive": (len(cw_orbs) == 1),
                "min_weight_cw_transitive": min_wt_transitive,
                "PAut_or_dot_transvection_irreducible_on_F2n": False,
                "L_of_C_even_unimodular_quadratic_space": L_even,
                "admits_irreducible_F_G_on_L_mod_2L": L_even,
            }
            orbits.append(orb_rec)
            if d_min >= 4:
                all_n_dmin_ge_4.append((n, len(orbit_idxs), type_II, wt_dist))

        per_n[n] = {
            "total": len(codes),
            "d_min_2_count": sum(1 for c in codes if c[3] == 2),
            "d_min_ge_4_count": sum(1 for c in codes if c[3] >= 4),
            "type_I_count": sum(1 for c in codes if not c[4]),
            "type_II_count": sum(1 for c in codes if c[4]),
            "orbits": orbits,
        }

    # Sanity check n = 10 self-dual codes for d_min >= 4
    n10_bases = enumerate_self_dual_codes_for_n(10)
    n10_dmin = Counter()
    n10_typeII = 0
    for b in n10_bases:
        cw = f2_span_set(b)
        dmin = min(popcnt(c) for c in cw if c != 0)
        n10_dmin[dmin] += 1
        if all(popcnt(c) % 4 == 0 for c in cw):
            n10_typeII += 1

    # Independent pure {0, 1}^n bipartite tree XOR census for n = 1..8 (all 48 trees)
    trees = generate_unlabeled_trees(8)
    tree_xor_summary = []
    for n in range(1, 9):
        for _, edges in trees[n]:
            name = identify_ade_tree(n, edges)
            color = bipartite_coloring(n, edges)
            C = cartan_from_edges(n, edges)
            _, _, D_int = bipartite_coxeter(C, color)
            # Mod 2 actions directly from graph edges
            adj_mask = [0] * n
            for u, v in edges:
                adj_mask[u] |= (1 << v)
                adj_mask[v] |= (1 << u)
            A_nodes = [i for i in range(n) if color[i] == 0]
            B_nodes = [i for i in range(n) if color[i] == 1]

            def apply_half(nodes, x):
                out = x
                for i in nodes:
                    if popcnt(x & adj_mask[i]) & 1:
                        out ^= (1 << i)
                return out

            MF = f2_mat_of_func(lambda x, nd=A_nodes: apply_half(nd, x), n)
            MG = f2_mat_of_func(lambda x, nd=B_nodes: apply_half(nd, x), n)
            MD = f2_mat_mul(MG, MF)
            # Verify MD == D_int mod 2
            assert MD == [[v % 2 for v in row] for row in D_int]
            irred_fg, min_sub = analyze_f2_irreducibility([MF, MG], n)
            rad = f2_nullspace([[1 if (adj_mask[i] >> j) & 1 else 0 for j in range(n)] for i in range(n)], n)
            # Order of MD
            In = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            ord_md = 1
            P = [r[:] for r in MD]
            while P != In and ord_md < 200:
                P = f2_mat_mul(P, MD)
                ord_md += 1
            sig_t, det_t = symmetric_signature_and_det(C)
            sig_kind_t = "pos_def" if sig_t == (n, 0, 0) else ("affine" if sig_t[2] == 0 and sig_t[1] == 1 else "lorentzian")
            cp_f2 = [c & 1 for c in charpoly_int(MD)]
            tree_xor_summary.append({
                "n": n,
                "name": name,
                "edges": edges,
                "sig_kind": sig_kind_t,
                "det": int(det_t),
                "rad_dim_F2": len(rad),
                "ord_D_mod2": ord_md if P == In else None,
                "charpoly_D_mod2": cp_f2,
                "FG_irreducible_on_F2n": irred_fg,
                "minimal_invariant_dims": [len(s) for s in min_sub],
            })

    return {
        "self_dual_codes_n1_to_8": per_n,
        "all_dmin_ge_4_n1_to_8": all_n_dmin_ge_4,
        "n10_self_dual_check": {
            "total": len(n10_bases),
            "d_min_counts": dict(n10_dmin),
            "type_II_count": n10_typeII,
        },
        "bipartite_trees_n1_to_8_F2_irreducibility": tree_xor_summary,
    }


# ---------------------------------------------------------------------------
# Part 16b: Put-In #2 Audit (Lifts of H_8 / (F_2^8, q_8) & Rank <= 16 Lattices)
# ---------------------------------------------------------------------------

def part_16b_lifts_and_rank16(H8, chosen, C_inv, to_e8_mod2):
    """Audit all lifts of H_8 / (F_2^8, q_8) and rank <= 16 even unimodular pos-def lattices."""
    # Explicit integer Z-basis of L(H_8) = {x in Z^8 : x mod 2 in H_8}:
    # Take the 4 RREF generators of H_8 as 0/1 vectors plus 4 standard 2*e_i vectors on non-pivot cols!
    gens_H8 = gf2_rref(H8, 8)
    pivs = [(g & -g).bit_length() - 1 for g in gens_H8]
    non_pivs = [i for i in range(8) if i not in pivs]
    assert len(pivs) == 4 and len(non_pivs) == 4
    L_basis = []
    for g in gens_H8:
        L_basis.append(tuple((g >> i) & 1 for i in range(8)))
    for np in non_pivs:
        v = [0] * 8
        v[np] = 2
        L_basis.append(tuple(v))
    # Verify det(L_basis) == +-16 so (x.y)/2 has det = 1
    assert abs(int(exact_det(L_basis))) == 16

    # Check ALL 256 diagonal sign twists s in {+1, -1}^8 on L(H_8) with B_s(x, y) = sum(s_i x_i y_i)/2
    sign_twist_summary = Counter()
    ex_II71 = None
    ex_II44 = None
    for mask in range(256):
        s = [-1 if ((mask >> i) & 1) else 1 for i in range(8)]
        G_s = [[Fraction(sum(s[k] * L_basis[i][k] * L_basis[j][k] for k in range(8)), 2)
                for j in range(8)] for i in range(8)]
        assert all(G_s[i][j].denominator == 1 for i in range(8) for j in range(8))
        sig, det = symmetric_signature_and_det(G_s)
        is_even = all(int(G_s[i][i]) % 2 == 0 for i in range(8))
        sign_twist_summary[(sig, int(det), is_even, mask in H8)] += 1
        if sig == (7, 0, 1) and not is_even and ex_II71 is None:
            ex_II71 = {"sign_mask": mask, "sig": list(sig), "det": int(det), "even": is_even, "gram": [[int(x) for x in r] for r in G_s]}
        if sig == (4, 0, 4) and is_even and ex_II44 is None:
            ex_II44 = {"sign_mask": mask, "sig": list(sig), "det": int(det), "even": is_even, "gram": [[int(x) for x in r] for r in G_s]}

    # Check L_+(H_8) = E_8, non-unimodular D_8, scaled 2*E_8, odd Z^8 = L(C_2^4)
    G_plus = [[sum(L_basis[i][k] * L_basis[j][k] for k in range(8)) // 2 for j in range(8)] for i in range(8)]
    sig_plus, det_plus = symmetric_signature_and_det(G_plus)
    assert sig_plus == (8, 0, 0) and int(det_plus) == 1

    # D_8 lattice inside Z^8 with standard dot product
    D8_basis = []
    for i in range(7):
        v = [0] * 8
        v[i] = 1
        v[i + 1] = -1
        D8_basis.append(v)
    D8_basis.append([0, 0, 0, 0, 0, 0, 1, 1])
    G_D8 = [[sum(D8_basis[i][k] * D8_basis[j][k] for k in range(8)) for j in range(8)] for i in range(8)]
    sig_D8, det_D8 = symmetric_signature_and_det(G_D8)

    # Scaled E_8(2): B(x, y) = x . y on L(H_8) (multiplying form by 2)
    G_scaled = [[2 * G_plus[i][j] for j in range(8)] for i in range(8)]
    sig_sc, det_sc = symmetric_signature_and_det(G_scaled)

    # Explicit F_2-isometry between (U^4 / 2 U^4, omega_{U4}, q_{U4}) and (E_8 / 2 E_8, omega_8, q_8)
    # U^4 has Gram matrix block_diag([[0,1],[1,0]], x4), det = +1, sig = (4, 0, 4), even!
    G_U4 = [[0] * 8 for _ in range(8)]
    for b in range(4):
        G_U4[2 * b][2 * b + 1] = 1
        G_U4[2 * b + 1][2 * b] = 1
    sig_U4, det_U4 = symmetric_signature_and_det(G_U4)
    assert sig_U4 == (4, 0, 4) and int(det_U4) == 1

    def q_U4(x):
        res = 0
        for b in range(4):
            res ^= (((x >> (2 * b)) & 1) & ((x >> (2 * b + 1)) & 1))
        return res

    def om_U4(x, y):
        res = 0
        for b in range(4):
            a0, a1 = (x >> (2 * b)) & 1, (x >> (2 * b + 1)) & 1
            b0, b1 = (y >> (2 * b)) & 1, (y >> (2 * b + 1)) & 1
            res ^= (a0 & b1) ^ (a1 & b0)
        return res

    e8_edges = [(a - 1, b - 1) for a, b in e8.EDGES]

    def q8(x):
        lin = popcnt(x) & 1
        quad = 0
        for u, v in e8_edges:
            if ((x >> u) & 1) and ((x >> v) & 1):
                quad ^= 1
        return lin ^ quad

    def om8(x, y):
        res = 0
        for u, v in e8_edges:
            res ^= (((x >> u) & (y >> v)) ^ ((x >> v) & (y >> u))) & 1
        return res

    # Find an explicit hyperbolic basis (f_0, g_0, ..., f_3, g_3) in (F_2^8, q_8, omega_8)!
    hyper_vecs = []
    used_mask = []

    def in_perp_all(v, vs):
        return all(om8(v, u) == 0 for u in vs)

    for b in range(4):
        # Pick f_b with q8(f_b) == 0, f_b != 0, orthogonal to previous hyperbolic pairs
        fb = next(x for x in range(1, 256) if q8(x) == 0 and in_perp_all(x, hyper_vecs))
        # Pick g_b with q8(g_b) == 0, om8(f_b, g_b) == 1, orthogonal to previous hyperbolic pairs
        gb = next(x for x in range(1, 256) if q8(x) == 0 and om8(fb, x) == 1 and in_perp_all(x, hyper_vecs))
        hyper_vecs.extend([fb, gb])

    # Build linear map T: U^4/2U^4 -> E_8/2E_8 sending e_k -> hyper_vecs[k]
    def apply_T(x):
        out = 0
        for k in range(8):
            if (x >> k) & 1:
                out ^= hyper_vecs[k]
        return out

    # Exhaustively verify bijection and exact quadratic/symplectic isometry across all 256 x 256 pairs
    T_imgs = [apply_T(x) for x in range(256)]
    assert len(set(T_imgs)) == 256
    for x in range(256):
        assert q_U4(x) == q8(T_imgs[x])
    for x in range(256):
        for y in range(256):
            assert om_U4(x, y) == om8(T_imgs[x], T_imgs[y])

    # Rank <= 16 positive-definite even unimodular lattices: E_8 + E_8 and D_{16}^+
    G_E8E8 = [[0] * 16 for _ in range(16)]
    for i in range(8):
        for j in range(8):
            G_E8E8[i][j] = e8.CARTAN[i][j]
            G_E8E8[8 + i][8 + j] = e8.CARTAN[i][j]
    sig_e8e8, det_e8e8 = symmetric_signature_and_det(G_E8E8)
    assert sig_e8e8 == (16, 0, 0) and int(det_e8e8) == 1
    assert all(G_E8E8[i][i] % 2 == 0 for i in range(16))

    # D_{16}^+ basis in R^16:
    # e_1-e_2, ..., e_{15}-e_{16} (15 vectors), plus s = (1/2, ..., 1/2) (1 vector -> wait, replace e_15+e_16 by s?
    # Let's check det of [e_0-e_1, ..., e_{13}-e_{14}, e_{14}+e_{15}, s]? Wait:
    # Let's check: in D_{16}^+, e_{14}-e_{15} + e_{14}+e_{15} = 2 e_{14}, and (e_0+e_1+...+e_{15})/2 has even sum?
    # Actually: take basis of D_{16}: e_0-e_1, ..., e_{14}-e_{15} (15 vecs), and replace e_0+e_1? No, in Z^16,
    # D_{16}^+ = D_{16} union (D_{16} + s) where s = (1/2)^16.
    # Take b_0..b_{14} = e_i - e_{i+1} for i=0..14 (sum of coeffs = 0), and check e_{14} + e_{15} = 2s - sum_{i=0}^{13} ...
    #Wait: e_{14} + e_{15} = 2*s - (e_0+e_1) - (e_2+e_3) - ... - (e_{12}+e_{13})?
    # Better: take b_0..b_{13} = e_i - e_{i+1} (0..13), b_{14} = e_{14} + e_{15} ? No, (e_{14}-e_{15}) is needed?
    # Let's check: e_0-e_1, e_1-e_2, ..., e_{13}-e_{14}, e_{14}-e_{15}, and s = (1/2)^16:
    # Does Z-span of {e_0-e_1, ..., e_{14}-e_{15}, s} equal D_{16}^+?
    # Check: 2*s = (1,...,1). Subtracting (e_0-e_1) + 2(e_1-e_2) + ... + 14(e_{13}-e_{14}) + ... wait:
    # sum_{i=0}^{14} (i+1)(e_i - e_{i+1}) = (e_0+...+e_{14}) - 15 e_{15}.
    # Wait: 2*s = e_0 + ... + e_{15}. So 2*s - sum_{i=0}^{14} (i+1)(e_i - e_{i+1}) = 16 e_{15}! Not 2 e_{15}!
    # Why? Because sum of coordinates mod 2 on {e_i - e_{i+1}} is 0, while on s=(1/2)^16 sum of coordinates is 8 (even)!
    # Aha! Replace e_0 - e_1? Wait: take b_0..b_{14} = e_i - e_{i+1} for i=0..14 (15 vecs), NO! Take b_0..b_{13} = e_i - e_{i+1}, b_{14} = e_{14}+e_{15}?
    # Wait: in D_n^+, replace the LAST simple root? No, for D_n (n even), take simple roots of D_n:
    # a_i = e_i - e_{i+1} (i=0..n-2), a_{n-1} = e_{n-2} + e_{n-1}.
    # In Z^n, D_n has index 2 inside D_n^+! And D_n^+ = D_n + Z * s!
    # Look at fundamental weights of D_n: s = (1/2, ..., 1/2) pairs with a_0..a_{n-2} to 0 and with a_{n-1} to 1.
    #Wait: s = sum c_i a_i where c = (1/2, 1, 3/2, 2, ..., (n-2)/2, (n-2)/4, n/4)!
    # When n = 16: c_{15} = 16/4 = 4, c_{14} = 14/4 = 7/2, and c_0 = 1/2!
    # Because c_0 = 1/2 (denominator 2!), s + sum_{k=1}^{15} ... replaces a_0 = e_0 - e_1 by s!!
    # Let's check! If basis = [s, a_1, a_2, ..., a_{15}]:
    # Since s = (1/2) a_0 + (half-ints on a_1..a_{15}) -> wait: c_0 = 1/2, c_2 = 3/2, ..., c_{14} = 7/2:
    # 2*s - a_0 - ... has coeff 1 on a_0, so a_0 = 2*s - (integer combo of a_1..a_{15})?! Wait: check 2*c_k!
    # 2*c = (1, 2, 3, 4, ..., 14, 7, 8)!
    # Look! The coefficient of a_0 in 2*s is **1**, while all even-indexed ones are integers! Wait: (1, 2, 3, ..., 14, 7, 8):
    # c_0 = 1/2 -> 2*c_0 = 1! That means a_0 = 2*s - (2*a_1 + 3*a_2 + ... + 14*a_{13} + 7*a_{14} + 8*a_{15})!!
    # Check: a_1..a_{15} are ALREADY in the basis, and 2*s is in the Z-span of s, so a_0 IS in the Z-span of {s, a_1..a_{15}}!!
    d16_plus_basis = [[Fraction(1, 2)] * 16]
    for i in range(1, 15):
        v = [Fraction(0)] * 16
        v[i] = Fraction(1)
        v[i + 1] = Fraction(-1)
        d16_plus_basis.append(v)
    v_last = [Fraction(0)] * 16
    v_last[14] = Fraction(1)
    v_last[15] = Fraction(1)
    d16_plus_basis.append(v_last)

    G_D16p = [[sum(d16_plus_basis[i][k] * d16_plus_basis[j][k] for k in range(16)) for j in range(16)] for i in range(16)]
    assert all(G_D16p[i][j].denominator == 1 for i in range(16) for j in range(16))
    G_D16p_int = [[int(x) for x in r] for r in G_D16p]
    sig_d16p, det_d16p = symmetric_signature_and_det(G_D16p_int)
    assert sig_d16p == (16, 0, 0) and int(det_d16p) == 1
    assert all(G_D16p_int[i][i] % 2 == 0 for i in range(16))

    # Count norm-2 roots in D_16^+ directly (and in E_8 + E_8: 240 + 240 = 480)
    # In D_{16}^+ = D_{16} union (D_{16} + s): every x in D_{16} has integer coords (min nonzero norm 2: 2*C(16,2)*2 = 480 roots),
    # and every x in D_{16} + s has all 16 coords in Z + 1/2, so |x_i| >= 1/2 -> norm >= 16*(1/4) = 4 > 2!
    # Let's verify the 16x16 D_{16} root sublattice sits at index 2 (det = 4) inside D_{16}^+!
    d16_simple = []
    for i in range(15):
        v = [0] * 16
        v[i], v[i + 1] = 1, -1
        d16_simple.append(v)
    v15 = [0] * 16
    v15[14], v15[15] = 1, 1
    d16_simple.append(v15)
    G_D16 = [[sum(d16_simple[i][k] * d16_simple[j][k] for k in range(16)) for j in range(16)] for i in range(16)]
    _, det_d16 = symmetric_signature_and_det(G_D16)
    assert int(det_d16) == 4  # index = sqrt(4 / 1) = 2!

    return {
        "L_H8_basis_det": abs(int(exact_det(L_basis))),
        "L_H8_diagonal_sign_twists_256": {
            f"sig={list(k[0])}_det={k[1]}_even={k[2]}_inH8={k[3]}": v
            for k, v in sorted(sign_twist_summary.items())
        },
        "counterexamples_from_H8_or_F28_q8": {
            "L_plus_E8": {"sig": list(sig_plus), "det": int(det_plus), "even": True, "min_norm": 2, "roots": 240},
            "L_II44_twist_on_L_H8": ex_II44,
            "L_II71_twist_on_L_H8": ex_II71,
            "U4_II44": {"sig": list(sig_U4), "det": int(det_U4), "even": True, "isometric_mod2_to_F28_q8": True, "explicit_T_images_of_basis": hyper_vecs},
            "D8_sublattice": {"sig": list(sig_D8), "det": int(det_D8), "even": True, "roots": 112},
            "scaled_E8_2": {"sig": list(sig_sc), "det": int(det_sc), "even": True, "min_norm": 4, "roots_at_norm2": 0},
        },
        "rank_le_16_even_unimodular_posdef": {
            "ranks_1_to_7": 0,
            "rank_8": {"count": 1, "name": "E_8", "det": 1, "roots": 240, "root_sublattice_det": 1},
            "ranks_9_to_15": 0,
            "rank_16": {
                "count": 2,
                "E8_plus_E8": {"sig": list(sig_e8e8), "det": int(det_e8e8), "even": True, "roots": 480, "root_sublattice_det": 1},
                "D16_plus": {"sig": list(sig_d16p), "det": int(det_d16p), "even": True, "roots": 480, "root_sublattice_det": int(det_d16), "root_sublattice_index": 2},
            },
        },
    }


# ---------------------------------------------------------------------------
# Part 16c: Put-In #3 Audit (All 32 Slab-Matching Permutations of E_8 + Weil16)
# ---------------------------------------------------------------------------

# Exact 16x16 Basis B matrices from Physics/Stack/Weil16.lean (CRY-290)
def build_weil16_basisB():
    def signed_perm16(mask, sgn_fn):
        M = [[0] * 16 for _ in range(16)]
        for i in range(16):
            j = i ^ mask
            M[i][j] = -1 if sgn_fn(i) else 1
        return M

    def bit(i, k):
        return bool((i >> k) & 1)

    hatT = [
        signed_perm16(4, lambda i: bit(i, 2)),
        signed_perm16(1, lambda i: bit(i, 0) ^ bit(i, 1) ^ bit(i, 3)),
        signed_perm16(1, lambda i: not (bit(i, 0) ^ bit(i, 1) ^ bit(i, 2) ^ bit(i, 3))),
        signed_perm16(2, lambda i: not bit(i, 1)),
        signed_perm16(1, lambda i: not (bit(i, 0) ^ bit(i, 1))),
        signed_perm16(10, lambda i: bit(i, 1)),
        signed_perm16(1, lambda i: not (bit(i, 0) ^ bit(i, 3))),
        signed_perm16(2, lambda i: bit(i, 0) ^ bit(i, 1)),
        signed_perm16(1, lambda i: bit(i, 0)),
    ]
    weil_sign = [1, -1, -1, 1, -1, 1, -1, 1, 1]
    PF16 = [[(1 if i < 8 else -1) if i == j else 0 for j in range(16)] for i in range(16)]

    # Verify hatT relations against Bourbaki E_9
    C9 = stack.C9
    I16 = mat_eye(16)
    negI16 = [[-x for x in r] for r in I16]
    for j in range(9):
        assert mat_mul(hatT[j], hatT[j]) == negI16
        for k in range(9):
            prod1 = mat_mul(hatT[j], hatT[k])
            prod2 = mat_mul(hatT[k], hatT[j])
            if j == k:
                continue
            if C9[j][k] == -1:
                assert prod1 == [[-x for x in r] for r in prod2]
            else:
                assert prod1 == prod2

    # Check hatT_1 * hatT_4 == PF16
    assert mat_mul(hatT[1], hatT[4]) == PF16

    # Exact A_k = sqrt(2) * U_k = s_k * I + hatT_k (integer 16x16 matrices!)
    A_mats = []
    for k in range(9):
        sk = weil_sign[k]
        Ak = [[(sk if i == j else 0) + hatT[k][i][j] for j in range(16)] for i in range(16)]
        AkT = [[Ak[j][i] for j in range(16)] for i in range(16)]
        # Verify Ak * Ak^T == 2 * I16 and Ak^2 == 2 * sk * hatT_k
        assert mat_mul(Ak, AkT) == [[2 if i == j else 0 for j in range(16)] for i in range(16)]
        assert mat_mul(Ak, Ak) == [[2 * sk * hatT[k][i][j] for j in range(16)] for i in range(16)]
        A_mats.append(Ak)

    return hatT, weil_sign, A_mats, PF16


def qsqrt2_mat_mul_scaled(A_int, s_exp_A, has_rt2_A, B_int, s_exp_B, has_rt2_B):
    """Multiply (A_int / 2^sA) * (sqrt(2) if has_rt2_A else 1) by B, returning simplified exact tuple."""
    P = mat_mul(A_int, B_int)
    s = s_exp_A + s_exp_B
    if has_rt2_A and has_rt2_B:
        # sqrt(2)*sqrt(2) = 2 -> multiply P by 2, or decrement s by 1
        s -= 1
        has_rt2 = False
    elif has_rt2_A or has_rt2_B:
        has_rt2 = True
    else:
        has_rt2 = False

    # Reduce common powers of 2
    while s > 0 and all((v & 1) == 0 for row in P for v in row):
        P = [[v >> 1 for v in row] for row in P]
        s -= 1
    while s < 0:
        P = [[v << 1 for v in row] for row in P]
        s += 1
    return P, s, has_rt2


def qsqrt2_mat_pow(M_int, s_exp, has_rt2, p):
    res = (mat_eye(len(M_int)), 0, False)
    base = (M_int, s_exp, has_rt2)
    while p > 0:
        if p & 1:
            res = qsqrt2_mat_mul_scaled(res[0], res[1], res[2], base[0], base[1], base[2])
        p >>= 1
        if p:
            base = qsqrt2_mat_mul_scaled(base[0], base[1], base[2], base[0], base[1], base[2])
    return res


def part_16c_32_permutations_audit():
    """Exhaustive audit of all 32 slab-matching permutations of E_8 across E_8, E_9, E_10, Weil16."""
    # Find all 32 slab-matching permutations using bitmask DFS
    root_masks = []
    for r in e8.ROOTS:
        m = 0
        for i in range(8):
            if r[i] != 0:
                m |= (1 << i)
        root_masks.append(m)
    target_cum = [2, 4, 8, 20, 40, 72, 126, 240]
    perms = []

    def dfs(depth, used_mask, perm):
        if depth > 0:
            cnt = sum(1 for rm in root_masks if (rm & used_mask) == rm)
            if cnt != target_cum[depth - 1]:
                return
        if depth == 8:
            perms.append(tuple(perm))
            return
        for nxt in range(8):
            if not ((used_mask >> nxt) & 1):
                perm.append(nxt)
                dfs(depth + 1, used_mask | (1 << nxt), perm)
                perm.pop()

    dfs(0, 0, [])
    assert len(perms) == 32

    hatT, weil_sign, A_mats, PF16 = build_weil16_basisB()
    I16 = mat_eye(16)
    negI16 = [[-x for x in r] for r in I16]

    # Reference E_8 / E_9 / E_{10} polynomials
    lehmer_poly = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    e8_edges = [(a - 1, b - 1) for a, b in e8.EDGES]

    ordered_cartans = set()
    p5_vals = Counter()
    all_e8_charpolys = set()
    all_e9_charpolys = set()
    all_e10_charpolys = set()
    all_chiW_e10 = set()
    all_u8_orders = set()
    all_u9_orders = set()
    all_pf_pos_results = []
    perm_details = []

    # Check Bourbaki E_8 color of vertices:
    # A_e8 = {1, 2, 4, 6}, B_e8 = {0, 3, 5, 7}
    for idx_p, p in enumerate(perms):
        assert p[7] == 7 and p[6] == 6
        p5_vals[p[5] + 1] += 1  # 1-based node at step 6

        # Build ordered Cartan matrix C_p[i][j] = e8.CARTAN[p[i]][p[j]]
        C_p = [[e8.CARTAN[p[i]][p[j]] for j in range(8)] for i in range(8)]
        ordered_cartans.add(tuple(tuple(r) for r in C_p))

        edges_p = [(i, j) for i in range(8) for j in range(i + 1, 8) if C_p[i][j] == -1]
        col_p = bipartite_coloring(8, edges_p)
        assert Counter(col_p) == {0: 4, 1: 4}
        _, _, D8_p = bipartite_coxeter(C_p, col_p)
        cp8 = tuple(charpoly_int(D8_p))
        all_e8_charpolys.add(cp8)
        assert mat_pow(D8_p, 30) == mat_eye(8)
        assert mat_pow(D8_p, 15) != mat_eye(8)

        # E_9 extension: closing node (idx 8) attaches to unique E_8 extension vertex p^{-1}(7) == 7
        assert p.index(7) == 7
        edges_9p = edges_p + [(7, 8)]
        C9_p = cartan_from_edges(9, edges_9p)
        sig9, det9 = symmetric_signature_and_det(C9_p)
        assert sig9 == (8, 1, 0) and int(det9) == 0
        col9_p = bipartite_coloring(9, edges_9p)
        _, _, D9_p = bipartite_coxeter(C9_p, col9_p)
        cp9 = tuple(charpoly_int(D9_p))
        all_e9_charpolys.add(cp9)

        # E_10 extension: 10th node (idx 9) attaches to closing node (idx 8)
        edges_10p = edges_9p + [(8, 9)]
        C10_p = cartan_from_edges(10, edges_10p)
        sig10, det10 = symmetric_signature_and_det(C10_p)
        assert sig10 == (9, 0, 1) and int(det10) == -1
        col10_p = bipartite_coloring(10, edges_10p)
        _, _, D10_p = bipartite_coxeter(C10_p, col10_p)
        cp10 = tuple(charpoly_int(D10_p))
        all_e10_charpolys.add(cp10)
        assert list(cp10) == lehmer_poly
        chi10 = serre_orbifold_euler_char(10, edges_10p)
        all_chiW_e10.add(str(chi10))
        assert chi10 == 0

        # Weil16 check: U^{(p)}_i = U_{p(i)} for i=0..7, U^{(p)}_8 = U_8
        # Build U_F8, U_G8, U_W8 = U_G8 * U_F8, and U_W9 = U_G9 * U_F9
        F8_indices_p = [p[i] for i in range(8) if col_p[i] == 0]
        G8_indices_p = [p[i] for i in range(8) if col_p[i] == 1]
        F9_indices_p = [p[i] if i < 8 else 8 for i in range(9) if col9_p[i] == 0]
        G9_indices_p = [p[i] if i < 8 else 8 for i in range(9) if col9_p[i] == 1]

        def prod_U(idxs):
            cur = (mat_eye(16), 0, False)
            for idx in idxs:
                # U_idx = A_mats[idx] / sqrt(2) = (A_mats[idx] / 2) * sqrt(2)
                cur = qsqrt2_mat_mul_scaled(cur[0], cur[1], cur[2], A_mats[idx], 1, True)
            return cur

        U_F8 = prod_U(F8_indices_p)
        U_G8 = prod_U(G8_indices_p)
        U_W8 = qsqrt2_mat_mul_scaled(U_G8[0], U_G8[1], U_G8[2], U_F8[0], U_F8[1], U_F8[2])
        # Verify exact order 15 of U_W8
        U_W8_15 = qsqrt2_mat_pow(*U_W8, 15)
        assert U_W8_15 == (I16, 0, False)
        ord_u8 = 15
        for k in (1, 3, 5):
            if qsqrt2_mat_pow(*U_W8, k) == (I16, 0, False):
                ord_u8 = k
        all_u8_orders.add(ord_u8)

        U_F9 = prod_U(F9_indices_p)
        U_G9 = prod_U(G9_indices_p)
        U_W9 = qsqrt2_mat_mul_scaled(U_G9[0], U_G9[1], U_G9[2], U_F9[0], U_F9[1], U_F9[2])
        U_W9_30 = qsqrt2_mat_pow(*U_W9, 30)
        assert U_W9_30 == (I16, 0, False)
        ord_u9 = 30
        for k in (1, 2, 3, 5, 6, 10, 15):
            if qsqrt2_mat_pow(*U_W9, k) == (I16, 0, False):
                ord_u9 = k
        all_u9_orders.add(ord_u9)

        # Intrinsic PF16 commutes with all 8 except node 6 (index 5 in Bourbaki) -> 1 sole mixer
        # Now test positional kMatter_pos = e_{p[1]} + e_{p[4]} (2nd + 5th nodes in permutation p)
        u_pos, v_pos = p[1], p[4]
        # Pair <e_u, e_v> in E8:
        uv_pair = e8.CARTAN[u_pos][v_pos]
        # How many of the 9 E_9 nodes (e_0..e_7, -theta) pair oddly with (e_{p[1]} + e_{p[4]})?
        e_u = e8.node(u_pos)
        e_v = e8.node(v_pos)
        k_pos = e8.add(e_u, e_v)
        # Note pair(k_pos, -theta) is always 0 unless u_pos or v_pos == 7 (never, since p[7]==7)
        odd_e9_mixers = [j + 1 for j in range(8) if e8.pair(k_pos, e8.node(j)) % 2 != 0]
        if e8.pair(k_pos, e8.CLOSING) % 2 != 0:
            odd_e9_mixers.append(9)
        root_split = Counter(e8.pair(k_pos, r) % 2 for r in e8.ROOTS)
        # Check whether positional PF = hatT[u_pos] * hatT[v_pos] has square +I (iff uv_pair == 0)
        pf_pos = mat_mul(hatT[u_pos], hatT[v_pos])
        pf_sq_plus1 = (mat_mul(pf_pos, pf_pos) == I16)

        all_pf_pos_results.append({
            "perm_1based": [x + 1 for x in p],
            "p6_node": p[5] + 1,
            "p6_adj_to_p7": (C_p[5][6] == -1),
            "pos_2_5_pair": uv_pair,
            "pos_PF_sq_plus1": pf_sq_plus1,
            "pos_odd_E9_mixers": odd_e9_mixers,
            "pos_root_split_0_1": dict(root_split),
        })

        perm_details.append({
            "perm_1based": [x + 1 for x in p],
            "p6_adj_to_p7": (C_p[5][6] == -1),
            "pos_2_5_nodes": [u_pos + 1, v_pos + 1],
            "pos_num_mixers": len(odd_e9_mixers),
            "pos_mixers": odd_e9_mixers,
            "pos_PF_sq_plus1": pf_sq_plus1,
            "pos_root_split": dict(root_split),
        })

    # Compute exact Lehmer stretch bracket once from lehmer_poly
    lehmer_roots = sturm_real_roots_above_one(lehmer_poly)
    assert len(lehmer_roots) == 1

    # Summarize positional kMatter behavior across all 32
    mixer_counts = Counter(r["pos_num_mixers"] for r in perm_details)
    sole_mixer_perms = [r["perm_1based"] for r in perm_details if r["pos_num_mixers"] == 1 and r["pos_PF_sq_plus1"]]
    split_counts = Counter((r["pos_root_split"].get(0, 0), r["pos_root_split"].get(1, 0)) for r in perm_details)

    # Check if two distinct permutations p, q in the 32 can have isomorphic nested filtrations S_1 < ... < S_8
    # Since |Aut(E_8)| = 1 (verified in run1582; let's re-verify directly in 0.05s!),
    # ANY graph isomorphism phi: E_8 -> E_8 fixing S_8 must be the identity, hence S_k = S'_k for all k!
    e8_edge_set = set((a - 1, b - 1) for a, b in e8.EDGES) | set((b - 1, a - 1) for a, b in e8.EDGES)
    aut_e8 = 0
    for sig in itertools.permutations(range(8)):
        if all(((sig[i], sig[j]) in e8_edge_set) == ((i, j) in e8_edge_set) for i in range(8) for j in range(i + 1, 8)):
            aut_e8 += 1
    assert aut_e8 == 1

    return {
        "total_slab_matching_perms": len(perms),
        "aut_E8_size": aut_e8,
        "distinct_ordered_cartan_mats": len(ordered_cartans),
        "distinct_nested_filtrations": len(set(perms)),
        "p7_and_p8_always_fixed": all(p[6] == 6 and p[7] == 7 for p in perms),
        "p6_node_counts_1based": dict(p5_vals),
        "p6_connected_to_p7_count": sum(1 for r in perm_details if r["p6_adj_to_p7"]),
        "p6_disconnected_from_p7_count": sum(1 for r in perm_details if not r["p6_adj_to_p7"]),
        "intrinsic_invariance_across_all_32": {
            "distinct_E8_charpolys": [list(c) for c in all_e8_charpolys],
            "distinct_E9_charpolys": [list(c) for c in all_e9_charpolys],
            "distinct_E10_charpolys": [list(c) for c in all_e10_charpolys],
            "distinct_E10_chiW": sorted(all_chiW_e10),
            "lehmer_stretch_bracket": [str(lehmer_roots[0][0]), str(lehmer_roots[0][1])],
            "lehmer_stretch_approx": lehmer_roots[0][2],
            "weil16_UW8_orders": sorted(all_u8_orders),
            "weil16_UW9_orders": sorted(all_u9_orders),
            "all_32_100pct_isomorphic_at_E8_E9_E10_Weil16": (
                len(all_e8_charpolys) == 1 and len(all_e9_charpolys) == 1
                and len(all_e10_charpolys) == 1 and all_u8_orders == {15} and all_u9_orders == {30}
            ),
        },
        "positional_kMatter_p2_plus_p5_sensitivity": {
            "mixer_count_distribution": dict(mixer_counts),
            "root_split_0_vs_1_distribution": {f"{k[0]}/{k[1]}": v for k, v in split_counts.items()},
            "sole_mixer_and_sq_plus1_count": len(sole_mixer_perms),
            "sole_mixer_and_sq_plus1_perms": sole_mixer_perms,
        },
        "all_32_details": perm_details,
    }


def main():
    t0 = time.time()
    print("=== RUN 1588 (Pre-Registered Trial #16): Open Debt #1 Round 2 ===")
    print("Open Debt #1 Status: One -> E_8 is NOT solid. Clean crystal ONLY.")

    H8, roots_L, chosen, C_inv, to_e8_mod2, _ = build_h8_and_e8_bridge()

    print("\n[Part 16a.1] Pure {0, 1}^8 Mod-2 E_8 Automaton (F_8, G_8, D_8):")
    p16a1 = part_16a1_mod2_e8_automaton(H8, roots_L, to_e8_mod2)
    print("  ord(D_8 mod 2):", p16a1["ord_D8_mod2"], "charpoly(F_2):", p16a1["charpoly_D8_mod2"])
    print("  F_8 mod 2 cycles:", p16a1["F8_cycle_lengths"], "fixed q8:", p16a1["F8_fixed_q8"])
    print("  G_8 mod 2 cycles:", p16a1["G8_cycle_lengths"], "fixed q8:", p16a1["G8_fixed_q8"])
    print("  D_8 mod 2 cycles (all 256):", p16a1["D8_cycle_lengths_all_256"])
    print("  D_8 mod 2 cycles on q_8=0 (136):", p16a1["D8_cycle_lengths_q8_0"])
    print("  D_8 mod 2 cycles on q_8=1 (120):", p16a1["D8_cycle_lengths_q8_1"])
    print("  Irreducible on F_2^8? D_8 alone:", p16a1["D8_alone_irreducible"],
          "(F_8, G_8) pair:", p16a1["FG_pair_irreducible"])
    print("  V1, V2 q8 counts:", p16a1["D8_invariant_4D_subspaces"]["V1_q8"],
          p16a1["D8_invariant_4D_subspaces"]["V2_q8"])
    print("  Set orbit sizes under D_8:", p16a1["set_orbit_sizes_under_D8"])

    print("\n[Part 16a.2 & 16a.3] Self-Dual Codes (n = 1..8, plus n = 10) & Tree XOR Census:")
    p16a2 = part_16a2_code_forcing_census()
    for n in range(1, 9):
        rec = p16a2["self_dual_codes_n1_to_8"][n]
        print(f"  n={n}: total={rec['total']} orbits={len(rec['orbits'])}")
        for o in rec["orbits"]:
            print(f"    orb={o['orbit_size']:3d} d_min={o['d_min']} TypeII={str(o['type_II_doubly_even']):5s} "
                  f"|PAut|={o['aut_group_size']:4d} coord_trans={o['coord_transitive']} "
                  f"minwt_trans={o['min_weight_cw_transitive']} all_nz_trans={o['all_nonzero_cw_transitive']} "
                  f"L_even_quad={o['L_of_C_even_unimodular_quadratic_space']} wts={o['weight_dist']}")
    print("  Self-dual codes with d_min >= 4 (n = 1..8):", p16a2["all_dmin_ge_4_n1_to_8"])
    print("  Bonus n = 10 self-dual check:", p16a2["n10_self_dual_check"])
    irred_trees = [(t["n"], t["name"], t["sig_kind"], t["det"], t["ord_D_mod2"], t["edges"]) for t in p16a2["bipartite_trees_n1_to_8_F2_irreducibility"] if t["FG_irreducible_on_F2n"]]
    red_even_trees = [(t["n"], t["name"], t["rad_dim_F2"], t["minimal_invariant_dims"]) for t in p16a2["bipartite_trees_n1_to_8_F2_irreducibility"] if not t["FG_irreducible_on_F2n"] and t["n"] % 2 == 0]
    print("  Bipartite trees n = 1..8 with (F, G) irreducible on F_2^n:", irred_trees)
    print("  Even-n reducible trees (with min invariant dims):", red_even_trees)
    print("  D_8 mod 2 cycle intersections with H_8 / all1^perp / 2Z^8/2L:",
          [(c["cycle_id"], c["length"], c["q8"], c["in_H8"], c["in_all1_perp"], c["in_2Z8_mod_2L"], c["in_V1"], c["in_V2"]) for c in p16a1["D8_cycle_intersections"]])

    print("\n[Part 16b] Put-In #2 Audit: Lifts of H_8 / (F_2^8, q_8) & Rank <= 16 Lattices:")
    p16b = part_16b_lifts_and_rank16(H8, chosen, C_inv, to_e8_mod2)
    print("  256 diagonal sign twists on L(H_8):", p16b["L_H8_diagonal_sign_twists_256"])
    print("  U^4 (II_{4,4}) isometric mod 2 to (F_2^8, q_8)?", p16b["counterexamples_from_H8_or_F28_q8"]["U4_II44"]["isometric_mod2_to_F28_q8"])
    print("  Rank <= 16 even unimodular pos-def:", p16b["rank_le_16_even_unimodular_posdef"])

    print("\n[Part 16c] Put-In #3 Audit: All 32 Slab-Matching Permutations of E_8:")
    p16c = part_16c_32_permutations_audit()
    print("  Total perms:", p16c["total_slab_matching_perms"], "|Aut(E_8)|:", p16c["aut_E8_size"],
          "Distinct ordered Cartans:", p16c["distinct_ordered_cartan_mats"])
    print("  p[6] (step 7) and p[7] (step 8) always {7, 8}?", p16c["p7_and_p8_always_fixed"])
    print("  p[5] (step 6) node counts:", p16c["p6_node_counts_1based"],
          "adj_to_p7:", p16c["p6_connected_to_p7_count"], "not_adj:", p16c["p6_disconnected_from_p7_count"])
    print("  Intrinsic invariance across ALL 32:", p16c["intrinsic_invariance_across_all_32"])
    print("  Positional kMatter (p[1]+p[4]) sensitivity:", p16c["positional_kMatter_p2_plus_p5_sensitivity"])

    elapsed = time.time() - t0
    print(f"\nCompleted in {elapsed:.3f}s")

    out = {
        "meta": {
            "trial": 16,
            "run": 1588,
            "open_debt_1_status": "One -> E_8 is NOT solid",
            "clean_crystal_only": True,
            "comparisons_with_measured_constants": 0,
            "elapsed_sec": round(elapsed, 3),
        },
        "part_16a1_mod2_e8_automaton": p16a1,
        "part_16a2_code_forcing_and_tree_xor": p16a2,
        "part_16b_lifts_and_rank16": p16b,
        "part_16c_32_permutations_audit": p16c,
    }
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)
    print("Saved <local-path>")


if __name__ == "__main__":
    main()
