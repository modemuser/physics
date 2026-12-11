"""Run 1415: Atlas sheet -- The mirror about the stack, storey by storey (8/10 down to 3/15, and the break below 3).

Clean crystal only: pure Python (stdlib only: fractions.Fraction, json, random, collections),
importing from tower.e8, tower.stack, tower.charges, tower.standard_model.
"""
import sys
import json
import random
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, '<local-path>')
from tower import e8, stack, charges, standard_model

# ------------------------------------------------------------------ Exact linear algebra (Fractions)
def edges_N(N):
    E = list(e8.EDGES)
    E += [(k - 1, k) for k in range(9, N + 1)]
    return E

def gram_N(N):
    G = [[2 if i == j else 0 for j in range(N)] for i in range(N)]
    for a, b in edges_N(N):
        G[a - 1][b - 1] = G[b - 1][a - 1] = -1
    return G

def mat_inv(M):
    """Exact inverse of a square matrix using Fractions."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            raise ValueError("Singular matrix")
        if p != c:
            A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]

def form(C, u, v=None):
    v = u if v is None else v
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))

def mirror_C(C, idx, v):
    n = len(C)
    c = sum(C[idx][k] * v[k] for k in range(n))
    return tuple(v[i] - (c if i == idx else 0) for i in range(n))

def mat_det(M):
    return e8.det(M)

def vadd(a, b):
    return tuple(x + y for x, y in zip(a, b))

def vsub(a, b):
    return tuple(x - y for x, y in zip(a, b))

def vscale(c, a):
    return tuple(c * x for x in a)

# ------------------------------------------------------------------ 1. The hinge 8/10
C8 = gram_N(8)
C9 = gram_N(9)
C10 = gram_N(10)
assert C8 == e8.CARTAN
assert C9 == stack.C9
assert C10 == stack.C10

def to_web(t):
    L = t[9]
    f = t[8] - t[9]
    x = tuple(t[i] - t[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)

def from_web(x, L, f):
    t8 = L + f
    return tuple(x[i] + t8 * e8.THETA[i] for i in range(8)) + (t8, L)

def web_pair(y1, y2):
    x1, L1, f1 = y1
    x2, L2, f2 = y2
    return e8.pair(x1, x2) - L1 * f2 - L2 * f1

def web_square(y):
    return web_pair(y, y)

def part1_hinge():
    random.seed(1415)
    for _ in range(2000):
        t = tuple(random.randint(-10, 10) for _ in range(10))
        y = to_web(t)
        assert from_web(*y) == t
        assert form(C10, t) == web_square(y)
        assert form(C10, t) == stack.nrm_formula(t)

        # s_9 (index 8)
        t9 = mirror_C(C10, 8, t)
        x, L, f = y
        p = e8.pair(x, e8.THETA) + L
        assert e8.pair(x, e8.THETA) == x[7]
        y9_pred = (vsub(x, vscale(p, e8.THETA)), L, f + p)
        assert to_web(t9) == y9_pred

        # s_10 (index 9)
        t10 = mirror_C(C10, 9, t)
        y10_pred = (x, f, L)
        assert to_web(t10) == y10_pred

    # On the two stacks (level 0 vs frame 0)
    # Level 0 stack: (x, 0, f). Check s_9 and s_10
    s9_preserves_L0 = True
    s9_preserves_f0 = True
    s10_swaps_stacks = True
    for r in e8.ROOTS:
        for fval in (-1, 0, 1, 2):
            tL0 = from_web(r, 0, fval)
            x9, L9, f9 = to_web(mirror_C(C10, 8, tL0))
            if L9 != 0:
                s9_preserves_L0 = False
            assert x9 == e8.mirror_root(e8.THETA, r)
            assert f9 == fval + e8.pair(r, e8.THETA)

            x10, L10, f10 = to_web(mirror_C(C10, 9, tL0))
            if not (x10 == r and L10 == fval and f10 == 0):
                s10_swaps_stacks = False

        for Lval in (1, 2):
            tf0 = from_web(r, Lval, 0)
            x9, L9, f9 = to_web(mirror_C(C10, 8, tf0))
            if f9 != 0:
                s9_preserves_f0 = False

    # Light directions and nodes
    d1 = from_web((0,) * 8, 0, 1)  # (0, 0, 1): first stack light direction
    d2 = from_web((0,) * 8, 1, 0)  # (0, 1, 0): second stack light direction
    node9 = tuple(1 if i == 8 else 0 for i in range(10))
    node10 = tuple(1 if i == 9 else 0 for i in range(10))
    assert to_web(node9) == (e8.CLOSING, 0, 1)
    assert to_web(node10) == ((0,) * 8, 1, -1)

    s9_d1 = to_web(mirror_C(C10, 8, d1))
    s9_d2 = to_web(mirror_C(C10, 8, d2))
    s10_d1 = to_web(mirror_C(C10, 9, d1))
    s10_d2 = to_web(mirror_C(C10, 9, d2))
    s10_node9 = to_web(mirror_C(C10, 9, node9))
    s10_node10 = to_web(mirror_C(C10, 9, node10))
    middle = from_web((0,) * 8, 1, 1)
    s10_middle = to_web(mirror_C(C10, 9, middle))

    # E8^perp inside E10
    assert all(form(C10, d1, tuple(1 if i == j else 0 for i in range(10))) == 0 for j in range(8))
    assert all(form(C10, d2, tuple(1 if i == j else 0 for i in range(10))) == 0 for j in range(8))
    gram_E8_perp = [[form(C10, d1, d1), form(C10, d1, d2)], [form(C10, d2, d1), form(C10, d2, d2)]]
    assert gram_E8_perp == [[0, -1], [-1, 0]]
    assert form(C10, middle) == -2
    assert form(C10, node10) == 2

    res = {
        "checked_random_vectors": 2000,
        "s9_formula": "(x - ((x, theta) + L)*theta, L, f + (x, theta) + L)",
        "s10_formula": "(x, f, L)",
        "s9_preserves_L0_stack": s9_preserves_L0,
        "s9_preserves_f0_stack": s9_preserves_f0,
        "s10_swaps_L0_and_f0_stacks": s10_swaps_stacks,
        "s9_on_d1_0_0_1": [list(s9_d1[0]), s9_d1[1], s9_d1[2]],
        "s9_on_d2_0_1_0": [list(s9_d2[0]), s9_d2[1], s9_d2[2]],
        "s10_on_d1_0_0_1": [list(s10_d1[0]), s10_d1[1], s10_d1[2]],
        "s10_on_d2_0_1_0": [list(s10_d2[0]), s10_d2[1], s10_d2[2]],
        "s10_on_node9": [list(s10_node9[0]), s10_node9[1], s10_node9[2]],
        "s10_on_node10": [list(s10_node10[0]), s10_node10[1], s10_node10[2]],
        "s10_on_middle_0_1_1": [list(s10_middle[0]), s10_middle[1], s10_middle[2]],
        "E8_perp_gram_in_d1_d2": gram_E8_perp,
    }
    return res

# ------------------------------------------------------------------ 2. Inside E8, storey by storey
def classify_diagram(simple):
    k = len(simple)
    C = [[e8.pair(u, v) for v in simple] for u in simple]
    adj = {i: [j for j in range(k) if j != i and C[i][j] == -1] for i in range(k)}
    assert all(C[i][i] == 2 for i in range(k))
    assert all(C[i][j] in (0, -1) for i in range(k) for j in range(k) if i != j)
    # Check connected
    seen = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    assert len(seen) == k
    degs = [len(adj[i]) for i in range(k)]
    det_val = int(mat_det(C))
    # Closure under reflections of `simple`
    cl = set(simple)
    todo = list(cl)
    while todo:
        v = todo.pop()
        for r in simple:
            w = tuple(int(t) for t in e8.mirror_root(r, v))
            if w not in cl:
                cl.add(w)
                todo.append(w)
    if all(d <= 2 for d in degs):
        ends = [i for i in range(k) if degs[i] <= 1]
        order = [ends[0]]
        while len(order) < k:
            order.append(next(j for j in adj[order[-1]] if j not in order))
        name = "A%d" % k
        return name, order, [], det_val, cl, C
    else:
        br = [i for i in range(k) if degs[i] == 3]
        assert len(br) == 1
        b = br[0]
        # Arm lengths from branch node b
        arms = []
        for nb in adj[b]:
            arm = [nb]
            prev = b
            cur = nb
            while True:
                nxts = [j for j in adj[cur] if j != prev]
                if not nxts:
                    break
                assert len(nxts) == 1
                prev, cur = cur, nxts[0]
                arm.append(cur)
            arms.append(arm)
        arm_lens = sorted(len(a) for a in arms)
        if arm_lens == [1, 1, k - 3]:
            name = "D%d" % k
        elif k == 7 and arm_lens == [1, 2, 3]:
            name = "E7"
        else:
            name = "branched(%s)" % arm_lens
        return name, list(range(k)), [(b, arms)], det_val, cl, C

def part2_complements(SM):
    by_idx = {r["i"]: r for r in SM["rows"]}
    out = []
    beta_chains = {}
    for n in range(7, 0, -1):
        bl = e8.blind(n)
        pos = [v for v in bl if e8.height(v) > 0]
        posset = set(pos)
        simple_pos = [v for v in pos if not any(vsub(v, u) in posset for u in pos)]
        name, order, branches, det_val, cl, C = classify_diagram(simple_pos)
        assert cl == set(bl), (n, len(cl), len(bl))
        simple_ordered = [simple_pos[i] for i in order]

        # Also check chain {node(n+2)..node(8), CLOSING} (0-based indices n+1..7) for n >= 3
        chain_info = None
        if n >= 3:
            chain = [e8.node(j) for j in range(n + 1, 8)] + [e8.CLOSING]
            cname, corder, _, cdet, ccl, cC = classify_diagram(chain)
            assert ccl == set(bl) and cname == "A%d" % (8 - n)
            assert corder == list(range(8 - n))
            beta_chains[n] = chain
            chain_info = {"name": cname, "det": cdet, "roots": [list(v) for v in chain]}
        elif n == 2:
            # Check D6 simple system obtained by attaching beta to node 6 of the n=3 chain
            d6_alt = [e8.node(4), e8.node(5), e8.node(6), e8.node(7), e8.CLOSING, (1, 1, 2, 2, 1, 0, 0, 0)]
            dname, _, dbranches, ddet, dcl, _ = classify_diagram(d6_alt)
            assert dcl == set(bl) and dname == "D6"
            chain_info = {"name": dname, "det": ddet, "roots": [list(v) for v in d6_alt], "branch_index": dbranches[0][0]}

        # Check node labels of simple_ordered
        node_names = {}
        for idx_s, v in enumerate(simple_ordered):
            found = [j + 1 for j in range(8) if v == e8.node(j)]
            if found:
                node_names[idx_s] = "node %d" % found[0]
            elif v == e8.CLOSING:
                node_names[idx_s] = "closing (-theta)"
            elif v == (1, 1, 2, 2, 1, 0, 0, 0):
                node_names[idx_s] = "beta=(1,1,2,2,1,0,0,0)"
            else:
                node_names[idx_s] = "root%s" % (list(v),)

        branch_desc = []
        for b, arms in branches:
            branch_desc.append({
                "branch_root": list(simple_ordered[b]),
                "branch_label": node_names[b],
                "arms": [
                    [{"root": list(simple_ordered[i]), "label": node_names[i]} for i in arm]
                    for arm in arms
                ],
                "arm_lengths": sorted(len(arm) for arm in arms),
            })

        # Check v_0 (node 1) values in positive roots of blind(n)
        v0_counts = Counter(v[0] for v in pos)

        # Standard model labelling of EVERY root in blind(n)
        grp_counts = Counter()
        kind_counts = Counter()
        mult_counts = Counter()
        mem_counts = Counter()
        slab_counts = Counter()
        cell_counts = Counter()
        carrier_pairs = []
        root_records = []
        for v in bl:
            rec = by_idx[e8.INDEX[v]]
            grp_counts[rec["g"]] += 1
            kind_counts[rec["kind"]] += 1
            mult_counts[rec["mult"]] += 1
            if rec["mem"] is not None:
                mem_counts[(rec["mem"], rec["ck"])] += 1
            slab_counts[rec["st"]] += 1
            cell_counts[rec["cell"]] += 1
            if rec["g"] == "nocharge":
                cp_pair = SM["ones"][tuple(v[5:8])]
                carrier_pairs.append({"root": list(v), "from": list(cp_pair[0]), "to": list(cp_pair[1]), "st": rec["st"]})
            root_records.append({
                "i": rec["i"],
                "v": list(v),
                "g": rec["g"],
                "kind": rec["kind"],
                "mult": rec["mult"],
                "mem": rec["mem"],
                "ck": rec["ck"],
                "cp": rec["cp"],
                "st": rec["st"],
                "hub": rec["hub"],
                "c": rec["c"],
                "T3": rec["T3"],
                "Y": rec["Y"],
                "Q": rec["Q"],
                "cell": rec["cell"],
                "name": rec["name"],
            })

        out.append({
            "n": n,
            "num_roots": len(bl),
            "diagram": name,
            "det": det_val,
            "simple_pos_ordered": [{"root": list(v), "label": node_names[i]} for i, v in enumerate(simple_ordered)],
            "branches": branch_desc,
            "chain_system": chain_info,
            "pos_v1_coeff_counts": dict(sorted(v0_counts.items())),
            "sm_groups": dict(sorted(grp_counts.items())),
            "sm_kinds": dict(sorted(kind_counts.items())),
            "sm_multiplets": dict(sorted(mult_counts.items())),
            "sm_members": {"%s (%s)" % k: val for k, val in sorted(mem_counts.items())},
            "sm_slabs": dict(sorted(slab_counts.items())),
            "sm_cells": dict(sorted(cell_counts.items())),
            "carrier_pairs": carrier_pairs,
            "roots": root_records,
        })
    return out, beta_chains

# ------------------------------------------------------------------ 3. The glue inside E8 (n = 3..7)
def part3_glue(SM, beta_chains):
    by_idx = {r["i"]: r for r in SM["rows"]}
    out = []
    for n in range(7, 2, -1):
        m = 8 - n
        q = m + 1  # 9 - n
        betas = beta_chains[n]  # length m, Gram = A_m
        Am = [[e8.pair(betas[i], betas[j]) for j in range(m)] for i in range(m)]
        Am_inv = mat_inv(Am)
        # Fundamental weights of A_m in Q^8
        ws = []
        for i in range(m):
            vec = tuple(sum(Am_inv[i][j] * betas[j][k] for j in range(m)) for k in range(8))
            ws.append(vec)
            for j in range(m):
                assert sum(vec[a] * e8.CARTAN[a][b] * betas[j][b] for a in range(8) for b in range(8)) == (1 if i == j else 0)
        # Storey L_n Gram and inverse
        Ln_nodes = [e8.node(j) for j in range(n)]
        GL = [row[:n] for row in e8.CARTAN[:n]]
        GL_inv = mat_inv(GL)
        assert int(mat_det(GL)) == q

        st_n_set = set(e8.storey(n))
        bl_n_set = set(e8.blind(n))

        classes = defaultdict(list)
        piA_sq_mod2 = defaultdict(set)
        piL_sq_mod2 = defaultdict(set)

        for v in e8.ROOTS:
            p = [e8.pair(v, betas[i]) for i in range(m)]
            cls_idx = sum((i + 1) * p[i] for i in range(m)) % q
            # Direct rational projection onto A_m and L_n
            piA = tuple(sum(p[i] * ws[i][k] for i in range(m)) for k in range(8))
            pL = [e8.pair(v, Ln_nodes[j]) for j in range(n)]
            piL = tuple(sum(GL_inv[i][j] * pL[j] for j in range(n)) if k < n else F(0) for k in range(8) for i in ([k] if k < n else [0]))
            # Wait: check v == piL + piA
            assert all(F(v[k]) == piL[k] + piA[k] for k in range(8))
            assert sum(piL[a] * e8.CARTAN[a][b] * piA[b] for a in range(8) for b in range(8)) == 0
            sqA = sum(piA[a] * e8.CARTAN[a][b] * piA[b] for a in range(8) for b in range(8))
            sqL = sum(piL[a] * e8.CARTAN[a][b] * piL[b] for a in range(8) for b in range(8))
            assert sqA + sqL == 2
            # Verify piA - cls_idx * w_1 is in A_m (integers in beta basis!)
            diff = tuple(piA[k] - cls_idx * ws[0][k] for k in range(8))
            # Express diff in beta basis: coeffs = Am_inv * [pair(diff, beta_j)]
            dp = [sum(diff[a] * e8.CARTAN[a][b] * betas[j][b] for a in range(8) for b in range(8)) for j in range(m)]
            dcoeff = [sum(Am_inv[i][j] * dp[j] for j in range(m)) for i in range(m)]
            assert all(x.denominator == 1 for x in dcoeff)

            classes[cls_idx].append(v)
            piA_sq_mod2[cls_idx].add(sqA % 2)
            piL_sq_mod2[cls_idx].add(sqL % 2)

        assert all(len(piA_sq_mod2[c]) == 1 and len(piL_sq_mod2[c]) == 1 for c in range(q))
        assert set(classes[0]) == (st_n_set | bl_n_set)
        assert len(classes[0]) == len(st_n_set) + len(bl_n_set)

        cls_summary = []
        for c in range(q):
            vs = classes[c]
            sqA_m2 = next(iter(piA_sq_mod2[c]))
            sqL_m2 = next(iter(piL_sq_mod2[c]))
            assert (sqA_m2 + sqL_m2) % 2 == 0
            grps = Counter()
            mults = Counter()
            cells = Counter()
            mems = Counter()
            in_storey = sum(1 for v in vs if v in st_n_set)
            in_comp = sum(1 for v in vs if v in bl_n_set)
            for v in vs:
                rec = by_idx[e8.INDEX[v]]
                grps[rec["g"]] += 1
                mults[rec["mult"]] += 1
                cells[rec["cell"]] += 1
                if rec["mem"] is not None:
                    mems[(rec["mem"], rec["ck"])] += 1
            cls_summary.append({
                "class": c,
                "count": len(vs),
                "in_storey": in_storey,
                "in_complement": in_comp,
                "piA_sq_mod2": str(sqA_m2),
                "piL_sq_mod2": str(sqL_m2),
                "sm_groups": dict(sorted(grps.items())),
                "sm_multiplets": dict(sorted(mults.items())),
                "sm_cells": dict(sorted(cells.items())),
                "sm_members": {"%s (%s)" % k: val for k, val in sorted(mems.items())},
            })

        out.append({
            "n": n,
            "m": m,
            "glue_order": q,
            "class_counts": [len(classes[c]) for c in range(q)],
            "classes": cls_summary,
        })
    return out

# ------------------------------------------------------------------ 4. Beside the web (m = 1..5, E11..E15)
def enumerate_Am_vectors(m, max_sq=10):
    """Exact enumeration of A_m vectors of square <= max_sq via zero-sum (m+1)-tuples in Z^{m+1}."""
    by_sq = defaultdict(list)
    cur = [0] * (m + 1)

    def rec(idx, cur_sum, cur_sq):
        if idx == m:
            last = -cur_sum
            tot_sq = cur_sq + last * last
            if tot_sq <= max_sq:
                cur[m] = last
                # Convert z = (z_0, ..., z_m) to k_j = sum_{i=0}^{j-1} z_i
                k = []
                s = 0
                for j in range(m):
                    s += cur[j]
                    k.append(s)
                by_sq[tot_sq].append(tuple(k))
            return
        rem_max = max_sq - cur_sq
        lim = 0
        while (lim + 1) * (lim + 1) <= rem_max:
            lim += 1
        for val in range(-lim, lim + 1):
            cur[idx] = val
            rec(idx + 1, cur_sum + val, cur_sq + val * val)

    rec(0, 0, 0)
    return by_sq

def Am_form(k):
    m = len(k)
    return 2 * sum(x * x for x in k) - 2 * sum(k[i] * k[i + 1] for i in range(m - 1))

def storey_disc_squares(n):
    """For n = 3..7, find cyclic generator of L_n^* / L_n and exact ordered squares mod 2."""
    q = 9 - n
    GL = [row[:n] for row in e8.CARTAN[:n]]
    GL_inv = mat_inv(GL)
    # Search columns and pairs of columns of GL_inv for an element of exact order q
    cands = [tuple(GL_inv[i][j] for i in range(n)) for j in range(n)]
    cands += [tuple(GL_inv[i][a] + GL_inv[i][b] for i in range(n)) for a in range(n) for b in range(a + 1, n)]

    def order_mod1(vec):
        d = 1
        for x in vec:
            d = (d * x.denominator) // _gcd(d, x.denominator)
        return d

    gen = next(c for c in cands if order_mod1(c) == q)
    # Wait: make sure gen matches the pairing order inside E8 if needed; check all k*gen squares mod 2
    vals = []
    for k in range(q):
        kv = tuple(k * x for x in gen)
        sq = sum(kv[a] * GL[a][b] * kv[b] for a in range(n) for b in range(n))
        vals.append(sq % 2)
    return gen, vals

def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def part4_beside_web():
    omega = from_web((0,) * 8, 0, -1)
    assert omega == (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
    for i in range(10):
        ei = tuple(1 if j == i else 0 for j in range(10))
        assert form(C10, omega, ei) == (1 if i == 9 else 0)

    random.seed(141504)
    out = []
    for m in range(1, 6):
        N = 10 + m
        CN = gram_N(N)
        det_CN = int(mat_det(CN))
        assert det_CN == 9 - N

        # Basis v_1, ..., v_m of A_m inside E_(10+m)
        v1 = omega + (1,) + (0,) * (m - 1)
        vs = [v1] + [tuple(1 if i == 10 + j else 0 for i in range(N)) for j in range(1, m)]
        for j in range(m):
            for i in range(10):
                ei = tuple(1 if a == i else 0 for a in range(N))
                assert form(CN, vs[j], ei) == 0
        G_piece = [[form(CN, vs[a], vs[b]) for b in range(m)] for a in range(m)]
        expected_Am = [[2 if a == b else (-1 if abs(a - b) == 1 else 0) for b in range(m)] for a in range(m)]
        assert G_piece == expected_Am

        def to_split(c):
            t = c[:10]
            ks = c[10:]
            k1 = ks[0]
            y_vec = tuple(t[i] - k1 * omega[i] for i in range(10))
            return to_web(y_vec), ks

        def from_split(y, ks):
            y_vec = from_web(*y)
            t = tuple(y_vec[i] + ks[0] * omega[i] for i in range(10))
            return t + tuple(ks)

        # Verify on 2000 random vectors
        for _ in range(2000):
            c = tuple(random.randint(-5, 5) for _ in range(N))
            y, ks = to_split(c)
            assert from_split(y, ks) == c
            assert form(CN, c) == web_square(y) + Am_form(ks)

            x, L, f = y
            # s_10 (index 9)
            c10 = mirror_C(CN, 9, c)
            y10, ks10 = to_split(c10)
            assert y10 == (x, f, L) and ks10 == ks

            # s_11 (index 10)
            c11 = mirror_C(CN, 10, c)
            y11, ks11 = to_split(c11)
            k1 = ks[0]
            k2 = ks[1] if m >= 2 else 0
            assert y11 == (x, L, f + L - 2 * k1 + k2)
            assert ks11 == (L - k1 + k2,) + ks[1:]

            # s_12 .. s_(10+m) (indices 11 .. 9+m)
            for j in range(1, m):
                cj = mirror_C(CN, 10 + j, c)
                yj, ksj = to_split(cj)
                assert yj == y
                kprev = ks[j - 1]
                knext = ks[j + 1] if j + 1 < m else 0
                expected_ks = ks[:j] + (kprev - ks[j] + knext,) + ks[j + 1:]
                assert ksj == expected_ks

        # Enumerate A_m vectors up to square 10
        by_sq = enumerate_Am_vectors(m, max_sq=10)
        sq_counts = {}
        for sq in range(0, 12, 2):
            vecs = by_sq.get(sq, [])
            for kv in vecs:
                assert Am_form(kv) == sq
            sq_counts[sq] = len(vecs)
        nonzero_sqs = [sq for sq in range(2, 12, 2) if sq_counts[sq] > 0]
        web_targets = [
            {"A_m_square": sq, "count": sq_counts[sq], "web_square": 2 - sq, "m_web": (sq - 2) // 2}
            for sq in nonzero_sqs
        ]

        # Dual class generators (fundamental weights of A_m inside E_(10+m))
        Am_inv = mat_inv(G_piece)
        ws_N = []
        for i in range(m):
            w = tuple(sum(Am_inv[i][j] * vs[j][a] for j in range(m)) for a in range(N))
            ws_N.append(w)
            for a in range(10):
                assert sum(w[r] * CN[r][a] for r in range(N)) == 0
            for b in range(m):
                assert sum(w[r] * CN[r][10 + b] for r in range(N)) == (1 if i == b else 0)
        w1 = ws_N[0]
        w1_sq = sum(w1[a] * CN[a][b] * w1[b] for a in range(N) for b in range(N))
        assert w1_sq == F(m, m + 1)
        piece_sq_mod2 = [(F(k * k) * w1_sq) % 2 for k in range(m + 1)]

        n_storey = 8 - m
        st_gen, st_sq_mod2 = storey_disc_squares(n_storey)
        # Check exact negative match (as multisets and class-for-class with possible sign flip on generator)
        neg_piece_set = {(-x) % 2 for x in piece_sq_mod2}
        assert neg_piece_set == set(st_sq_mod2)
        assert sorted((-x) % 2 for x in piece_sq_mod2) == sorted(st_sq_mod2)

        out.append({
            "m": m,
            "N": N,
            "det_CN": det_CN,
            "basis_vs": [list(v) for v in vs],
            "gram_piece": G_piece,
            "checked_random_vectors": 2000,
            "s10_action": "(x, L, f; k) -> (x, f, L; k)",
            "s11_action": "(x, L, f; k_1, ...) -> (x, L, f + L - 2*k_1 + k_2; L - k_1 + k_2, ...)",
            "s12_plus_action": "fixes y = (x, L, f) completely; reflects k_j -> k_{j-1} - k_j + k_{j+1}",
            "squares_up_to_10": {str(sq): sq_counts[sq] for sq in range(0, 12, 2)},
            "nonzero_squares_up_to_10": nonzero_sqs,
            "web_targets": web_targets,
            "w1_in_EN": [str(x) for x in w1],
            "w1_square": str(w1_sq),
            "piece_class_squares_mod2": [str(x) for x in piece_sq_mod2],
            "mirrored_storey": n_storey,
            "storey_gen": [str(x) for x in st_gen],
            "storey_class_squares_mod2": [str(x) for x in st_sq_mod2],
            "forms_are_exact_negatives_mod2": True,
        })
    return out

def main():
    SM = standard_model.build()
    p1 = part1_hinge()
    p2, beta_chains = part2_complements(SM)
    p3 = part3_glue(SM, beta_chains)
    p4 = part4_beside_web()

    results = {
        "part1_hinge_8_10": p1,
        "part2_complements_in_E8": p2,
        "part3_glue_in_E8": p3,
        "part4_beside_web": p4,
    }
    with open('<local-path>', 'w') as fh:
        json.dump(results, fh, indent=2)

    print("=== PART 1: HINGE 8/10 ===")
    print("Checked 2000 random vectors: exact match.")
    print("s9 preserves L=0:", p1["s9_preserves_L0_stack"], "| preserves f=0:", p1["s9_preserves_f0_stack"])
    print("s10 swaps L=0 and f=0:", p1["s10_swaps_L0_and_f0_stacks"])
    print("s9(d1) =", p1["s9_on_d1_0_0_1"], "| s9(d2) =", p1["s9_on_d2_0_1_0"])
    print("s10(d1) =", p1["s10_on_d1_0_0_1"], "| s10(d2) =", p1["s10_on_d2_0_1_0"])
    print("E8^perp Gram in (d1, d2):", p1["E8_perp_gram_in_d1_d2"])

    print("\n=== PART 2: COMPLEMENTS IN E8 ===")
    for item in p2:
        print(f"n={item['n']}: {item['num_roots']} roots, diagram={item['diagram']}, det={item['det']}, v1_pos_coeffs={item['pos_v1_coeff_counts']}")
        print(f"   simple_pos: {[s['label'] for s in item['simple_pos_ordered']]}")
        if item["branches"]:
            b = item["branches"][0]
            print(f"   branch at {b['branch_label']}, arm lengths={b['arm_lengths']}, arms={[[x['label'] for x in arm] for arm in b['arms']]}")
        print(f"   groups={item['sm_groups']}")
        print(f"   multiplets={item['sm_multiplets']}")
        print(f"   members={item['sm_members']}")
        print(f"   slabs={item['sm_slabs']}")
        if item['n'] >= 5:
            print(f"   carrier_pairs={[(cp['from'], cp['to'], cp['st']) for cp in item['carrier_pairs']]}")

    print("\n=== PART 3: GLUE IN E8 (n=3..7) ===")
    for item in p3:
        print(f"n={item['n']} (A{item['m']}, order {item['glue_order']}): counts={item['class_counts']}")
        for c in item["classes"]:
            print(f"   class {c['class']}: count={c['count']} (storey={c['in_storey']}, comp={c['in_complement']}), piA^2={c['piA_sq_mod2']}, piL^2={c['piL_sq_mod2']}, groups={c['sm_groups']}")
            if c['sm_members']:
                print(f"      members={c['sm_members']}")
            if item["n"] == 4:
                print(f"      cells={c['sm_cells']}")

    print("\n=== PART 4: BESIDE THE WEB (m=1..5) ===")
    for item in p4:
        print(f"m={item['m']} (E{item['N']}, det={item['det_CN']}): squares<=10={item['squares_up_to_10']}")
        print(f"   w1^2={item['w1_square']}, piece_mod2={item['piece_class_squares_mod2']} vs storey {item['mirrored_storey']} mod2={item['storey_class_squares_mod2']}")
        print(f"   web targets: {[(t['web_square'], t['m_web'], t['count']) for t in item['web_targets']]}")

if __name__ == "__main__":
    main()
